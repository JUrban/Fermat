(* ========================================================================= *)
(* Modularity lifting, the final assembly for levels without squares: a      *)
(* semistable elliptic curve over the rationals that is residually modular   *)
(* at an odd prime p of a level in which no square of a prime other than p   *)
(* divides is modular of its exact conductor.                                *)
(*                                                                           *)
(* The two top theorems:                                                     *)
(*   ML_H_ML3_SQF  for k an algebraic closure of the rationals and w a       *)
(*                 semistable integral model with nonzero discriminant and   *)
(*                 irreducible 3-torsion: if w is residually modular at 3 of *)
(*                 a level M > 0 in which no square of a prime other than 3  *)
(*                 divides, if no inertia group at 3 fixes a nonzero         *)
(*                 3-torsion point when 9 divides M, and if not (w is good   *)
(*                 at 3, 3 divides a_3 - 1 or a_3 + 1, and 3 divides M),     *)
(*                 then ec_modular_exact_conductor w;                        *)
(*   ML_H_ML_SQF   the same for p = 3 or 5 and a level M that p^2 does not   *)
(*                 divide.                                                   *)
(* The reduction of Fermat's Last Theorem to the Frey curve                  *)
(* (FLT/fermat_reduction_sqf.ml) rests on them.                              *)
(*                                                                           *)
(* The level of the hypothesis has no square of a prime other than p, so the *)
(* descent to the minimal level never passes from q^2 to q, and the three    *)
(* lifts (FLT/ml_frame_lift2.ml) end in an eigenform of a SQUAREFREE         *)
(* level, to which ML_EXACT_SQF applies directly. The statements on the      *)
(* square of a prime in the level (the step from q^2 to q of the descent;    *)
(* the descent from a level with squares to a squarefree level) are not      *)
(* used, and their inputs do not occur.                                      *)
(*                                                                           *)
(* The statements, in the order of the file (RM M = ec_residually_modular_   *)
(* of_level (A1,..,A6) p M; SQF M = no square of a prime other than p        *)
(* divides M).                                                               *)
(*   MLTOP2_DESCENT_SQF  (arithmetic) a property R of levels that goes from  *)
(*      a squarefree M to M DIV q at a prime q <> p dividing M with U q,     *)
(*      where U q holds at the primes q <> p not dividing a level with R:    *)
(*      every level M <> 0 with R M, without p^2 and with SQF M, has a       *)
(*      squarefree divisor N with R N whose primes other than p are exactly  *)
(*      the primes q with not U q.                                           *)
(*   MLTOP_SKELETON_SQF  (arithmetic) the case analysis at p.                *)
(*   MLTOP2_SKELETON3    (arithmetic) the case of a level divisible by 9.    *)
(*   ML_MIN_LEVEL_SQF    RM M, p^2 not dividing M, SQF M: then RM N for a    *)
(*      squarefree divisor N of M whose primes other than p are exactly the  *)
(*      primes at which the p-torsion is ramified.                           *)
(*   ML_MAIN_SQF         the text of ML_H_ML_SQF for every odd prime p, the  *)
(*      model as a tuple and k on any type.                                  *)
(*   ML_MAIN3_SQF        the text of ML_H_ML3_SQF in the same form.          *)
(*   ML_H_ML3_SQF, ML_H_ML_SQF   the two tops.                               *)
(*                                                                           *)
(* How the proofs go.                                                        *)
(*  - ML_MIN_LEVEL_SQF is MLTOP2_DESCENT_SQF at R = RM and U = "unramified   *)
(*    at", with the two steps ML_LL_Q (the squarefree step) and ML_LL_UNR    *)
(*    (unramified outside the level).                                        *)
(*  - ML_MAIN_SQF is the case analysis MLTOP_SKELETON_SQF. If the model is   *)
(*    good at p, ML_ATP_GOOD_LEVEL gives a level prime to p, the descent     *)
(*    MLTOP2_DESCENT_SQF with the two steps a minimal one, and ML_LIFT_GOOD2 *)
(*    an eigenform of a squarefree level with the coefficients of the curve. *)
(*    If it is bad at p and residually modular of SOME squarefree level      *)
(*    prime to p, a minimal level below that level and ML_LIFT_MULT_OLD2. If *)
(*    it is bad at p and there is no such level, the minimal level below M   *)
(*    is divisible by p, it is N0 * p, and ML_LIFT_MULT_NEW2 applies. In     *)
(*    each case ML_EXACT_SQF concludes.                                      *)
(*  - ML_MAIN3_SQF: if 9 divides M, ML_ATP_LEVEL3 lowers the level to 3 M'   *)
(*    with 3 not dividing M' (a divisor of M: it has SQF); then ML_MAIN_SQF  *)
(*    at p = 3.                                                              *)
(*  - The tops are ML_MAIN3_SQF and ML_MAIN_SQF at k:(real#num)ring.         *)
(*                                                                           *)
(* The inputs. A theorem that this file takes from another file can carry    *)
(* antecedents between its binders and the hypotheses of its statement,      *)
(* which begin with qbar_setting k. The file reads them off each theorem     *)
(* that it uses and passes them on (mltop2_open, mltop2_close).              *)
(*                                                                           *)
(* The first section has the arithmetic of the levels, with no constant of   *)
(* modular forms or curves. No new definitions.                              *)
(*                                                                           *)
(* Loading. The needs lines, each with a theorem or constant that this file  *)
(* takes from it:                                                            *)
(*   FLT/ml_frame_lift2.ml    ML_LIFT_GOOD2, ML_LIFT_MULT_OLD2               *)
(*   FLT/ml_frame_lift2_new.ml                                               *)
(*                                 ML_LIFT_MULT_NEW2                         *)
(*   FLT/ml_q_llq.ml          ML_LL_Q                                        *)
(*   FLT/flt_regular.ml       (no name: it is read here, under the           *)
(*                                 calls prioritize_int, _num, _real,        *)
(*                                 _complex, as the checked files of the     *)
(*                                 tree read it)                             *)
(*   FLT/fermat_reduction.ml  nothing: it stands for the order               *)
(*                                 in which the files are read; after the    *)
(*                                 calls prioritize_int, _num, _complex,     *)
(*                                 _real                                     *)
(*   FLT/ml_frame_resrep.ml   ML_LL_UNR                                      *)
(*   FLT/ml_frame_exact.ml    ML_EXACT_SQF                                   *)
(*   FLT/ml_frame_atpgood.ml  ML_ATP_GOOD_LEVEL                              *)
(*   FLT/ml_p_level3_join.ml  ML_ATP_LEVEL3                                  *)
(*   FLT/ml_aut_t1.ml         nothing: it stands for the order               *)
(*                                 in which the files are read               *)
(* type_invention_error is switched off before every needs line and put back *)
(* after the last one. For its own text the file calls prioritize_complex,   *)
(* _real, _int, _num (the natural numbers on top) with type_invention_error  *)
(* on, and puts the_interface and the flag back at the end.                  *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 10 theorems of this file are kept.   *)

let ml_frame_top2_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_frame_lift2.ml";;
type_invention_error := false;;
needs "FLT/ml_frame_lift2_new.ml";;
type_invention_error := false;;
needs "FLT/ml_q_llq.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/flt_regular.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/fermat_reduction.ml";;
type_invention_error := false;;
needs "FLT/ml_frame_resrep.ml";;
type_invention_error := false;;
needs "FLT/ml_frame_exact.ml";;
type_invention_error := false;;
needs "FLT/ml_frame_atpgood.ml";;
type_invention_error := false;;
needs "FLT/ml_p_level3_join.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_t1.ml";;
type_invention_error := ml_frame_top2_saved_tie;;

let ml_frame_top2_saved_interface = !the_interface;;
prioritize_complex();;
prioritize_real();;
prioritize_int();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* The arithmetic of the levels. No constant of modular forms or of curves   *)
(* occurs: R is a property of levels, U one of primes.                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The descent to a minimal level, by induction on the level. The level has  *)
(* no square of a prime (p^2 and the squares of the other primes are         *)
(* excluded), so it is squarefree, and so is every divisor: while a prime    *)
(* q <> p with U q divides M, pass to M DIV q.                               *)
(* ------------------------------------------------------------------------- *)

let MLTOP2_DESCENT_SQF = prove
 (`!p (R:num->bool) (U:num->bool).
     prime p /\
     (!M q. squarefree M /\ prime q /\ ~(q = p) /\ q divides M /\ U q /\ R M
            ==> R (M DIV q)) /\
     (!M q. ~(M = 0) /\ prime q /\ ~(q = p) /\ ~(q divides M) /\ R M ==> U q)
     ==> !M. ~(M = 0) /\ ~(p EXP 2 divides M) /\
             (!q. prime q /\ ~(q = p) ==> ~(q EXP 2 divides M)) /\ R M
             ==> ?N. N divides M /\ squarefree N /\
                     (!q. prime q /\ ~(q = p) ==> (q divides N <=> ~U q)) /\
                     R N`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `M:num` THEN
  DISCH_THEN(LABEL_TAC "ih") THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!q. prime q /\ q divides M /\ (R:num->bool) (M DIV q)
        ==> ?N. N divides M /\ squarefree N /\
                (!q. prime q /\ ~(q = p) ==> (q divides N <=> ~U q)) /\ R N`
  (LABEL_TAC "desc") THENL
   [X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    UNDISCH_TAC `(q:num) divides (M:num)` THEN
    GEN_REWRITE_TAC LAND_CONV [divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC) THEN
    SUBGOAL_THEN `(q * d) DIV q = d` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC DIV_MULT THEN ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    USE_THEN "ih" (MP_TAC o SPEC `d:num`) THEN ANTS_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE
        `2 * (d:num) <= (q:num) * d /\ ~(d = 0) ==> d < q * d`) THEN
      ASM_SIMP_TAC[LE_MULT_RCANCEL; PRIME_GE_2] THEN ASM_MESON_TAC[MULT_EQ_0];
      ALL_TAC] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_MESON_TAC[MULT_EQ_0]; ASM_MESON_TAC[DIVIDES_LMUL];
        ASM_MESON_TAC[DIVIDES_LMUL]; ASM_REWRITE_TAC[]];
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[DIVIDES_LMUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `squarefree M` ASSUME_TAC THENL
   [REWRITE_TAC[SQUAREFREE_PRIME] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `?q. prime q /\ ~(q = p) /\ q divides M /\ (U:num->bool) q`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
    USE_THEN "desc" MATCH_MP_TAC THEN EXISTS_TAC `q:num` THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `M:num` THEN ASM_REWRITE_TAC[DIVIDES_REFL] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The case analysis at p. R and U as in MLTOP2_DESCENT_SQF; gd stands for   *)
(* "the curve is good at p", xc for the clause on a_p, hng for the           *)
(* conclusion. The antecedents: p prime; the two steps of the descent; a     *)
(* level prime to p when gd holds; the conclusion from a minimal level prime *)
(* to p, for gd and for ~gd; the conclusion from a minimal level N0 * p when *)
(* ~gd holds and no squarefree level prime to p has R. In the last case the  *)
(* minimal level N1 below M is divisible by p, since N1 would be such a      *)
(* level, and N1 = p * d with d squarefree and prime to p. A divisor of M    *)
(* has no square of a prime other than p, as M has none.                     *)
(* ------------------------------------------------------------------------- *)

let MLTOP_SKELETON_SQF = prove
 (`!p (R:num->bool) (U:num->bool) (gd:bool) (xc:bool) (hng:bool).
     prime p /\
     (!M q. squarefree M /\ prime q /\ ~(q = p) /\ q divides M /\ U q /\ R M
            ==> R (M DIV q)) /\
     (!M q. ~(M = 0) /\ prime q /\ ~(q = p) /\ ~(q divides M) /\ R M
            ==> U q) /\
     (!M. gd /\ ~(M = 0) /\ R M /\ ~(p EXP 2 divides M) /\
          ~(gd /\ xc /\ p divides M)
          ==> ?M'. M' divides M /\ ~(p divides M') /\ R M') /\
     (!N0. gd /\ squarefree N0 /\
           (!q. prime q /\ ~(q = p) ==> (q divides N0 <=> ~U q)) /\
           ~(p divides N0) /\ R N0 ==> hng) /\
     (!N0. ~gd /\ squarefree N0 /\
           (!q. prime q /\ ~(q = p) ==> (q divides N0 <=> ~U q)) /\
           ~(p divides N0) /\ R N0 ==> hng) /\
     (!N0. ~gd /\ squarefree N0 /\
           (!q. prime q /\ ~(q = p) ==> (q divides N0 <=> ~U q)) /\
           ~(p divides N0) /\
           ~(?N'. ~(N' = 0) /\ ~(p divides N') /\ squarefree N' /\ R N') /\
           R (N0 * p) ==> hng)
     ==> !M. 0 < M /\ R M /\ ~(p EXP 2 divides M) /\
             (!q. prime q /\ ~(q = p) ==> ~(q EXP 2 divides M)) /\
             ~(gd /\ xc /\ p divides M)
             ==> hng`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
      (zip ["pr";"llq";"unr";"atp";"lg";"lo";"ln"] (CONJUNCTS th))) THEN
  X_GEN_TAC `M:num` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~(M = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `R:num->bool`; `U:num->bool`]
    MLTOP2_DESCENT_SQF) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "pr" ACCEPT_TAC; USE_THEN "llq" ACCEPT_TAC;
      USE_THEN "unr" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "min")] THEN
  ASM_CASES_TAC `gd:bool` THENL
   [USE_THEN "atp" (MP_TAC o SPEC `M:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `M':num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~(M' = 0)` ASSUME_TAC THENL
     [ASM_SMT_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
    USE_THEN "min" (MP_TAC o SPEC `M':num`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[DIVIDES_TRANS; DIVIDES_REXP; DIVIDES_REFL;
                      ARITH_RULE `~((2:num) = 0)`];
        ASM_SMT_TAC[DIVIDES_TRANS]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `N0:num` STRIP_ASSUME_TAC) THEN
    USE_THEN "lg" MATCH_MP_TAC THEN EXISTS_TAC `N0:num` THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[DIVIDES_TRANS];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `?N'. ~(N' = 0) /\ ~(p divides N') /\ squarefree N' /\ (R:num->bool) N'`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `N':num` STRIP_ASSUME_TAC) THEN
    USE_THEN "min" (MP_TAC o SPEC `N':num`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `squarefree N'` THEN REWRITE_TAC[SQUAREFREE_PRIME] THEN
      USE_THEN "pr" (fun pr -> MESON_TAC[pr]);
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `N0:num` STRIP_ASSUME_TAC) THEN
    USE_THEN "lo" MATCH_MP_TAC THEN EXISTS_TAC `N0:num` THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[DIVIDES_TRANS];
    ALL_TAC] THEN
  USE_THEN "min" (MP_TAC o SPEC `M:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N1:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(p:num) divides N1` MP_TAC THENL
   [MATCH_MP_TAC(TAUT `(~a ==> F) ==> a`) THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~(?N'. ~(N' = 0) /\ ~(p divides N') /\ squarefree N' /\
             (R:num->bool) N')` THEN
    REWRITE_TAC[] THEN
    EXISTS_TAC `N1:num` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[SQUAREFREE_0];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `squarefree d /\ ~(p divides d)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `squarefree(p * d)` THEN REWRITE_TAC[SQUAREFREE_MUL] THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. prime q /\ ~(q = p) ==> (q divides d <=> ~(U:num->bool) q)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_DIVPROD_EQ; DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
  SUBGOAL_THEN `(R:num->bool) (d * p)` ASSUME_TAC THENL
   [ASM_SMT_TAC[MULT_SYM]; ALL_TAC] THEN
  USE_THEN "ln" MATCH_MP_TAC THEN EXISTS_TAC `d:num` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The case of a level divisible by 9. If M = 3^e M' with 3 not dividing M'  *)
(* and 9 dividing M, then 3 M' divides M and 9 does not divide 3 M'. The     *)
(* skeleton: R goes from such an M to 3 M' when nf holds, and the conclusion *)
(* cnc holds for the levels that 9 does not divide.                          *)
(* ------------------------------------------------------------------------- *)

let MLTOP2_LEVEL3_ARITH = prove
 (`!e M' M. M = 3 EXP e * M' /\ ~(3 divides M') /\ 3 EXP 2 divides M /\ 0 < M
            ==> (3 * M') divides M /\ ~(3 * M' = 0) /\
                ~(3 EXP 2 divides 3 * M')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `~(M' = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `0 < 3 EXP e * 0` THEN REWRITE_TAC[MULT_CLAUSES; LT_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(3 EXP 2 divides 3 * M')` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `3 EXP 2 = 3 * 3`] THEN
    ASM_SIMP_TAC[DIVIDES_LMUL2_EQ; ARITH_EQ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ] THEN
  SUBGOAL_THEN `~(e = 0)` MP_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `3 EXP 2 divides 3 EXP 0 * M'` THEN
    REWRITE_TAC[EXP; MULT_CLAUSES] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (NUMBER_RULE
     `(a EXP 2) divides b ==> a divides b`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SPEC_TAC(`e:num`,`e:num`) THEN INDUCT_TAC THEN REWRITE_TAC[NOT_SUC] THEN
  REWRITE_TAC[EXP] THEN CONV_TAC NUMBER_RULE);;

let MLTOP2_SKELETON3 = prove
 (`!(R:num->bool) (gd:bool) (xc:bool) (nf:bool) (cnc:bool).
     (!M. 0 < M /\ R M /\ 3 EXP 2 divides M /\ nf
          ==> ?e M'. M = 3 EXP e * M' /\ ~(3 divides M') /\ R (3 * M')) /\
     (!M. 0 < M /\ R M /\ ~(3 EXP 2 divides M) /\
          (!q. prime q /\ ~(q = 3) ==> ~(q EXP 2 divides M)) /\
          ~(gd /\ xc /\ 3 divides M)
          ==> cnc)
     ==> !M. 0 < M /\ R M /\ (3 EXP 2 divides M ==> nf) /\
             (!q. prime q /\ ~(q = 3) ==> ~(q EXP 2 divides M)) /\
             ~(gd /\ xc /\ 3 divides M)
             ==> cnc`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lev3") (LABEL_TAC "main")) THEN
  X_GEN_TAC `M:num` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_CASES_TAC `3 EXP 2 divides M` THENL
   [USE_THEN "lev3" (MP_TAC o SPEC `M:num`) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num` (X_CHOOSE_THEN `M':num`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPECL [`e:num`; `M':num`; `M:num`] MLTOP2_LEVEL3_ARITH) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; STRIP_TAC] THEN
    USE_THEN "main" MATCH_MP_TAC THEN EXISTS_TAC `3 * M'` THEN
    SUBGOAL_THEN `3 divides M` ASSUME_TAC THENL
     [ASM_MESON_TAC[DIVIDES_TRANS; DIVIDES_REXP; DIVIDES_REFL;
                    ARITH_RULE `~((2:num) = 0)`];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC; ASM_SMT_TAC[DIVIDES_TRANS]; ASM_SMT_TAC[]];
    USE_THEN "main" MATCH_MP_TAC THEN EXISTS_TAC `M:num` THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The inputs: how they are read off a theorem and passed on.                *)
(*                                                                           *)
(* A theorem of the files loaded above has the form                          *)
(*     [I ==> .. ==>] !x1 .. xn. [J ==> .. ==>] (qbar_setting k /\ ..) ==> c *)
(* with the inputs I in front of the binders and the inputs J after them;    *)
(* the body is the implication whose antecedent begins with qbar_setting. An *)
(* input may be a conjunction of inputs. The joins below are proved from the *)
(* bodies, with the inputs as hypotheses of the theorems that the proofs     *)
(* use, and get the inputs back as antecedents at the end.                   *)
(* ========================================================================= *)

let mltop2_is_frame (t:term) : bool =
  is_imp t &&
  (match hd(conjuncts(lhand t)) with
     Comb(Const("qbar_setting",_),_) -> true
   | _ -> false);;

(* ------------------------------------------------------------------------- *)
(* The fixed order of the inputs: the                                        *)
(* statements without a name: the existence of the representation at the     *)
(* points of a Hecke algebra (it speaks of galois_rep_unramified_at),        *)
(* flatness at p, unipotence on inertia; anything else last. mltop2_sort     *)
(* removes repetitions and sorts, keeping the order of the list among        *)
(* inputs of one rank.                                                       *)
(* ------------------------------------------------------------------------- *)

let mltop2_rank (t:term) : int =
  let has s =
    can (find_term (fun c -> is_const c && fst(dest_const c) = s)) t in
  if has "galois_rep_flat_at" then 32
  else if has "galois_rep_unipotent_on_inertia_at" then 33
  else if has "galois_rep_unramified_at" then 31
  else 40;;

let mltop2_sort (l:term list) : term list =
  let rec setify l =
    match l with
      [] -> []
    | h::t -> h::setify(filter (fun x -> not(aconv x h)) t) in
  let rec ins x l =
    match l with
      [] -> [x]
    | h::t -> if mltop2_rank h <= mltop2_rank x then h::ins x t else x::l in
  rev_itlist ins (setify l) [];;

(* ------------------------------------------------------------------------- *)
(* mltop2_assume a: the conjuncts of a, and |- a with them as hypotheses.    *)
(* ------------------------------------------------------------------------- *)

let rec mltop2_assume (a:term) : term list * thm =
  if is_conj a then
    let il,thl = mltop2_assume (lhand a) and ir,thr = mltop2_assume (rand a) in
    il @ ir,CONJ thl thr
  else [a],ASSUME a;;

(* ------------------------------------------------------------------------- *)
(* mltop2_open th tms: th as above, tms terms for its first binders (the     *)
(* types of th are instantiated to fit them). The result: the list of the    *)
(* inputs of th, those in front and then those after the binders at tms,     *)
(* each conjunct by itself; and the body of th at tms, generalized over the  *)
(* other binders, with these inputs as hypotheses. An input after the        *)
(* binders in which one of the other binders occurs is refused.              *)
(* ------------------------------------------------------------------------- *)

let mltop2_open (th:thm) (tms:term list) : term list * thm =
  let rec skip t =
    if is_imp t && not(mltop2_is_frame t) then skip(rand t) else t in
  let avs =
    fst(chop_list (length tms) (fst(strip_forall(skip(concl th))))) in
  let tyin = itlist2 type_match (map type_of avs) (map type_of tms) [] in
  let rec strip ins th =
    if is_imp(concl th) && not(mltop2_is_frame(concl th)) then
      let i,ath = mltop2_assume (lhand(concl th)) in
      strip (ins @ i) (MP th ath)
    else ins,th in
  let ins1,th1 = strip [] (INST_TYPE tyin th) in
  let th2 = SPECL tms th1 in
  let vs = variants (thm_frees th2) (fst(strip_forall(concl th2))) in
  let ins2,th3 = strip [] (SPECL vs th2) in
  if not(mltop2_is_frame(concl th3)) then failwith "mltop2_open: no body"
  else if exists (fun i -> exists (fun v -> vfree_in v i) vs) ins2
  then failwith "mltop2_open: an input with a variable outside the frame"
  else ins1 @ ins2,GENL vs th3;;

(* ------------------------------------------------------------------------- *)
(* mltop2_close vs ins th: th a theorem with free variables vs whose         *)
(* hypotheses hold inputs of the list ins. The inputs of ins that are        *)
(* hypotheses of th become antecedents, in the fixed order: those in which a *)
(* variable of vs occurs after the binders vs, the others in front.          *)
(* ------------------------------------------------------------------------- *)

let mltop2_close (vs:term list) (ins:term list) (th:thm) : thm =
  let ins' = filter (fun i -> exists (aconv i) (hyp th)) (mltop2_sort ins) in
  let op,cl = partition (fun i -> exists (fun v -> vfree_in v i) vs) ins' in
  itlist DISCH cl (GENL vs (itlist DISCH op th));;

(* ========================================================================= *)
(* The joins. The frame: the field k, the prime p, the model (A1,..,A6).     *)
(* ========================================================================= *)

let mltop2_frame =
  [`k:A ring`; `p:num`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`];;

(* ------------------------------------------------------------------------- *)
(* A homomorphism h of the rationals into k with h(real_of_int m) =          *)
(* ring_of_int k m: the step of level lowering at q has the curve over k     *)
(* through such an h, the other statements through ring_of_int k.            *)
(* ------------------------------------------------------------------------- *)

let MLTOP2_QBAR_H = prove
 (`!k:A ring.
      qbar_setting k
      ==> ?h. ring_homomorphism (rational_field,k) h /\
              !m. h(real_of_int m) = ring_of_int k m`,
  GEN_TAC THEN REWRITE_TAC[qbar_setting] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RATIONAL_FIELD_EMBEDDING_CHAR_0) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
  MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[ring_monomorphism]);;

(* ------------------------------------------------------------------------- *)
(* The two steps of the descent at R = "residually modular of level" and     *)
(* U = "the p-torsion is unramified at": the inputs of ML_LL_Q and           *)
(* ML_LL_UNR, and the tactics that prove the two step antecedents of         *)
(* MLTOP2_DESCENT_SQF when the hypotheses of the frame and an h as above are *)
(* assumed.                                                                  *)
(* ------------------------------------------------------------------------- *)

let mltop2_rm_tm = `ec_residually_modular_of_level (A1,A2,A3,A4,A6) p`
and mltop2_unr_tm =
 `\q. ec_galois_unramified_at (subfield_generated (k:A ring) {},k) I
        (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
         ring_of_int k A4,ring_of_int k A6) p q`;;

let mltop2_h_tac : tactic =
  MP_TAC(ISPEC `k:A ring` MLTOP2_QBAR_H) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:real->A` STRIP_ASSUME_TAC);;

let mltop2_step_ins,mltop2_llq_tac,mltop2_unr_tac =
  let frh = `k:A ring` :: `h:real->A` :: tl mltop2_frame in
  let i1,llq = mltop2_open ML_LL_Q frh
  and i3,unr = mltop2_open ML_LL_UNR mltop2_frame in
  i1 @ i3,
  (MP_TAC llq THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
   MAP_EVERY X_GEN_TAC [`M1:num`; `q:num`] THEN STRIP_TAC THEN
   FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
   ASM_MESON_TAC[SQUAREFREE_PRIME]),
  (MAP_EVERY X_GEN_TAC [`M1:num`; `q:num`] THEN STRIP_TAC THEN
   MATCH_MP_TAC(SPECL [`M1:num`; `q:num`] unr) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* ML_MAIN_SQF: the case analysis MLTOP_SKELETON_SQF at R, U as before, gd = *)
(* "good at p", xc = "p divides a_p - 1 or a_p + 1", hng = the antecedent of *)
(* ML_EXACT_SQF on the eigenform, which is the conclusion of the three       *)
(* lifts. Its antecedents: the two steps; ML_ATP_GOOD_LEVEL; ML_LIFT_GOOD2;  *)
(* ML_LIFT_MULT_OLD2; ML_LIFT_MULT_NEW2.                                     *)
(* ------------------------------------------------------------------------- *)

let ML_MAIN_SQF =
  let i4,atp = mltop2_open ML_ATP_GOOD_LEVEL mltop2_frame
  and i5,lg = mltop2_open ML_LIFT_GOOD2 mltop2_frame
  and i6,lo = mltop2_open ML_LIFT_MULT_OLD2 mltop2_frame
  and i7,ln = mltop2_open ML_LIFT_MULT_NEW2 mltop2_frame
  and i8,exa = mltop2_open ML_EXACT_SQF mltop2_frame in
  let lift_tac th =
    X_GEN_TAC `N0:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC(SPEC `N0:num` th) THEN ASM_REWRITE_TAC[] in
  mltop2_close (mltop2_frame @ [`M:num`])
   (mltop2_step_ins @ i4 @ i5 @ i6 @ i7 @ i8)
   (TAC_PROOF(([],
     `qbar_setting (k:A ring) /\ prime p /\ ~(p = 2) /\
      ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
      ec_semistable_model (A1,A2,A3,A4,A6) /\
      ec_mod_rep_irreducible k (A1,A2,A3,A4,A6) p /\
      0 < M /\ ec_residually_modular_of_level (A1,A2,A3,A4,A6) p M /\
      ~(p EXP 2 divides M) /\
      (!q. prime q /\ ~(q = p) ==> ~(q EXP 2 divides M)) /\
      ~(ec_good_prime_for (A1,A2,A3,A4,A6) p /\
        ((&p:int) divides (ec_ap (A1,A2,A3,A4,A6) p - &1) \/
         (&p:int) divides (ec_ap (A1,A2,A3,A4,A6) p + &1)) /\
        p divides M)
      ==> ec_modular_exact_conductor (A1,A2,A3,A4,A6)`),
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MATCH_MP_TAC exa THEN ASM_REWRITE_TAC[] THEN
    W(fun (_,w) -> MP_TAC(ISPECL
     [`p:num`; mltop2_rm_tm; mltop2_unr_tm;
      `ec_good_prime_for (A1,A2,A3,A4,A6) p`;
      `(&p:int) divides (ec_ap (A1,A2,A3,A4,A6) p - &1) \/
       (&p:int) divides (ec_ap (A1,A2,A3,A4,A6) p + &1)`; w]
     MLTOP_SKELETON_SQF)) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [mltop2_h_tac THEN REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; mltop2_llq_tac; mltop2_unr_tac;
        X_GEN_TAC `M1:num` THEN STRIP_TAC THEN
        MATCH_MP_TAC(SPEC `M1:num` atp) THEN ASM_REWRITE_TAC[];
        lift_tac lg; lift_tac lo; lift_tac ln];
      DISCH_THEN(MP_TAC o SPEC `M:num`) THEN ASM_REWRITE_TAC[]]));;

(* ------------------------------------------------------------------------- *)
(* ML_MAIN3_SQF: MLTOP2_SKELETON3 at R = "residually modular at 3 of level", *)
(* nf = "no inertia group at 3 fixes a nonzero 3-torsion point", cnc = the   *)
(* conclusion. Its two antecedents are ML_ATP_LEVEL3 (the model as one       *)
(* variable there) and ML_MAIN_SQF at p = 3.                                 *)
(* ------------------------------------------------------------------------- *)

let ML_MAIN3_SQF =
  let fr3 = `k:A ring` :: tl(tl mltop2_frame) in
  let i1,lev3 =
    mltop2_open ML_ATP_LEVEL3
     [`k:A ring`; `(A1,A2,A3,A4,A6):int#int#int#int#int`]
  and i2,main = mltop2_open ML_MAIN_SQF (`k:A ring` :: `3` :: tl fr3) in
  mltop2_close (fr3 @ [`M:num`]) (i1 @ i2)
   (TAC_PROOF(([],
     `qbar_setting (k:A ring) /\
      ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
      ec_semistable_model (A1,A2,A3,A4,A6) /\
      ec_mod_rep_irreducible k (A1,A2,A3,A4,A6) 3 /\ 0 < M /\
      ec_residually_modular_of_level (A1,A2,A3,A4,A6) 3 M /\
      (3 EXP 2 divides M
       ==> ec_no_inertia_fixed_torsion k (A1,A2,A3,A4,A6) 3) /\
      (!q. prime q /\ ~(q = 3) ==> ~(q EXP 2 divides M)) /\
      ~(ec_good_prime_for (A1,A2,A3,A4,A6) 3 /\
        ((&3:int) divides (ec_ap (A1,A2,A3,A4,A6) 3 - &1) \/
         (&3:int) divides (ec_ap (A1,A2,A3,A4,A6) 3 + &1)) /\
        3 divides M)
      ==> ec_modular_exact_conductor (A1,A2,A3,A4,A6)`),
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`ec_residually_modular_of_level (A1,A2,A3,A4,A6) 3`;
      `ec_good_prime_for (A1,A2,A3,A4,A6) 3`;
      `(&3:int) divides (ec_ap (A1,A2,A3,A4,A6) 3 - &1) \/
       (&3:int) divides (ec_ap (A1,A2,A3,A4,A6) 3 + &1)`;
      `ec_no_inertia_fixed_torsion (k:A ring) (A1,A2,A3,A4,A6) 3`;
      `ec_modular_exact_conductor (A1,A2,A3,A4,A6)`] MLTOP2_SKELETON3) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN X_GEN_TAC `M1:num` THEN STRIP_TAC THENL
       [MATCH_MP_TAC(SPEC `M1:num` lev3) THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC main THEN EXISTS_TAC `M1:num` THEN
        ASM_REWRITE_TAC[PRIME_CONV `prime 3`; ARITH_EQ]];
      DISCH_THEN(MP_TAC o SPEC `M:num`) THEN ASM_REWRITE_TAC[]]));;

(* ========================================================================= *)
(* The tops: ML_MAIN3_SQF and ML_MAIN_SQF for k on the type real#num and the *)
(* model as one variable w (FORALL_PAIR_THM splits it into its five          *)
(* coefficients).                                                            *)
(* ========================================================================= *)

let mltop2_ty = [`:real#num`,`:A`];;

let ML_H_ML3_SQF = prove
 (`!(k:(real#num)ring) w M.
        qbar_setting k /\ ~(ec_disc(integer_ring,w) = &0) /\
        ec_semistable_model w /\ ec_mod_rep_irreducible k w 3 /\
        0 < M /\ ec_residually_modular_of_level w 3 M /\
        (3 EXP 2 divides M ==> ec_no_inertia_fixed_torsion k w 3) /\
        (!q. prime q /\ ~(q = 3) ==> ~(q EXP 2 divides M)) /\
        ~(ec_good_prime_for w 3 /\
          ((&3:int) divides (ec_ap w 3 - &1) \/
           (&3:int) divides (ec_ap w 3 + &1)) /\
          3 divides M)
        ==> ec_modular_exact_conductor w`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC(INST_TYPE mltop2_ty ML_MAIN3_SQF) THEN
  MAP_EVERY EXISTS_TAC [`k:(real#num)ring`; `M:num`] THEN
  ASM_REWRITE_TAC[]);;

let ML_H_ML_SQF = prove
 (`!(k:(real#num)ring) p w M.
        qbar_setting k /\ (p = 3 \/ p = 5) /\
        ~(ec_disc(integer_ring,w) = &0) /\ ec_semistable_model w /\
        ec_mod_rep_irreducible k w p /\
        0 < M /\ ec_residually_modular_of_level w p M /\
        ~(p EXP 2 divides M) /\
        (!q. prime q /\ ~(q = p) ==> ~(q EXP 2 divides M)) /\
        ~(ec_good_prime_for w p /\
          ((&p:int) divides (ec_ap w p - &1) \/
           (&p:int) divides (ec_ap w p + &1)) /\
          p divides M)
        ==> ec_modular_exact_conductor w`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC(INST_TYPE mltop2_ty ML_MAIN_SQF) THEN
  MAP_EVERY EXISTS_TAC [`k:(real#num)ring`; `p:num`; `M:num`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[PRIME_CONV `prime 3`; PRIME_CONV `prime 5`; ARITH_EQ]);;

the_interface := ml_frame_top2_saved_interface;;
type_invention_error := ml_frame_top2_saved_tie;;
