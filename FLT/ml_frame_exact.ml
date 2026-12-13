(* ========================================================================= *)
(* The exact conductor of a modular elliptic curve.                          *)
(*                                                                           *)
(* ML_EXACT_SQF: let w = (A1,A2,A3,A4,A6) be a semistable integral model     *)
(* with nonzero discriminant, k an algebraically closed field of             *)
(* characteristic 0 that is Galois over its prime subfield (qbar_setting k), *)
(* p a prime, and fm a normalized eigenform of weight two on gamma0 N, for a *)
(* squarefree N all of whose primes are bad for w, such that                 *)
(* qcoefficient (&1) fm l = ec_ap w l at the good primes l other than p.     *)
(* Then ec_modular_exact_conductor w, with the witness (N,fm) itself.        *)
(* ML_EXACT_CONDUCTOR is the same for any finite set Sp of exceptional       *)
(* primes in the place of {p}, without the hypotheses on p.                  *)
(*                                                                           *)
(* The proof. The primes of N are bad by hypothesis; every bad prime q       *)
(* divides N (ML_EXACT_BAD_DIVIDES): the model is multiplicative at q, so at *)
(* an odd prime lam other than q the Tate module has trace e (q + 1) with    *)
(* e = 1 or -1 at a Frobenius element at q (ML_PTW_FROB_TRACE), and          *)
(* ML_EXACT_LEVEL_OF_TRACE applies. So N is the product of the bad primes.   *)
(* The coefficients of fm are those of w at every good prime, also at p      *)
(* (ML_AP_ALL).                                                              *)
(*                                                                           *)
(* Loading. Three needs lines, type_invention_error off before each:         *)
(* FLT/ml_frame_exact_traces.ml (ML_AP_ALL, ML_EXACT_LEVEL_OF_TRACE,         *)
(* ML_EXACT_TATE_BASES_EXIST; its closure has what else this file cites),    *)
(* FLT/mfnotions.ml (ec_modular_exact_conductor) and                         *)
(* FLT/ml_frame_tate.ml (ML_PTW_FROB_TRACE). The third line reads four       *)
(* files that the first has not loaded (FLT/ordinarypoints.ml,               *)
(* strictpoints.ml, ml_p_ectate.ml, ml_frame_tate.ml), each under numeral    *)
(* priorities that ml_p_ectate.ml and ml_frame_tate.ml set themselves, as in *)
(* a fresh load of ml_frame_tate.ml: no call of prioritize_ is needed before *)
(* it. For its own text the file calls prioritize_int, _num, _real, _complex *)
(* (the complex numbers on top) with type_invention_error on, and restores   *)
(* the interface and the flag at the end.                                    *)
(* ========================================================================= *)

let ml_frame_exact_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_frame_exact_traces.ml";;
type_invention_error := false;;
needs "FLT/mfnotions.ml";;
type_invention_error := false;;
needs "FLT/ml_frame_tate.ml";;
type_invention_error := ml_frame_exact_saved_tie;;

let ml_frame_exact_saved_interface = !the_interface;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Every prime q at which the model is bad and multiplicative divides the    *)
(* level N of an eigenform fm on gamma0 N that has the coefficients of the   *)
(* curve at the good primes outside a finite set. Take an odd auxiliary      *)
(* prime lam other than q (3, or 5 when q = 3), Tate bases at lam and a      *)
(* Frobenius element t at a place over q                                     *)
(* (QBAR_VALUATION_LIES_OVER_FROBENIUS_EXISTS of FLT/dsgalimage.ml):         *)
(* the Tate module has trace e (q + 1) at t with e = 1 or -1                 *)
(* (ML_PTW_FROB_TRACE), and ML_EXACT_LEVEL_OF_TRACE applies.                 *)
(* ------------------------------------------------------------------------- *)

let ML_EXACT_BAD_DIVIDES = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 N (fm:complex->complex) Sp q.
        qbar_setting k /\ ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        ~(N = 0) /\ gamma0_normalized_eigenform N 2 fm /\ FINITE Sp /\
        (!l. prime l /\ ec_good_prime_for (A1,A2,A3,A4,A6) l /\ ~(l IN Sp)
             ==> qcoefficient (&1) fm l =
                 Cx(real_of_int(ec_ap (A1,A2,A3,A4,A6) l))) /\
        prime q /\
        (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))
        ==> q divides N`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ml_exact_labels ["qb";"";"";"";"";"ag";"";"";""]) THEN
  SUBGOAL_THEN `?lam. prime lam /\ ~(lam = 2) /\ ~(q:num = lam)`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `q = 3` THENL [EXISTS_TAC `5`; EXISTS_TAC `3`] THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN
    CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `lam:num`] ML_EXACT_TATE_BASES_EXIST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:num->(A#A)option`
   (X_CHOOSE_TAC `Q:num->(A#A)option`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`]
    QBAR_VALUATION_LIES_OVER_FROBENIUS_EXISTS) THEN
  ANTS_TAC THENL
   [USE_THEN "qb" (MP_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `m:A->bool`
   (X_CHOOSE_THEN `t:A->A` STRIP_ASSUME_TAC))) THEN
  (* the trace of the Tate module at t *)
  MP_TAC(ISPECL
   [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
    `lam:num`; `P:num->(A#A)option`; `Q:num->(A#A)option`; `q:num`;
    `v:A->bool`; `m:A->bool`; `t:A->A`] ML_PTW_FROB_TRACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:int`
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `N:num`;
    `fm:complex->complex`; `lam:num`; `Sp:num->bool`;
    `P:num->(A#A)option`; `Q:num->(A#A)option`; `q:num`; `v:A->bool`;
    `m:A->bool`; `t:A->A`; `e:int`] ML_EXACT_LEVEL_OF_TRACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

(* ========================================================================= *)
(* The exact conductor.                                                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A semistable model w with an eigenform fm of a squarefree level N whose   *)
(* primes are bad for w and whose coefficients are those of w at the good    *)
(* primes outside a finite set: w is modular of exact conductor, with the    *)
(* witness (N,fm). The primes of N are the bad primes by                     *)
(* ML_EXACT_BAD_DIVIDES (a bad prime of a semistable model is                *)
(* multiplicative), and the coefficients are right at every good prime by    *)
(* ML_AP_ALL.                                                                *)
(* ------------------------------------------------------------------------- *)

let ML_EXACT_CONDUCTOR = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 N (fm:complex->complex) Sp.
        qbar_setting k /\ ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        ec_semistable_model (A1,A2,A3,A4,A6) /\ squarefree N /\
        (!q. prime q /\ q divides N
             ==> ~ec_good_prime_for (A1,A2,A3,A4,A6) q) /\
        gamma0_normalized_eigenform N 2 fm /\ FINITE Sp /\
        (!l. prime l /\ ec_good_prime_for (A1,A2,A3,A4,A6) l /\ ~(l IN Sp)
             ==> qcoefficient (&1) fm l =
                 Cx(real_of_int(ec_ap (A1,A2,A3,A4,A6) l)))
        ==> ec_modular_exact_conductor (A1,A2,A3,A4,A6)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ml_exact_labels
   ["qb";"";"ss";"sq";"bad";"";"";"ag"]) THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN USE_THEN "sq" MP_TAC THEN
    REWRITE_TAC[SQUAREFREE_0];
    ALL_TAC] THEN
  REWRITE_TAC[ec_modular_exact_conductor; ec_modular_model_of_level] THEN
  EXISTS_TAC `N:num` THEN ASM_SIMP_TAC[LT_NZ] THEN CONJ_TAC THENL
   [X_GEN_TAC `q:num` THEN DISCH_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [USE_THEN "bad" (MP_TAC o SPEC `q:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[ec_good_prime_for]];
      MP_TAC(ISPECL
       [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
        `N:num`; `fm:complex->complex`; `Sp:num->bool`; `q:num`]
       ML_EXACT_BAD_DIVIDES) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      USE_THEN "ss" (MP_TAC o SPEC `q:num` o
        REWRITE_RULE[ec_semistable_model]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]]];
    EXISTS_TAC `fm:complex->complex` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ML_AP_ALL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `Sp:num->bool`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The form used by the main theorems of modularity lifting: the setting of  *)
(* those theorems (an odd prime p with irreducible p-torsion; neither is     *)
(* used here) and an eigenform of a squarefree level supported on the bad    *)
(* primes that has the coefficients of the curve at the good primes other    *)
(* than p. It is ML_EXACT_CONDUCTOR at Sp = {p}.                             *)
(* ------------------------------------------------------------------------- *)

let ML_EXACT_SQF = prove
 (`!(k:A ring) (p:num) (A1:int) (A2:int) (A3:int) (A4:int) (A6:int).
     qbar_setting k /\ prime p /\ ~(p = 2) /\
           ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
           ec_semistable_model (A1,A2,A3,A4,A6) /\
           ec_mod_rep_irreducible k (A1,A2,A3,A4,A6) p /\
         (?N (fm:complex->complex).
              squarefree N /\
              (!q. prime q /\ q divides N
                   ==> ~ec_good_prime_for (A1,A2,A3,A4,A6) q) /\
              gamma0_normalized_eigenform N 2 fm /\
              (!l. prime l /\ ec_good_prime_for (A1,A2,A3,A4,A6) l /\
                   ~(l = p)
                   ==> qcoefficient (&1) fm l =
                       Cx(real_of_int(ec_ap (A1,A2,A3,A4,A6) l))))
         ==> ec_modular_exact_conductor (A1,A2,A3,A4,A6)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ml_exact_labels ["qb";"";"";"";"ss";"";"ex"]) THEN
  REMOVE_THEN "ex" (X_CHOOSE_THEN `N:num`
   (X_CHOOSE_THEN `fm:complex->complex`
     (ml_exact_labels ["sq";"bad";"";"ag"]))) THEN
  MATCH_MP_TAC ML_EXACT_CONDUCTOR THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `N:num`; `fm:complex->complex`; `{p:num}`] THEN
  ASM_REWRITE_TAC[FINITE_SING; IN_SING]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_frame_exact_saved_interface;;
type_invention_error := ml_frame_exact_saved_tie;;
