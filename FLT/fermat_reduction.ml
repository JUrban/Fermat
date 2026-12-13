(* ========================================================================= *)
(* Lemmas for the reduction of Fermat's Last Theorem to the Frey curve       *)
(* (FLT/fermat_reduction_sqf.ml) and for the last step of the proof          *)
(* (FLT/fermat_last_theorem.ml).                                             *)
(*                                                                           *)
(*   SQUAREFREE_PRIME_POWERS   no square and no cube of a prime divides a    *)
(*                             squarefree number;                            *)
(*   EC_RESIDUALLY_MODULAR_OF_SWITCH                                         *)
(*                             a curve w is residually modular at 5 of the   *)
(*                             level N of a modular curve w' if the bad      *)
(*                             primes of w' divide N and a_l(w') = a_l(w)    *)
(*                             modulo 5 at the common good primes l <> 5;    *)
(*   FERMAT_EXPONENT_DIVISOR   Fermat's statement for a divisor d of n gives *)
(*                             it for n;                                     *)
(*   DIVIDES_FOUR_THREE_OR_PRIME_GE_FIVE                                     *)
(*                             every n >= 3 is divisible by 4, by 3 or by a  *)
(*                             prime p >= 5.                                 *)
(*                                                                           *)
(* The needs lines bring the theorems that the reduction cites, directly or  *)
(* through FLT/frey_notions_bridges.ml: FLT_3_REGULAR                        *)
(* (FLT/flt_regular_three.ml: the exponent 3 by Kummer's theorem),           *)
(* FLT4_INT (Library/pythagorean.ml: the exponent 4 by descent),             *)
(* FREY_PACKAGE_OF_COUNTEREXAMPLE, FREY_CURVE_INT_DISC,                      *)
(* FREY_CURVE_INT_DISC_DIVIDES, FREY_CURVE_INT_SEMISTABLE and                *)
(* FREY_TRACE_THREE (Elliptic/freypkg.ml), EC_TRACE_ABS_LE                   *)
(* (Elliptic/ecgalq.ml), EC_MOD_THREE_OR_FIVE_IRREDUCIBLE                    *)
(* (Elliptic/ecthreefive.ml), EC_THREE_FIVE_SWITCH_CURVE_MULT and            *)
(* FREY_TRACE_FIVE (FLT/ecswitch.ml), S2_GAMMA0_2                            *)
(* (FLT/mf_gamma0.ml), MAZUR_FREY_SMALL (FLT/mazur_frey_small.ml:            *)
(* the p-torsion of the Frey curve is irreducible for p <= 13) and           *)
(* COMPLEX_RING_OF_INTEGERS_MAXIMAL_IDEAL_PRIME (FLT/zbar.ml). The           *)
(* notions are those of FLT/ecnotions.ml and FLT/mfnotions.ml.               *)
(* ========================================================================= *)

needs "FLT/mf_gamma0.ml";;
needs "FLT/mazur_frey_small.ml";;
needs "FLT/ecswitch.ml";;
needs "Elliptic/flt3.ml";;
needs "Elliptic/flt4.ml";;
needs "Elliptic/freypkg.ml";;
needs "Elliptic/ecthreefive.ml";;
needs "Elliptic/ecgalq.ml";;
needs "FLT/zbar.ml";;
needs "FLT/mfnotions.ml";;
needs "FLT/frey_notions_bridges.ml";;
needs "FLT/flt_regular_three.ml";;
needs "Library/pythagorean.ml";;
needs "ANT/complex_embeddings_lemmas.ml";;

(* ------------------------------------------------------------------------- *)
(* Helpers.                                                                  *)
(* ------------------------------------------------------------------------- *)

(* A squarefree number has no prime square or prime cube factor.             *)
let SQUAREFREE_PRIME_POWERS = prove
 (`!N p. squarefree N /\ prime p
         ==> ~(p EXP 2 divides N) /\ ~(p EXP 3 divides N)`,
  REWRITE_TAC[squarefree] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p EXP 2 divides N)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `~(p EXP 2 divides N)` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `p EXP 3` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[divides] THEN EXISTS_TAC `p:num` THEN CONV_TAC NUM_RING;
    ASM_REWRITE_TAC[]]);;

(* If w' is modular of level N, N is divisible by the primes bad for w', and *)
(* a_l(w') = a_l(w) mod 5 at the primes l <> 5 good for both, then w is      *)
(* residually modular of level N at 5.                                       *)
let EC_RESIDUALLY_MODULAR_OF_SWITCH = prove
 (`!w w' N.
        ec_modular_model_of_level w' N /\
        (!l. prime l /\ ~ec_good_prime_for w' l ==> l divides N) /\
        (!l. prime l /\ ec_good_prime_for w l /\ ec_good_prime_for w' l /\
             ~(l = 5)
             ==> (&5:int) divides (ec_ap w' l - ec_ap w l))
        ==> ec_residually_modular_of_level w 5 N`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ec_modular_model_of_level; ec_residually_modular_of_level] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `f:complex->complex` (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "ap")))
    (CONJUNCTS_THEN2 (LABEL_TAC "bad") (LABEL_TAC "cong"))) THEN
  MP_TAC(SPEC `5` COMPLEX_RING_OF_INTEGERS_MAXIMAL_IDEAL_PRIME) THEN
  ANTS_TAC THENL [CONV_TAC PRIME_CONV; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:complex->bool` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`f:complex->complex`; `m:complex->bool`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ec_good_prime_for (w':int#int#int#int#int) l` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  USE_THEN "ap" (MP_TAC o SPEC `l:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[RING_OF_INTEGERS_COMPLEX_INT] THEN
  USE_THEN "cong" (MP_TAC o SPEC `l:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:int` ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_sub (ring_of_integers complex_ring) (Cx(real_of_int(ec_ap w' l)))
      (Cx(real_of_int(ec_ap (w:int#int#int#int#int) l))) =
    ring_mul (ring_of_integers complex_ring) (Cx(real_of_int t)) (Cx(&5))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RING_OF_INTEGERS_COMPLEX_SUB; RING_OF_INTEGERS;
                COMPLEX_RING_CLAUSES] THEN
    REWRITE_TAC[GSYM CX_SUB; GSYM CX_MUL; CX_INJ] THEN
    SUBGOAL_THEN
     `real_of_int(ec_ap w' l) - real_of_int(ec_ap (w:int#int#int#int#int) l) =
      real_of_int(ec_ap w' l - ec_ap w l)` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_OF_INT_CLAUSES]; ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_OF_INT_CLAUSES] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
  ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL; RING_OF_INTEGERS_COMPLEX_INT]);;

(* ------------------------------------------------------------------------- *)
(* The exponents.                                                            *)
(* ------------------------------------------------------------------------- *)

(* FLT for a divisor d of n gives FLT for n.                                 *)
let FERMAT_EXPONENT_DIVISOR = prove
 (`!d n x y z.
        d divides n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0) /\
        (!a b c:int. a pow d + b pow d = c pow d
                     ==> a = &0 \/ b = &0 \/ c = &0)
        ==> ~(x EXP n + y EXP n = z EXP n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `m:num` SUBST1_TAC)
    STRIP_ASSUME_TAC) THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN REWRITE_TAC[GSYM EXP_EXP] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`&(x EXP m):int`; `&(y EXP m):int`;
    `&(z EXP m):int`]) THEN
  REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_ADD; INT_OF_NUM_EQ; EXP_EQ_0] THEN
  ASM_REWRITE_TAC[]);;

(* Every n >= 3 is divisible by 4, by 3 or by a prime p >= 5.                *)
let DIVIDES_FOUR_THREE_OR_PRIME_GE_FIVE = prove
 (`!n. 3 <= n
       ==> 4 divides n \/ 3 divides n \/ ?p. prime p /\ 5 <= p /\ p divides n`,
  let lemma = prove
   (`!k. 3 <= 2 EXP k ==> 4 divides 2 EXP k`,
    GEN_TAC THEN ASM_CASES_TAC `k = 0` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
    ASM_CASES_TAC `k = 1` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `k = (k - 2) + 2` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[EXP_ADD; divides] THEN DISCH_TAC THEN
    EXISTS_TAC `2 EXP (k - 2)` THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?k m. ODD m /\ n = 2 EXP k * m` MP_TAC THENL
   [REWRITE_TAC[EVEN_ODD_DECOMPOSITION] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num`
   (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)) THEN
  ASM_CASES_TAC `m = 1` THENL
   [DISJ1_TAC THEN UNDISCH_TAC `3 <= n` THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; lemma];
    ALL_TAC] THEN
  MP_TAC(SPEC `m:num` PRIME_FACTOR) THEN ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(p:num) divides n` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_TRANS; DIVIDES_LMUL; DIVIDES_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 2)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `(p:num) divides m` THEN
    ASM_REWRITE_TAC[DIVIDES_2] THEN
    ASM_REWRITE_TAC[GSYM NOT_ODD];
    ALL_TAC] THEN
  ASM_CASES_TAC `p = 3` THENL [ASM_MESON_TAC[]; DISJ2_TAC THEN DISJ2_TAC] THEN
  EXISTS_TAC `p:num` THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MP_TAC(SPEC `p:num` PRIME_GE_2) THEN ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `p = 4` THENL
   [ASM_MESON_TAC[PRIME_CONV `prime 4`];
    UNDISCH_TAC `~(p = 2)` THEN UNDISCH_TAC `~(p = 3)` THEN
    UNDISCH_TAC `~(p = 4)` THEN ARITH_TAC]);;
