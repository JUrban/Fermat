(* ========================================================================= *)
(* Integers and one prime: divisibility of powers, cancelling powers of a    *)
(* prime, the index of an integer at a prime.                                *)
(*                                                                           *)
(* General lemmas:                                                           *)
(*   INT_PRIME_DIVIDES_POW, INT_PRIME_DIVIDES_POW_EQ,                        *)
(*   INT_PRIME_DIVIDES_POW_PRODUCT    a prime divides a positive power of    *)
(*        an integer iff it divides the integer.                             *)
(*   INT_PRIME_NOT_DIVIDES_COPRIME    a prime does not divide both of two    *)
(*        coprime integers; INT_PRIME_DIVIDES_FERMAT_TRIPLE: for coprime     *)
(*        a, b with a^n + b^n = c^n a prime divides at most one of a, b, c.  *)
(*   INT_PRIME_POWER_CANCEL, _ABS, _ABS_2    x p^i = y p^u with x, y prime   *)
(*        to p gives x = y.                                                  *)
(*   INT_PRIMEPOW_DIVIDES_INDEX    l^n divides a nonzero integer x iff       *)
(*        n <= index l (num_of_int(abs x)); INDEX_256.                       *)
(*   INT_ABS_EQ_UP_TO_PRIME_POWERS    two nonzero integers with the same     *)
(*        index at every prime other than p have the same absolute value up  *)
(*        to powers of p (EQ_INDEX).                                         *)
(*   ISOGENY_TRIPLE_ORDERS_MULT, _GOOD    two statements on natural numbers  *)
(*        used for the orders of a triple at one prime.                      *)
(* Also the variant of prove for theorems that rest on premises.             *)
(*                                                                           *)
(* No new constant.                                                          *)
(* ========================================================================= *)
(* Pruned for this repository: 12 of the 13 theorems of this file are kept.  *)

let mg_frey_cofixed_int_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_frey_endgame_pow.ml";;

let mg_frey_cofixed_int_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A prime and the powers of an integer.                                     *)
(* ------------------------------------------------------------------------- *)

(* A prime that divides a power of an integer divides the integer. *)
let INT_PRIME_DIVIDES_POW = prove
 (`!p (x:int) n. prime p /\ &p divides x pow n ==> &p divides x`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[INT_POW] THENL
   [REWRITE_TAC[GSYM num_divides; DIVIDES_ONE] THEN MESON_TAC[PRIME_1];
    STRIP_TAC THEN
    MP_TAC(SPECL [`p:num`; `x:int`; `(x:int) pow n`]
      PRIME_INT_DIVPROD_EQ) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* A prime does not divide both of two coprime integers. *)
let INT_PRIME_NOT_DIVIDES_COPRIME = prove
 (`!p (x:int) y. prime p /\ coprime(x,y)
                 ==> ~(&p divides x /\ &p divides y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(&p:int) divides &1` MP_TAC THENL
   [ASM_MESON_TAC[INTEGER_RULE
     `!d x y:int. coprime(x,y) /\ d divides x /\ d divides y
                  ==> d divides &1`];
    REWRITE_TAC[GSYM num_divides; DIVIDES_ONE] THEN
    ASM_MESON_TAC[PRIME_1]]);;

(* Cancelling powers of a prime p between two integers prime to p. *)
let INT_PRIME_POWER_CANCEL = prove
 (`!p (x:int) y i u.
        prime p /\ ~(&p divides x) /\ ~(&p divides y) /\
        x * &p pow i = y * &p pow u
        ==> x = y`,
  SUBGOAL_THEN
   `!p (x:int) y i d.
        prime p /\ ~(&p divides x) /\ x * &p pow i = y * &p pow (i + d)
        ==> x = y`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[INT_POW_ADD; INT_ARITH `y * (a * b):int = (y * b) * a`;
                INT_EQ_MUL_RCANCEL; INT_POW_EQ_0; INT_OF_NUM_EQ] THEN
    STRIP_TAC THENL [ALL_TAC; ASM_MESON_TAC[PRIME_0]] THEN
    UNDISCH_TAC `x:int = y * &p pow d` THEN
    STRUCT_CASES_TAC(SPEC `d:num` num_CASES) THEN
    REWRITE_TAC[INT_POW; INT_MUL_RID] THEN
    ASM_MESON_TAC[INTEGER_RULE `!p y z:int. p divides y * (p * z)`];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  DISJ_CASES_TAC(SPECL [`i:num`; `u:num`] LE_CASES) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [LE_EXISTS]) THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `i:num`; `d:num`] THEN
    ASM_REWRITE_TAC[];
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `u:num`; `d:num`] THEN
    ASM_REWRITE_TAC[]]);;

(* The sizes of a slot without a factor p: if Y and s are prime to p and     *)
(* abs Y and abs s pow n differ by powers of p, they are equal; the same     *)
(* with a power of 2 beside abs Y, p odd.                                    *)
let INT_PRIME_POWER_CANCEL_ABS = prove
 (`!p (y:int) s n.
        prime p /\ ~(&p divides y) /\ ~(&p divides s) /\
        (?i u. abs y * &p pow i = abs s pow n * &p pow u)
        ==> abs y = abs s pow n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INT_PRIME_POWER_CANCEL THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `i:num`; `u:num`] THEN
  ASM_REWRITE_TAC[INT_DIVIDES_RABS] THEN
  ASM_MESON_TAC[INT_PRIME_DIVIDES_POW; INT_DIVIDES_RABS]);;

let INT_PRIME_POWER_CANCEL_ABS_2 = prove
 (`!p (y:int) s n k.
        prime p /\ ~(p = 2) /\ ~(&p divides y) /\ ~(&p divides s) /\
        (?i u. &2 pow k * abs y * &p pow i = abs s pow n * &p pow u)
        ==> &2 pow k * abs y = abs s pow n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INT_PRIME_POWER_CANCEL THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `i:num`; `u:num`] THEN
  ASM_REWRITE_TAC[GSYM INT_MUL_ASSOC] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[PRIME_INT_DIVPROD_EQ; INT_DIVIDES_RABS] THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `&2:int`; `k:num`] INT_PRIME_DIVIDES_POW) THEN
    ASM_REWRITE_TAC[GSYM num_divides] THEN
    ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2];
    ASM_MESON_TAC[INT_PRIME_DIVIDES_POW; INT_DIVIDES_RABS]]);;

(* For coprime a, b with a^n + b^n = c^n, n not 0, a prime divides at most   *)
(* one of a, b, c.                                                           *)
let INT_PRIME_DIVIDES_FERMAT_TRIPLE = prove
 (`!p (a:int) b c n.
        prime p /\ coprime(a,b) /\ a pow n + b pow n = c pow n /\ ~(n = 0)
        ==> ~(&p divides a /\ &p divides b) /\
            ~(&p divides a /\ &p divides c) /\
            ~(&p divides b /\ &p divides c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a:int`; `b:int`] INT_PRIME_NOT_DIVIDES_COPRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?m. n = SUC m` (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[num_CASES]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:int. &p divides x ==> &p divides x pow (SUC m)`
  ASSUME_TAC THENL
   [REWRITE_TAC[INT_POW] THEN CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  CONJ_TAC THEN STRIP_TAC THENL
   [SUBGOAL_THEN `(&p:int) divides b pow (SUC m)` ASSUME_TAC THENL
     [SUBGOAL_THEN `(b:int) pow (SUC m) = c pow (SUC m) - a pow (SUC m)`
      SUBST1_TAC THENL
       [UNDISCH_TAC `(a:int) pow SUC m + b pow SUC m = c pow SUC m` THEN
        INT_ARITH_TAC;
        ASM_SIMP_TAC[INT_DIVIDES_SUB]];
      ASM_MESON_TAC[INT_PRIME_DIVIDES_POW]];
    SUBGOAL_THEN `(&p:int) divides a pow (SUC m)` ASSUME_TAC THENL
     [SUBGOAL_THEN `(a:int) pow (SUC m) = c pow (SUC m) - b pow (SUC m)`
      SUBST1_TAC THENL
       [UNDISCH_TAC `(a:int) pow SUC m + b pow SUC m = c pow SUC m` THEN
        INT_ARITH_TAC;
        ASM_SIMP_TAC[INT_DIVIDES_SUB]];
      ASM_MESON_TAC[INT_PRIME_DIVIDES_POW]]]);;

(* A prime divides a positive power of an integer iff it divides the         *)
(* integer; the same for a product of three powers.                          *)
let INT_PRIME_DIVIDES_POW_EQ = prove
 (`!l (x:int) n. prime l /\ ~(n = 0)
                 ==> (&l divides x pow n <=> &l divides x)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ASM_MESON_TAC[INT_PRIME_DIVIDES_POW];
    MP_TAC(SPEC `n:num` num_CASES) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST1_TAC) THEN
    REWRITE_TAC[INT_POW] THEN CONV_TAC INTEGER_RULE]);;

let INT_PRIME_DIVIDES_POW_PRODUCT = prove
 (`!l (a:int) b c n.
        prime l /\ ~(n = 0)
        ==> (&l divides a pow n * b pow n * c pow n <=>
             &l divides a * b * c)`,
  SIMP_TAC[PRIME_INT_DIVPROD_EQ; INT_PRIME_DIVIDES_POW_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The index of an integer at a prime.                                       *)
(* ------------------------------------------------------------------------- *)

(* A power of a prime divides a nonzero integer iff the exponent is at most  *)
(* the index.                                                                *)
let INT_PRIMEPOW_DIVIDES_INDEX = prove
 (`!l (x:int) n.
        prime l /\ ~(x = &0)
        ==> (&l pow n divides x <=> n <= index l (num_of_int(abs x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `abs(x:int)` INT_OF_NUM_OF_INT) THEN
  REWRITE_TAC[INT_ABS_POS] THEN
  ABBREV_TAC `m = num_of_int(abs(x:int))` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `&0:int = abs x` THEN
    ASM_REWRITE_TAC[INT_ARITH `&0:int = abs x <=> x = &0`];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM INT_DIVIDES_RABS] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && free_in `x:int` (concl th))) THEN
  REWRITE_TAC[INT_OF_NUM_POW; GSYM num_divides; LE_INDEX] THEN
  ASM_MESON_TAC[PRIME_1]);;

(* The index of 256 at a prime. *)
let INDEX_256 = prove
 (`!l. prime l ==> index l 256 = if l = 2 then 8 else 0`,
  REPEAT STRIP_TAC THEN SUBST1_TAC(ARITH_RULE `256 = 2 EXP 8`) THEN
  ASM_SIMP_TAC[INDEX_EXP; INDEX_PRIME; PRIME_2] THEN
  ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

(* Two nonzero integers with the same index at every prime other than p      *)
(* have the same absolute value up to powers of p.                           *)
let INT_ABS_EQ_UP_TO_PRIME_POWERS = prove
 (`!p (x:int) y.
        prime p /\ ~(x = &0) /\ ~(y = &0) /\
        (!l. prime l /\ ~(l = p)
             ==> index l (num_of_int(abs x)) = index l (num_of_int(abs y)))
        ==> ?i u. abs x * &p pow i = abs y * &p pow u`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`index p (num_of_int(abs(y:int)))`;
    `index p (num_of_int(abs(x:int)))`] THEN
  MP_TAC(SPEC `abs(x:int)` INT_OF_NUM_OF_INT) THEN
  MP_TAC(SPEC `abs(y:int)` INT_OF_NUM_OF_INT) THEN
  REWRITE_TAC[INT_ABS_POS] THEN
  ABBREV_TAC `m = num_of_int(abs(x:int))` THEN
  ABBREV_TAC `n = num_of_int(abs(y:int))` THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  SUBGOAL_THEN `~(m = 0) /\ ~(n = 0)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
    ASM_REWRITE_TAC[INT_ABS_ZERO];
    ALL_TAC] THEN
  REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_MUL; INT_OF_NUM_EQ] THEN
  GEN_REWRITE_TAC I [EQ_INDEX] THEN
  ASM_SIMP_TAC[MULT_EQ_0; EXP_EQ_0; PRIME_IMP_NZ] THEN
  X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GEN_ALL INDEX_MUL; EXP_EQ_0; PRIME_IMP_NZ; INDEX_EXP;
               INDEX_PRIME] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ARITH_TAC;
    REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]]);;

(* The orders at one prime, in numbers: the multiplicative case and the     *)
(* good case.                                                                *)
let ISOGENY_TRIPLE_ORDERS_MULT = prove
 (`!p t k iA iB iC ia ib ic iV iW.
        2 <= p /\
        t + iV = 2 * (iA + iB + iC) /\ t + iW = 2 * (ia + ib + ic) /\
        iV = p * iW /\
        (iA = 0 <=> ia = 0) /\ (iB = 0 <=> ib = 0) /\ (iC = 0 <=> ic = 0) /\
        (ia = 0 \/ ib = 0) /\ (ia = 0 \/ ic = 0) /\ (ib = 0 \/ ic = 0) /\
        (t = 8 /\ k = 4 * p - 4 /\ ~(ib = 0) \/ t = 0 /\ k = 0)
        ==> iA = p * ia /\ k + iB = p * ib /\ iC = p * ic`,
  let subst_tac =
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th))))) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(AP_TERM `( * ) (p:num)`
   (ASSUME `t + iW = 2 * (ia + ib + ic)`)) THEN
  subst_tac THEN RULE_ASSUM_TAC(REWRITE_RULE[]) THEN subst_tac THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN ARITH_TAC);;

the_interface := mg_frey_cofixed_int_saved_interface;;
type_invention_error := mg_frey_cofixed_int_saved_tie;;
