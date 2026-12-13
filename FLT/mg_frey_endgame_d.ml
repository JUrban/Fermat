(* ========================================================================= *)
(* THE END-GAME FOR A SOLUTION OF a^p + b^p = c^p: THERE IS NO TRIPLE OF     *)
(* INTEGERS OF SUM 0 WITH THE ABSOLUTE VALUES |a|^(p^2), |b|^(p^2)/2^(4p-4), *)
(* |c|^(p^2), ALSO WHEN ONE OF THE THREE IS CHANGED BY POWERS OF p.          *)
(*                                                                           *)
(* Let p >= 7 be a prime and a, b, c nonzero integers with a, b coprime, b   *)
(* even and a^p + b^p = c^p. There are no integers Ya, Yb, Yc with           *)
(*   Ya + Yb + Yc = 0,  |Ya| = |a|^(p^2),  2^(4p-4) |Yb| = |b|^(p^2),        *)
(*   |Yc| = |c|^(p^2),                                                       *)
(* and none if in ONE of the three slots the two sides of the equation are   *)
(* allowed to differ by powers of p:  |Ya| p^i = |a|^(p^2) p^u  (slot a:     *)
(* FREY_ENDGAME_D_A),  2^(4p-4) |Yb| p^i = |b|^(p^2) p^u  (slot b: _D_B),    *)
(* |Yc| p^i = |c|^(p^2) p^u  (slot c: _D_C). FREY_ENDGAME_D has the three    *)
(* slot conditions as a disjunction. (These are the triples of the           *)
(* differences of the roots of a curve isogenous to the Frey curve.)         *)
(*                                                                           *)
(* The proofs. Slots a and c are one statement (FREY_ENDGAME_D_DIFF): for    *)
(* coprime x, y with |y| >= 2 and z^p = x^p - y^p, z not 0, the cofactor N   *)
(* of x - y in z^p has a prime divisor r other than p, which is 1 modulo p   *)
(* (INT_POW_SUB_COFACTOR_PRIMITIVE_PRIME), so r >= 16. Then r divides z,     *)
(* r^p divides z^p = x^p - y^p and the member Yz of the triple; modulo r^p   *)
(* the sum of the other two members times 2^(4p-4) is (+-2^(4p-4) +- 1)      *)
(* x^(p^2), and r is prime to x: r^p divides 2^(4p-4) +- 1 < 16^p.           *)
(* Slot b: Ya = +-a^(p^2), Yc = +-c^(p^2). If |Yb| = |a^(p^2) - c^(p^2)|,    *)
(* this is |b|^p N with N the cofactor of a^p - c^p, an odd number           *)
(* (INT_POW_SUB_COFACTOR_ODD), and 2^(4p-4) N p^i = |b|^(p^2-p) p^u is       *)
(* impossible at 2 as p^2 - p >= 4p - 3. If |Yb| = |a^(p^2) + c^(p^2)|, a    *)
(* prime r other than p of the cofactor of a^p + c^p (r is 1 modulo p, so    *)
(* odd) divides Yb, hence b, hence a^p - c^p; it divides a^(p^2) + c^(p^2),  *)
(* which is 2 a^(p^2) modulo r: r divides a and b.                           *)
(*                                                                           *)
(* The hypotheses on a, b, c, p are among those of the Frey triples defined  *)
(* in Elliptic/freypkg.ml (with 7 <= p in the place of 5 <= p).              *)
(* No new constant. It pins the numeral priorities                           *)
(* after its needs line and restores the interface and the type invention    *)
(* flag at its end.                                                          *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 6 theorems of this file are kept.    *)

let mg_frey_endgame_d_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_frey_endgame_pow.ml";;

let mg_frey_endgame_d_saved_interface = !the_interface;;
prioritize_real();;
prioritize_num();;
prioritize_int();;
type_invention_error := true;;

(* ========================================================================= *)
(* 1. A SOLUTION WITH a, b COPRIME AND b EVEN: PARITIES AND COPRIMALITY.     *)
(* ========================================================================= *)

let FREY_ENDGAME_COPRIME_PARITY = prove
 (`!p (a:int) b c.
        prime p /\ 5 <= p /\ ~(b = &0) /\
        a pow p + b pow p = c pow p /\ coprime(a,b) /\ (&2:int) divides b
        ==> ODD p /\ ~(p = 0) /\ &2 <= abs b /\
            coprime(c,b) /\ coprime(a,c) /\
            ~(&2 divides a) /\ ~(&2 divides c)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `ODD p` ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` PRIME_ODD) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC ACCEPT_TAC) THEN
    UNDISCH_TAC `5 <= 2` THEN REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `5 <= p` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(&2 divides (a:int))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(&2:int) divides &1` MP_TAC THENL
     [MATCH_MP_TAC(INTEGER_RULE
       `!a b:int. coprime(a,b) /\ d divides a /\ d divides b
                  ==> d divides &1`) THEN
      MAP_EVERY EXISTS_TAC [`a:int`; `b:int`] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM num_divides; DIVIDES_ONE; ARITH]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`&2:int`; `b:int`] INT_DIVIDES_LE) THEN
    ASM_REWRITE_TAC[INT_ABS_NUM];
    SUBGOAL_THEN `coprime((c:int) pow p,(b:int) pow p)` MP_TAC THENL
     [SUBST1_TAC(SYM(ASSUME `(a:int) pow p + b pow p = c pow p`)) THEN
      MATCH_MP_TAC(INTEGER_RULE
       `coprime(a:int,b) ==> coprime(a + b,b)`) THEN
      ASM_REWRITE_TAC[INT_COPRIME_POW2];
      ASM_REWRITE_TAC[INT_COPRIME_POW2]];
    SUBGOAL_THEN `coprime((a:int) pow p,(c:int) pow p)` MP_TAC THENL
     [SUBST1_TAC(SYM(ASSUME `(a:int) pow p + b pow p = c pow p`)) THEN
      MATCH_MP_TAC(INTEGER_RULE
       `coprime(a:int,b) ==> coprime(a,a + b)`) THEN
      ASM_REWRITE_TAC[INT_COPRIME_POW2];
      ASM_REWRITE_TAC[INT_COPRIME_POW2]];
    SUBGOAL_THEN
     `&2 divides ((a:int) pow p + b pow p) <=> &2 divides ((c:int) pow p)`
    MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[INT_2_DIVIDES_ADD; INT_2_DIVIDES_POW] THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* 2. THE SLOTS a AND c: z^p = x^p - y^p WITH THE FREE POWERS OF p AT z.     *)
(* ========================================================================= *)

let FREY_ENDGAME_D_DIFF = prove
 (`!p (x:int) y z Yx Yy Yz i u.
        prime p /\ 7 <= p /\ coprime(x,y) /\ &2 <= abs y /\ ~(z = &0) /\
        z pow p = x pow p - y pow p /\
        Yx + Yy + Yz = &0 /\
        abs Yx = abs x pow (p EXP 2) /\
        &2 pow (4 * p - 4) * abs Yy = abs y pow (p EXP 2) /\
        abs Yz * &p pow i = abs z pow (p EXP 2) * &p pow u
        ==> F`,
  let lemma16 = prove
   (`!p r. prime p /\ 7 <= p /\ prime r /\ (r == 1) (mod p) ==> 16 <= r`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`p:num`; `r:num`] PRIME_CONG_1_GE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MP_TAC(SPEC `p:num` PRIME_ODD) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC ACCEPT_TAC) THEN
      UNDISCH_TAC `7 <= 2` THEN REWRITE_TAC[ARITH];
      ALL_TAC] THEN
    ASM_CASES_TAC `r = 15` THENL
     [UNDISCH_TAC `prime r` THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN REWRITE_TAC[];
      MAP_EVERY UNDISCH_TAC [`~(r = 15)`; `7 <= p`] THEN ARITH_TAC])
  and lemmapow = prove
   (`!p. ~(p = 0) ==> (&16:int) pow p = &16 * &2 pow (4 * p - 4)`,
    INDUCT_TAC THEN REWRITE_TAC[NOT_SUC] THEN
    REWRITE_TAC[INT_POW; ARITH_RULE `4 * SUC p - 4 = 4 * p`] THEN
    AP_TERM_TAC THEN REWRITE_TAC[GSYM INT_POW_POW] THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[])
  and lemmasign = prove
   (`!d s t k a b c:int.
        a + b + c = &0 /\ d divides c /\ (s == t) (mod d) /\
        coprime(d,s) /\ (a = s \/ a = --s) /\ (k * b = t \/ k * b = --t)
        ==> d divides (k + &1) \/ d divides (k - &1)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
     [DISJ1_TAC; DISJ2_TAC; DISJ2_TAC; DISJ1_TAC] THEN
    REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INTEGER_RULE) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~(p = 0) /\ 5 <= p` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `7 <= p` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(x:int = y)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `(z:int) pow p = y pow p - y pow p` THEN
    ASM_REWRITE_TAC[INT_SUB_REFL; INT_POW_EQ_0];
    ALL_TAC] THEN
  X_CHOOSE_THEN `N:int` (ASSUME_TAC o SYM o CONJUNCT1)
   (SPECL [`x:int`; `y:int`; `p:num`] INT_POW_SUB_COFACTOR_CONG) THEN
  MP_TAC(SPECL [`p:num`; `x:int`; `y:int`; `N:int`]
    INT_POW_SUB_COFACTOR_PRIMITIVE_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `int_prime(&r)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_PRIME]; ALL_TAC] THEN
  SUBGOAL_THEN `&r divides (z:int)` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_PRIME_DIVPOW THEN EXISTS_TAC `p:num` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!h N a:int. c = a /\ h * N = a /\ r divides N ==> r divides c`) THEN
    MAP_EVERY EXISTS_TAC
     [`x - y:int`; `N:int`; `(x:int) pow p - y pow p`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `((x:int) pow p == y pow p) (mod (z pow p))` ASSUME_TAC THENL
   [MATCH_MP_TAC(INTEGER_RULE
     `(c:int) = a - b ==> (a == b) (mod c)`) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  UNDISCH_THEN `(z:int) pow p = x pow p - y pow p` (K ALL_TAC) THEN
  UNDISCH_THEN `(x - y) * N:int = x pow p - y pow p` (K ALL_TAC) THEN
  SUBGOAL_THEN `&r pow p divides (z:int) pow p` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_DIVIDES_POW THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `((x:int) pow p == y pow p) (mod (&r pow p))` ASSUME_TAC
  THENL
   [MAP_EVERY UNDISCH_TAC
     [`((x:int) pow p == y pow p) (mod (z pow p))`;
      `&r pow p divides (z:int) pow p`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&r divides (x:int))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`&r:int`; `x:int`; `y:int`] INT_COPRIME_PRIME) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INT_PRIME_DIVPOW THEN EXISTS_TAC `p:num` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!a m:int. (a == b) (mod m) /\ r divides m /\ r divides a
                ==> r divides b`) THEN
    MAP_EVERY EXISTS_TAC [`(x:int) pow p`; `(z:int) pow p`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC INT_DIVIDES_RPOW THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC INT_DIVIDES_RPOW THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&r pow p divides (Yz:int)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM INT_DIVIDES_RABS] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!q:int. d divides (a * q) /\ coprime(d,q) ==> d divides a`) THEN
    EXISTS_TAC `(&p:int) pow i` THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INT_DIVIDES_RMUL THEN
      REWRITE_TAC[GSYM INT_ABS_POW; INT_DIVIDES_RABS] THEN
      MATCH_MP_TAC INT_DIVIDES_TRANS THEN EXISTS_TAC `(z:int) pow p` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN
      REWRITE_TAC[EXP_2; LE_SQUARE_REFL];
      REWRITE_TAC[INT_COPRIME_LPOW; INT_COPRIME_RPOW] THEN
      DISJ1_TAC THEN DISJ1_TAC THEN REWRITE_TAC[GSYM num_coprime] THEN
      MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((x:int) pow (p EXP 2) == y pow (p EXP 2)) (mod (&r pow p))`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXP_2; GSYM INT_POW_POW] THEN MATCH_MP_TAC INT_CONG_POW THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(&r pow p,(x:int) pow (p EXP 2))` ASSUME_TAC THENL
   [REWRITE_TAC[INT_COPRIME_LPOW; INT_COPRIME_RPOW] THEN
    DISJ1_TAC THEN DISJ1_TAC THEN ASM_SIMP_TAC[INT_PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `&16 pow p <= (&r:int) pow p` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_POW_LE2 THEN
    REWRITE_TAC[INT_POS; INT_OF_NUM_LE; LE_0] THEN
    MATCH_MP_TAC lemma16 THEN EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&16:int) pow p = &16 * &2 pow (4 * p - 4)` ASSUME_TAC THENL
   [MATCH_MP_TAC lemmapow THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&2 <= (&2:int) pow (4 * p - 4)` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_LE_TRANS THEN EXISTS_TAC `(&2:int) pow 1` THEN
    CONJ_TAC THENL [CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
    MATCH_MP_TAC INT_POW_MONO THEN CONV_TAC INT_REDUCE_CONV THEN
    UNDISCH_TAC `7 <= p` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`(&r:int) pow p`; `(x:int) pow (p EXP 2)`; `(y:int) pow (p EXP 2)`;
    `(&2:int) pow (4 * p - 4)`; `Yx:int`; `Yy:int`; `Yz:int`] lemmasign) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC(INT_ARITH
     `abs(a:int) = abs b ==> a = b \/ a = --b`) THEN
    ASM_REWRITE_TAC[INT_ABS_MUL; INT_ABS_POW; INT_ABS_NUM];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN (MP_TAC o MATCH_MP INT_DIVIDES_LE)) THEN
  REWRITE_TAC[INT_ABS_POW; INT_ABS_NUM] THEN
  MAP_EVERY UNDISCH_TAC
   [`&2 <= (&2:int) pow (4 * p - 4)`;
    `(&16:int) pow p = &16 * &2 pow (4 * p - 4)`;
    `&16 pow p <= (&r:int) pow p`] THEN
  INT_ARITH_TAC);;

let FREY_ENDGAME_D_C = prove
 (`!p (a:int) b c Ya Yb Yc.
        ~(a = &0) /\ ~(b = &0) /\ ~(c = &0) /\ prime p /\ 7 <= p /\
        a pow p + b pow p = c pow p /\ coprime(a,b) /\ (&2:int) divides b /\
        Ya + Yb + Yc = &0 /\
        abs Ya = abs a pow (p EXP 2) /\
        &2 pow (4 * p - 4) * abs Yb = abs b pow (p EXP 2) /\
        (?i u. abs Yc * &p pow i = abs c pow (p EXP 2) * &p pow u)
        ==> F`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `i:num` (X_CHOOSE_TAC `u:num`)) THEN
  MP_TAC(SPECL [`p:num`; `a:int`; `b:int`; `c:int`]
    FREY_ENDGAME_COPRIME_PARITY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `7 <= p` THEN ARITH_TAC;
    STRIP_TAC] THEN
  MATCH_MP_TAC FREY_ENDGAME_D_DIFF THEN
  MAP_EVERY EXISTS_TAC
   [`p:num`; `a:int`; `--b:int`; `c:int`; `Ya:int`; `Yb:int`; `Yc:int`;
    `i:num`; `u:num`] THEN
  ASM_REWRITE_TAC[INT_COPRIME_RNEG; INT_ABS_NEG; INT_POW_NEG; GSYM NOT_ODD;
                  INT_SUB_RNEG]);;

let FREY_ENDGAME_D_A = prove
 (`!p (a:int) b c Ya Yb Yc.
        ~(a = &0) /\ ~(b = &0) /\ ~(c = &0) /\ prime p /\ 7 <= p /\
        a pow p + b pow p = c pow p /\ coprime(a,b) /\ (&2:int) divides b /\
        Ya + Yb + Yc = &0 /\
        (?i u. abs Ya * &p pow i = abs a pow (p EXP 2) * &p pow u) /\
        &2 pow (4 * p - 4) * abs Yb = abs b pow (p EXP 2) /\
        abs Yc = abs c pow (p EXP 2)
        ==> F`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `i:num` (X_CHOOSE_TAC `u:num`)) THEN
  MP_TAC(SPECL [`p:num`; `a:int`; `b:int`; `c:int`]
    FREY_ENDGAME_COPRIME_PARITY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `7 <= p` THEN ARITH_TAC;
    STRIP_TAC] THEN
  MATCH_MP_TAC FREY_ENDGAME_D_DIFF THEN
  MAP_EVERY EXISTS_TAC
   [`p:num`; `c:int`; `b:int`; `a:int`; `Yc:int`; `Yb:int`; `Ya:int`;
    `i:num`; `u:num`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `(a:int) pow p + b pow p = c pow p` THEN INT_ARITH_TAC;
    UNDISCH_TAC `Ya + Yb + Yc:int = &0` THEN INT_ARITH_TAC]);;

(* ========================================================================= *)
(* 3. THE SLOT b.                                                            *)
(* ========================================================================= *)

let FREY_ENDGAME_D_B = prove
 (`!p (a:int) b c Ya Yb Yc.
        ~(a = &0) /\ ~(b = &0) /\ ~(c = &0) /\ prime p /\ 7 <= p /\
        a pow p + b pow p = c pow p /\ coprime(a,b) /\ (&2:int) divides b /\
        Ya + Yb + Yc = &0 /\
        abs Ya = abs a pow (p EXP 2) /\
        (?i u. &2 pow (4 * p - 4) * abs Yb * &p pow i =
               abs b pow (p EXP 2) * &p pow u) /\
        abs Yc = abs c pow (p EXP 2)
        ==> F`,
  let lemma0 = prove
   (`!c w:int. ~(c = &0) /\ (&2 * c) divides (c * w) ==> &2 divides w`,
    REPEAT GEN_TAC THEN REWRITE_TAC[int_divides] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `d:int`)) THEN
    EXISTS_TAC `d:int` THEN REPEAT(POP_ASSUM MP_TAC) THEN
    CONV_TAC INT_RING) in
  let lemma1 = prove
   (`!p (a:int) b c Yb i u.
        prime p /\ 5 <= p /\ ~(b = &0) /\
        a pow p + b pow p = c pow p /\ coprime(a,b) /\ (&2:int) divides b /\
        abs Yb = abs(a pow (p EXP 2) - c pow (p EXP 2)) /\
        &2 pow (4 * p - 4) * abs Yb * &p pow i =
        abs b pow (p EXP 2) * &p pow u
        ==> F`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC(SPECL [`p:num`; `a:int`; `b:int`; `c:int`]
      FREY_ENDGAME_COPRIME_PARITY) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    X_CHOOSE_THEN `N:int` (ASSUME_TAC o SYM o CONJUNCT1)
     (SPECL [`(a:int) pow p`; `(c:int) pow p`; `p:num`]
       INT_POW_SUB_COFACTOR_CONG) THEN
    SUBGOAL_THEN `~((a:int) pow p = c pow p)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `(a:int) pow p + b pow p = c pow p` THEN
      ASM_REWRITE_TAC[INT_ARITH `c + x:int = c <=> x = &0`; INT_POW_EQ_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(&2 divides (N:int))` ASSUME_TAC THENL
     [MATCH_MP_TAC INT_POW_SUB_COFACTOR_ODD THEN
      MAP_EVERY EXISTS_TAC [`p:num`; `(a:int) pow p`; `(c:int) pow p`] THEN
      ASM_REWRITE_TAC[INT_2_DIVIDES_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN `abs(Yb:int) = abs b pow p * abs N` ASSUME_TAC THENL
     [SUBST1_TAC(ASSUME
       `abs(Yb:int) = abs(a pow (p EXP 2) - c pow (p EXP 2))`) THEN
      REWRITE_TAC[EXP_2; GSYM INT_POW_POW] THEN
      SUBST1_TAC(SYM(ASSUME
       `((a:int) pow p - c pow p) * N =
        (a pow p) pow p - (c pow p) pow p`)) THEN
      REWRITE_TAC[INT_ABS_MUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[GSYM INT_ABS_POW] THEN
      UNDISCH_TAC `(a:int) pow p + b pow p = c pow p` THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&2 pow (4 * p - 4) * (abs(N:int) * &p pow i) =
      abs(b:int) pow (p * p - p) * &p pow u`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(INT_RING
       `!e:int. ~(e = &0) /\ k * (e * n) * q = (e * f) * v
                ==> k * (n * q) = f * v`) THEN
      EXISTS_TAC `abs(b:int) pow p` THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[INT_POW_EQ_0; INT_ABS_ZERO]; ALL_TAC] THEN
      REWRITE_TAC[GSYM INT_POW_ADD] THEN
      SUBGOAL_THEN `p + (p * p - p) = p EXP 2` SUBST1_TAC THENL
       [REWRITE_TAC[EXP_2] THEN MP_TAC(SPEC `p:num` LE_SQUARE_REFL) THEN
        ARITH_TAC;
        ALL_TAC] THEN
      SUBST1_TAC(SYM(ASSUME `abs(Yb:int) = abs b pow p * abs N`)) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&2 pow (4 * p - 3) divides abs(b:int) pow (p * p - p)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC INT_DIVIDES_TRANS THEN
      EXISTS_TAC `(&2:int) pow (p * p - p)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN
        MP_TAC(SPECL [`5`; `p:num`; `p:num`] LE_MULT_RCANCEL) THEN
        ASM_REWRITE_TAC[] THEN ARITH_TAC;
        MATCH_MP_TAC INT_DIVIDES_POW THEN
        ASM_REWRITE_TAC[INT_DIVIDES_RABS]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&2 pow (4 * p - 3) divides
      &2 pow (4 * p - 4) * (abs(N:int) * &p pow i)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INT_DIVIDES_RMUL THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&2 divides (abs(N:int) * &p pow i)` MP_TAC THENL
     [MATCH_MP_TAC lemma0 THEN
      EXISTS_TAC `(&2:int) pow (4 * p - 4)` THEN CONJ_TAC THENL
       [REWRITE_TAC[INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH]; ALL_TAC] THEN
      REWRITE_TAC[GSYM(CONJUNCT2 INT_POW)] THEN
      SUBGOAL_THEN `SUC(4 * p - 4) = 4 * p - 3` SUBST1_TAC THENL
       [UNDISCH_TAC `5 <= p` THEN ARITH_TAC; ALL_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[INT_2_DIVIDES_MUL; INT_2_DIVIDES_POW; INT_DIVIDES_RABS;
                GSYM num_divides; DIVIDES_2; GSYM NOT_ODD] THEN
    ASM_REWRITE_TAC[])
  and lemma2 = prove
   (`!p (a:int) b c Yb i u.
        prime p /\ 5 <= p /\ ~(b = &0) /\
        a pow p + b pow p = c pow p /\ coprime(a,b) /\ (&2:int) divides b /\
        abs Yb = abs(a pow (p EXP 2) + c pow (p EXP 2)) /\
        &2 pow (4 * p - 4) * abs Yb * &p pow i =
        abs b pow (p EXP 2) * &p pow u
        ==> F`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC(SPECL [`p:num`; `a:int`; `b:int`; `c:int`]
      FREY_ENDGAME_COPRIME_PARITY) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `coprime((a:int) pow p,(c:int) pow p)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[INT_COPRIME_POW2]; ALL_TAC] THEN
    SUBGOAL_THEN
     `&2 <= abs((a:int) pow p) \/ &2 <= abs((c:int) pow p)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `&4 <= abs((b:int) pow p)` MP_TAC THENL
       [REWRITE_TAC[INT_ABS_POW] THEN MATCH_MP_TAC INT_LE_TRANS THEN
        EXISTS_TAC `(&2:int) pow p` THEN CONJ_TAC THENL
         [MATCH_MP_TAC INT_LE_TRANS THEN EXISTS_TAC `(&2:int) pow 2` THEN
          CONJ_TAC THENL [CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
          MATCH_MP_TAC INT_POW_MONO THEN CONV_TAC INT_REDUCE_CONV THEN
          UNDISCH_TAC `5 <= p` THEN ARITH_TAC;
          MATCH_MP_TAC INT_POW_LE2 THEN ASM_REWRITE_TAC[INT_POS]];
        UNDISCH_TAC `(a:int) pow p + b pow p = c pow p` THEN
        INT_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((a:int) pow p = --(c pow p))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `((c:int) pow p) divides &1` MP_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`(a:int) pow p = --(c pow p)`;
          `coprime((a:int) pow p,(c:int) pow p)`] THEN
        CONV_TAC INTEGER_RULE;
        ALL_TAC] THEN
      REWRITE_TAC[INT_DIVIDES_ONE_ABS] THEN
      MAP_EVERY UNDISCH_TAC
       [`(a:int) pow p = --(c pow p)`;
        `&2 <= abs((a:int) pow p) \/ &2 <= abs((c:int) pow p)`] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    X_CHOOSE_THEN `N:int` (MP_TAC o SYM o CONJUNCT1)
     (SPECL [`(a:int) pow p`; `--((c:int) pow p)`; `p:num`]
       INT_POW_SUB_COFACTOR_CONG) THEN
    ASM_REWRITE_TAC[INT_POW_NEG; GSYM NOT_ODD; INT_SUB_RNEG; INT_POW_POW;
                    GSYM EXP_2] THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `(a:int) pow p`; `--((c:int) pow p)`; `N:int`]
      INT_POW_SUB_COFACTOR_PRIMITIVE_PRIME) THEN
    ASM_REWRITE_TAC[INT_COPRIME_RNEG; INT_ABS_NEG; INT_POW_NEG;
                    GSYM NOT_ODD; INT_SUB_RNEG; INT_POW_POW; GSYM EXP_2] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `int_prime(&r)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[INT_PRIME]; ALL_TAC] THEN
    SUBGOAL_THEN `~(r = 2)` ASSUME_TAC THENL
     [MP_TAC(SPECL [`p:num`; `r:num`] PRIME_CONG_1_GE) THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `5 <= p` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&r divides (b:int)` ASSUME_TAC THENL
     [SUBGOAL_THEN `&r divides (abs(b:int) pow (p EXP 2) * &p pow u)`
      ASSUME_TAC THENL
       [SUBST1_TAC(SYM(ASSUME
         `&2 pow (4 * p - 4) * abs(Yb:int) * &p pow i =
          abs b pow (p EXP 2) * &p pow u`)) THEN
        SUBST1_TAC(ASSUME
         `abs(Yb:int) = abs(a pow (p EXP 2) + c pow (p EXP 2))`) THEN
        SUBST1_TAC(SYM(ASSUME
         `((a:int) pow p + c pow p) * N =
          a pow (p EXP 2) + c pow (p EXP 2)`)) THEN
        MATCH_MP_TAC INT_DIVIDES_LMUL THEN
        MATCH_MP_TAC INT_DIVIDES_RMUL THEN
        REWRITE_TAC[INT_DIVIDES_RABS] THEN
        MATCH_MP_TAC INT_DIVIDES_LMUL THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      MP_TAC(SPECL
       [`&r:int`; `abs(b:int) pow (p EXP 2)`; `(&p:int) pow u`]
       INT_PRIME_DIVPROD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
       [ASM_MESON_TAC[INT_PRIME_DIVPOW; INT_DIVIDES_RABS];
        ASM_MESON_TAC[INT_PRIME_DIVPOW; num_divides; DIVIDES_PRIME_PRIME]];
      ALL_TAC] THEN
    SUBGOAL_THEN `&r divides (&2 * ((a:int) pow p) pow p)` ASSUME_TAC THENL
     [MATCH_MP_TAC(INTEGER_RULE
       `!h N s:int. h * N = e + s /\ r divides N /\ (s == e) (mod r)
                    ==> r divides (&2 * e)`) THEN
      MAP_EVERY EXISTS_TAC
       [`(a:int) pow p + c pow p`; `N:int`; `((c:int) pow p) pow p`] THEN
      REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[INT_POW_POW; GSYM EXP_2];
        FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC INT_CONG_POW THEN
        MATCH_MP_TAC(INTEGER_RULE
         `!b:int. a + b = c /\ r divides b ==> (c == a) (mod r)`) THEN
        EXISTS_TAC `(b:int) pow p` THEN CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          MATCH_MP_TAC INT_DIVIDES_RPOW THEN ASM_REWRITE_TAC[]]];
      ALL_TAC] THEN
    MP_TAC(SPECL [`&r:int`; `&2:int`; `((a:int) pow p) pow p`]
      INT_PRIME_DIVPROD) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM num_divides] THEN
    ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`&r:int`; `a:int`; `b:int`] INT_COPRIME_PRIME) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[INT_PRIME_DIVPOW]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `i:num` (X_CHOOSE_TAC `u:num`)) THEN
  SUBGOAL_THEN
   `abs(Yb:int) = abs(a pow (p EXP 2) - c pow (p EXP 2)) \/
    abs Yb = abs(a pow (p EXP 2) + c pow (p EXP 2))`
  MP_TAC THENL
   [MATCH_MP_TAC(INT_ARITH
     `!ya yc:int. ya + yb + yc = &0 /\ abs ya = abs s /\ abs yc = abs t
                  ==> abs yb = abs(s - t) \/ abs yb = abs(s + t)`) THEN
    MAP_EVERY EXISTS_TAC [`Ya:int`; `Yc:int`] THEN
    ASM_REWRITE_TAC[INT_ABS_POW];
    ALL_TAC] THEN
  DISCH_THEN DISJ_CASES_TAC THENL
   [MATCH_MP_TAC lemma1; MATCH_MP_TAC lemma2] THEN
  MAP_EVERY EXISTS_TAC
   [`p:num`; `a:int`; `b:int`; `c:int`; `Yb:int`; `i:num`; `u:num`] THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC `7 <= p` THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_frey_endgame_d_saved_interface;;
type_invention_error := mg_frey_endgame_d_saved_tie;;
