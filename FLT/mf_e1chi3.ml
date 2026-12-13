(* ========================================================================= *)
(* The weight-one Eisenstein series for the character chi_{-3} on Gamma1(3)  *)
(* is the hexagonal theta series: r(n) = #{(a,b) in Z x Z | a^2+ab+b^2 = n}  *)
(* equals e1_chi3 n (1 for n = 0, 6 sigma_chi3 n for n >= 1).                *)
(*                                                                           *)
(* Theorems: E1_CHI3_IS_MODULAR (a modular form of weight 1 for Gamma1(3)    *)
(* whose width-1 q-coefficients are e1_chi3 n and whose value on the upper   *)
(* half plane is the q-series); E1_CHI3_QSERIES_EQ_HEXAGONAL_SUM;            *)
(* THREE_DIVIDES_COEFF_MUL_E1_CHI3_SUB.                                      *)
(*                                                                           *)
(* Route: HEXAGONAL_REPR_COUNT gives &(r n) = e1_chi3 n by strong induction  *)
(* on n with the prime recursion                                             *)
(* r(p m) = (1 + chi p) r(m) - chi p [p | m] r(m / p), shared by sigma_chi3  *)
(* (HEX_SIGMA_CHI3_REC). Its helpers HEX_ are local lets: the norm form of   *)
(* Z[w], the split, inert and ramified primes (Fermat, a cube root of unity  *)
(* mod p from a primitive root, Thue's pigeonhole for p = a^2+ab+b^2), and   *)
(* r(1) = 6. HEXAGONAL_REPR_FINITE is shared with the q-series theorem; the  *)
(* witness is the hexagonal theta series of FLT/mf_hextheta2.ml.             *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 5 theorems of this file are kept.    *)

needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/homology.ml";;
needs "Multivariate/vectors.ml";;
needs "Multivariate/determinants.ml";;
needs "Multivariate/topology.ml";;
needs "Multivariate/convex.ml";;
needs "Multivariate/paths.ml";;
needs "Multivariate/polytope.ml";;
needs "Multivariate/degree.ml";;
needs "Multivariate/derivatives.ml";;
needs "Multivariate/integration.ml";;
needs "Multivariate/measure.ml";;
needs "Multivariate/complex_algebra.ml";;
needs "Multivariate/complexes.ml";;
needs "Multivariate/canal.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/gamma.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "Library/primitive.ml";;
needs "FLT/mf_hextheta2.ml";;
needs "FLT/mf_heckemaxthree.ml";;

let HEXAGONAL_REPR_FINITE = prove
 (`(!a b:int. &0 <= a pow 2 + a * b + b pow 2) /\
   (!k. FINITE {p:int#int | FST p pow 2 + FST p * SND p + SND p pow 2 = &k})`,
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(SPEC `&2 * a + b:int` INT_LE_POW_2) THEN
    MP_TAC(SPEC `b:int` INT_LE_POW_2) THEN
    SUBGOAL_THEN `(&2 * a + b:int) pow 2 =
                  &4 * (a pow 2 + a * b + b pow 2) - &3 * b pow 2`
    SUBST1_TAC THENL [CONV_TAC INT_RING; INT_ARITH_TAC];
    GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{x:int | abs x <= &(2 * k)} CROSS {x:int | abs x <= &(2 *
        k)}` THEN
    SIMP_TAC[FINITE_CROSS; FINITE_INT_ABS_LE] THEN
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN DISCH_TAC THEN
    MP_TAC(SPEC `a:int` INT_ABS_LE_POW2) THEN
    MP_TAC(SPEC `b:int` INT_ABS_LE_POW2) THEN
    MP_TAC(SPEC `a + b:int` INT_LE_POW_2) THEN
    MP_TAC(SPEC `a:int` INT_LE_POW_2) THEN
    MP_TAC(SPEC `b:int` INT_LE_POW_2) THEN
    SUBGOAL_THEN `(a + b:int) pow 2 = a pow 2 + &2 * a * b + b pow 2`
    SUBST1_TAC THENL [CONV_TAC INT_RING; ALL_TAC] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    UNDISCH_TAC `a pow 2 + a * b + b pow 2 = &k:int` THEN INT_ARITH_TAC]);;

let HEXAGONAL_REPR_COUNT =
  let HEX_INT_FERMAT = prove
   (`!(a:int) p. prime p /\ coprime(a,&p) ==> (a pow (p - 1) == &1) (mod &p)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(&p:int = &0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[INT_OF_NUM_EQ; PRIME_IMP_NZ]; ALL_TAC] THEN
    MP_TAC(SPECL [`num_of_int(a rem &p)`; `p:num`] FERMAT_LITTLE_PRIME) THEN
    ASM_SIMP_TAC[num_congruent; num_coprime; GSYM INT_OF_NUM_POW;
                 INT_OF_NUM_OF_INT; INT_REM_POS; INT_COPRIME_LREM] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `(x:int == y) (mod n) ==> (y == &1) (mod n) ==> (x == &1) (mod n)`) THEN
    MATCH_MP_TAC INT_CONG_POW THEN REWRITE_TAC[INT_CONG_RREM; INT_CONG_REFL]) in
  let HEX_INT_COPRIME = prove
   (`!p (c:int). prime p /\ ~((&p:int) divides c) ==> coprime(c,&p)`,
    (* FLT/mf_group.ml *)
    ACCEPT_TAC INT_COPRIME_OF_PRIME_NOT_DIVIDES) in
  let HEX_INERT_DIVIDES = prove
   (`!p (c:int) d. prime p /\ p MOD 3 = 2 /\
                   &p divides c pow 2 + c * d + d pow 2
                   ==> &p divides c /\ &p divides d`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!x:int. &p divides x * x ==> &p divides x` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_INT_DIVPROD_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN `&p divides (d:int)` ASSUME_TAC THENL
     [ALL_TAC;
      ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `&p divides c pow 2 + c * d + (d:int) pow 2` THEN
      UNDISCH_TAC `&p divides (d:int)` THEN CONV_TAC INTEGER_RULE] THEN
    REFUTE_THEN ASSUME_TAC THEN
    SUBGOAL_THEN `~(&p divides (c:int))` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(&p divides (d:int))` THEN
      REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `&p divides c pow 2 + c * d + (d:int) pow 2` THEN
      UNDISCH_TAC `&p divides (c:int)` THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN `p - 1 = 3 * (p DIV 3) + 1` ASSUME_TAC THENL
     [MP_TAC(SPECL [`p:num`; `3`] DIVISION) THEN ASM_REWRITE_TAC[ARITH_EQ] THEN
      ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `((c:int) pow (p - 1) == &1) (mod &p) /\
                  ((d:int) pow (p - 1) == &1) (mod &p)` MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC HEX_INT_FERMAT THEN
      ASM_SIMP_TAC[HEX_INT_COPRIME]; ALL_TAC] THEN
    ASM_REWRITE_TAC[INT_POW_ADD; INT_POW_1; GSYM INT_POW_POW] THEN
    SUBGOAL_THEN `((c:int) pow 3 == d pow 3) (mod &p)` MP_TAC THENL
     [UNDISCH_TAC `&p divides c pow 2 + c * d + (d:int) pow 2` THEN
      CONV_TAC INTEGER_RULE; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `p DIV 3` o MATCH_MP INT_CONG_POW) THEN
    SPEC_TAC(`((c:int) pow 3) pow (p DIV 3)`,`x:int`) THEN
    SPEC_TAC(`((d:int) pow 3) pow (p DIV 3)`,`y:int`) THEN
    REPEAT GEN_TAC THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(K ALL_TAC o check (is_forall o concl)) THEN
    MP_TAC(SPECL [`&p:int`; `x:int`; `y:int`; `c:int`; `d:int`] (INTEGER_RULE
     `!n x y c d:int. (x == y) (mod n) /\ (x * c == &1) (mod n) /\
        (y * d == &1) (mod n) /\ n divides c pow 2 + c * d + d pow 2
        ==> n divides &3 * d * d`)) THEN
    ASM_SIMP_TAC[PRIME_INT_DIVPROD_EQ] THEN
    REWRITE_TAC[GSYM num_divides] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    MP_TAC(SPEC `p:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[ARITH_EQ] THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `p = 2 \/ p = 3` ASSUME_TAC THENL
     [ASM_ARITH_TAC; FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC)] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[DIVIDES_MOD]) THEN
    RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN ASM_REWRITE_TAC[]) in
  let HEX_SPLIT_DIVIDES = prove
   (`!p (a:int) b c d.
       prime p /\ a pow 2 + a * b + b pow 2 = &p /\
       &p divides c pow 2 + c * d + d pow 2
       ==> (?e f. c = a * e - b * f /\ d = a * f + b * e + b * f) \/
           (?e f. c = (a + b) * e + b * f /\ d = (a + b) * f - b * e - b * f)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(&p:int = &0)` ASSUME_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_EQ] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    SUBGOAL_THEN `&p divides (c * b - a * d) * (c * b + a * d + b * d:int)`
        MP_TAC THENL
     [SUBGOAL_THEN `(c * b - a * d) * (c * b + a * d + b * d:int) =
                    b pow 2 * (c pow 2 + c * d + d pow 2) - d pow 2 * &p`
      SUBST1_TAC THENL
       [UNDISCH_TAC `a pow 2 + a * b + b pow 2 = (&p:int)` THEN CONV_TAC
           INT_RING;
        UNDISCH_TAC `&p divides c pow 2 + c * d + (d:int) pow 2` THEN
        CONV_TAC INTEGER_RULE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[PRIME_INT_DIVPROD_EQ] THEN STRIP_TAC THENL
     [DISJ1_TAC THEN
      SUBGOAL_THEN `&p divides (c * a + c * b + d * b:int) * (c * a + c * b +
          d * b)`
      MP_TAC THENL
       [SUBGOAL_THEN
         `(c * a + c * b + d * b:int) * (c * a + c * b + d * b) =
          (c pow 2 + c * d + d pow 2) * &p -
          (d * a - c * b) * ((c * a + c * b + d * b) + (d * a - c * b))`
        SUBST1_TAC THENL
         [UNDISCH_TAC `a pow 2 + a * b + b pow 2 = (&p:int)` THEN CONV_TAC
             INT_RING;
          UNDISCH_TAC `&p divides c * b - a * (d:int)` THEN CONV_TAC
              INTEGER_RULE];
        ALL_TAC] THEN
      ASM_SIMP_TAC[PRIME_INT_DIVPROD_EQ] THEN REWRITE_TAC[int_divides] THEN
      DISCH_THEN(X_CHOOSE_TAC `e:int` o REWRITE_RULE[]) THEN
      UNDISCH_TAC `&p divides c * b - a * (d:int)` THEN
      REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_TAC `g:int`) THEN
      MAP_EVERY EXISTS_TAC [`e:int`; `--g:int`] THEN
      CONJ_TAC THEN MATCH_MP_TAC(INT_RING
       `!p x y:int. ~(p = &0) /\ p * x = p * y ==> x = y`) THEN
      EXISTS_TAC `&p:int` THEN ASM_REWRITE_TAC[] THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN CONV_TAC
          INT_RING;
      DISJ2_TAC THEN
      SUBGOAL_THEN `&p divides (c * a - d * b:int) * (c * a - d * b)` MP_TAC
          THENL
       [SUBGOAL_THEN
         `(c * a - d * b:int) * (c * a - d * b) =
          (c pow 2 + c * d + d pow 2) * &p -
          (c * b + a * d + b * d) * ((c * a - d * b) + (c * b + a * d + b * d))`
        SUBST1_TAC THENL
         [UNDISCH_TAC `a pow 2 + a * b + b pow 2 = (&p:int)` THEN CONV_TAC
             INT_RING;
          UNDISCH_TAC `&p divides c * b + a * d + b * (d:int)` THEN
          CONV_TAC INTEGER_RULE];
        ALL_TAC] THEN
      ASM_SIMP_TAC[PRIME_INT_DIVPROD_EQ] THEN REWRITE_TAC[int_divides] THEN
      DISCH_THEN(X_CHOOSE_TAC `e:int` o REWRITE_RULE[]) THEN
      UNDISCH_TAC `&p divides c * b + a * d + b * (d:int)` THEN
      REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_TAC `g:int`) THEN
      MAP_EVERY EXISTS_TAC [`e:int`; `g:int`] THEN
      CONJ_TAC THEN MATCH_MP_TAC(INT_RING
       `!p x y:int. ~(p = &0) /\ p * x = p * y ==> x = y`) THEN
      EXISTS_TAC `&p:int` THEN ASM_REWRITE_TAC[] THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN CONV_TAC
          INT_RING]) in
  let HEX_SPLIT_BOTH = prove
   (`!p (a:int) b c d.
       prime p /\ ~(p = 2) /\ ~(p = 3) /\ a pow 2 + a * b + b pow 2 = &p /\
       (?e f. c = a * e - b * f /\ d = a * f + b * e + b * f) /\
       (?e f. c = (a + b) * e + b * f /\ d = (a + b) * f - b * e - b * f)
       ==> &p divides c /\ &p divides d`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(&p:int = &0)` ASSUME_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_EQ] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    SUBGOAL_THEN `&p divides (&2 * a + b) * (c:int) /\
                  &p divides (&2 * a + b) * (d:int)` MP_TAC THENL
     [REWRITE_TAC[int_divides] THEN CONJ_TAC THENL
       [EXISTS_TAC `e + e':int`; EXISTS_TAC `f + f':int`] THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
      CONV_TAC INT_RING;
      ALL_TAC] THEN
    ASM_SIMP_TAC[PRIME_INT_DIVPROD_EQ] THEN
    ASM_CASES_TAC `&p divides &2 * a + (b:int)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `F ==> p`) THEN
    SUBGOAL_THEN `&p divides &3 * b * (b:int)` MP_TAC THENL
     [SUBGOAL_THEN `&3 * b * b = &4 * &p - (&2 * a + b) * (&2 * a + (b:int))`
      SUBST1_TAC THENL
       [UNDISCH_TAC `a pow 2 + a * b + b pow 2 = (&p:int)` THEN CONV_TAC
           INT_RING;
        UNDISCH_TAC `&p divides &2 * a + (b:int)` THEN CONV_TAC INTEGER_RULE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[PRIME_INT_DIVPROD_EQ; GSYM num_divides; DIVIDES_PRIME_PRIME;
                 PRIME_3] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `&p divides &2 * (a:int)` MP_TAC THENL
     [UNDISCH_TAC `&p divides b:int` THEN
      UNDISCH_TAC `&p divides &2 * a + (b:int)` THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    ASM_SIMP_TAC[PRIME_INT_DIVPROD_EQ; GSYM num_divides; DIVIDES_PRIME_PRIME;
                 PRIME_2] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `&p divides (&1:int)` MP_TAC THENL
     [UNDISCH_TAC `&p divides a:int` THEN UNDISCH_TAC `&p divides b:int` THEN
      REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_TAC `y:int`) THEN
      DISCH_THEN(X_CHOOSE_TAC `x:int`) THEN
      EXISTS_TAC `x pow 2 + x * y + (y:int) pow 2` THEN
      MATCH_MP_TAC(INT_RING `!p u v:int. ~(p = &0) /\ p * u = p * v ==> u =
          v`) THEN
      EXISTS_TAC `&p:int` THEN ASM_REWRITE_TAC[] THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
      CONV_TAC INT_RING;
      ASM_SIMP_TAC[GSYM num_divides; DIVIDES_ONE] THEN
          ASM_MESON_TAC[PRIME_1]]) in
  let HEX_THREE_DIVIDES = prove
   (`!c d:int. &3 divides c pow 2 + c * d + d pow 2
               ==> ?e f. c = e - f /\ d = e + &2 * f`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `&3 divides (c - d:int)` MP_TAC THENL
     [MP_TAC(SPECL [`3`; `c - d:int`; `c - d:int`] PRIME_INT_DIVPROD_EQ) THEN
      REWRITE_TAC[PRIME_3] THEN
      DISCH_THEN(SUBST1_TAC o SYM o REWRITE_RULE[TAUT `p \/ p <=> p`]) THEN
      SUBGOAL_THEN
       `(c - d) * (c - d) = (c pow 2 + c * d + d pow 2) - &3 * c * (d:int)`
      SUBST1_TAC THENL
       [CONV_TAC INT_RING;
        MATCH_MP_TAC(INTEGER_RULE
         `!m x y:int. m divides x ==> m divides x - m * y`) THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_THEN `k:int` MP_TAC)
          THEN
      DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`c - k:int`; `--k:int`] THEN
      POP_ASSUM MP_TAC THEN INT_ARITH_TAC]) in
  let HEX_CUBE_ROOT_EXISTS = prove
   (`!p. prime p /\ p MOD 3 = 1
         ==> ?x:int. (x pow 2 + x + &1 == &0) (mod &p)`,
    let lemma = prove
     (`!p y:int.
          int_prime p /\ (y pow 3 == &1) (mod p) /\ ~((y == &1) (mod p))
          ==> (y pow 2 + y + &1 == &0) (mod p)`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(p:int) divides (y - &1) * (y pow 2 + y + &1)` MP_TAC THENL
       [UNDISCH_TAC `((y:int) pow 3 == &1) (mod p)` THEN CONV_TAC INTEGER_RULE;
        ASM_SIMP_TAC[INT_PRIME_DIVPROD_EQ]] THEN
      ASM_REWRITE_TAC[INTEGER_RULE
       `!p a b:int. p divides (a - b) <=> (a == b) (mod p)`] THEN
      CONV_TAC INTEGER_RULE) in
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `?m. p = 1 + m * 3` (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THENL
     [EXISTS_TAC `p DIV 3` THEN MP_TAC(SPECL [`p:num`; `3`] DIVISION) THEN
      ASM_REWRITE_TAC[ARITH_EQ] THEN ARITH_TAC;
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIMITIVE_ROOT_MODULO_PRIME) THEN
    REWRITE_TAC[ADD_SUB2] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:num` (ASSUME_TAC o CONJUNCT2)) THEN
    SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `prime(1 + m * 3)` THEN
      ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; PRIME_1];
      ALL_TAC] THEN
    EXISTS_TAC `&(g EXP m):int` THEN MATCH_MP_TAC lemma THEN
    ASM_REWRITE_TAC[INT_PRIME; INT_OF_NUM_POW; EXP_EXP; GSYM num_congruent] THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`1 + m * 3`; `g:num`] ORDER) THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC ORDER_MINIMAL THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(m = 0)` THEN ARITH_TAC]) in
  let HEX_PRIME_SQRT_BOUND = prove
   (`!p. prime p ==> ?s. s EXP 2 < p /\ p < (s + 1) EXP 2`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `\n. p < (n + 1) EXP 2` num_WOP) THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `a /\ (b ==> c) ==> (a <=> b) ==> c`) THEN CONJ_TAC THENL
     [EXISTS_TAC `p:num` THEN MP_TAC(SPEC `p + 1` LE_SQUARE_REFL) THEN
      REWRITE_TAC[EXP_2] THEN ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
    ASM_CASES_TAC `n = 0` THENL
     [UNDISCH_TAC `p < (n + 1) EXP 2` THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n - 1`) THEN
    ASM_SIMP_TAC[ARITH_RULE `~(n = 0) ==> n - 1 < n /\ n - 1 + 1 = n`;
                 NOT_LT] THEN
    REWRITE_TAC[LE_LT] THEN
    DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC ASSUME_TAC) THEN
    UNDISCH_TAC `prime p` THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[PRIME_EXP; ARITH_EQ]) in
  let HEX_THUE = prove
   (`!p (t:int). prime p
       ==> ?x y:int. ~(x = &0 /\ y = &0) /\ x pow 2 < &p /\ y pow 2 < &p /\
                     (x == t * y) (mod &p)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(X_CHOOSE_THEN `s:num` STRIP_ASSUME_TAC o
      MATCH_MP HEX_PRIME_SQRT_BOUND) THEN
    SUBGOAL_THEN `~(&p:int = &0)` ASSUME_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_EQ] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    ABBREV_TAC
     `f = \z:num#num. num_of_int((&(FST z) - t * &(SND z)) rem &p)` THEN
    SUBGOAL_THEN
     `~(!u v. u IN (0..s) CROSS (0..s) /\ v IN (0..s) CROSS (0..s) /\
              (f:num#num->num) u = f v ==> u = v)` MP_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`f:num#num->num`; `(0..s) CROSS (0..s)`]
        CARD_IMAGE_INJ) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [FIRST_ASSUM MATCH_ACCEPT_TAC;
                        SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG]];
        ALL_TAC] THEN
      SIMP_TAC[FINITE_NUMSEG; CARD_CROSS; CARD_NUMSEG; SUB_0] THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`IMAGE (f:num#num->num) ((0..s) CROSS (0..s))`;
                     `0..p-1`] CARD_SUBSET) THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG; SUB_0] THEN
      MATCH_MP_TAC(TAUT `a /\ ~b ==> ~(a ==> b)`) THEN
      CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_NUMSEG;
                    IN_CROSS] THEN
        MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN DISCH_TAC THEN
        EXPAND_TAC "f" THEN REWRITE_TAC[LE_0; FST; SND] THEN
        MP_TAC(SPECL [`&x - t * &y:int`; `&p:int`] INT_DIVISION) THEN
        ASM_REWRITE_TAC[INT_ABS_NUM] THEN
        SPEC_TAC(`(&x - t * &y) rem &p`, `r:int`) THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC(ARITH_RULE `n < p ==> n <= p - 1`) THEN
        REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN ASM_SIMP_TAC[INT_OF_NUM_OF_INT];
        FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
        UNDISCH_TAC `p < (s + 1) EXP 2` THEN REWRITE_TAC[EXP_2] THEN
        ASM_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; EXISTS_PAIR_THM; IN_CROSS; IN_NUMSEG;
                PAIR_EQ; LE_0; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`x1:num`; `y1:num`; `x2:num`; `y2:num`] THEN
    EXPAND_TAC "f" THEN REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(&x1 - t * &y1) rem &p = (&x2 - t * &y2:int) rem &p`
    MP_TAC THENL
     [MP_TAC(SPECL [`&x1 - t * &y1:int`; `&p:int`] INT_DIVISION) THEN
      MP_TAC(SPECL [`&x2 - t * &y2:int`; `&p:int`] INT_DIVISION) THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      ASM_MESON_TAC[INT_OF_NUM_OF_INT];
      ALL_TAC] THEN
    REWRITE_TAC[INT_REM_EQ] THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`&x1 - &x2:int`; `&y1 - &y2:int`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_OF_NUM_LE]) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[INT_SUB_0; INT_OF_NUM_EQ] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC INT_LET_TRANS THEN EXISTS_TAC `(&s:int) pow 2` THEN
      ASM_REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_LT; GSYM INT_LE_SQUARE_ABS]
          THEN
      ASM_INT_ARITH_TAC;
      MATCH_MP_TAC INT_LET_TRANS THEN EXISTS_TAC `(&s:int) pow 2` THEN
      ASM_REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_LT; GSYM INT_LE_SQUARE_ABS]
          THEN
      ASM_INT_ARITH_TAC;
      UNDISCH_TAC `(&x1 - t * &y1 == &x2 - t * &y2:int) (mod &p)` THEN
      CONV_TAC INTEGER_RULE]) in
  let HEX_SPLIT_EXISTS = prove
   (`!p. prime p /\ p MOD 3 = 1 ==> ?a b:int. a pow 2 + a * b + b pow 2 = &p`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `p:num` HEX_CUBE_ROOT_EXISTS) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `t:int`) THEN
    MP_TAC(SPECL [`p:num`; `t:int`] HEX_THUE) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:int` (X_CHOOSE_THEN `y:int`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `&p divides x pow 2 + x * y + (y:int) pow 2` MP_TAC THENL
     [UNDISCH_TAC `(x == t * y:int) (mod &p)` THEN
      UNDISCH_TAC `((t:int) pow 2 + t + &1 == &0) (mod &p)` THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_TAC `k:int`) THEN
    SUBGOAL_THEN `&1 <= (x:int) pow 2 \/ &1 <= (y:int) pow 2` ASSUME_TAC THENL
     [MP_TAC(SPECL [`&1:int`; `x:int`] INT_LE_SQUARE_ABS) THEN
      MP_TAC(SPECL [`&1:int`; `y:int`] INT_LE_SQUARE_ABS) THEN
      REWRITE_TAC[INT_ABS_NUM; INT_POW_ONE] THEN
      REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&p * &0 < &p * k /\ &p * k < &p * (&3:int)` MP_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      MP_TAC(SPEC `&2 * x + y:int` INT_LE_POW_2) THEN
      MP_TAC(SPEC `&2 * y + x:int` INT_LE_POW_2) THEN
      MP_TAC(SPEC `x - y:int` INT_LE_POW_2) THEN
      ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < &p:int` (fun th -> SIMP_TAC[th; INT_LT_LMUL_EQ]) THENL
     [REWRITE_TAC[INT_OF_NUM_LT] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (INT_ARITH
     `&0 < (k:int) /\ k < &3 ==> k = &1 \/ k = &2`)) THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THENL
     [MAP_EVERY EXISTS_TAC [`x:int`; `y:int`] THEN ASM_REWRITE_TAC[INT_MUL_RID];
      ALL_TAC] THEN
    MP_TAC(SPECL [`2`; `x:int`; `y:int`] HEX_INERT_DIVIDES) THEN
    REWRITE_TAC[PRIME_2] THEN CONV_TAC NUM_REDUCE_CONV THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[int_divides] THEN EXISTS_TAC `&p:int` THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[int_divides] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `u:int`) (X_CHOOSE_TAC `v:int`))
        THEN
    SUBGOAL_THEN `(&2:int) divides &p` MP_TAC THENL
     [REWRITE_TAC[int_divides] THEN
      EXISTS_TAC `u pow 2 + u * v + (v:int) pow 2` THEN
      UNDISCH_TAC `x pow 2 + x * y + (y:int) pow 2 = &p * &2` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC INT_RING;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM num_divides] THEN
    ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2] THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    UNDISCH_TAC `2 MOD 3 = 1` THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[]) in
  let HEX_REPR_THREE = prove
   (`!n. CARD {p:int#int | FST p pow 2 + FST p * SND p + SND p pow 2 =
                           &(3 * n)} =
         CARD {p:int#int | FST p pow 2 + FST p * SND p + SND p pow 2 = &n}`,
    GEN_TAC THEN
    SUBGOAL_THEN
     `{p:int#int | FST p pow 2 + FST p * SND p + SND p pow 2 = &(3 * n)} =
      IMAGE (\q:int#int. (FST q - SND q, FST q + &2 * SND q))
       {p:int#int | FST p pow 2 + FST p * SND p + SND p pow 2 = &n}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; FORALL_PAIR_THM;
                  EXISTS_PAIR_THM; PAIR_EQ; FST; SND] THEN
      MAP_EVERY X_GEN_TAC [`c:int`; `d:int`] THEN EQ_TAC THENL
       [DISCH_TAC THEN
        MP_TAC(SPECL [`c:int`; `d:int`] HEX_THREE_DIVIDES) THEN ANTS_TAC THENL
         [ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN MESON_TAC[int_divides];
          ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `e:int` (X_CHOOSE_THEN `f:int`
          STRIP_ASSUME_TAC)) THEN
        MAP_EVERY EXISTS_TAC [`e:int`; `f:int`] THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `c pow 2 + c * d + (d:int) pow 2 = &(3 * n)` THEN
        ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN INT_ARITH_TAC;
        DISCH_THEN(X_CHOOSE_THEN `e:int` (X_CHOOSE_THEN `f:int`
          STRIP_ASSUME_TAC)) THEN
        ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
        UNDISCH_TAC `e pow 2 + e * f + (f:int) pow 2 = &n` THEN
        CONV_TAC INT_RING];
      MATCH_MP_TAC CARD_IMAGE_INJ THEN
      REWRITE_TAC[HEXAGONAL_REPR_FINITE; FORALL_PAIR_THM; PAIR_EQ; FST; SND]
          THEN
      INT_ARITH_TAC]) in
  let HEX_REPR_INERT = prove
   (`!p m. prime p /\ p MOD 3 = 2
           ==> CARD {q:int#int | FST q pow 2 + FST q * SND q + SND q pow 2 =
                                 &(p * m)} =
               if p divides m
               then CARD {q:int#int | FST q pow 2 + FST q * SND q +
                                      SND q pow 2 = &(m DIV p)}
               else 0`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(p = 0) /\ ~(&p:int = &0)` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_EQ] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC o
        REWRITE_RULE[divides]) THEN
      ASM_SIMP_TAC[DIV_MULT] THEN
      SUBGOAL_THEN
       `{q:int#int | FST q pow 2 + FST q * SND q + SND q pow 2 =
                     &(p * p * k)} =
        IMAGE (\q:int#int. (&p * FST q, &p * SND q))
         {q:int#int | FST q pow 2 + FST q * SND q + SND q pow 2 = &k}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; FORALL_PAIR_THM;
                    EXISTS_PAIR_THM; PAIR_EQ; FST; SND] THEN
        MAP_EVERY X_GEN_TAC [`c:int`; `d:int`] THEN EQ_TAC THENL
         [DISCH_TAC THEN
          MP_TAC(SPECL [`p:num`; `c:int`; `d:int`] HEX_INERT_DIVIDES) THEN
          ANTS_TAC THENL
           [ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
            MESON_TAC[int_divides; INT_MUL_ASSOC];
            ALL_TAC] THEN
          REWRITE_TAC[int_divides] THEN
          DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `e:int`)
            (X_CHOOSE_TAC `f:int`)) THEN
          MAP_EVERY EXISTS_TAC [`e:int`; `f:int`] THEN ASM_REWRITE_TAC[] THEN
          UNDISCH_TAC `c pow 2 + c * d + (d:int) pow 2 = &(p * p * k)` THEN
          UNDISCH_TAC `~(&p:int = &0)` THEN
          ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INT_RING;
          DISCH_THEN(X_CHOOSE_THEN `e:int` (X_CHOOSE_THEN `f:int`
            STRIP_ASSUME_TAC)) THEN
          ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
          UNDISCH_TAC `e pow 2 + e * f + (f:int) pow 2 = &k` THEN
          CONV_TAC INT_RING];
        MATCH_MP_TAC CARD_IMAGE_INJ THEN
        REWRITE_TAC[HEXAGONAL_REPR_FINITE; FORALL_PAIR_THM; PAIR_EQ; FST; SND]
            THEN
        ASM_REWRITE_TAC[INT_EQ_MUL_LCANCEL] THEN MESON_TAC[]];
      SIMP_TAC[CARD_EQ_0; HEXAGONAL_REPR_FINITE] THEN
      REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM; FORALL_PAIR_THM;
                  FST; SND] THEN
      MAP_EVERY X_GEN_TAC [`c:int`; `d:int`] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`p:num`; `c:int`; `d:int`] HEX_INERT_DIVIDES) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN MESON_TAC[int_divides];
        ALL_TAC] THEN
      REWRITE_TAC[int_divides] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `e:int`)
        (X_CHOOSE_TAC `f:int`)) THEN
      UNDISCH_TAC `~((p:num) divides m)` THEN REWRITE_TAC[num_divides;
          int_divides] THEN
      EXISTS_TAC `e pow 2 + e * f + (f:int) pow 2` THEN
      UNDISCH_TAC `c pow 2 + c * d + (d:int) pow 2 = &(p * m)` THEN
      UNDISCH_TAC `~(&p:int = &0)` THEN
      ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INT_RING]) in
  let HEX_REPR_DIVSET = prove
   (`!p m. prime p
           ==> CARD {q:int#int | FST q pow 2 + FST q * SND q + SND q pow 2 =
                                 &(p * m) /\
                                 &p divides FST q /\ &p divides SND q} =
               if p divides m
               then CARD {q:int#int | FST q pow 2 + FST q * SND q +
                                      SND q pow 2 = &(m DIV p)}
               else 0`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(p = 0) /\ ~(&p:int = &0)` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_EQ] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC o
        REWRITE_RULE[divides]) THEN
      ASM_SIMP_TAC[DIV_MULT] THEN
      SUBGOAL_THEN
       `{q:int#int | FST q pow 2 + FST q * SND q + SND q pow 2 =
                     &(p * p * k) /\
                     &p divides FST q /\ &p divides SND q} =
        IMAGE (\q:int#int. (&p * FST q, &p * SND q))
         {q:int#int | FST q pow 2 + FST q * SND q + SND q pow 2 = &k}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; FORALL_PAIR_THM;
                    EXISTS_PAIR_THM; PAIR_EQ; FST; SND] THEN
        MAP_EVERY X_GEN_TAC [`c:int`; `d:int`] THEN EQ_TAC THENL
         [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
            (X_CHOOSE_TAC `e:int`) (X_CHOOSE_TAC `f:int`)) o
            REWRITE_RULE[int_divides]) THEN
          MAP_EVERY EXISTS_TAC [`e:int`; `f:int`] THEN ASM_REWRITE_TAC[] THEN
          UNDISCH_TAC `c pow 2 + c * d + (d:int) pow 2 = &(p * p * k)` THEN
          UNDISCH_TAC `~(&p:int = &0)` THEN
          ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INT_RING;
          DISCH_THEN(X_CHOOSE_THEN `e:int` (X_CHOOSE_THEN `f:int`
            STRIP_ASSUME_TAC)) THEN
          ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL; int_divides] THEN
          CONJ_TAC THENL
           [UNDISCH_TAC `e pow 2 + e * f + (f:int) pow 2 = &k` THEN
            CONV_TAC INT_RING;
            MESON_TAC[]]];
        MATCH_MP_TAC CARD_IMAGE_INJ THEN
        REWRITE_TAC[HEXAGONAL_REPR_FINITE; FORALL_PAIR_THM; PAIR_EQ; FST; SND]
            THEN
        ASM_REWRITE_TAC[INT_EQ_MUL_LCANCEL] THEN MESON_TAC[]];
      REWRITE_TAC[CARD_EQ_0] THEN
      SUBGOAL_THEN `FINITE {q:int#int | FST q pow 2 + FST q * SND q +
                       SND q pow 2 = &(p * m) /\
                       &p divides FST q /\ &p divides SND q}`
       (fun th -> REWRITE_TAC[MATCH_MP CARD_EQ_0 th]) THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `{q:int#int | FST q pow 2 + FST q * SND q +
                       SND q pow 2 = &(p * m)}` THEN
        REWRITE_TAC[HEXAGONAL_REPR_FINITE; SUBSET; IN_ELIM_THM] THEN
            MESON_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM; FORALL_PAIR_THM;
                  FST; SND] THEN
      MAP_EVERY X_GEN_TAC [`c:int`; `d:int`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
        (X_CHOOSE_TAC `e:int`) (X_CHOOSE_TAC `f:int`)) o
        REWRITE_RULE[int_divides]) THEN
      UNDISCH_TAC `~((p:num) divides m)` THEN REWRITE_TAC[num_divides;
          int_divides] THEN
      EXISTS_TAC `e pow 2 + e * f + (f:int) pow 2` THEN
      UNDISCH_TAC `c pow 2 + c * d + (d:int) pow 2 = &(p * m)` THEN
      UNDISCH_TAC `~(&p:int = &0)` THEN
      ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INT_RING]) in
  let HEX_REPR_SPLIT = prove
   (`!p m. prime p /\ p MOD 3 = 1
           ==> &(CARD {q:int#int | FST q pow 2 + FST q * SND q + SND q pow 2 =
                                   &(p * m)}) =
               &2 * &(CARD {q:int#int | FST q pow 2 + FST q * SND q +
                                        SND q pow 2 = &m}) -
               (if p divides m
                then &(CARD {q:int#int | FST q pow 2 + FST q * SND q +
                                         SND q pow 2 = &(m DIV p)})
                else (&0:int))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(p = 2) /\ ~(p = 3)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
      RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(&p:int = &0)` ASSUME_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_EQ] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    MP_TAC(SPEC `p:num` HEX_SPLIT_EXISTS) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_TAC `b:int`)) THEN
    ABBREV_TAC `A = IMAGE (\w:int#int. (a * FST w - b * SND w,
                                        a * SND w + b * FST w + b * SND w))
       {q:int#int | FST q pow 2 + FST q * SND q + SND q pow 2 = &m}` THEN
    ABBREV_TAC `B = IMAGE (\w:int#int. ((a + b) * FST w + b * SND w,
                                        (a + b) * SND w - b * FST w - b * SND
                                            w))
       {q:int#int | FST q pow 2 + FST q * SND q + SND q pow 2 = &m}` THEN
    SUBGOAL_THEN
     `{q:int#int | FST q pow 2 + FST q * SND q + SND q pow 2 = &(p * m)} =
      A UNION B` SUBST1_TAC THENL
     [MAP_EVERY EXPAND_TAC ["A"; "B"] THEN
      REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE; IN_ELIM_THM; FORALL_PAIR_THM;
                  EXISTS_PAIR_THM; PAIR_EQ; FST; SND] THEN
      MAP_EVERY X_GEN_TAC [`c:int`; `d:int`] THEN EQ_TAC THENL
       [DISCH_TAC THEN
        MP_TAC(SPECL [`p:num`; `a:int`; `b:int`; `c:int`; `d:int`]
          HEX_SPLIT_DIVIDES) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN MESON_TAC[int_divides];
          ALL_TAC] THEN
        STRIP_TAC THENL [DISJ1_TAC; DISJ2_TAC] THEN
        MAP_EVERY EXISTS_TAC [`e:int`; `f:int`] THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `c pow 2 + c * d + (d:int) pow 2 = &(p * m)` THEN
        UNDISCH_TAC `a pow 2 + a * b + (b:int) pow 2 = &p` THEN
        UNDISCH_TAC `~(&p:int = &0)` THEN
        ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INT_RING;
        DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `e:int`
          (X_CHOOSE_THEN `f:int` STRIP_ASSUME_TAC))) THEN
        ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
        UNDISCH_TAC `e pow 2 + e * f + (f:int) pow 2 = &m` THEN
        UNDISCH_TAC `a pow 2 + a * b + (b:int) pow 2 = &p` THEN
        CONV_TAC INT_RING];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(A:int#int->bool) INTER B =
      {q:int#int | FST q pow 2 + FST q * SND q + SND q pow 2 = &(p * m) /\
                   &p divides FST q /\ &p divides SND q}` ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["A"; "B"] THEN
      REWRITE_TAC[EXTENSION; IN_INTER; IN_IMAGE; IN_ELIM_THM; FORALL_PAIR_THM;
                  EXISTS_PAIR_THM; PAIR_EQ; FST; SND] THEN
      MAP_EVERY X_GEN_TAC [`c:int`; `d:int`] THEN EQ_TAC THENL
       [DISCH_THEN(CONJUNCTS_THEN2
         (X_CHOOSE_THEN `e:int` (X_CHOOSE_THEN `f:int` STRIP_ASSUME_TAC))
         (X_CHOOSE_THEN `g:int` (X_CHOOSE_THEN `h:int` STRIP_ASSUME_TAC))) THEN
        MP_TAC(SPECL [`p:num`; `a:int`; `b:int`; `c:int`; `d:int`]
          HEX_SPLIT_BOTH) THEN
        ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `e pow 2 + e * f + (f:int) pow 2 = &m` THEN
        UNDISCH_TAC `a pow 2 + a * b + (b:int) pow 2 = &p` THEN
        UNDISCH_TAC `c = a * e - b * (f:int)` THEN
        UNDISCH_TAC `d = a * f + b * e + b * (f:int)` THEN
        REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INT_RING;
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
          (X_CHOOSE_TAC `e:int`) (X_CHOOSE_TAC `f:int`)) o
          REWRITE_RULE[int_divides]) THEN
        CONJ_TAC THENL
         [MAP_EVERY EXISTS_TAC [`(a + b) * e + b * f:int`;
                                `(a + b) * f - b * e - b * f:int`];
          MAP_EVERY EXISTS_TAC [`a * e - b * f:int`;
                                `a * f + b * e + b * f:int`]] THEN
        UNDISCH_TAC `c pow 2 + c * d + (d:int) pow 2 = &(p * m)` THEN
        UNDISCH_TAC `a pow 2 + a * b + (b:int) pow 2 = &p` THEN
        UNDISCH_TAC `~(&p:int = &0)` THEN
        ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INT_RING];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `CARD(A:int#int->bool) =
      CARD {q:int#int | FST q pow 2 + FST q * SND q + SND q pow 2 = &m} /\
      CARD(B:int#int->bool) =
      CARD {q:int#int | FST q pow 2 + FST q * SND q + SND q pow 2 = &m}`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["A"; "B"] THEN CONJ_TAC THEN
      MATCH_MP_TAC CARD_IMAGE_INJ THEN
      REWRITE_TAC[HEXAGONAL_REPR_FINITE; FORALL_PAIR_THM; PAIR_EQ; FST; SND]
          THEN
      REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
      UNDISCH_TAC `a pow 2 + a * b + (b:int) pow 2 = &p` THEN
      UNDISCH_TAC `~(&p:int = &0)` THEN CONV_TAC INT_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(A:int#int->bool) /\ FINITE(B:int#int->bool)`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["A"; "B"] THEN
      SIMP_TAC[FINITE_IMAGE; HEXAGONAL_REPR_FINITE];
      ALL_TAC] THEN
    SUBGOAL_THEN `CARD((A:int#int->bool) INTER B) <= CARD A` MP_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[INTER_SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[CARD_UNION_GEN] THEN
    ASM_SIMP_TAC[HEX_REPR_DIVSET] THEN
    COND_CASES_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; LE_0;
                 ARITH_RULE `(z:num) <= y ==> z <= y + y`] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_ADD;
                INT_ARITH `!y z:int. (y + y) - z = &2 * y - z`]) in
  let HEX_SIGMA_CHI3_REC = prove
   (`!p m. prime p /\ ~(m = 0)
           ==> sigma_chi3(p * m) =
               (&1 + chi_neg_three p) * sigma_chi3 m -
               chi_neg_three p *
               (if p divides m then sigma_chi3(m DIV p) else &0)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    SUBGOAL_THEN `!n. ~(n = 0) ==> FINITE {d | d divides n}` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `0..n` THEN
      REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
      ASM_MESON_TAC[DIVIDES_LE];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[sigma_chi3; MULT_EQ_0] THEN
    SUBGOAL_THEN
     `{d | (d:num) divides p * m} =
      {d | (d:num) divides m} UNION IMAGE (\d. p * d) {d | (d:num) divides m}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `d:num` THEN EQ_TAC THENL
       [DISCH_TAC THEN ASM_CASES_TAC `(p:num) divides d` THENL
         [DISJ2_TAC THEN FIRST_X_ASSUM(X_CHOOSE_THEN `e:num` SUBST_ALL_TAC o
            REWRITE_RULE[divides]) THEN
          EXISTS_TAC `e:num` THEN REWRITE_TAC[] THEN
          UNDISCH_TAC `(p:num) * e divides p * m` THEN
          ASM_REWRITE_TAC[divides; GSYM MULT_ASSOC; EQ_MULT_LCANCEL];
          DISJ1_TAC THEN
          ASM_MESON_TAC[COPRIME_DIVPROD; PRIME_COPRIME_EQ; COPRIME_SYM]];
        DISCH_THEN(DISJ_CASES_THEN2 MP_TAC (X_CHOOSE_THEN `e:num`
          (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC))) THEN
        CONV_TAC NUMBER_RULE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`{d | (d:num) divides m}`; `IMAGE (\d. p * d) {d | (d:num)
        divides m}`;
                   `chi_neg_three`] ISUM_INCL_EXCL) THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN
    SUBGOAL_THEN
     `{d | (d:num) divides m} INTER IMAGE (\d. p * d) {d | (d:num) divides m} =
      IMAGE (\d. p * d) {e | (p:num) * e divides m}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `d:num` THEN EQ_TAC THENL
       [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `e:num`
          STRIP_ASSUME_TAC)) THEN
        EXISTS_TAC `e:num` THEN ASM_MESON_TAC[];
        DISCH_THEN(X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC) THEN
        ASM_REWRITE_TAC[] THEN EXISTS_TAC `e:num` THEN
        UNDISCH_TAC `(p:num) * e divides m` THEN CONV_TAC NUMBER_RULE];
      ALL_TAC] THEN
    SUBGOAL_THEN `!s. isum (IMAGE (\d. p * d) s) chi_neg_three =
                      chi_neg_three p * isum s chi_neg_three`
      (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN
      W(MP_TAC o PART_MATCH (lhand o rand) ISUM_IMAGE o lhand o snd) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[EQ_MULT_LCANCEL]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[o_DEF; CHI_NEG_THREE_MUL; ISUM_LMUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `isum {e | (p:num) * e divides m} chi_neg_three =
      if p divides m then isum {d | d divides m DIV p} chi_neg_three else &0`
    SUBST1_TAC THENL
     [COND_CASES_TAC THENL
       [FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC o
          REWRITE_RULE[divides]) THEN
        ASM_SIMP_TAC[DIV_MULT] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        REWRITE_TAC[EXTENSION] THEN X_GEN_TAC `e:num` THEN
        ASM_REWRITE_TAC[IN_ELIM_THM; divides; GSYM MULT_ASSOC;
                        EQ_MULT_LCANCEL];
        SUBGOAL_THEN `{e | (p:num) * e divides m} = {}`
          (fun th -> REWRITE_TAC[th; ISUM_CLAUSES]) THEN
        REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
        GEN_TAC THEN UNDISCH_TAC `~((p:num) divides m)` THEN
        MATCH_MP_TAC(TAUT `(b ==> a) ==> ~a ==> ~b`) THEN
        CONV_TAC NUMBER_RULE];
      ALL_TAC] THEN
    SUBGOAL_THEN `p divides m ==> ~(m DIV p = 0)` MP_TAC THENL
     [REWRITE_TAC[divides] THEN STRIP_TAC THEN
      UNDISCH_TAC `~(m = 0)` THEN ASM_SIMP_TAC[DIV_MULT; MULT_EQ_0];
      ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(INT_ARITH
     `!s u t c:int. s + c * s = u + c * t ==> u = (&1 + c) * s - c * t`) THEN
    ASM_REWRITE_TAC[]) in
  let HEX_REPR_ONE = prove
   (`CARD {q:int#int | FST q pow 2 + FST q * SND q + SND q pow 2 = &1} = 6`,
    SUBGOAL_THEN
     `{q:int#int | FST q pow 2 + FST q * SND q + SND q pow 2 = &1} =
      {(&1,&0), (-- &1,&0), (&0,&1), (&0,-- &1), (&1,-- &1), (-- &1,&1)}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY;
                  FORALL_PAIR_THM; PAIR_EQ; FST; SND] THEN
      MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN EQ_TAC THENL
       [DISCH_TAC THEN
        SUBGOAL_THEN `abs(a:int) <= &1 /\ abs(b:int) <= &1` MP_TAC THENL
         [MP_TAC(SPECL [`b:int`; `&1:int`] INT_LE_SQUARE_ABS) THEN
          MP_TAC(SPECL [`a:int`; `&1:int`] INT_LE_SQUARE_ABS) THEN
          REWRITE_TAC[INT_ABS_NUM; INT_POW_ONE] THEN
          REPEAT(DISCH_THEN SUBST1_TAC) THEN
          MP_TAC(SPEC `&2 * a + b:int` INT_LE_POW_2) THEN
          MP_TAC(SPEC `&2 * b + a:int` INT_LE_POW_2) THEN
          UNDISCH_TAC `a pow 2 + a * b + (b:int) pow 2 = &1` THEN
          INT_ARITH_TAC;
          ALL_TAC] THEN
        DISCH_THEN(CONJUNCTS_THEN (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC o
          MATCH_MP (INT_ARITH
           `abs(x:int) <= &1 ==> x = -- &1 \/ x = &0 \/ x = &1`))) THEN
        POP_ASSUM MP_TAC THEN CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[];
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV];
      SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
               NOT_IN_EMPTY; PAIR_EQ] THEN
      CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[] THEN
      CONV_TAC NUM_REDUCE_CONV]) in
  let HEX_REPR_REC = prove
   (`!p m. prime p
           ==> &(CARD {q:int#int | FST q pow 2 + FST q * SND q + SND q pow 2 =
                                   &(p * m)}) =
               (&1 + chi_neg_three p) *
               &(CARD {q:int#int | FST q pow 2 + FST q * SND q + SND q pow 2 =
                                   &m}) -
               chi_neg_three p *
               (if p divides m
                then &(CARD {q:int#int | FST q pow 2 + FST q * SND q +
                                         SND q pow 2 = &(m DIV p)})
                else &0)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `p MOD 3 = 0 \/ p MOD 3 = 1 \/ p MOD 3 = 2` MP_TAC THENL
     [MP_TAC(SPECL [`p:num`; `3`] DIVISION) THEN ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THENL
     [SUBGOAL_THEN `p = 3` SUBST_ALL_TAC THENL
       [MP_TAC(SPECL [`3`; `p:num`] DIVIDES_PRIME_PRIME) THEN
        ASM_REWRITE_TAC[PRIME_3; DIVIDES_MOD] THEN MESON_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[HEX_REPR_THREE; chi_neg_three] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[INT_MUL_LZERO; INT_SUB_RZERO; INT_ADD_RID; INT_MUL_LID];
      ASM_SIMP_TAC[HEX_REPR_SPLIT] THEN ASM_REWRITE_TAC[chi_neg_three] THEN
      REWRITE_TAC[INT_MUL_LID; INT_ARITH `&1 + &1:int = &2`];
      ASM_SIMP_TAC[HEX_REPR_INERT] THEN ASM_REWRITE_TAC[chi_neg_three] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN
      REWRITE_TAC[INT_ARITH `!x z:int. (&1 + -- &1) * x - -- &1 * z = z`]]) in
prove
 (`!n. &(CARD {p:int#int | FST p pow 2 + FST p * SND p + SND p pow 2 =
                           &n}) = e1_chi3 n`,
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[E1_CHI3_0] THEN
    SUBGOAL_THEN `{p:int#int | FST p pow 2 + FST p * SND p + SND p pow 2 =
                               &0} = {(&0:int,&0:int)}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; FORALL_PAIR_THM; PAIR_EQ;
                  FST; SND] THEN
      MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN EQ_TAC THENL
       [DISCH_TAC THEN
        SUBGOAL_THEN `(b:int) pow 2 = &0 /\ (&2 * a + b:int) pow 2 = &0`
        MP_TAC THENL
         [MP_TAC(SPEC `&2 * a + b:int` INT_LE_POW_2) THEN
          MP_TAC(SPEC `b:int` INT_LE_POW_2) THEN
          UNDISCH_TAC `(a:int) pow 2 + a * b + b pow 2 = &0` THEN
          INT_ARITH_TAC;
          REWRITE_TAC[INT_POW_EQ_0; ARITH_EQ] THEN INT_ARITH_TAC];
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV];
      REWRITE_TAC[CARD_SING]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[e1_chi3] THEN
  ASM_CASES_TAC `n = 1` THENL
   [ASM_REWRITE_TAC[HEX_REPR_ONE] THEN MP_TAC E1_CHI3_1 THEN
    REWRITE_TAC[e1_chi3; ARITH_EQ] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `n:num` PRIME_FACTOR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `~(m = 0) /\ m < p * m` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(p * m = 0)` THEN REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ARITH_RULE `1 * m < p * m ==> m < p * m`) THEN
    ASM_REWRITE_TAC[LT_MULT_RCANCEL] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[HEX_REPR_REC; HEX_SIGMA_CHI3_REC] THEN
  ASM_REWRITE_TAC[e1_chi3] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN
     `&(CARD {q:int#int | FST q pow 2 + FST q * SND q + SND q pow 2 =
                          &(m DIV p)}) = &6 * sigma_chi3 (m DIV p)`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `m DIV p`) THEN
      SUBGOAL_THEN `m DIV p < p * m /\ ~(m DIV p = 0)`
        (fun th -> REWRITE_TAC[th; e1_chi3]) THEN
      UNDISCH_TAC `(p:num) divides m` THEN REWRITE_TAC[divides] THEN
      DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC) THEN
      SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[DIV_MULT] THEN
      UNDISCH_TAC `~(p * k = 0)` THEN REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(ARITH_RULE `1 * k <= p * k /\ p * k < x ==> k < x`) THEN
      ASM_REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC;
      CONV_TAC INT_RING];
    CONV_TAC INT_RING]);;

let E1_CHI3_QSERIES_EQ_HEXAGONAL_SUM =
  let HEX_QTERM = prove
   (`!a b:int z:complex.
       cexp(Cx(&2) * Cx pi * ii * z *
            (Cx(real_of_int a) pow 2 + Cx(real_of_int a) * Cx(real_of_int b) +
             Cx(real_of_int b) pow 2)) =
       nome (&1:real) z pow (num_of_int(a pow 2 + a * b + b pow 2))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[nome; COMPLEX_DIV_1; GSYM CEXP_N] THEN
    SUBGOAL_THEN
     `&(num_of_int(a pow 2 + a * b + b pow 2)) =
      real_of_int a pow 2 + real_of_int a * real_of_int b +
      real_of_int b pow 2`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM int_of_num_th; GSYM int_pow_th; GSYM int_mul_th;
                  GSYM int_add_th] THEN
      AP_TERM_TAC THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
      REWRITE_TAC[HEXAGONAL_REPR_FINITE];
      AP_TERM_TAC THEN REWRITE_TAC[CX_ADD; CX_MUL; CX_POW] THEN
      CONV_TAC COMPLEX_RING]) in
prove
 (`!s. &0 < Im s
       ==> family_sum (:num)
            (\n. Cx(real_of_int(e1_chi3 n)) *
                 cexp(Cx(&2) * Cx pi * ii * Cx(&n) * s)) =
           family_sum (:int#int)
            (\p. cexp(Cx(&2) * Cx pi * ii * s *
                      (Cx(real_of_int(FST p)) pow 2 +
                       Cx(real_of_int(FST p)) * Cx(real_of_int(SND p)) +
                       Cx(real_of_int(SND p)) pow 2)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MP_TAC(ISPECL
   [`\p:int#int. num_of_int(FST p pow 2 + FST p * SND p + SND p pow 2)`;
    `(:int#int)`; `(:num)`;
    `\p:int#int. cexp(Cx(&2) * Cx pi * ii * s *
                      (Cx(real_of_int(FST p)) pow 2 +
                       Cx(real_of_int(FST p)) * Cx(real_of_int(SND p)) +
                       Cx(real_of_int(SND p)) pow 2))`]
   FAMILY_SUMS_PARTITION) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_UNIV] THEN
    MP_TAC(SPEC `s:complex` SUMMABLE_THETATERM_AND_TSUM_NEG_INV_THREE_MUL)
        THEN
    ANTS_TAC THENL [ASM_MESON_TAC[IN_UPPER_HALFPLANE]; SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; IN_UNIV] THEN X_GEN_TAC `k:num` THEN
  SUBGOAL_THEN
   `{x:int#int | num_of_int(FST x pow 2 + FST x * SND x + SND x pow 2) = k} =
    {p | FST p pow 2 + FST p * SND p + SND p pow 2 = &k}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:int#int` THEN
    EQ_TAC THENL
     [DISCH_THEN(SUBST1_TAC o SYM) THEN
      SIMP_TAC[INT_OF_NUM_OF_INT; HEXAGONAL_REPR_FINITE];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NUM_OF_INT_OF_NUM]];
    ALL_TAC] THEN
  SIMP_TAC[FAMILY_SUM_FINITE; HEXAGONAL_REPR_FINITE] THEN
  REWRITE_TAC[HEX_QTERM] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `vsum {p:int#int | FST p pow 2 + FST p * SND p + SND p pow 2 = &k}
         (\p. nome (&1:real) s pow k)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM];
    SIMP_TAC[VSUM_CONST; HEXAGONAL_REPR_FINITE; COMPLEX_CMUL]] THEN
  REWRITE_TAC[GSYM HEXAGONAL_REPR_COUNT; int_of_num_th] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[nome; COMPLEX_DIV_1; GSYM CEXP_N] THEN
  AP_TERM_TAC THEN CONV_TAC COMPLEX_RING);;

let E1_CHI3_IS_MODULAR = prove
 (`?f. modular_form 1 (congruence_subgroup_1 3) f /\
       (!n. qcoefficient (&1) f n = Cx(real_of_int(e1_chi3 n))) /\
       !z. z IN upper_halfplane
           ==> f z = family_sum (:num)
                      (\n. Cx(real_of_int(e1_chi3 n)) *
                           cexp(Cx(&2) * Cx pi * ii * Cx(&n) * z))`,
  EXISTS_TAC
   `\z. family_sum (:int#int)
         (\p. cexp(Cx(&2) * Cx pi * ii * z *
                   (Cx(real_of_int(FST p)) pow 2 +
                    Cx(real_of_int(FST p)) * Cx(real_of_int(SND p)) +
                    Cx(real_of_int(SND p)) pow 2)))` THEN
  REWRITE_TAC[HEXAGONAL_THETA_MODULAR_FORM_QCOEFF_CARD] THEN
  SIMP_TAC[IN_UPPER_HALFPLANE; E1_CHI3_QSERIES_EQ_HEXAGONAL_SUM] THEN
  REWRITE_TAC[GSYM HEXAGONAL_REPR_COUNT; int_of_num_th]);;
