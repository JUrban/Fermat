(* ========================================================================= *)
(* Lemmas on Dirichlet characters to a multiple of the modulus that the      *)
(* proofs of this repository use beside 100/dirichlet.ml.                    *)
(* ========================================================================= *)

needs "100/dirichlet.ml";;

let DIRICHLET_CHARACTER_INDUCED_MULTIPLE = prove
 (`!n m c.
        n divides m /\ dirichlet_character n c
        ==> dirichlet_character m (\j. if coprime(j,m) then c j else Cx(&0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[dirichlet_character] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN
    REWRITE_TAC[NUMBER_RULE `coprime(j + m:num,m) <=> coprime(j,m)`] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(n:num) divides m` THEN
    CONV_TAC NUMBER_RULE;
    X_GEN_TAC `j:num` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_EQ_0 th]) THEN
    MAP_EVERY UNDISCH_TAC [`coprime(j:num,m)`; `(n:num) divides m`] THEN
    CONV_TAC NUMBER_RULE;
    MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN
    REWRITE_TAC[COPRIME_LMUL] THEN
    ASM_CASES_TAC `coprime(a:num,m)` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
    ASM_CASES_TAC `coprime(b:num,m)` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    ASM_MESON_TAC[DIRICHLET_CHARACTER_MUL]]);;

let DIRICHLET_CHARACTER_MUL_NPRODUCT_PRIMES = prove
 (`!n c s.
        FINITE s /\ dirichlet_character n c /\
        (!p. p IN s ==> prime p /\ p divides n)
        ==> dirichlet_character (n * nproduct s (\p. p)) c`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DIRICHLET_CHARACTER_SAME_PRIMES THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  X_GEN_TAC `r:num` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:num`; `n:num`; `nproduct s (\p:num. p)`]
    PRIME_DIVPROD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(r:num) IN s` THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(r,nproduct s (\p:num. p))` MP_TAC THENL
   [ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ] THEN
    ASM_MESON_TAC[DISTINCT_PRIME_COPRIME];
    ASM_SIMP_TAC[PRIME_COPRIME_EQ]]);;
