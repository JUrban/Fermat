(* ========================================================================= *)
(* Krull dimension and the height of a prime ideal, as suprema of the        *)
(* lengths of chains of prime ideals (Matsumura sections 5 and 13,           *)
(* Atiyah-Macdonald chapter 11, Eisenbud chapters 9 and 10).                 *)
(* ========================================================================= *)

needs "Algebra/artinian.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/nullstellensatz.ml";;

(* ------------------------------------------------------------------------- *)
(* Chains of prime ideals c 0 PSUBSET c 1 PSUBSET ... PSUBSET c n, of length *)
(* n. The Krull dimension of r is the least bound on their lengths and the   *)
(* height of a prime p the least bound on the lengths of those ending at p,  *)
(* each paired with a finiteness predicate, as for module_length in          *)
(* artinian.ml; the value is unspecified when the predicate fails. A trivial *)
(* ring has no prime ideals, so by this convention it has finite dimension 0 *)
(* (where some texts say -1).                                                *)
(* ------------------------------------------------------------------------- *)

let prime_chain = new_definition
 `prime_chain (r:A ring) (c:num->A->bool) (n:num) <=>
        (!i. i <= n ==> prime_ideal r (c i)) /\
        (!i. i < n ==> c i PSUBSET c(SUC i))`;;

let finite_krull_dim = new_definition
 `finite_krull_dim (r:A ring) <=>
        ?N. !c n. prime_chain r c n ==> n <= N`;;

let krull_dim = new_definition
 `krull_dim (r:A ring) = minimal N. !c n. prime_chain r c n ==> n <= N`;;

let finite_prime_height = new_definition
 `finite_prime_height (r:A ring) (p:A->bool) <=>
        ?N. !c n. prime_chain r c n /\ c n = p ==> n <= N`;;

let prime_height = new_definition
 `prime_height (r:A ring) (p:A->bool) =
        minimal N. !c n. prime_chain r c n /\ c n = p ==> n <= N`;;

let PRIME_CHAIN_0 = prove
 (`!r (p:A->bool). prime_chain r (\i. p) 0 <=> prime_ideal r p`,
  REWRITE_TAC[prime_chain; LE; LT] THEN MESON_TAC[]);;

let PRIME_CHAIN_SUBSET = prove
 (`!r (c:num->A->bool) n i j.
        prime_chain r c n /\ i <= j /\ j <= n ==> c i SUBSET c j`,
  REWRITE_TAC[prime_chain] THEN REPEAT STRIP_TAC THEN
  UNDISCH_TAC `i:num <= j` THEN REWRITE_TAC[LE_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC) THEN
  UNDISCH_TAC `i + d <= (n:num)` THEN SPEC_TAC(`d:num`,`d:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ADD_CLAUSES; SUBSET_REFL] THEN DISCH_TAC THEN
  MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `(c:num->A->bool)(i + d)` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    MATCH_MP_TAC(SET_RULE `!s t:A->bool. s PSUBSET t ==> s SUBSET t`) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_ARITH_TAC]);;

let PRIME_CHAIN_PSUBSET = prove
 (`!r (c:num->A->bool) n i j.
        prime_chain r c n /\ i < j /\ j <= n ==> c i PSUBSET c j`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_PSUBSET_TRANS THEN
  EXISTS_TAC `(c:num->A->bool)(j - 1)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC PRIME_CHAIN_SUBSET THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `n:num`] THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    SUBGOAL_THEN `j = SUC(j - 1)` (fun th ->
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THENL
     [ASM_ARITH_TAC;
      RULE_ASSUM_TAC(REWRITE_RULE[prime_chain]) THEN
      FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2) THEN ASM_ARITH_TAC]]);;

let PRIME_CHAIN_MONO = prove
 (`!r (c:num->A->bool) m n.
        prime_chain r c n /\ m <= n ==> prime_chain r c m`,
  REWRITE_TAC[prime_chain] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let PRIME_CHAIN_EXTEND = prove
 (`!r (c:num->A->bool) n q.
        prime_chain r c n /\ c n PSUBSET q /\ prime_ideal r q
        ==> prime_chain r (\i. if i <= n then c i else q) (SUC n)`,
  REWRITE_TAC[prime_chain] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[] THENL
   [COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ASM_CASES_TAC `SUC i <= n` THENL
     [ASM_SIMP_TAC[ARITH_RULE `SUC i <= n ==> i:num <= n`] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      SUBGOAL_THEN `i:num = n` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[LE_REFL; ARITH_RULE `~(SUC n <= n)`]]]);;

let PRIME_CHAIN_EXTEND_TO = prove
 (`!r (c:num->A->bool) n p.
        prime_chain r c n /\ prime_ideal r p /\ c n SUBSET p
        ==> ?d m. prime_chain r d m /\ d m = p /\ n <= m`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `(c:num->A->bool) n = p` THENL
   [MAP_EVERY EXISTS_TAC [`c:num->A->bool`; `n:num`] THEN
    ASM_REWRITE_TAC[LE_REFL];
    MAP_EVERY EXISTS_TAC
     [`\i. if i <= n then (c:num->A->bool) i else p`; `SUC n`] THEN
    ASM_SIMP_TAC[PRIME_CHAIN_EXTEND; PSUBSET] THEN
    REWRITE_TAC[ARITH_RULE `~(SUC n <= n) /\ n <= SUC n`]]);;

let PRIME_CHAIN_CONCAT = prove
 (`!r (c:num->A->bool) d m n.
        prime_chain r c m /\ prime_chain r d n /\ c m SUBSET d 0
        ==> prime_chain r (\i. if i <= m then c i else d(i - m)) (m + n)`,
  REWRITE_TAC[prime_chain] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THENL
   [COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `SUC i <= m` THENL
   [ASM_SIMP_TAC[ARITH_RULE `SUC i <= m ==> i:num <= m`] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `i:num = m` THENL
   [ASM_REWRITE_TAC[LE_REFL; ARITH_RULE `SUC m - m = SUC 0`] THEN
    MATCH_MP_TAC SUBSET_PSUBSET_TRANS THEN
    EXISTS_TAC `(d:num->A->bool) 0` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ASM_SIMP_TAC[ARITH_RULE
     `~(SUC i <= m) /\ ~(i:num = m) ==> ~(i <= m) /\ SUC i - m = SUC(i - m)`]
    THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let PRIME_CHAIN_TRIVIAL_RING = prove
 (`!r (c:num->A->bool) n. trivial_ring r ==> ~prime_chain r c n`,
  REWRITE_TAC[prime_chain] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?j:A->bool. proper_ideal r j` MP_TAC THENL
   [EXISTS_TAC `(c:num->A->bool) 0` THEN
    ASM_MESON_TAC[PRIME_IMP_PROPER_IDEAL; LE_0];
    ASM_REWRITE_TAC[PROPER_IDEAL_EXISTS]]);;

let PRIME_CHAIN_EXISTS = prove
 (`!r:A ring. (?c. prime_chain r c 0) <=> ~trivial_ring r`,
  GEN_TAC THEN EQ_TAC THENL
   [MESON_TAC[PRIME_CHAIN_TRIVIAL_RING];
    REWRITE_TAC[GSYM MAXIMAL_IDEAL_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_TAC `m:A->bool`) THEN
    EXISTS_TAC `(\i. m):num->A->bool` THEN
    ASM_SIMP_TAC[PRIME_CHAIN_0; MAXIMAL_IMP_PRIME_IDEAL]]);;

let KRULL_DIM = prove
 (`!r:A ring.
        finite_krull_dim r
        ==> (!c n. prime_chain r c n ==> n <= krull_dim r) /\
            (~trivial_ring r ==> ?c. prime_chain r c (krull_dim r))`,
  GEN_TAC THEN REWRITE_TAC[finite_krull_dim] THEN
  DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [MINIMAL]) THEN
  REWRITE_TAC[GSYM krull_dim] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN ASM_CASES_TAC `krull_dim(r:A ring) = 0` THENL
   [ASM_MESON_TAC[PRIME_CHAIN_EXISTS]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `krull_dim(r:A ring) - 1`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[NOT_FORALL_THM; NOT_IMP]] THEN
  REWRITE_TAC[NOT_LE] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->A->bool` (X_CHOOSE_THEN `n:num`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `c:num->A->bool` THEN MATCH_MP_TAC PRIME_CHAIN_MONO THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`c:num->A->bool`; `n:num`]) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let KRULL_DIM_LE = prove
 (`!r:A ring N.
        finite_krull_dim r
        ==> (krull_dim r <= N <=> !c n. prime_chain r c n ==> n <= N)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ASM_MESON_TAC[KRULL_DIM; LE_TRANS];
    DISCH_TAC THEN
    MP_TAC(GEN_REWRITE_RULE I [MINIMAL] (REWRITE_RULE[finite_krull_dim]
     (ASSUME `finite_krull_dim(r:A ring)`))) THEN
    REWRITE_TAC[GSYM krull_dim] THEN
    DISCH_THEN(MP_TAC o SPEC `N:num` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[NOT_LT]]);;

let KRULL_DIM_UNIQUE = prove
 (`!r (c:num->A->bool) n.
        prime_chain r c n /\ (!d m. prime_chain r d m ==> m <= n)
        ==> finite_krull_dim r /\ krull_dim r = n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `finite_krull_dim(r:A ring)` ASSUME_TAC THENL
   [REWRITE_TAC[finite_krull_dim] THEN ASM_MESON_TAC[]; ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[GSYM LE_ANTISYM] THEN ASM_SIMP_TAC[KRULL_DIM_LE] THEN
  ASM_MESON_TAC[KRULL_DIM]);;

let KRULL_DIM_TRIVIAL_RING = prove
 (`!r:A ring. trivial_ring r ==> finite_krull_dim r /\ krull_dim r = 0`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `finite_krull_dim(r:A ring)` ASSUME_TAC THENL
   [REWRITE_TAC[finite_krull_dim] THEN ASM_MESON_TAC[PRIME_CHAIN_TRIVIAL_RING];
    ASM_SIMP_TAC[GSYM LE_ANTISYM; LE_0; KRULL_DIM_LE] THEN
    ASM_MESON_TAC[PRIME_CHAIN_TRIVIAL_RING]]);;

let PRIME_HEIGHT = prove
 (`!r (p:A->bool).
        prime_ideal r p /\ finite_prime_height r p
        ==> (!c n. prime_chain r c n /\ c n = p ==> n <= prime_height r p) /\
            ?c. prime_chain r c (prime_height r p) /\
                c(prime_height r p) = p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_prime_height] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o GEN_REWRITE_RULE I [MINIMAL])) THEN
  REWRITE_TAC[GSYM prime_height] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `prime_height r (p:A->bool) = 0` THENL
   [EXISTS_TAC `(\i. p):num->A->bool` THEN
    ASM_REWRITE_TAC[PRIME_CHAIN_0];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `prime_height r (p:A->bool) - 1`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[NOT_FORALL_THM; NOT_IMP]] THEN
  REWRITE_TAC[NOT_LE] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->A->bool` (X_CHOOSE_THEN `n:num`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `n = prime_height r (p:A->bool)` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`c:num->A->bool`; `n:num`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    EXISTS_TAC `c:num->A->bool` THEN ASM_REWRITE_TAC[]]);;

let PRIME_HEIGHT_LE = prove
 (`!r (p:A->bool) N.
        finite_prime_height r p
        ==> (prime_height r p <= N <=>
             !c n. prime_chain r c n /\ c n = p ==> n <= N)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(GEN_REWRITE_RULE I [MINIMAL] (REWRITE_RULE[finite_prime_height]
     (ASSUME `finite_prime_height r (p:A->bool)`))) THEN
  REWRITE_TAC[GSYM prime_height] THEN STRIP_TAC THEN EQ_TAC THENL
   [ASM_MESON_TAC[LE_TRANS];
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `N:num`) THEN
    ASM_REWRITE_TAC[NOT_LT]]);;

(* ------------------------------------------------------------------------- *)
(* Monotonicity of the height, primes of height 0 (the minimal primes), and  *)
(* the dimension as the supremum of the heights of the primes, attained at a *)
(* maximal ideal.                                                            *)
(* ------------------------------------------------------------------------- *)

let PRIME_HEIGHT_MONO = prove
 (`!r p (q:A->bool).
        prime_ideal r p /\ prime_ideal r q /\ p SUBSET q /\
        finite_prime_height r q
        ==> finite_prime_height r p /\ prime_height r p <= prime_height r q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c n. prime_chain r c n /\ c n = (p:A->bool)
          ==> n <= prime_height r q`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `c:num->A->bool`; `n:num`; `q:A->bool`]
      PRIME_CHAIN_EXTEND_TO) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num->A->bool` (X_CHOOSE_THEN `m:num`
      STRIP_ASSUME_TAC)) THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `m:num` THEN
    ASM_MESON_TAC[PRIME_HEIGHT];
    ALL_TAC] THEN
  SUBGOAL_THEN `finite_prime_height r (p:A->bool)` ASSUME_TAC THENL
   [REWRITE_TAC[finite_prime_height] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[PRIME_HEIGHT_LE]);;

let PRIME_HEIGHT_STRICT_MONO = prove
 (`!r p (q:A->bool).
        prime_ideal r p /\ prime_ideal r q /\ p PSUBSET q /\
        finite_prime_height r q
        ==> finite_prime_height r p /\ prime_height r p < prime_height r q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A->bool`; `q:A->bool`] PRIME_HEIGHT_MONO) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[PSUBSET]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A->bool`] PRIME_HEIGHT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->A->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:A ring`; `c:num->A->bool`; `prime_height r (p:A->bool)`;
                 `q:A->bool`] PRIME_CHAIN_EXTEND) THEN
  ASM_REWRITE_TAC[GSYM LE_SUC_LT] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `q:A->bool`] PRIME_HEIGHT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
  EXISTS_TAC
   `\i. if i <= prime_height r (p:A->bool) then (c:num->A->bool) i else q`
  THEN
  ASM_REWRITE_TAC[ARITH_RULE `~(SUC n <= n)`]);;

let PRIME_HEIGHT_EQ_0 = prove
 (`!r p:A->bool.
        prime_ideal r p
        ==> (finite_prime_height r p /\ prime_height r p = 0 <=>
             !q. prime_ideal r q /\ q SUBSET p ==> q = p)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [STRIP_TAC THEN X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `q:A->bool`; `p:A->bool`]
      PRIME_HEIGHT_STRICT_MONO) THEN
    ASM_REWRITE_TAC[PSUBSET] THEN ARITH_TAC;
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `!c n. prime_chain r c n /\ c n = (p:A->bool) ==> n <= 0`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`c:num->A->bool`; `n:num`] THEN STRIP_TAC THEN
    REWRITE_TAC[ARITH_RULE `n <= 0 <=> ~(0 < n)`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `c:num->A->bool`; `n:num`; `0`; `n:num`]
      PRIME_CHAIN_PSUBSET) THEN
    ASM_REWRITE_TAC[LE_REFL; PSUBSET] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(c:num->A->bool) 0`) THEN
    ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[prime_chain; LE_0]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `c:num->A->bool`; `n:num`; `0`; `n:num`]
      PRIME_CHAIN_SUBSET) THEN
    ASM_REWRITE_TAC[LE_0; LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `finite_prime_height r (p:A->bool)` ASSUME_TAC THENL
   [REWRITE_TAC[finite_prime_height] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(ARITH_RULE `n <= 0 ==> n = 0`) THEN
  ASM_MESON_TAC[PRIME_HEIGHT_LE]);;

let FINITE_KRULL_DIM_PRIME_HEIGHT = prove
 (`!r (p:A->bool).
        finite_krull_dim r
        ==> finite_prime_height r p /\ prime_height r p <= krull_dim r`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `finite_prime_height r (p:A->bool)` ASSUME_TAC THENL
   [REWRITE_TAC[finite_prime_height] THEN
    EXISTS_TAC `krull_dim(r:A ring)` THEN ASM_MESON_TAC[KRULL_DIM];
    ASM_SIMP_TAC[PRIME_HEIGHT_LE] THEN ASM_MESON_TAC[KRULL_DIM]]);;

let KRULL_DIM_LE_PRIME_HEIGHT = prove
 (`!r:A ring N.
        finite_krull_dim r
        ==> (krull_dim r <= N <=>
             !p. prime_ideal r p ==> prime_height r p <= N)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ASM_MESON_TAC[FINITE_KRULL_DIM_PRIME_HEIGHT; LE_TRANS]; ALL_TAC] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[KRULL_DIM_LE] THEN
  MAP_EVERY X_GEN_TAC [`c:num->A->bool`; `n:num`] THEN DISCH_TAC THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `prime_height r ((c:num->A->bool) n)` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[FINITE_KRULL_DIM_PRIME_HEIGHT; PRIME_HEIGHT; prime_chain;
                  LE_REFL];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[prime_chain; LE_REFL]]);;

let FINITE_KRULL_DIM_EQ_PRIME_HEIGHT = prove
 (`!r:A ring.
        finite_krull_dim r <=>
        ?N. !p. prime_ideal r p
                ==> finite_prime_height r p /\ prime_height r p <= N`,
  GEN_TAC THEN EQ_TAC THENL
   [MESON_TAC[FINITE_KRULL_DIM_PRIME_HEIGHT]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN REWRITE_TAC[finite_krull_dim] THEN
  EXISTS_TAC `N:num` THEN MAP_EVERY X_GEN_TAC [`c:num->A->bool`; `n:num`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `prime_ideal r ((c:num->A->bool) n)` ASSUME_TAC THENL
   [ASM_MESON_TAC[prime_chain; LE_REFL]; ALL_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `prime_height r ((c:num->A->bool) n)` THEN
  ASM_MESON_TAC[PRIME_HEIGHT]);;

let KRULL_DIM_EQ_PRIME_HEIGHT = prove
 (`!r:A ring.
        finite_krull_dim r /\ ~trivial_ring r
        ==> ?m. maximal_ideal r m /\ prime_height r m = krull_dim r`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP KRULL_DIM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_TAC `c:num->A->bool`)) THEN
  SUBGOAL_THEN `prime_ideal r ((c:num->A->bool)(krull_dim r))`
  ASSUME_TAC THENL [ASM_MESON_TAC[prime_chain; LE_REFL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(c:num->A->bool)(krull_dim(r:A ring))`]
    MAXIMAL_SUPERIDEAL_EXISTS) THEN
  ASM_SIMP_TAC[PRIME_IMP_PROPER_IDEAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:A->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `m:A->bool` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_PRIME_IDEAL) THEN
  SUBGOAL_THEN `(c:num->A->bool)(krull_dim(r:A ring)) = m` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `c:num->A->bool`; `krull_dim(r:A ring)`;
                   `m:A->bool`] PRIME_CHAIN_EXTEND) THEN
    ASM_REWRITE_TAC[PSUBSET] THEN
    DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM LE_ANTISYM] THEN
  ASM_SIMP_TAC[FINITE_KRULL_DIM_PRIME_HEIGHT] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] PRIME_HEIGHT) THEN
  ASM_SIMP_TAC[FINITE_KRULL_DIM_PRIME_HEIGHT] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
  EXISTS_TAC `c:num->A->bool` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Comparing dimensions and heights by transferring chains between rings.    *)
(* ------------------------------------------------------------------------- *)

let KRULL_DIM_LE_CHAINS = prove
 (`!(r:A ring) (r':B ring).
        finite_krull_dim r' /\
        (!c n. prime_chain r c n ==> ?c'. prime_chain r' c' n)
        ==> finite_krull_dim r /\ krull_dim r <= krull_dim r'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c n. prime_chain (r:A ring) c n ==> n <= krull_dim(r':B ring)`
  ASSUME_TAC THENL [ASM_MESON_TAC[KRULL_DIM]; ALL_TAC] THEN
  SUBGOAL_THEN `finite_krull_dim(r:A ring)` ASSUME_TAC THENL
   [REWRITE_TAC[finite_krull_dim] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_MESON_TAC[KRULL_DIM_LE]);;

let KRULL_DIM_EQ_CHAINS = prove
 (`!(r:A ring) (r':B ring).
        (!c n. prime_chain r c n ==> ?c'. prime_chain r' c' n) /\
        (!c n. prime_chain r' c n ==> ?c'. prime_chain r c' n)
        ==> (finite_krull_dim r <=> finite_krull_dim r') /\
            krull_dim r = krull_dim r'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[finite_krull_dim; krull_dim] THEN
  SUBGOAL_THEN
   `!N. (!c n. prime_chain (r:A ring) c n ==> n <= N) <=>
        (!c n. prime_chain (r':B ring) c n ==> n <= N)`
   (fun th -> REWRITE_TAC[th]) THEN
  ASM_MESON_TAC[]);;

let PRIME_HEIGHT_EQ_KRULL_DIM_CHAINS = prove
 (`!(r:A ring) p (r':B ring).
        (!c n. prime_chain r c n /\ c n = p ==> ?c'. prime_chain r' c' n) /\
        (!c n. prime_chain r' c n
               ==> ?c' m. prime_chain r c' m /\ c' m = p /\ n <= m)
        ==> (finite_prime_height r p <=> finite_krull_dim r') /\
            prime_height r p = krull_dim r'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[finite_prime_height; finite_krull_dim; prime_height;
              krull_dim] THEN
  SUBGOAL_THEN
   `!N. (!c n. prime_chain (r:A ring) c n /\ c n = p ==> n <= N) <=>
        (!c n. prime_chain (r':B ring) c n ==> n <= N)`
   (fun th -> REWRITE_TAC[th]) THEN
  ASM_MESON_TAC[LE_TRANS]);;

(* ------------------------------------------------------------------------- *)
(* Epimorphic images and quotient rings, by pulling back chains, and ht p +  *)
(* dim(r/p) <= dim r, by joining a chain ending at p to the preimage of a    *)
(* chain in r/p.                                                             *)
(* ------------------------------------------------------------------------- *)

let PRIME_CHAIN_EPIMORPHIC_PREIMAGE = prove
 (`!r r' (f:A->B) c n.
        ring_epimorphism(r,r') f /\ prime_chain r' c n
        ==> prime_chain r (\i. {x | x IN ring_carrier r /\ f x IN c i}) n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[prime_chain] THEN STRIP_TAC THEN
  CONJ_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THENL
   [MATCH_MP_TAC PRIME_IDEAL_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `r':B ring` THEN
    ASM_SIMP_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM];
    SUBGOAL_THEN
     `(c:num->B->bool) i PSUBSET c(SUC i) /\ c(SUC i) SUBSET ring_carrier r'`
    MP_TAC THENL
     [ASM_SIMP_TAC[] THEN MATCH_MP_TAC PRIME_IDEAL_IMP_SUBSET THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [ring_epimorphism]) THEN
      SET_TAC[]]]);;

let KRULL_DIM_EPIMORPHIC_IMAGE = prove
 (`!r r' (f:A->B).
        ring_epimorphism(r,r') f /\ finite_krull_dim r
        ==> finite_krull_dim r' /\ krull_dim r' <= krull_dim r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC KRULL_DIM_LE_CHAINS THEN
  ASM_SMT_TAC[PRIME_CHAIN_EPIMORPHIC_PREIMAGE]);;

let ISOMORPHIC_RING_KRULL_DIM = prove
 (`!(r:A ring) (r':B ring).
        r isomorphic_ring r'
        ==> (finite_krull_dim r <=> finite_krull_dim r') /\
            krull_dim r = krull_dim r'`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC KRULL_DIM_EQ_CHAINS THEN
  FIRST_ASSUM(MP_TAC o ONCE_REWRITE_RULE[ISOMORPHIC_RING_SYM]) THEN
  UNDISCH_TAC `(r:A ring) isomorphic_ring (r':B ring)` THEN
  REWRITE_TAC[isomorphic_ring] THEN
  DISCH_THEN(X_CHOOSE_TAC `f:A->B`) THEN
  DISCH_THEN(X_CHOOSE_TAC `g:B->A`) THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THENL
   [EXISTS_TAC `\i. {x | x IN ring_carrier r' /\ (g:B->A) x IN c(i:num)}`;
    EXISTS_TAC `\i. {x | x IN ring_carrier r /\ (f:A->B) x IN c(i:num)}`] THEN
  MATCH_MP_TAC PRIME_CHAIN_EPIMORPHIC_PREIMAGE THENL
   [EXISTS_TAC `r:A ring`; EXISTS_TAC `r':B ring`] THEN
  ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_EPIMORPHISM]);;

let KRULL_DIM_QUOTIENT_RING = prove
 (`!r j:A->bool.
        ring_ideal r j /\ finite_krull_dim r
        ==> finite_krull_dim(quotient_ring r j) /\
            krull_dim(quotient_ring r j) <= krull_dim r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC KRULL_DIM_EPIMORPHIC_IMAGE THEN
  EXISTS_TAC `ring_coset r (j:A->bool)` THEN
  ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET]);;

let PRIME_HEIGHT_ADD_KRULL_DIM_QUOTIENT = prove
 (`!r p:A->bool.
        prime_ideal r p /\ finite_krull_dim r
        ==> prime_height r p + krull_dim(quotient_ring r p) <= krull_dim r`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A->bool`] KRULL_DIM_QUOTIENT_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A->bool`] FINITE_KRULL_DIM_PRIME_HEIGHT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A->bool`] PRIME_HEIGHT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->A->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPEC `quotient_ring r (p:A->bool)` KRULL_DIM) THEN
  ASM_SIMP_TAC[TRIVIAL_QUOTIENT_RING; PRIME_IMP_PROPER_IDEAL] THEN
  DISCH_THEN(X_CHOOSE_TAC `e:num->(A->bool)->bool` o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_ring r (p:A->bool)`;
                 `ring_coset r (p:A->bool)`; `e:num->(A->bool)->bool`;
                 `krull_dim(quotient_ring r (p:A->bool))`]
    PRIME_CHAIN_EPIMORPHIC_PREIMAGE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `p SUBSET {x | x IN ring_carrier r /\
                  ring_coset r p x IN (e:num->(A->bool)->bool) 0}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `p:A->bool`] RING_KERNEL_RING_COSET) THEN
    ASM_REWRITE_TAC[ring_kernel] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_RING_IDEAL_0 THEN MATCH_MP_TAC PRIME_IMP_RING_IDEAL THEN
    UNDISCH_TAC `prime_chain (quotient_ring r (p:A->bool)) e
                  (krull_dim(quotient_ring r p))` THEN
    SIMP_TAC[prime_chain; LE_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `c:num->A->bool`;
                 `\i. {x | x IN ring_carrier r /\
                           ring_coset r p x IN (e:num->(A->bool)->bool) i}`;
                 `prime_height r (p:A->bool)`;
                 `krull_dim(quotient_ring r (p:A->bool))`]
    PRIME_CHAIN_CONCAT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (CONJUNCT1(MATCH_MP KRULL_DIM
   (ASSUME `finite_krull_dim(r:A ring)`)))) THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Localization: chains of primes disjoint from s correspond to chains in    *)
(* the localization, so dim(S^-1 r) <= dim r and ht p = dim r_p, via the     *)
(* prime correspondence of Library/ringtheory.ml. The dimension of a local   *)
(* ring is the height of its maximal ideal.                                  *)
(* ------------------------------------------------------------------------- *)

let PRIME_CHAIN_LOCALIZATION = prove
 (`!r s (c:num->A->bool) n.
        ring_multsys r s /\ prime_chain r c n /\ c n INTER s = {}
        ==> prime_chain (ring_localization r s)
             (\i. {ring_localequiv r s (a,b) | a,b | a IN c i /\ b IN s}) n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i <= n ==> prime_ideal r ((c:num->A->bool) i) /\ c i INTER s = {}`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[prime_chain];
      MP_TAC(ISPECL [`r:A ring`; `c:num->A->bool`; `n:num`; `i:num`;
                     `n:num`] PRIME_CHAIN_SUBSET) THEN
      ASM_REWRITE_TAC[LE_REFL] THEN
      UNDISCH_TAC `(c:num->A->bool) n INTER s = {}` THEN SET_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[prime_chain] THEN CONJ_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[PRIME_IDEAL_LOCALIZATION]; ALL_TAC] THEN
  SUBGOAL_THEN `(c:num->A->bool) i PSUBSET c(SUC i)` MP_TAC THENL
   [ASM_MESON_TAC[prime_chain]; ALL_TAC] THEN
  REWRITE_TAC[SET_RULE
   `!s t:Z->bool. s PSUBSET t <=> s SUBSET t /\ ~(t SUBSET s)`] THEN
  ASM_SIMP_TAC[RING_LOCALIZATION_PRIME_IDEAL_SUBSET; LT_IMP_LE;
               ARITH_RULE `i < n ==> SUC i <= n`]);;

let PRIME_CHAIN_LOCALIZATION_CONTRACTION = prove
 (`!r s (c:num->(A#A->bool)->bool) n.
        ring_multsys r s /\ prime_chain (ring_localization r s) c n
        ==> prime_chain r
             (\i. {x | x IN ring_carrier r /\ ring_fractionate r s x IN c i})
             n /\
            {x | x IN ring_carrier r /\ ring_fractionate r s x IN c n}
            INTER s = {}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i <= n
        ==> prime_ideal r
              {x | x IN ring_carrier r /\ ring_fractionate r s x IN c i} /\
            {x | x IN ring_carrier r /\ ring_fractionate r s x IN c i}
            INTER s = {} /\
            {ring_localequiv r s (a,b) | a,b |
             a IN {x | x IN ring_carrier r /\ ring_fractionate r s x IN c i} /\
             b IN s} = (c:num->(A#A->bool)->bool) i`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC PRIME_IDEAL_LOCALIZATION_CONTRACTION_EXTENSION THEN
    ASM_MESON_TAC[prime_chain];
    ALL_TAC] THEN
  REWRITE_TAC[prime_chain] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[];
    ALL_TAC;
    ASM_SIMP_TAC[LE_REFL]] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `i <= n /\ SUC i <= n` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(c:num->(A#A->bool)->bool) i PSUBSET c(SUC i)` MP_TAC THENL
   [ASM_SMT_TAC[prime_chain]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(MATCH_MP th (ASSUME `SUC i <= n`)) THEN
    MP_TAC(MATCH_MP th (ASSUME `i:num <= n`))) THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:A->bool`;
    `{x | x IN ring_carrier r /\
          ring_fractionate r s x IN (c:num->(A#A->bool)->bool) i}`;
    `{x | x IN ring_carrier r /\
          ring_fractionate r s x IN (c:num->(A#A->bool)->bool) (SUC i)}`]
   RING_LOCALIZATION_PRIME_IDEAL_SUBSET) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:A->bool`;
    `{x | x IN ring_carrier r /\
          ring_fractionate r s x IN (c:num->(A#A->bool)->bool) (SUC i)}`;
    `{x | x IN ring_carrier r /\
          ring_fractionate r s x IN (c:num->(A#A->bool)->bool) i}`]
   RING_LOCALIZATION_PRIME_IDEAL_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(c:num->(A#A->bool)->bool) i PSUBSET c(SUC i)` THEN
  REWRITE_TAC[SET_RULE
   `!s t:Z->bool. s PSUBSET t <=> s SUBSET t /\ ~(t SUBSET s)`] THEN
  CONV_TAC TAUT);;

let KRULL_DIM_LOCALIZATION_LE = prove
 (`!r s:A->bool.
        ring_multsys r s /\ finite_krull_dim r
        ==> finite_krull_dim(ring_localization r s) /\
            krull_dim(ring_localization r s) <= krull_dim r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC KRULL_DIM_LE_CHAINS THEN
  ASM_SMT_TAC[PRIME_CHAIN_LOCALIZATION_CONTRACTION]);;

let PRIME_HEIGHT_LOCALIZATION = prove
 (`!r p:A->bool.
        prime_ideal r p
        ==> (finite_prime_height r p <=>
             finite_krull_dim(ring_localization r (ring_carrier r DIFF p))) /\
            prime_height r p =
            krull_dim(ring_localization r (ring_carrier r DIFF p))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC PRIME_HEIGHT_EQ_KRULL_DIM_CHAINS THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_NONPRIME) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IDEAL_IMP_SUBSET) THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`c:num->A->bool`; `n:num`] THEN STRIP_TAC THEN
    EXISTS_TAC
     `\i. {ring_localequiv r (ring_carrier r DIFF p) (a,b) | a,b |
           a IN (c:num->A->bool) i /\ b IN ring_carrier r DIFF p}` THEN
    MATCH_MP_TAC PRIME_CHAIN_LOCALIZATION THEN ASM_REWRITE_TAC[] THEN
    SET_TAC[];
    MAP_EVERY X_GEN_TAC [`c:num->(A#A->bool)->bool`; `n:num`] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_carrier r DIFF p:A->bool`;
                   `c:num->(A#A->bool)->bool`; `n:num`]
      PRIME_CHAIN_LOCALIZATION_CONTRACTION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC PRIME_CHAIN_EXTEND_TO THEN
    EXISTS_TAC
     `\i. {x | x IN ring_carrier r /\
               ring_fractionate r (ring_carrier r DIFF p) x IN
               (c:num->(A#A->bool)->bool) i}` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN SET_TAC[]]);;

let KRULL_DIM_LOCAL_RING = prove
 (`!r m:A->bool.
        local_ring r /\ maximal_ideal r m
        ==> (finite_krull_dim r <=> finite_prime_height r m) /\
            krull_dim r = prime_height r m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(MESON[]
   `(a <=> b) /\ x:num = y ==> (b <=> a) /\ y = x`) THEN
  MATCH_MP_TAC PRIME_HEIGHT_EQ_KRULL_DIM_CHAINS THEN CONJ_TAC THENL
   [MESON_TAC[]; REPEAT STRIP_TAC] THEN
  MATCH_MP_TAC PRIME_CHAIN_EXTEND_TO THEN
  EXISTS_TAC `c:num->A->bool` THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL] THEN
  SUBGOAL_THEN `prime_ideal r ((c:num->A->bool) n)` MP_TAC THENL
   [ASM_MESON_TAC[prime_chain; LE_REFL]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP PRIME_IMP_PROPER_IDEAL) THEN
  DISCH_THEN(MP_TAC o MATCH_MP MAXIMAL_SUPERIDEAL_EXISTS) THEN
  DISCH_THEN(X_CHOOSE_THEN `m':A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `m':A->bool = m` (fun th -> ASM_MESON_TAC[th]) THEN
  ASM_MESON_TAC[local_ring]);;

(* ------------------------------------------------------------------------- *)
(* Dimension 0: every prime is maximal. So a ring is Artinian iff it is      *)
(* Noetherian of dimension 0 (Akizuki-Hopkins, Atiyah-Macdonald 8.5), a      *)
(* field has dimension 0, and so does an integral domain only if it is a     *)
(* field.                                                                    *)
(* ------------------------------------------------------------------------- *)

let KRULL_DIM_EQ_0 = prove
 (`!r:A ring.
        finite_krull_dim r /\ krull_dim r = 0 <=>
        !p. prime_ideal r p ==> maximal_ideal r p`,
  GEN_TAC THEN EQ_TAC THENL
   [STRIP_TAC THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `p:A->bool`] MAXIMAL_SUPERIDEAL_EXISTS) THEN
    ASM_SIMP_TAC[PRIME_IMP_PROPER_IDEAL] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:A->bool` STRIP_ASSUME_TAC) THEN
    ASM_CASES_TAC `p:A->bool = m` THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `(\i. p):num->A->bool`; `0`; `m:A->bool`]
      PRIME_CHAIN_EXTEND) THEN
    ASM_SIMP_TAC[PRIME_CHAIN_0; PSUBSET; MAXIMAL_IMP_PRIME_IDEAL] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (CONJUNCT1(MATCH_MP KRULL_DIM
     (ASSUME `finite_krull_dim(r:A ring)`)))) THEN
    ASM_REWRITE_TAC[ARITH_RULE `~(SUC 0 <= 0)`];
    DISCH_TAC] THEN
  SUBGOAL_THEN `!c n. prime_chain r (c:num->A->bool) n ==> n <= 0`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`c:num->A->bool`; `n:num`] THEN
    REWRITE_TAC[prime_chain] THEN STRIP_TAC THEN
    REWRITE_TAC[ARITH_RULE `n <= 0 <=> ~(0 < n)`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `maximal_ideal r ((c:num->A->bool) 0)` MP_TAC THENL
     [ASM_MESON_TAC[LE_0]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [maximal_ideal]) THEN
    REWRITE_TAC[] THEN EXISTS_TAC `(c:num->A->bool)(SUC 0)` THEN
    ASM_MESON_TAC[PRIME_IMP_PROPER_IDEAL; ARITH_RULE `0 < n ==> SUC 0 <= n`];
    ALL_TAC] THEN
  SUBGOAL_THEN `finite_krull_dim(r:A ring)` ASSUME_TAC THENL
   [REWRITE_TAC[finite_krull_dim] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(ARITH_RULE `n <= 0 ==> n = 0`) THEN
  ASM_MESON_TAC[KRULL_DIM_LE]);;

let ARTINIAN_EQ_NOETHERIAN_KRULL_DIM_0 = prove
 (`!r:A ring.
        artinian_ring r <=>
        noetherian_ring r /\ finite_krull_dim r /\ krull_dim r = 0`,
  REWRITE_TAC[AKIZUKI_HOPKINS; KRULL_DIM_EQ_0]);;

let KRULL_DIM_FIELD = prove
 (`!r:A ring. field r ==> finite_krull_dim r /\ krull_dim r = 0`,
  MESON_TAC[KRULL_DIM_EQ_0; FIELD_EQ_PROPER_IMP_MAXIMAL_IDEAL;
            PRIME_IMP_PROPER_IDEAL]);;

let INTEGRAL_DOMAIN_KRULL_DIM_EQ_0 = prove
 (`!r:A ring.
        integral_domain r
        ==> (finite_krull_dim r /\ krull_dim r = 0 <=> field r)`,
  MESON_TAC[KRULL_DIM_EQ_0; PRIME_IDEAL_0; MAXIMAL_IDEAL_0; KRULL_DIM_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Integral extensions: contraction maps chains to chains, strictly by       *)
(* incomparability, so dim s <= dim r; and for an injective integral         *)
(* extension chains lift by lying over and going up, so dim s = dim r        *)
(* (Atiyah-Macdonald exercise 5.2 and corollaries 5.8-5.11, Matsumura 9.4).  *)
(* ------------------------------------------------------------------------- *)

let PRIME_CHAIN_INTEGRAL_CONTRACTION = prove
 (`!r s (h:A->B) c n.
        integral_extension (r,s) h /\ prime_chain s c n
        ==> prime_chain r (\i. {a | a IN ring_carrier r /\ h a IN c i}) n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[prime_chain] THEN STRIP_TAC THEN
  CONJ_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THENL
   [MATCH_MP_TAC PRIME_IDEAL_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `s:B ring` THEN ASM_SIMP_TAC[] THEN
    ASM_MESON_TAC[integral_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:num->B->bool) i PSUBSET c(SUC i)` MP_TAC THENL
   [ASM_SIMP_TAC[]; REWRITE_TAC[PSUBSET] THEN STRIP_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `(c:num->B->bool) i SUBSET c(SUC i)` THEN SET_TAC[];
    DISCH_TAC] THEN
  UNDISCH_TAC `~((c:num->B->bool) i = c(SUC i))` THEN REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC INTEGRAL_EXTENSION_INCOMPARABILITY THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `s:B ring`; `h:A->B`] THEN
  ASM_SIMP_TAC[LT_IMP_LE; ARITH_RULE `i < n ==> SUC i <= n`]);;

let PRIME_CHAIN_INTEGRAL_LIFT = prove
 (`!r s (h:A->B) c n.
        integral_extension (r,s) h /\ ring_monomorphism(r,s) h /\
        prime_chain r c n
        ==> ?d. prime_chain s d n /\
                !i. i <= n ==> {a | a IN ring_carrier r /\ h a IN d i} = c i`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!k. k <= n
        ==> ?d. prime_chain s d k /\
                !i. i <= k ==> {a | a IN ring_carrier r /\ (h:A->B) a IN d i} =
                               (c:num->A->bool) i`
   (fun th -> MESON_TAC[th; LE_REFL]) THEN
  INDUCT_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `(c:num->A->bool) 0`]
      INTEGRAL_EXTENSION_LYING_OVER_MONOMORPHISM) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[prime_chain; LE_0]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:B->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(\i. q):num->B->bool` THEN
    REWRITE_TAC[PRIME_CHAIN_0; LE; FORALL_UNWIND_THM2] THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num->B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `{a | a IN ring_carrier r /\ (h:A->B) a IN (d:num->B->bool) k} =
    (c:num->A->bool) k`
  ASSUME_TAC THENL [ASM_SIMP_TAC[LE_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `(c:num->A->bool) k PSUBSET c(SUC k)` ASSUME_TAC THENL
   [ASM_SMT_TAC[prime_chain; ARITH_RULE `SUC k <= n ==> k < n`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `(d:num->B->bool) k`;
                 `(c:num->A->bool)(SUC k)`] GOING_UP_INTEGRAL_EXTENSION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[prime_chain; LE_REFL];
      ASM_SMT_TAC[prime_chain];
      ASM_MESON_TAC[PSUBSET]];
    DISCH_THEN(X_CHOOSE_THEN `q:B->bool` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `~((d:num->B->bool) k = q)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `(c:num->A->bool) k PSUBSET c(SUC k)` THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl))) THEN
    REWRITE_TAC[PSUBSET_IRREFL];
    ALL_TAC] THEN
  EXISTS_TAC `\i. if i <= k then (d:num->B->bool) i else q` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PRIME_CHAIN_EXTEND THEN ASM_REWRITE_TAC[PSUBSET];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `i = SUC k` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]]);;

let KRULL_DIM_INTEGRAL_EXTENSION_LE = prove
 (`!r s (h:A->B).
        integral_extension (r,s) h /\ finite_krull_dim r
        ==> finite_krull_dim s /\ krull_dim s <= krull_dim r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC KRULL_DIM_LE_CHAINS THEN
  ASM_SMT_TAC[PRIME_CHAIN_INTEGRAL_CONTRACTION]);;

let KRULL_DIM_INTEGRAL_EXTENSION = prove
 (`!r s (h:A->B).
        integral_extension (r,s) h /\ ring_monomorphism(r,s) h
        ==> (finite_krull_dim s <=> finite_krull_dim r) /\
            krull_dim s = krull_dim r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC KRULL_DIM_EQ_CHAINS THEN
  ASM_SMT_TAC[PRIME_CHAIN_INTEGRAL_CONTRACTION; PRIME_CHAIN_INTEGRAL_LIFT]);;

(* ------------------------------------------------------------------------- *)
(* Symbolic powers: p^(n) is the set of x with c * x IN p^n for some c       *)
(* outside p, the contraction of p^n r_p when p is prime. They are ideals    *)
(* containing p^n, decreasing in n, with p^(1) = p, and x IN p^(n) whenever  *)
(* u * x IN p^(n) for some u outside p.                                      *)
(* ------------------------------------------------------------------------- *)

let symbolic_power = new_definition
 `symbolic_power (r:A ring) (p:A->bool) (n:num) =
        {x | x IN ring_carrier r /\
             ?c. c IN ring_carrier r DIFF p /\
                 ring_mul r c x IN ideal_pow r p n}`;;

let SYMBOLIC_POWER_SUBSET = prove
 (`!r (p:A->bool) n. symbolic_power r p n SUBSET ring_carrier r`,
  REWRITE_TAC[symbolic_power] THEN SET_TAC[]);;

let IN_SYMBOLIC_POWER_LOCALIZATION = prove
 (`!r (p:A->bool) n x.
        prime_ideal r p /\ x IN ring_carrier r
        ==> (x IN symbolic_power r p n <=>
             ring_fractionate r (ring_carrier r DIFF p) x IN
             {ring_localequiv r (ring_carrier r DIFF p) (a,b) | a,b |
              a IN ideal_pow r p n /\ b IN ring_carrier r DIFF p})`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_carrier r DIFF p:A->bool`;
                 `ideal_pow r (p:A->bool) n`; `x:A`]
    IDEAL_LOCALIZATION_CONTRACTION) THEN
  ASM_SIMP_TAC[RING_MULTSYS_NONPRIME; RING_IDEAL_IDEAL_POW] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[symbolic_power; IN_ELIM_THM] THEN ASM_REWRITE_TAC[]);;

let RING_IDEAL_SYMBOLIC_POWER = prove
 (`!r (p:A->bool) n.
        prime_ideal r p ==> ring_ideal r (symbolic_power r p n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `symbolic_power r p n =
    {x | x IN ring_carrier r /\
         ring_fractionate r (ring_carrier r DIFF p) x IN
         {ring_localequiv r (ring_carrier r DIFF p) (a,b) | a,b |
          a IN ideal_pow r (p:A->bool) n /\ b IN ring_carrier r DIFF p}}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:A` THEN
    GEN_REWRITE_TAC RAND_CONV [IN_ELIM_THM] THEN
    ASM_CASES_TAC `(x:A) IN ring_carrier r` THEN
    ASM_SIMP_TAC[IN_SYMBOLIC_POWER_LOCALIZATION] THEN
    ASM_MESON_TAC[SYMBOLIC_POWER_SUBSET; SUBSET];
    MATCH_MP_TAC RING_IDEAL_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `ring_localization r (ring_carrier r DIFF (p:A->bool))` THEN
    REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FRACTIONATE; RING_MULTSYS_NONPRIME;
                 RING_IDEAL_LOCALIZATION; RING_IDEAL_IDEAL_POW]]);;

let IDEAL_POW_SUBSET_SYMBOLIC_POWER = prove
 (`!r (p:A->bool) n.
        prime_ideal r p ==> ideal_pow r p n SUBSET symbolic_power r p n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[symbolic_power; SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW; SUBSET];
    ASM_REWRITE_TAC[]] THEN
  EXISTS_TAC `ring_1 r:A` THEN
  ASM_SIMP_TAC[IN_DIFF; RING_1; RING_MUL_LID] THEN
  ASM_MESON_TAC[PRIME_IMP_PROPER_IDEAL; PROPER_IDEAL]);;

let SYMBOLIC_POWER_ANTIMONO = prove
 (`!r (p:A->bool) m n.
        prime_ideal r p /\ m <= n
        ==> symbolic_power r p n SUBSET symbolic_power r p m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[symbolic_power; SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A->bool`; `m:num`; `n:num`]
    IDEAL_POW_ANTIMONO) THEN
  ASM_SIMP_TAC[PRIME_IDEAL_IMP_SUBSET] THEN ASM SET_TAC[]);;

let SYMBOLIC_POWER_CANCEL = prove
 (`!r (p:A->bool) n u x.
        prime_ideal r p /\ u IN ring_carrier r /\ ~(u IN p) /\
        x IN ring_carrier r /\ ring_mul r u x IN symbolic_power r p n
        ==> x IN symbolic_power r p n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[symbolic_power; IN_ELIM_THM; IN_DIFF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `ring_mul r c u:A` THEN
  ASM_SIMP_TAC[RING_MUL; GSYM RING_MUL_ASSOC] THEN
  ASM_MESON_TAC[prime_ideal]);;

let SYMBOLIC_POWER_1 = prove
 (`!r p:A->bool. prime_ideal r p ==> symbolic_power r p 1 = p`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[symbolic_power; IDEAL_POW_1; PRIME_IMP_RING_IDEAL] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IDEAL_IMP_SUBSET) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:A` THEN
  REWRITE_TAC[IN_ELIM_THM; IN_DIFF] THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `c:A`
      STRIP_ASSUME_TAC)) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`c:A`; `x:A`] o CONJUNCT2 o
      GEN_REWRITE_RULE I [prime_ideal]) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
  EXISTS_TAC `ring_1 r:A` THEN ASM_SIMP_TAC[RING_1; RING_MUL_LID] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_PROPER_IDEAL) THEN
  SIMP_TAC[PROPER_IDEAL]);;

(* ------------------------------------------------------------------------- *)
(* Krull's principal ideal theorem (Matsumura 13.5, Atiyah-Macdonald 11.16,  *)
(* Eisenbud 10.1): a prime minimal over a principal ideal has height at most *)
(* 1, and exactly 1 in a domain when the generator is nonzero. In the local  *)
(* case with x in no non-maximal prime, r/(x) is Artinian, so for a prime q  *)
(* not containing x the chain q^(n) + (x) is eventually constant; then q^(n) *)
(* = q^(n+1) by Nakayama, so (q r_q)^n = 0, again by Nakayama, and q is a    *)
(* minimal prime.                                                            *)
(* ------------------------------------------------------------------------- *)

let KRULL_PRINCIPAL_IDEAL_LEMMA = prove
 (`!r (x:A) q.
        noetherian_ring r /\ local_ring r /\ x IN ring_carrier r /\
        ~ring_unit r x /\
        (!p. prime_ideal r p /\ x IN p ==> maximal_ideal r p) /\
        prime_ideal r q /\ ~(x IN q)
        ==> !q'. prime_ideal r q' /\ q' SUBSET q ==> q' = q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?n. symbolic_power r q n SUBSET symbolic_power r (q:A->bool) (n + 1)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `quotient_ring r (ideal_generated r {x:A})`;
      `ring_coset r (ideal_generated r {x:A})`;
      `\n. ring_setadd r (symbolic_power r q n) (ideal_generated r {x:A})`]
     ARTINIAN_RING_EPIMORPHIC_PREIMAGE_DCC) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET; RING_IDEAL_IDEAL_GENERATED;
                   RING_KERNEL_RING_COSET] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ARTINIAN_QUOTIENT_RING_PRIMES_MAXIMAL THEN
        ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
        X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
        ASM_REWRITE_TAC[IN_IDEAL_GENERATED_SELF];
        X_GEN_TAC `n:num` THEN REPEAT CONJ_TAC THENL
         [ASM_SIMP_TAC[RING_IDEAL_SETADD; RING_IDEAL_SYMBOLIC_POWER;
                       RING_IDEAL_IDEAL_GENERATED];
          MATCH_MP_TAC RING_SETADD_SUPERSET_RIGHT THEN
          ASM_SIMP_TAC[IDEAL_GENERATED_SUBSET; IN_RING_IDEAL_0;
                       RING_IDEAL_SYMBOLIC_POWER];
          MATCH_MP_TAC RING_SETADD_MONO THEN
          ASM_SIMP_TAC[SUBSET_REFL; SYMBOLIC_POWER_ANTIMONO;
                       ARITH_RULE `n <= n + 1`]]];
      DISCH_THEN(X_CHOOSE_TAC `n:num`)] THEN
    EXISTS_TAC `n:num` THEN MATCH_MP_TAC NAKAYAMA_LEMMA_LOCAL THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `ideal_generated r {x:A}`] THEN
    ASM_SIMP_TAC[PROPER_IDEAL_IDEAL_GENERATED_SING;
                 RING_IDEAL_SYMBOLIC_POWER] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[noetherian_ring; RING_IDEAL_SYMBOLIC_POWER]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(y:A) IN ring_setadd r (symbolic_power r q (n + 1))
                             (ideal_generated r {x})`
    MP_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC(SET_RULE `!s t. y IN s /\ s SUBSET t ==> (y:A) IN t`) THEN
      EXISTS_TAC `symbolic_power r (q:A->bool) n` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_SETADD_SUPERSET_LEFT THEN
      ASM_SIMP_TAC[SYMBOLIC_POWER_SUBSET; IN_RING_IDEAL_0;
                   RING_IDEAL_IDEAL_GENERATED];
      ALL_TAC] THEN
    REWRITE_TAC[ring_setadd; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` (X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`z:A`; `w:A`] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `?a:A. a IN ring_carrier r /\ w = ring_mul r x a`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_IDEAL_GENERATED_SING_EQ; ring_divides]; ALL_TAC] THEN
    SUBGOAL_THEN `(z:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[SYMBOLIC_POWER_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `(a:A) IN symbolic_power r q n` ASSUME_TAC THENL
     [MATCH_MP_TAC SYMBOLIC_POWER_CANCEL THEN EXISTS_TAC `x:A` THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_mul r x a:A = ring_sub r y z` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[RING_RULE
         `ring_sub r (ring_add r z (ring_mul r x a)) z:A = ring_mul r x a`];
        MATCH_MP_TAC IN_RING_IDEAL_SUB THEN
        ASM_SIMP_TAC[RING_IDEAL_SYMBOLIC_POWER] THEN
        ASM_MESON_TAC[SYMBOLIC_POWER_ANTIMONO; ARITH_RULE `n <= n + 1`;
                      SUBSET]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_IN_IDEAL_PROD THEN
    ASM_SIMP_TAC[IN_IDEAL_GENERATED_SELF] THEN
    ASM_MESON_TAC[SYMBOLIC_POWER_SUBSET; SUBSET];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_NONPRIME) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IDEAL_IMP_SUBSET) THEN
  SUBGOAL_THEN `q INTER (ring_carrier r DIFF q):A->bool = {}` ASSUME_TAC
  THENL [SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ideal_pow r q n SUBSET ring_carrier(r:A ring)` ASSUME_TAC
  THENL [MESON_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{ring_localequiv r (ring_carrier r DIFF q) (a,b) | a,b |
     a IN ideal_pow r q n /\ b IN ring_carrier r DIFF q} =
    {ring_0(ring_localization r (ring_carrier r DIFF (q:A->bool)))}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(prove
     (`!r i j:A->bool.
          local_ring r /\ proper_ideal r i /\ finitely_generated_ideal r j /\
          j SUBSET ideal_prod r i j
          ==> j = {ring_0 r}`,
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `i:A->bool`; `j:A->bool`; `{ring_0 r:A}`]
        NAKAYAMA_LEMMA_LOCAL) THEN
      ASM_SIMP_TAC[RING_IDEAL_0; RING_SETADD_LZERO; RING_IDEAL_IMP_SUBSET;
                   RING_IDEAL_IDEAL_PROD] THEN
      MP_TAC(ISPECL [`r:A ring`; `j:A->bool`] IN_RING_IDEAL_0) THEN
      ASM_SIMP_TAC[FINITELY_GENERATED_IMP_RING_IDEAL] THEN SET_TAC[])) THEN
    EXISTS_TAC `{ring_localequiv r (ring_carrier r DIFF q) (a,b) | a,b |
                 a IN q /\ b IN ring_carrier r DIFF (q:A->bool)}` THEN
    ASM_SIMP_TAC[LOCAL_RING_LOCALIZATION; PRIME_IMP_PROPER_IDEAL;
                 PRIME_IDEAL_LOCALIZATION] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `ring_carrier r DIFF q:A->bool`]
        NOETHERIAN_RING_LOCALIZATION) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[noetherian_ring] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_IDEAL_LOCALIZATION; RING_IDEAL_IDEAL_POW];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `{ring_localequiv r (ring_carrier r DIFF q) (a,b) | a,b |
       a IN ideal_pow r q (SUC n) /\ b IN ring_carrier r DIFF (q:A->bool)}`
    THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
      MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_LOCALEQUIV_SPLIT_EXPLICIT] THEN
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
      ASM_SIMP_TAC[RING_IDEAL_LOCALIZATION; RING_IDEAL_IDEAL_POW;
                   RING_LOCALEQUIV_IN_CARRIER; RING_1] THEN
      ASM_SIMP_TAC[GSYM IN_SYMBOLIC_POWER_LOCALIZATION] THEN
      REWRITE_TAC[ADD1] THEN
      MP_TAC(ISPECL [`r:A ring`; `q:A->bool`; `n:num`]
        IDEAL_POW_SUBSET_SYMBOLIC_POWER) THEN
      ASM SET_TAC[];
      REWRITE_TAC[IDEAL_POW_SUC] THEN
      MATCH_MP_TAC RING_LOCALIZATION_IDEAL_PROD_SUBSET THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `q':A->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `q':A->bool`; `q:A->bool`; `n:num`]
    IDEAL_POW_SUBSET_PRIME_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p ==> (p <=> q /\ r) ==> q`) THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `z:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_fractionate r (ring_carrier r DIFF q) (z:A) IN
    {ring_localequiv r (ring_carrier r DIFF q) (a,b) | a,b |
     a IN ideal_pow r q n /\ b IN ring_carrier r DIFF q}`
  MP_TAC THENL
   [REWRITE_TAC[ring_fractionate; IN_ELIM_THM] THEN
    ASM_MESON_TAC[RING_1_IN_MULTSYS];
    ASM_REWRITE_TAC[IN_SING]] THEN
  ASM_SIMP_TAC[RING_FRACTIONATE_EQ_0_GEN; IN_DIFF] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`u:A`; `z:A`] (CONJUNCT2(GEN_REWRITE_RULE I [prime_ideal]
    (ASSUME `prime_ideal r (q':A->bool)`)))) THEN
  ASM_SIMP_TAC[IN_RING_IDEAL_0; PRIME_IMP_RING_IDEAL] THEN
  ASM SET_TAC[]);;

let KRULL_PRINCIPAL_IDEAL_LOCAL = prove
 (`!r x:A.
        noetherian_ring r /\ local_ring r /\ x IN ring_carrier r /\
        ~ring_unit r x /\
        (!p. prime_ideal r p /\ x IN p ==> maximal_ideal r p)
        ==> finite_krull_dim r /\ krull_dim r <= 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!c n. prime_chain r (c:num->A->bool) n ==> n <= 1`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`c:num->A->bool`; `n:num`] THEN DISCH_TAC THEN
    REWRITE_TAC[ARITH_RULE `n <= 1 <=> ~(2 <= n)`] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `prime_ideal r ((c:num->A->bool)(n - 2)) /\ prime_ideal r (c(n - 1)) /\
      prime_ideal r (c n) /\ c(n - 2) PSUBSET c(n - 1) /\
      c(n - 1) PSUBSET c n`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN
      TRY(FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [prime_chain])
          THEN DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC) THEN
      MATCH_MP_TAC PRIME_CHAIN_PSUBSET THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `n:num`] THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `x:A`; `(c:num->A->bool)(n - 1)`]
      KRULL_PRINCIPAL_IDEAL_LEMMA) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `maximal_ideal r ((c:num->A->bool)(n - 1))` MP_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [maximal_ideal]) THEN
      REWRITE_TAC[] THEN EXISTS_TAC `(c:num->A->bool) n` THEN
      ASM_SIMP_TAC[PRIME_IMP_PROPER_IDEAL];
      DISCH_THEN(MP_TAC o SPEC `(c:num->A->bool)(n - 2)`) THEN
      ASM_MESON_TAC[PSUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN `finite_krull_dim(r:A ring)` ASSUME_TAC THENL
   [REWRITE_TAC[finite_krull_dim] THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[KRULL_DIM_LE]]);;

let KRULL_PRINCIPAL_IDEAL_ALT = prove
 (`!r (x:A) p.
        noetherian_ring r /\ x IN ring_carrier r /\ prime_ideal r p /\
        x IN p /\ (!q. prime_ideal r q /\ x IN q /\ q SUBSET p ==> q = p)
        ==> finite_prime_height r p /\ prime_height r p <= 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A->bool`] PRIME_HEIGHT_LOCALIZATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  MATCH_MP_TAC KRULL_PRINCIPAL_IDEAL_LOCAL THEN
  EXISTS_TAC `ring_fractionate r (ring_carrier r DIFF p) (x:A)` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_NONPRIME) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IDEAL_IMP_SUBSET) THEN
  SUBGOAL_THEN `p INTER (ring_carrier r DIFF p):A->bool = {}` ASSUME_TAC
  THENL [SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[NOETHERIAN_LOCAL_RING_LOCALIZATION;
               RING_FRACTIONATE_IN_CARRIER] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `ring_carrier r DIFF p:A->bool`;
                   `p:A->bool`; `x:A`]
      PRIME_IDEAL_LOCALIZATION_CONTRACTION) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM(MATCH_MP RING_LOCALIZATION_AT_PRIME_NONUNITS
      (ASSUME `prime_ideal r (p:A->bool)`))] THEN
    SIMP_TAC[IN_ELIM_THM];
    X_GEN_TAC `Q:(A#A->bool)->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_carrier r DIFF p:A->bool`;
                   `Q:(A#A->bool)->bool`]
      PRIME_IDEAL_LOCALIZATION_CONTRACTION_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(x:A) IN {x | x IN ring_carrier r /\
                    ring_fractionate r (ring_carrier r DIFF p) x IN Q}`
    MP_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    SPEC_TAC(`{x | x IN ring_carrier r /\
                   ring_fractionate r (ring_carrier r DIFF p) (x:A) IN Q}`,
             `P:A->bool`) THEN
    X_GEN_TAC `P:A->bool` THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `P:A->bool = p` SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IDEAL_IMP_SUBSET o
        check ((=) `prime_ideal r (P:A->bool)` o concl)) THEN
      ASM SET_TAC[];
      ASM_SIMP_TAC[MAXIMAL_IDEAL_LOCALIZATION_AT_PRIME]]]);;

let KRULL_PRINCIPAL_IDEAL = prove
 (`!r (x:A) p.
        noetherian_ring r /\ x IN ring_carrier r /\
        minimal_prime_over r (ideal_generated r {x}) p
        ==> finite_prime_height r p /\ prime_height r p <= 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC KRULL_PRINCIPAL_IDEAL_ALT THEN
  EXISTS_TAC `x:A` THEN
  MP_TAC(ISPECL [`r:A ring`; `x:A`; `p:A->bool`]
    MINIMAL_PRIME_OVER_PRINCIPAL) THEN
  ASM_SIMP_TAC[]);;

let KRULL_PRINCIPAL_IDEAL_DOMAIN = prove
 (`!r (x:A) p.
        integral_domain r /\ noetherian_ring r /\ x IN ring_carrier r /\
        ~(x = ring_0 r) /\ minimal_prime_over r (ideal_generated r {x}) p
        ==> finite_prime_height r p /\ prime_height r p = 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `x:A`; `p:A->bool`] KRULL_PRINCIPAL_IDEAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `prime_ideal r (p:A->bool) /\ x IN p` STRIP_ASSUME_TAC
  THENL [ASM_MESON_TAC[MINIMAL_PRIME_OVER_PRINCIPAL]; ALL_TAC] THEN
  MATCH_MP_TAC(ARITH_RULE `SUC 0 <= n /\ n <= 1 ==> n = 1`) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `(\i. {ring_0 r}):num->A->bool`; `0`;
                 `p:A->bool`] PRIME_CHAIN_EXTEND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[PRIME_CHAIN_0; PRIME_IDEAL_0; PSUBSET; SING_SUBSET] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[IN_RING_IDEAL_0; PRIME_IMP_RING_IDEAL]; ASM SET_TAC[]];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A->bool`] PRIME_HEIGHT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
  EXISTS_TAC `\i. if i <= 0 then (\i. {ring_0 r}) i else (p:A->bool)` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[ARITH_RULE `~(SUC 0 <= 0)`]]);;

(* ------------------------------------------------------------------------- *)
(* Krull's height theorem (Matsumura 13.5, Eisenbud 10.2): a prime minimal   *)
(* over an ideal generated by n elements has height at most n, so in a       *)
(* Noetherian ring every prime has finite height. By induction on n: for q   *)
(* maximal among the primes strictly below p, pick x in s but not in q; then *)
(* p is minimal over q + (x), so for y in s, u * y^k = a + b * x with u      *)
(* outside p and a in q (MINIMAL_PRIME_OVER_POW, Library/ringtheory.ml), and *)
(* q is minimal over the n - 1 elements a, by the principal ideal theorem in *)
(* r/(a).                                                                    *)
(* ------------------------------------------------------------------------- *)

let KRULL_PRINCIPAL_IDEAL_RELATIVE = prove
 (`!r j (x:A) p q q'.
        noetherian_ring r /\ ring_ideal r j /\ x IN ring_carrier r /\
        prime_ideal r p /\ j SUBSET p /\ x IN p /\
        (!q. prime_ideal r q /\ j SUBSET q /\ x IN q /\ q SUBSET p ==> q = p) /\
        prime_ideal r q /\ prime_ideal r q' /\ j SUBSET q' /\
        q' SUBSET q /\ q PSUBSET p
        ==> q' = q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_RING_COSET) THEN
  SUBGOAL_THEN `(j:A->bool) SUBSET q` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `p:A->bool`]
    PRIME_IDEAL_QUOTIENT_RING_IMAGE) THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `q:A->bool`]
    PRIME_IDEAL_QUOTIENT_RING_IMAGE) THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `q':A->bool`]
    PRIME_IDEAL_QUOTIENT_RING_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`quotient_ring r (j:A->bool)`; `ring_coset r j (x:A)`;
                 `IMAGE (ring_coset r (j:A->bool)) p`]
    KRULL_PRINCIPAL_IDEAL_ALT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NOETHERIAN_QUOTIENT_RING; FUN_IN_IMAGE] THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `ring_epimorphism(r,quotient_ring r j) (ring_coset r (j:A->bool))` THEN
      REWRITE_TAC[ring_epimorphism] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `K:(A->bool)->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `quotient_ring r (j:A->bool)`;
                   `ring_coset r (j:A->bool)`; `K:(A->bool)->bool`]
      RING_EPIMORPHISM_IDEAL_CORRESPONDENCE) THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RING_KERNEL_RING_COSET] THEN
    DISCH_THEN(X_CHOOSE_THEN `P:A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `P:A->bool = p` (fun th -> ASM_SMT_TAC[th]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `quotient_ring r (j:A->bool)`;
                     `ring_coset r (j:A->bool)`; `P:A->bool`;
                     `K:(A->bool)->bool`] PRIME_IDEAL_CORRESPONDENCE) THEN
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
      ASM SET_TAC[];
      ASM SET_TAC[]];
    STRIP_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `IMAGE (ring_coset r j) q' PSUBSET IMAGE (ring_coset r (j:A->bool)) q /\
    IMAGE (ring_coset r j) q PSUBSET IMAGE (ring_coset r (j:A->bool)) p`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[PSUBSET] THEN REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC IMAGE_SUBSET THEN ASM SET_TAC[]) THEN
    DISCH_THEN(MP_TAC o AP_TERM
     `\k. {y | y IN ring_carrier r /\ ring_coset r (j:A->bool) y IN k}`) THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `prime_chain (quotient_ring r (j:A->bool))
     (\i. if i = 0 then IMAGE (ring_coset r j) q'
          else if i = 1 then IMAGE (ring_coset r j) q
          else IMAGE (ring_coset r j) p) 2`
  ASSUME_TAC THENL
   [REWRITE_TAC[prime_chain; ARITH_RULE `i <= 2 <=> i = 0 \/ i = 1 \/ i = 2`;
                ARITH_RULE `i < 2 <=> i = 0 \/ i = 1`] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`quotient_ring r (j:A->bool)`;
                 `IMAGE (ring_coset r (j:A->bool)) p`] PRIME_HEIGHT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL
   [`\i. if i = 0 then IMAGE (ring_coset r j) q'
         else if i = 1 then IMAGE (ring_coset r j) q
         else IMAGE (ring_coset r (j:A->bool)) p`; `2`] o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

let KRULL_HEIGHT_STEP = prove
 (`!r s (x:A) p q.
        noetherian_ring r /\ FINITE s /\ s SUBSET ring_carrier r /\
        prime_ideal r p /\ s SUBSET p /\
        (!q. prime_ideal r q /\ s SUBSET q /\ q SUBSET p ==> q = p) /\
        prime_ideal r q /\ q PSUBSET p /\
        ~(?q'. prime_ideal r q' /\ q PSUBSET q' /\ q' PSUBSET p) /\
        x IN s /\ ~(x IN q)
        ==> ?t. FINITE t /\ t SUBSET q /\ CARD t <= CARD(s DELETE x) /\
                !q'. prime_ideal r q' /\ t SUBSET q' /\ q' SUBSET q ==> q' = q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN p /\ x IN ring_carrier r` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(q:A->bool) SUBSET p` ASSUME_TAC THENL
   [ASM_MESON_TAC[PSUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. prime_ideal r P /\
        ring_setadd r q (ideal_generated r {x:A}) SUBSET P /\
        P SUBSET p ==> P = p`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(q:A->bool) SUBSET P /\ (x:A) IN P` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC SUBSET_TRANS THEN
        EXISTS_TAC `ring_setadd r q (ideal_generated r {x:A})` THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_SETADD_SUPERSET_LEFT THEN
        ASM_SIMP_TAC[PRIME_IDEAL_IMP_SUBSET; IN_RING_IDEAL_0;
                     RING_IDEAL_IDEAL_GENERATED];
        MATCH_MP_TAC(SET_RULE
         `!s t. (a:A) IN s /\ s SUBSET t /\ t SUBSET u ==> a IN u`) THEN
        MAP_EVERY EXISTS_TAC
         [`ideal_generated r {x:A}`;
          `ring_setadd r q (ideal_generated r {x:A})`] THEN
        ASM_REWRITE_TAC[IN_IDEAL_GENERATED_SELF] THEN
        MATCH_MP_TAC RING_SETADD_SUPERSET_RIGHT THEN
        ASM_SIMP_TAC[IDEAL_GENERATED_SUBSET; IN_RING_IDEAL_0;
                     PRIME_IMP_RING_IDEAL]];
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~(?q'. prime_ideal r q' /\ q PSUBSET q' /\ q' PSUBSET (p:A->bool))` THEN
    REWRITE_TAC[] THEN EXISTS_TAC `P:A->bool` THEN
    ASM_REWRITE_TAC[PSUBSET] THEN DISCH_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. y IN s
          ==> ?u k a b. u IN ring_carrier r DIFF p /\ a IN q /\
                        b IN ideal_generated r {x} /\
                        ring_mul r u (ring_pow r y k) = ring_add r a b`
  MP_TAC THENL
   [X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_setadd r q (ideal_generated r {x:A})`;
                   `p:A->bool`; `y:A`] MINIMAL_PRIME_OVER_POW) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_THEN
       `!q. prime_ideal r q /\ s SUBSET q /\ q SUBSET p ==> q = (p:A->bool)`
       (K ALL_TAC) THEN
      UNDISCH_THEN
       `!P. prime_ideal r P /\
            ring_setadd r q (ideal_generated r {x:A}) SUBSET P /\
            P SUBSET p ==> P = p`
       (K ALL_TAC) THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_IDEAL_SETADD; PRIME_IMP_RING_IDEAL;
                     RING_IDEAL_IDEAL_GENERATED];
        MATCH_MP_TAC RING_SETADD_SUBSET_IDEAL THEN
        ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN
        MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
        ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; SING_SUBSET];
        UNDISCH_TAC `(s:A->bool) SUBSET p` THEN
        UNDISCH_TAC `(y:A) IN s` THEN SET_TAC[]];
      REWRITE_TAC[ring_setadd; IN_ELIM_THM] THEN MESON_TAC[]];
    GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
    GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A->A` (X_CHOOSE_THEN `k:A->num`
     (X_CHOOSE_THEN `a:A->A` (X_CHOOSE_TAC `b:A->A`))))] THEN
  UNDISCH_THEN
   `!P. prime_ideal r P /\
        ring_setadd r q (ideal_generated r {x:A}) SUBSET P /\
        P SUBSET p ==> P = p`
   (K ALL_TAC) THEN
  EXISTS_TAC `IMAGE (a:A->A) (s DELETE x)` THEN
  SUBGOAL_THEN `IMAGE (a:A->A) (s DELETE x) SUBSET q` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_DELETE] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  UNDISCH_THEN
   `!q. prime_ideal r q /\ s SUBSET q /\ q SUBSET p ==> q = (p:A->bool)`
   (fun minp ->
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_DELETE; CARD_IMAGE_LE] THEN
  X_GEN_TAC `q':A->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC KRULL_PRINCIPAL_IDEAL_RELATIVE THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `ideal_generated r (IMAGE (a:A->A) (s DELETE x))`;
    `x:A`; `p:A->bool`] THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN ASM_MESON_TAC[SUBSET_TRANS];
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MP_TAC(SPEC `P:A->bool` minp)
    THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    ASM_CASES_TAC `y:A = x` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(y:A) IN ring_carrier r` ASSUME_TAC THENL
     [UNDISCH_TAC `(s:A->bool) SUBSET ring_carrier r` THEN
      UNDISCH_TAC `(y:A) IN s` THEN SET_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(y:A) IN s`) o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `b:A->A`)) (concl th))) THEN
    REWRITE_TAC[IN_DIFF] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_mul r ((u:A->A) y) (ring_pow r y (k y)) IN P`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN CONJ_TAC THENL
       [UNDISCH_TAC
         `ideal_generated r (IMAGE (a:A->A) (s DELETE x)) SUBSET P` THEN
        MATCH_MP_TAC(SET_RULE `(z:A) IN t ==> t SUBSET u ==> z IN u`) THEN
        MATCH_MP_TAC(SET_RULE `!s. (z:A) IN s /\ s SUBSET t ==> z IN t`) THEN
        EXISTS_TAC `IMAGE (a:A->A) (s DELETE x)` THEN CONJ_TAC THENL
         [REWRITE_TAC[IN_IMAGE; IN_DELETE] THEN ASM_MESON_TAC[];
          MATCH_MP_TAC IDEAL_GENERATED_SUBSET_CARRIER_SUBSET THEN
          ASM_MESON_TAC[PRIME_IDEAL_IMP_SUBSET; SUBSET_TRANS]];
        UNDISCH_TAC `(b:A->A) y IN ideal_generated r {x}` THEN
        MATCH_MP_TAC(SET_RULE `t SUBSET u ==> (z:A) IN t ==> z IN u`) THEN
        MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
        ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; SING_SUBSET]];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((u:A->A) y IN P)` ASSUME_TAC THENL
     [UNDISCH_TAC `(P:A->bool) SUBSET p` THEN
      UNDISCH_TAC `~((u:A->A) y IN p)` THEN SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`(u:A->A) y`; `ring_pow r (y:A) (k y)`]
     (CONJUNCT2(GEN_REWRITE_RULE I [prime_ideal]
       (ASSUME `prime_ideal r (P:A->bool)`)))) THEN
    ASM_SIMP_TAC[RING_POW; RING_POW_IN_PRIME_IDEAL];
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]]));;

let KRULL_HEIGHT_THEOREM_ALT = prove
 (`!r n s p:A->bool.
        noetherian_ring r /\ FINITE s /\ s SUBSET ring_carrier r /\
        CARD s <= n /\ prime_ideal r p /\ s SUBSET p /\
        (!q. prime_ideal r q /\ s SUBSET q /\ q SUBSET p ==> q = p)
        ==> finite_prime_height r p /\ prime_height r p <= n`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[LE] THEN STRIP_TAC THEN
    SUBGOAL_THEN `s:A->bool = {}` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[CARD_EQ_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[PRIME_HEIGHT_EQ_0] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[EMPTY_SUBSET]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!q. prime_ideal r q /\ q PSUBSET (p:A->bool)
        ==> finite_prime_height r q /\ prime_height r q <= n`
  ASSUME_TAC THENL
   [X_GEN_TAC `q0:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPEC `r:A ring` NOETHERIAN_RING_EQ_MAXIMAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC
     `{q:A->bool | prime_ideal r q /\ q0 SUBSET q /\ q PSUBSET p}`) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN CONJ_TAC THENL
       [EXISTS_TAC `q0:A->bool` THEN ASM_REWRITE_TAC[SUBSET_REFL];
        SIMP_TAC[PRIME_IMP_RING_IDEAL]];
      DISCH_THEN(X_CHOOSE_THEN `q:A->bool` STRIP_ASSUME_TAC)] THEN
    SUBGOAL_THEN `~((s:A->bool) SUBSET q)` MP_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(SPEC `q:A->bool` (ASSUME
       `!q. prime_ideal r q /\ s SUBSET q /\ q SUBSET p ==> q = (p:A->bool)`))
      THEN ANTS_TAC THENL
       [ASM_MESON_TAC[PSUBSET]; ASM_MESON_TAC[PSUBSET_IRREFL]];
      REWRITE_TAC[SUBSET; NOT_FORALL_THM; NOT_IMP] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `x:A`; `p:A->bool`; `q:A->bool`]
      KRULL_HEIGHT_STEP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `q':A->bool` THEN
      STRIP_TAC THEN
      MP_TAC(SPEC `q':A->bool` (ASSUME
       `!j. prime_ideal r j /\ q0 SUBSET j /\ j PSUBSET p
            ==> ~(q PSUBSET (j:A->bool))`)) THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[PSUBSET; SUBSET_TRANS];
      DISCH_THEN(X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC)] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`t:A->bool`; `q:A->bool`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_MESON_TAC[PRIME_IDEAL_IMP_SUBSET; SUBSET_TRANS];
        MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `CARD(s DELETE (x:A))` THEN
        ASM_SIMP_TAC[CARD_DELETE] THEN ASM_ARITH_TAC];
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `q0:A->bool`; `q:A->bool`]
      PRIME_HEIGHT_MONO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c m. prime_chain r c m /\ c m = (p:A->bool) ==> m <= SUC n`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`c:num->A->bool`; `m:num`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `m = 0` THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(c:num->A->bool)(m - 1)`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [prime_chain])
        THEN DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC;
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
        MATCH_MP_TAC PRIME_CHAIN_PSUBSET THEN
        MAP_EVERY EXISTS_TAC [`r:A ring`; `m:num`] THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `(c:num->A->bool)(m - 1)`] PRIME_HEIGHT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [prime_chain]) THEN
      DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC;
      DISCH_THEN(MP_TAC o SPECL [`c:num->A->bool`; `m - 1`] o CONJUNCT1)] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[] THEN MATCH_MP_TAC PRIME_CHAIN_MONO THEN
      EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `finite_prime_height r (p:A->bool)` ASSUME_TAC THENL
   [REWRITE_TAC[finite_prime_height] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[PRIME_HEIGHT_LE]);;

let KRULL_HEIGHT_THEOREM = prove
 (`!r s p:A->bool.
        noetherian_ring r /\ FINITE s /\ s SUBSET ring_carrier r /\
        minimal_prime_over r (ideal_generated r s) p
        ==> finite_prime_height r p /\ prime_height r p <= CARD s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC KRULL_HEIGHT_THEOREM_ALT THEN EXISTS_TAC `s:A->bool` THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `p:A->bool`]
    MINIMAL_PRIME_OVER_GENERATED) THEN
  ASM_SIMP_TAC[LE_REFL]);;

let FINITE_PRIME_HEIGHT_NOETHERIAN = prove
 (`!r p:A->bool.
        noetherian_ring r /\ prime_ideal r p ==> finite_prime_height r p`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `p:A->bool` o
    GEN_REWRITE_RULE I [noetherian_ring]) THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; finitely_generated_ideal] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `p:A->bool`]
    KRULL_HEIGHT_THEOREM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[minimal_prime_over; SUBSET_REFL] THEN
    MESON_TAC[SUBSET_ANTISYM];
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The converse (Matsumura 13.6, Eisenbud 10.5): a prime of height n is      *)
(* minimal over an ideal generated by n of its elements, chosen one at a     *)
(* time by prime avoidance outside the finitely many minimal primes over the *)
(* ideal generated by the previous ones (finite since they are associated    *)
(* primes of r/j: FINITE_MINIMAL_PRIMES_OVER, primary.ml).                   *)
(* ------------------------------------------------------------------------- *)

let KRULL_HEIGHT_THEOREM_CONVERSE = prove
 (`!r p:A->bool.
        noetherian_ring r /\ prime_ideal r p
        ==> ?s. FINITE s /\ s SUBSET p /\ CARD s = prime_height r p /\
                minimal_prime_over r (ideal_generated r s) p`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IDEAL_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `!i. i <= prime_height r p
        ==> ?s. FINITE s /\ s SUBSET p /\ CARD s = i /\
                !P. minimal_prime_over r (ideal_generated r s) P
                    ==> i <= prime_height r (P:A->bool)`
  (MP_TAC o SPEC `prime_height r (p:A->bool)`) THENL
   [INDUCT_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `{}:A->bool` THEN
      REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; CARD_CLAUSES; LE_0];
      DISCH_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(s:A->bool) SUBSET ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSET_TRANS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!P. minimal_prime_over r (ideal_generated r s) P
          ==> ~((p:A->bool) SUBSET P)`
    ASSUME_TAC THENL
     [X_GEN_TAC `P:A->bool` THEN REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `P:A->bool`]
        KRULL_HEIGHT_THEOREM) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `p:A->bool`; `P:A->bool`]
        PRIME_HEIGHT_MONO) THEN
      ANTS_TAC THENL
       [ASM_MESON_TAC[minimal_prime_over]; STRIP_TAC THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~((p:A->bool) SUBSET
        UNIONS {P | minimal_prime_over r (ideal_generated r s) P})`
    MP_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL
       [`r:A ring`; `p:A->bool`;
        `{P:A->bool | minimal_prime_over r (ideal_generated r s) P}`]
        PRIME_AVOIDANCE) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; FINITE_MINIMAL_PRIMES_OVER;
                     RING_IDEAL_IDEAL_GENERATED; IN_ELIM_THM] THEN
        SIMP_TAC[minimal_prime_over];
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]];
      DISCH_THEN(MP_TAC o REWRITE_RULE[SUBSET; NOT_FORALL_THM; NOT_IMP]) THEN
      DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC)] THEN
    SUBGOAL_THEN `~((x:A) IN s)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `ideal_generated r (s:A->bool)`;
                     `p:A->bool`] MINIMAL_PRIME_OVER_EXISTS) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
        ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
        DISCH_THEN(X_CHOOSE_THEN `P:A->bool` STRIP_ASSUME_TAC)] THEN
      UNDISCH_TAC
       `~((x:A) IN UNIONS {P | minimal_prime_over r (ideal_generated r s) P})`
      THEN REWRITE_TAC[IN_UNIONS; IN_ELIM_THM] THEN
      EXISTS_TAC `P:A->bool` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(SET_RULE
       `!s t. (x:A) IN s /\ s SUBSET t /\ t SUBSET u ==> x IN u`) THEN
      MAP_EVERY EXISTS_TAC [`s:A->bool`; `ideal_generated r (s:A->bool)`] THEN
      ASM_SIMP_TAC[IDEAL_GENERATED_SUBSET_CARRIER_SUBSET] THEN
      ASM_MESON_TAC[minimal_prime_over];
      ALL_TAC] THEN
    EXISTS_TAC `(x:A) INSERT s` THEN
    ASM_SIMP_TAC[FINITE_INSERT; CARD_CLAUSES; INSERT_SUBSET] THEN
    X_GEN_TAC `Q:A->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `ideal_generated r (s:A->bool)`; `Q:A->bool`]
      MINIMAL_PRIME_OVER_EXISTS) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_MESON_TAC[minimal_prime_over]; ALL_TAC] THEN
      MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `ideal_generated r ((x:A) INSERT s)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC IDEAL_GENERATED_MONO THEN SET_TAC[];
        ASM_MESON_TAC[minimal_prime_over]];
      DISCH_THEN(X_CHOOSE_THEN `P:A->bool` STRIP_ASSUME_TAC)] THEN
    SUBGOAL_THEN `(x:A) IN Q` ASSUME_TAC THENL
     [MATCH_MP_TAC(SET_RULE
       `!s t. (x:A) IN s /\ s SUBSET t /\ t SUBSET u ==> x IN u`) THEN
      MAP_EVERY EXISTS_TAC
       [`(x:A) INSERT s`; `ideal_generated r ((x:A) INSERT s)`] THEN
      REWRITE_TAC[IN_INSERT] THEN CONJ_TAC THENL
       [MATCH_MP_TAC IDEAL_GENERATED_SUBSET_CARRIER_SUBSET THEN
        REWRITE_TAC[INSERT_SUBSET] THEN ASM_MESON_TAC[SUBSET];
        ASM_MESON_TAC[minimal_prime_over]];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((x:A) IN P)` ASSUME_TAC THENL
     [UNDISCH_TAC
       `~((x:A) IN UNIONS {P | minimal_prime_over r (ideal_generated r s) P})`
      THEN REWRITE_TAC[IN_UNIONS; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `Q:A->bool`]
      PRIME_HEIGHT_STRICT_MONO) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[PSUBSET] THEN REPEAT CONJ_TAC THENL
       [ASM_MESON_TAC[minimal_prime_over];
        ASM_MESON_TAC[minimal_prime_over];
        ASM_MESON_TAC[];
        ASM_MESON_TAC[FINITE_PRIME_HEIGHT_NOETHERIAN; minimal_prime_over]];
      STRIP_TAC] THEN
    MP_TAC(MATCH_MP (ASSUME
     `!P. minimal_prime_over r (ideal_generated r s) P
          ==> i <= prime_height r (P:A->bool)`)
     (ASSUME `minimal_prime_over r (ideal_generated r s) (P:A->bool)`)) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `s:A->bool` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `ideal_generated r (s:A->bool)`; `p:A->bool`]
    MINIMAL_PRIME_OVER_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    DISCH_THEN(X_CHOOSE_THEN `P:A->bool` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `P:A->bool = p` (fun th -> ASM_MESON_TAC[th]) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `p:A->bool`]
    PRIME_HEIGHT_STRICT_MONO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[PSUBSET] THEN
    ASM_MESON_TAC[minimal_prime_over; FINITE_PRIME_HEIGHT_NOETHERIAN];
    STRIP_TAC] THEN
  MP_TAC(MATCH_MP (ASSUME
   `!P. minimal_prime_over r (ideal_generated r s) P
        ==> prime_height r (p:A->bool) <= prime_height r P`)
   (ASSUME `minimal_prime_over r (ideal_generated r s) (P:A->bool)`)) THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Noetherian local rings (Matsumura 13.4 and section 14, Atiyah-Macdonald   *)
(* 11.14): the dimension is finite, at most the number of generators of the  *)
(* maximal ideal m, and equal to the least number of generators of an ideal  *)
(* over which m is minimal (an m-primary ideal). A system of parameters is a *)
(* set of dim r such generators; one exists.                                 *)
(* ------------------------------------------------------------------------- *)

let KRULL_DIM_LOCAL_LE_GENERATORS = prove
 (`!r m s:A->bool.
        noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
        FINITE s /\ s SUBSET ring_carrier r /\
        minimal_prime_over r (ideal_generated r s) m
        ==> finite_krull_dim r /\ krull_dim r <= CARD s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] KRULL_DIM_LOCAL_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  MATCH_MP_TAC KRULL_HEIGHT_THEOREM THEN ASM_REWRITE_TAC[]);;

let KRULL_DIM_LOCAL_LE_GENERATORS_MAXIMAL = prove
 (`!r m s:A->bool.
        noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
        FINITE s /\ s SUBSET ring_carrier r /\ ideal_generated r s = m
        ==> finite_krull_dim r /\ krull_dim r <= CARD s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC KRULL_DIM_LOCAL_LE_GENERATORS THEN
  EXISTS_TAC `m:A->bool` THEN
  ASM_SIMP_TAC[minimal_prime_over; MAXIMAL_IMP_PRIME_IDEAL; SUBSET_REFL] THEN
  MESON_TAC[SUBSET_ANTISYM]);;

let FINITE_KRULL_DIM_NOETHERIAN_LOCAL = prove
 (`!r:A ring. noetherian_ring r /\ local_ring r ==> finite_krull_dim r`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [local_ring]) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:A->bool` (ASSUME_TAC o CONJUNCT1) o
    GEN_REWRITE_RULE I [EXISTS_UNIQUE]) THEN
  FIRST_ASSUM(MP_TAC o SPEC `m:A->bool` o
    GEN_REWRITE_RULE I [noetherian_ring]) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL; PRIME_IMP_RING_IDEAL;
               finitely_generated_ideal] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `s:A->bool`]
    KRULL_DIM_LOCAL_LE_GENERATORS_MAXIMAL) THEN
  ASM_SIMP_TAC[]);;

let KRULL_DIM_LOCAL_LE_MINIMAL_GENERATORS = prove
 (`!r m:A->bool.
        noetherian_ring r /\ local_ring r /\ maximal_ideal r m
        ==> finite_krull_dim r /\
            krull_dim r <=
            minimal n. ?s. FINITE s /\ s SUBSET ring_carrier r /\
                           CARD s = n /\ ideal_generated r s = m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?n s. FINITE s /\ s SUBSET ring_carrier r /\ CARD s = n /\
          ideal_generated r s = (m:A->bool)`
  MP_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `m:A->bool` o
      GEN_REWRITE_RULE I [noetherian_ring]) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL; PRIME_IMP_RING_IDEAL;
                 finitely_generated_ideal] THEN
    MESON_TAC[];
    GEN_REWRITE_TAC LAND_CONV [MINIMAL] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:A->bool` STRIP_ASSUME_TAC)] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check
   ((=) `CARD:(A->bool)->num` o rator o lhand o concl)) THEN
  MATCH_MP_TAC KRULL_DIM_LOCAL_LE_GENERATORS_MAXIMAL THEN
  EXISTS_TAC `m:A->bool` THEN ASM_REWRITE_TAC[]);;

let KRULL_DIM_LOCAL_PRIMARY_GENERATORS = prove
 (`!r m:A->bool.
        noetherian_ring r /\ local_ring r /\ maximal_ideal r m
        ==> krull_dim r =
            minimal n. ?s. FINITE s /\ s SUBSET ring_carrier r /\
                           CARD s = n /\
                           minimal_prime_over r (ideal_generated r s) m`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC MINIMAL_UNIQUE THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] KRULL_HEIGHT_THEOREM_CONVERSE) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `s:A->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[MAXIMAL_IMP_PRIME_IDEAL; PRIME_IDEAL_IMP_SUBSET;
                    SUBSET_TRANS];
      ASM_MESON_TAC[KRULL_DIM_LOCAL_RING]];
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `s:A->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `s:A->bool`]
      KRULL_DIM_LOCAL_LE_GENERATORS) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let system_of_parameters = new_definition
 `system_of_parameters (r:A ring) s <=>
        FINITE s /\ s SUBSET ring_carrier r /\ CARD s = krull_dim r /\
        !m. maximal_ideal r m
            ==> minimal_prime_over r (ideal_generated r s) m`;;

let SYSTEM_OF_PARAMETERS_EXISTS = prove
 (`!r:A ring.
        noetherian_ring r /\ local_ring r ==> ?s. system_of_parameters r s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [local_ring]) THEN
  REWRITE_TAC[EXISTS_UNIQUE] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(fun uth ->
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] KRULL_HEIGHT_THEOREM_CONVERSE) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `s:A->bool` THEN REWRITE_TAC[system_of_parameters] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `m:A->bool` THEN
      ASM_SIMP_TAC[PRIME_IDEAL_IMP_SUBSET; MAXIMAL_IMP_PRIME_IDEAL];
      MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] KRULL_DIM_LOCAL_RING) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `m':A->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `m':A->bool = m` SUBST1_TAC THENL
       [MATCH_MP_TAC uth THEN ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]]]));;

let SYSTEM_OF_PARAMETERS_LOCAL = prove
 (`!r m s:A->bool.
        local_ring r /\ maximal_ideal r m
        ==> (system_of_parameters r s <=>
             FINITE s /\ s SUBSET ring_carrier r /\ CARD s = krull_dim r /\
             minimal_prime_over r (ideal_generated r s) m)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[system_of_parameters] THEN
  SUBGOAL_THEN `!m'. maximal_ideal r m' <=> m' = (m:A->bool)`
   (fun th -> REWRITE_TAC[th; FORALL_UNWIND_THM2]) THEN
  ASM_MESON_TAC[local_ring; EXISTS_UNIQUE]);;

(* ------------------------------------------------------------------------- *)
(* Quotients of a Noetherian local ring by elements of m (Matsumura 14.1):   *)
(* dim(r/(t)) >= dim r - CARD t, lifting a system of parameters of r/(t),    *)
(* with equality when t is part of a system of parameters, by the height     *)
(* theorem in r/(t). KRULL_DIM_QUOTIENT_UNION_GE is the version relative to  *)
(* r/(t), and KRULL_DIM_QUOTIENT_GENERATED_GE is its case t = {}; if m is    *)
(* minimal over (t) then r/(t) has dimension 0.                              *)
(* ------------------------------------------------------------------------- *)

let NOETHERIAN_LOCAL_QUOTIENT_RING = prove
 (`!r m j:A->bool.
        noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
        ring_ideal r j /\ j SUBSET m
        ==> noetherian_ring(quotient_ring r j) /\
            local_ring(quotient_ring r j) /\
            maximal_ideal (quotient_ring r j) (IMAGE (ring_coset r j) m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NOETHERIAN_QUOTIENT_RING] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_PRIME_IDEAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `m:A->bool`]
    PRIME_IDEAL_QUOTIENT_RING_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC LOCAL_RING_EPIMORPHIC_IMAGE THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `ring_coset r (j:A->bool)`] THEN
    ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET; TRIVIAL_QUOTIENT_RING] THEN
    REWRITE_TAC[PROPER_IDEAL] THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_PROPER_IDEAL o
      check ((=) `prime_ideal r (m:A->bool)` o concl)) THEN
    REWRITE_TAC[PROPER_IDEAL] THEN
    UNDISCH_TAC `(j:A->bool) SUBSET m` THEN SET_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `quotient_ring r (j:A->bool)`;
                   `ring_coset r (j:A->bool)`; `m:A->bool`;
                   `IMAGE (ring_coset r (j:A->bool)) m`]
      MAXIMAL_IDEAL_CORRESPONDENCE) THEN
    ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET; PRIME_IMP_RING_IDEAL]]);;

let MINIMAL_PRIME_OVER_QUOTIENT_RING = prove
 (`!r t u p:A->bool.
        t SUBSET ring_carrier r /\ u SUBSET ring_carrier r /\
        prime_ideal r p /\ t SUBSET p
        ==> (minimal_prime_over (quotient_ring r (ideal_generated r t))
              (ideal_generated (quotient_ring r (ideal_generated r t))
                (IMAGE (ring_coset r (ideal_generated r t)) u))
              (IMAGE (ring_coset r (ideal_generated r t)) p) <=>
             minimal_prime_over r (ideal_generated r (t UNION u)) p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `j = ideal_generated r (t:A->bool)` THEN
  SUBGOAL_THEN `ring_ideal r (j:A->bool) /\ j SUBSET p` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "j" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!q:A->bool. ring_ideal r q ==> (j SUBSET q <=> t SUBSET q)`
  (LABEL_TAC "jt") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "j" THEN EQ_TAC THENL
     [ASM_MESON_TAC[IDEAL_GENERATED_SUBSET_CARRIER_SUBSET; SUBSET_TRANS];
      ASM_SIMP_TAC[IDEAL_GENERATED_MINIMAL]];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_RING_COSET) THEN
  SUBGOAL_THEN
   `!q. prime_ideal r q /\ j SUBSET q
        ==> prime_ideal (quotient_ring r j) (IMAGE (ring_coset r j) q) /\
            {x | x IN ring_carrier r /\
                 ring_coset r j x IN IMAGE (ring_coset r j) q} = (q:A->bool)`
  (LABEL_TAC "corr") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC PRIME_IDEAL_QUOTIENT_RING_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ring_coset r j) (u:A->bool) SUBSET
    ring_carrier(quotient_ring r j) /\
    t UNION u SUBSET ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
    UNDISCH_TAC
     `ring_epimorphism(r,quotient_ring r j) (ring_coset r (j:A->bool))` THEN
    REWRITE_TAC[ring_epimorphism] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MINIMAL_PRIME_OVER_GENERATED] THEN
  USE_THEN "corr" (fun th -> MP_TAC(MATCH_MP th
   (CONJ (ASSUME `prime_ideal r (p:A->bool)`)
         (ASSUME `(j:A->bool) SUBSET p`)))) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[UNION_SUBSET] THEN
  SUBGOAL_THEN
   `IMAGE (ring_coset r j) (u:A->bool) SUBSET IMAGE (ring_coset r j) p <=>
    u SUBSET p`
  SUBST1_TAC THENL
   [EQ_TAC THENL [ALL_TAC; SIMP_TAC[IMAGE_SUBSET]] THEN
    UNDISCH_TAC
     `{x | x IN ring_carrier r /\
           ring_coset r j x IN IMAGE (ring_coset r j) p} = (p:A->bool)` THEN
    UNDISCH_TAC `(u:A->bool) SUBSET ring_carrier r` THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `(u:A->bool) SUBSET p` THEN ASM_REWRITE_TAC[] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(j:A->bool) SUBSET q` ASSUME_TAC THENL
     [USE_THEN "jt" (fun th -> MP_TAC(MATCH_MP th (MATCH_MP
        PRIME_IMP_RING_IDEAL (ASSUME `prime_ideal r (q:A->bool)`)))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "corr" (fun th -> MP_TAC(MATCH_MP th
     (CONJ (ASSUME `prime_ideal r (q:A->bool)`)
           (ASSUME `(j:A->bool) SUBSET q`)))) THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `IMAGE (ring_coset r j) (q:A->bool)`) THEN
    ASM_SIMP_TAC[IMAGE_SUBSET] THEN
    DISCH_THEN(MP_TAC o AP_TERM
     `\k. {x | x IN ring_carrier r /\ ring_coset r (j:A->bool) x IN k}`) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `K:(A->bool)->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `quotient_ring r (j:A->bool)`;
                   `ring_coset r (j:A->bool)`; `K:(A->bool)->bool`]
      RING_EPIMORPHISM_IDEAL_CORRESPONDENCE) THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RING_KERNEL_RING_COSET] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `prime_ideal r (q:A->bool)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `quotient_ring r (j:A->bool)`;
                     `ring_coset r (j:A->bool)`; `q:A->bool`;
                     `K:(A->bool)->bool`] PRIME_IDEAL_CORRESPONDENCE) THEN
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `q:A->bool = p` (fun th ->
      UNDISCH_TAC `IMAGE (ring_coset r j) (q:A->bool) = K` THEN
      REWRITE_TAC[th] THEN MESON_TAC[]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[GSYM CONJ_ASSOC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `j:A->bool` THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "j" THEN
      ASM_SIMP_TAC[IDEAL_GENERATED_SUBSET_CARRIER_SUBSET];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC
       `IMAGE (ring_coset r j) (u:A->bool) SUBSET K` THEN
      UNDISCH_TAC
       `{x | x IN ring_carrier r /\ ring_coset r j x IN K} = (q:A->bool)` THEN
      UNDISCH_TAC `(u:A->bool) SUBSET ring_carrier r` THEN SET_TAC[];
      UNDISCH_TAC `K SUBSET IMAGE (ring_coset r j) (p:A->bool)` THEN
      UNDISCH_TAC
       `{x | x IN ring_carrier r /\ ring_coset r j x IN K} = (q:A->bool)` THEN
      UNDISCH_TAC
       `{x | x IN ring_carrier r /\
             ring_coset r j x IN IMAGE (ring_coset r j) p} = (p:A->bool)` THEN
      SET_TAC[]]]);;

let KRULL_DIM_QUOTIENT_UNION_GE = prove
 (`!r m t v:A->bool.
        noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
        FINITE t /\ t SUBSET m /\ FINITE v /\ v SUBSET m
        ==> krull_dim(quotient_ring r (ideal_generated r t)) <=
            CARD v +
            krull_dim(quotient_ring r (ideal_generated r (t UNION v)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_PRIME_IDEAL) THEN
  SUBGOAL_THEN `(t:A->bool) SUBSET ring_carrier r /\ v SUBSET ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IDEAL_IMP_SUBSET; SUBSET_TRANS]; ALL_TAC] THEN
  ABBREV_TAC `w = (t:A->bool) UNION v` THEN
  SUBGOAL_THEN
   `FINITE(w:A->bool) /\ w SUBSET m /\ w SUBSET ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `ideal_generated r (w:A->bool)`]
    NOETHERIAN_LOCAL_QUOTIENT_RING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    STRIP_TAC] THEN
  MP_TAC(ISPEC `quotient_ring r (ideal_generated r (w:A->bool))`
    SYSTEM_OF_PARAMETERS_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s':(A->bool)->bool` MP_TAC) THEN
  MP_TAC(ISPECL [`quotient_ring r (ideal_generated r (w:A->bool))`;
                 `IMAGE (ring_coset r (ideal_generated r w)) (m:A->bool)`;
                 `s':(A->bool)->bool`] SYSTEM_OF_PARAMETERS_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?u:A->bool. FINITE u /\ u SUBSET ring_carrier r /\
        IMAGE (ring_coset r (ideal_generated r w)) u =
        (s':(A->bool)->bool) /\
        CARD u = CARD(IMAGE (ring_coset r (ideal_generated r w)) u)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_coset r (ideal_generated r (w:A->bool))`;
                   `ring_carrier r:A->bool`; `s':(A->bool)->bool`]
      FINITE_SUBSET_IMAGE) THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`; `ideal_generated r (w:A->bool)`]
        RING_EPIMORPHISM_RING_COSET) THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; ring_epimorphism] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `v':A->bool` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL [`ring_coset r (ideal_generated r (w:A->bool))`;
                   `v':A->bool`] IMAGE_INJECTIVE_IMAGE_OF_SUBSET) THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `u:A->bool` THEN
    SUBGOAL_THEN `FINITE(u:A->bool)` ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SUBSET_TRANS];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:A->bool`; `u:A->bool`; `m:A->bool`]
    MINIMAL_PRIME_OVER_QUOTIENT_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `t:A->bool`; `(v:A->bool) UNION u`;
                 `m:A->bool`] MINIMAL_PRIME_OVER_QUOTIENT_RING) THEN
  ASM_REWRITE_TAC[GSYM UNION_ASSOC; UNION_SUBSET] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `ideal_generated r (t:A->bool)`]
    NOETHERIAN_LOCAL_QUOTIENT_RING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`quotient_ring r (ideal_generated r (t:A->bool))`;
    `IMAGE (ring_coset r (ideal_generated r t)) (m:A->bool)`;
    `IMAGE (ring_coset r (ideal_generated r t)) ((v:A->bool) UNION u)`]
   KRULL_DIM_LOCAL_LE_GENERATORS) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_UNION] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `ideal_generated r (t:A->bool)`]
      RING_EPIMORPHISM_RING_COSET) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; ring_epimorphism] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    MATCH_MP_TAC IMAGE_SUBSET THEN ASM_REWRITE_TAC[UNION_SUBSET];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`ring_coset r (ideal_generated r (t:A->bool))`;
                 `(v:A->bool) UNION u`] CARD_IMAGE_LE) THEN
  MP_TAC(ISPECL [`v:A->bool`; `u:A->bool`] CARD_UNION_LE) THEN
  ASM_REWRITE_TAC[FINITE_UNION] THEN ASM_ARITH_TAC);;

let KRULL_DIM_QUOTIENT_MINIMAL_MAXIMAL = prove
 (`!r m t:A->bool.
        noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
        t SUBSET m /\ minimal_prime_over r (ideal_generated r t) m
        ==> krull_dim(quotient_ring r (ideal_generated r t)) = 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_PRIME_IDEAL) THEN
  SUBGOAL_THEN `(t:A->bool) SUBSET ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IDEAL_IMP_SUBSET; SUBSET_TRANS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `ideal_generated r (t:A->bool)`]
    NOETHERIAN_LOCAL_QUOTIENT_RING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `t:A->bool`; `{}:A->bool`; `m:A->bool`]
    MINIMAL_PRIME_OVER_QUOTIENT_RING) THEN
  ASM_REWRITE_TAC[EMPTY_SUBSET; UNION_EMPTY; IMAGE_CLAUSES] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`quotient_ring r (ideal_generated r (t:A->bool))`;
                 `IMAGE (ring_coset r (ideal_generated r t)) (m:A->bool)`;
                 `{}:(A->bool)->bool`] KRULL_DIM_LOCAL_LE_GENERATORS) THEN
  ASM_REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; CARD_CLAUSES] THEN
  STRIP_TAC THEN ASM_ARITH_TAC);;

let KRULL_DIM_QUOTIENT_GENERATED_GE = prove
 (`!r m t:A->bool.
        noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
        FINITE t /\ t SUBSET m
        ==> krull_dim r <=
            CARD t + krull_dim(quotient_ring r (ideal_generated r t))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `{}:A->bool`; `t:A->bool`]
    KRULL_DIM_QUOTIENT_UNION_GE) THEN
  ASM_REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; UNION_EMPTY] THEN
  MP_TAC(MATCH_MP ISOMORPHIC_RING_KRULL_DIM
   (ISPEC `r:A ring` QUOTIENT_RING_ZERO_ISOMORPHIC)) THEN
  SIMP_TAC[IDEAL_GENERATED_EMPTY]);;

let KRULL_DIM_QUOTIENT_PARAMETERS = prove
 (`!r s t:A->bool.
        noetherian_ring r /\ local_ring r /\ system_of_parameters r s /\
        t SUBSET s
        ==> krull_dim(quotient_ring r (ideal_generated r t)) =
            krull_dim r - CARD t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [local_ring]) THEN
  REWRITE_TAC[EXISTS_UNIQUE] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:A->bool` (ASSUME_TAC o CONJUNCT1)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_PRIME_IDEAL) THEN
  UNDISCH_TAC `system_of_parameters r (s:A->bool)` THEN
  ASM_SIMP_TAC[SYSTEM_OF_PARAMETERS_LOCAL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(s:A->bool) SUBSET m` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `ideal_generated r (s:A->bool)` THEN
    ASM_SIMP_TAC[IDEAL_GENERATED_SUBSET_CARRIER_SUBSET] THEN
    ASM_MESON_TAC[minimal_prime_over];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(t:A->bool) /\ t SUBSET ring_carrier r /\ t SUBSET m`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; SUBSET_TRANS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `t:A->bool`]
    KRULL_DIM_QUOTIENT_GENERATED_GE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(ARITH_RULE `d <= c - t /\ c <= t + d ==> d:num = c - t`) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `ideal_generated r (t:A->bool)`]
    NOETHERIAN_LOCAL_QUOTIENT_RING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`quotient_ring r (ideal_generated r (t:A->bool))`;
    `IMAGE (ring_coset r (ideal_generated r t)) (m:A->bool)`;
    `IMAGE (ring_coset r (ideal_generated r t)) ((s:A->bool) DIFF t)`]
   KRULL_DIM_LOCAL_LE_GENERATORS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_DIFF] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `ideal_generated r (t:A->bool)`]
        RING_EPIMORPHISM_RING_COSET) THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; ring_epimorphism] THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
      MATCH_MP_TAC IMAGE_SUBSET THEN
      UNDISCH_TAC `(s:A->bool) SUBSET ring_carrier r` THEN SET_TAC[];
      MP_TAC(ISPECL [`r:A ring`; `t:A->bool`; `(s:A->bool) DIFF t`;
                     `m:A->bool`] MINIMAL_PRIME_OVER_QUOTIENT_RING) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(s:A->bool) SUBSET ring_carrier r` THEN SET_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN `(t:A->bool) UNION (s DIFF t) = s` SUBST1_TAC THENL
       [UNDISCH_TAC `(t:A->bool) SUBSET s` THEN SET_TAC[];
        ASM_REWRITE_TAC[]]];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`ring_coset r (ideal_generated r (t:A->bool))`;
                 `(s:A->bool) DIFF t`] CARD_IMAGE_LE) THEN
  ASM_SIMP_TAC[FINITE_DIFF; CARD_DIFF] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Cutting a Noetherian local ring by one element of m lowers the dimension  *)
(* by at most 1.                                                             *)
(* ------------------------------------------------------------------------- *)

let KRULL_DIM_QUOTIENT_ELEMENT_GE = prove
 (`!r m x:A.
        noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\ x IN m
        ==> krull_dim r <=
            krull_dim(quotient_ring r (ideal_generated r {x})) + 1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `{x:A}`]
    KRULL_DIM_QUOTIENT_GENERATED_GE) THEN
  ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET; CARD_SING] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Power series rings. If p is prime then so is p[[s]], the series with all  *)
(* coefficients in p, since (r/p)[[s]] is a domain; so a chain of primes in  *)
(* r gives one in r[[s]], extended by the series with constant term in a     *)
(* maximal ideal over its top. Hence dim r + 1 <= dim r[[s]] for v IN s, and *)
(* dim r + CARD s <= dim r[[s]] for r Noetherian local and s finite.         *)
(* ------------------------------------------------------------------------- *)

let PRIME_IDEAL_POWSER_COEFFICIENTS = prove
 (`!r (s:V->bool) p:A->bool.
        prime_ideal r p
        ==> prime_ideal (powser_ring r s)
             {f | f IN ring_carrier(powser_ring r s) /\ !m. f m IN p}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_ring r (p:A->bool)`;
                 `ring_coset r (p:A->bool)`; `s:V->bool`]
    RING_HOMOMORPHISM_POWSER_RINGS) THEN
  ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET;
               RING_EPIMORPHISM_IMP_HOMOMORPHISM] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`powser_ring (r:A ring) (s:V->bool)`;
    `powser_ring (quotient_ring r (p:A->bool)) (s:V->bool)`;
    `\f. ring_coset r (p:A->bool) o (f:(V->num)->A)`;
    `{ring_0(powser_ring (quotient_ring r (p:A->bool)) (s:V->bool))}`]
   PRIME_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
  ASM_SIMP_TAC[PRIME_IDEAL_0; INTEGRAL_DOMAIN_POWSER_RING;
               INTEGRAL_DOMAIN_QUOTIENT_RING] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `f:(V->num)->A` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_CASES_TAC `(f:(V->num)->A) IN ring_carrier(powser_ring r s)` THEN
  ASM_REWRITE_TAC[IN_SING] THEN
  SUBGOAL_THEN `!m. (f:(V->num)->A) m IN ring_carrier r` ASSUME_TAC THENL
   [UNDISCH_TAC `(f:(V->num)->A) IN ring_carrier(powser_ring r s)` THEN
    REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[POWSER_RING; poly_0; poly_const; COND_ID] THEN
  GEN_REWRITE_TAC LAND_CONV [FUN_EQ_THM] THEN REWRITE_TAC[o_THM] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL]);;

let PRIME_CHAIN_POWSER_COEFFICIENTS = prove
 (`!r (s:V->bool) (c:num->A->bool) n.
        prime_chain r c n
        ==> prime_chain (powser_ring r s)
             (\i. {f | f IN ring_carrier(powser_ring r s) /\ !m. f m IN c i})
             n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[prime_chain] THEN STRIP_TAC THEN
  CONJ_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THENL
   [MATCH_MP_TAC PRIME_IDEAL_POWSER_COEFFICIENTS THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:num->A->bool) i PSUBSET c(SUC i)` MP_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `prime_ideal r ((c:num->A->bool)(SUC i))` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[PSUBSET_ALT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:A`
    STRIP_ASSUME_TAC)) THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `(c:num->A->bool) i SUBSET c(SUC i)` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  EXISTS_TAC `poly_const r (a:A):(V->num)->A` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; POWSER_CONST; poly_const; NOT_FORALL_THM] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `m:V->num` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_RING_IDEAL_0 THEN ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    EXISTS_TAC `monomial_1:V->num` THEN ASM_REWRITE_TAC[]]);;

let PRIME_CHAIN_POWSER_RING = prove
 (`!r (s:V->bool) v (c:num->A->bool) n.
        v IN s /\ prime_chain r c n
        ==> ?d. prime_chain (powser_ring r s) d (n + 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `prime_ideal r ((c:num->A->bool) n)` ASSUME_TAC THENL
   [ASM_MESON_TAC[prime_chain; LE_REFL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(c:num->A->bool) n`]
    MAXIMAL_SUPERIDEAL_EXISTS) THEN
  ASM_SIMP_TAC[PRIME_IMP_PROPER_IDEAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(monomial_1 = monomial_var (v:V))` ASSUME_TAC THENL
   [REWRITE_TAC[monomial_1; monomial_var; FUN_EQ_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `v:V`) THEN REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`powser_ring (r:A ring) (s:V->bool)`;
    `\i. {f | f IN ring_carrier(powser_ring (r:A ring) (s:V->bool)) /\
              !k. f k IN (c:num->A->bool) i}`;
    `n:num`;
    `{f | f IN ring_carrier(powser_ring (r:A ring) (s:V->bool)) /\
          f monomial_1 IN (m:A->bool)}`] PRIME_CHAIN_EXTEND) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC PRIME_CHAIN_POWSER_COEFFICIENTS THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[PSUBSET_ALT] THEN CONJ_TAC THENL
       [UNDISCH_TAC `(c:num->A->bool) n SUBSET m` THEN SET_TAC[];
        EXISTS_TAC `poly_var r (v:V):(V->num)->A` THEN
        ASM_REWRITE_TAC[IN_ELIM_THM; POWSER_VAR; poly_var] THEN
        REWRITE_TAC[NOT_FORALL_THM] THEN CONJ_TAC THENL
         [MATCH_MP_TAC IN_RING_IDEAL_0 THEN
          ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL; PRIME_IMP_RING_IDEAL];
          EXISTS_TAC `monomial_var (v:V)` THEN REWRITE_TAC[] THEN
          ASM_MESON_TAC[PRIME_IMP_PROPER_IDEAL; PROPER_IDEAL]]];
      MP_TAC(ISPECL
       [`powser_ring (r:A ring) (s:V->bool)`; `r:A ring`;
        `\p:(V->num)->A. poly_evaluate (r:A ring) p (\i:V. ring_0 r)`;
        `m:A->bool`]
        PRIME_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_POWSER_EVALUATE_AT_0;
                   MAXIMAL_IMP_PRIME_IDEAL] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `f:(V->num)->A` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_CASES_TAC `(f:(V->num)->A) IN ring_carrier(powser_ring r s)` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(f:(V->num)->A) IN ring_carrier(powser_ring r s)` THEN
      SIMP_TAC[POWSER_RING; IN_ELIM_THM; POWSER_EVALUATE_AT_0]];
    REWRITE_TAC[GSYM ADD1] THEN SMT_TAC[]]);;

let KRULL_DIM_POWSER_RING_GE = prove
 (`!(r:A ring) (s:V->bool) v.
        ~trivial_ring r /\ v IN s /\ finite_krull_dim(powser_ring r s)
        ==> finite_krull_dim r /\
            krull_dim r + 1 <= krull_dim(powser_ring r s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c n. prime_chain r (c:num->A->bool) n
          ==> n + 1 <= krull_dim(powser_ring (r:A ring) (s:V->bool))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `v:V`; `c:num->A->bool`;
                   `n:num`] PRIME_CHAIN_POWSER_RING) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num->((V->num)->A)->bool`
     (MP_TAC o MATCH_MP (CONJUNCT1(MATCH_MP KRULL_DIM
       (ASSUME `finite_krull_dim(powser_ring (r:A ring) (s:V->bool))`))))) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `finite_krull_dim(r:A ring)` ASSUME_TAC THENL
   [REWRITE_TAC[finite_krull_dim] THEN
    EXISTS_TAC `krull_dim(powser_ring (r:A ring) (s:V->bool))` THEN
    ASM_MESON_TAC[ARITH_RULE `n + 1 <= d ==> n:num <= d`];
    ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP KRULL_DIM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:num->A->bool` o CONJUNCT2) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `c:num->A->bool` THEN
  ASM_REWRITE_TAC[]);;

let KRULL_DIM_POWSER_RING_LOCAL_GE = prove
 (`!r:A ring.
        noetherian_ring r /\ local_ring r
        ==> !s:V->bool. FINITE s
                        ==> krull_dim r + CARD s <= krull_dim(powser_ring r s)`,
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  CONJ_TAC THENL
   [REWRITE_TAC[CARD_CLAUSES; ADD_CLAUSES] THEN
    MP_TAC(ISPECL [`r:A ring`; `powser_ring (r:A ring) ({}:V->bool)`]
      KRULL_DIM_LE_CHAINS) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_KRULL_DIM_NOETHERIAN_LOCAL THEN
        ASM_SIMP_TAC[NOETHERIAN_POWSER_RING; LOCAL_POWSER_RING; FINITE_EMPTY];
        SMT_TAC[PRIME_CHAIN_POWSER_COEFFICIENTS]];
      SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`v:V`; `u:V->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `noetherian_ring(powser_ring (r:A ring) (u:V->bool)) /\
    local_ring(powser_ring r u) /\ ~trivial_ring(powser_ring r u)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NOETHERIAN_POWSER_RING; LOCAL_POWSER_RING;
                 TRIVIAL_POWSER_RING; LOCAL_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `u:V->bool`; `{v:V}`]
    ISOMORPHIC_RING_POWSER_POWSER) THEN
  ASM_REWRITE_TAC[DISJOINT_SING] THEN
  SUBGOAL_THEN `(u:V->bool) UNION {v} = v INSERT u` SUBST1_TAC THENL
   [SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_RING_KRULL_DIM) THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MP_TAC(ISPECL [`powser_ring (r:A ring) (u:V->bool)`; `{v:V}`; `v:V`]
    KRULL_DIM_POWSER_RING_GE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_SING] THEN
    MATCH_MP_TAC FINITE_KRULL_DIM_NOETHERIAN_LOCAL THEN
    ASM_SIMP_TAC[NOETHERIAN_POWSER_RING; LOCAL_POWSER_RING; FINITE_SING];
    ASM_SIMP_TAC[CARD_CLAUSES] THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The upper bound: the kernel of evaluation at 0 on r[[v]] is generated by  *)
(* v, so r[[v]]/(v) is isomorphic to r and dim r[[v]] <= dim r + 1 when r is *)
(* Noetherian local. So dim r[[s]] = dim r + CARD s for finite s (Matsumura  *)
(* 15.4, here for r local).                                                  *)
(* ------------------------------------------------------------------------- *)

let RING_KERNEL_POWSER_EVALUATE_AT_0_SING = prove
 (`!(r:A ring) (v:V).
        ring_kernel (powser_ring r {v},r)
                    (\p. poly_evaluate r p (\i. ring_0 r)) =
        ideal_generated (powser_ring r {v}) {poly_var r v}`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[IDEAL_GENERATED_SING; POWSER_VAR; IN_SING; ring_kernel] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `p:(V->num)->A` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
   [STRIP_TAC THEN
    SUBGOAL_THEN `ring_powerseries r (p:(V->num)->A)` ASSUME_TAC THENL
     [MP_TAC(ASSUME `(p:(V->num)->A) IN ring_carrier(powser_ring r {v})`) THEN
      SIMP_TAC[POWSER_RING; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(p:(V->num)->A) monomial_1 = ring_0 r` ASSUME_TAC THENL
     [UNDISCH_TAC
       `poly_evaluate r (p:(V->num)->A) (\i. ring_0 r) = ring_0 r` THEN
      ASM_SIMP_TAC[POWSER_EVALUATE_AT_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!m. (p:(V->num)->A) m IN ring_carrier r) /\
      (!m. ~monomial {v} m ==> p m = ring_0 r)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ASSUME `(p:(V->num)->A) IN ring_carrier(powser_ring r {v})`) THEN
      REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM];
      ALL_TAC] THEN
    REWRITE_TAC[ring_divides] THEN ASM_REWRITE_TAC[POWSER_VAR; IN_SING] THEN
    SUBGOAL_THEN
     `!m:V->num. monomial {v} (monomial_mul m (monomial_var v))
                 ==> monomial {v} m`
    ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[monomial] THEN
      MATCH_MP_TAC(SET_RULE
       `!t:V->bool. s SUBSET t /\ (FINITE t ==> FINITE s)
            ==> FINITE t /\ t SUBSET u ==> FINITE s /\ s SUBSET u`) THEN
      CONJ_TAC THENL
       [REWRITE_TAC[monomial_vars; monomial_mul; SUBSET; IN_ELIM_THM] THEN
        ARITH_TAC;
        MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
        REWRITE_TAC[monomial_vars; monomial_mul; SUBSET; IN_ELIM_THM] THEN
        ARITH_TAC];
      ALL_TAC] THEN
    EXISTS_TAC `\m:V->num. p(monomial_mul m (monomial_var v)):A` THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      DISCH_TAC] THEN
    SUBGOAL_THEN
     `ring_powerseries r (\m:V->num. p(monomial_mul m (monomial_var v)):A)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(\m:V->num. p(monomial_mul m (monomial_var v)):A) IN
        ring_carrier(powser_ring r {v})` THEN
      SIMP_TAC[POWSER_RING; IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[POWSER_RING; POWSER_VAR_MUL] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:V->num` THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[MONOMIAL_DIV_RMUL] THEN
    ASM_CASES_TAC `monomial {v:V} m` THENL
     [ALL_TAC; ASM_MESON_TAC[]] THEN
    SUBGOAL_THEN `m:V->num = monomial_1` (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[GSYM MONOMIAL_VARS_EQ_EMPTY] THEN
    UNDISCH_TAC `~monomial_divides (monomial_var v) (m:V->num)` THEN
    UNDISCH_TAC `monomial {v:V} m` THEN
    REWRITE_TAC[monomial; MONOMIAL_VAR_DIVIDES] THEN SET_TAC[];
    REWRITE_TAC[ring_divides] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `g:(V->num)->A` STRIP_ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_powerseries r (g:(V->num)->A)` ASSUME_TAC THENL
     [UNDISCH_TAC `(g:(V->num)->A) IN ring_carrier(powser_ring r {v})` THEN
      SIMP_TAC[POWSER_RING; IN_ELIM_THM];
      ALL_TAC] THEN
    UNDISCH_TAC `(p:(V->num)->A) IN ring_carrier(powser_ring r {v})` THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[POWSER_RING; IN_ELIM_THM; POWSER_EVALUATE_AT_0] THEN
    DISCH_TAC THEN ASM_SIMP_TAC[POWSER_VAR_MUL] THEN
    REWRITE_TAC[MONOMIAL_VAR_DIVIDES; MONOMIAL_VARS_1; NOT_IN_EMPTY]]);;

let KRULL_DIM_POWSER_RING_LE_SING = prove
 (`!(r:A ring) (v:V).
        noetherian_ring r /\ local_ring r
        ==> krull_dim(powser_ring r {v}) <= krull_dim r + 1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `noetherian_ring(powser_ring (r:A ring) {v:V}) /\
    local_ring(powser_ring r {v}) /\
    ~trivial_ring r`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NOETHERIAN_POWSER_RING; LOCAL_POWSER_RING; FINITE_SING;
                 LOCAL_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `proper_ideal (powser_ring (r:A ring) {v:V})
      (ideal_generated (powser_ring r {v}) {poly_var r v})`
  MP_TAC THENL
   [SIMP_TAC[PROPER_IDEAL_IDEAL_GENERATED_SING; POWSER_VAR; IN_SING] THEN
    ASM_SIMP_TAC[RING_UNIT_POWSER_RING; POWSER_VAR; IN_SING; poly_var] THEN
    SUBGOAL_THEN `~(monomial_1 = monomial_var (v:V))`
     (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[monomial_1; monomial_var; FUN_EQ_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `v:V`) THEN REWRITE_TAC[] THEN ARITH_TAC;
      ASM_REWRITE_TAC[RING_UNIT_0]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MAXIMAL_SUPERIDEAL_EXISTS) THEN
  DISCH_THEN(X_CHOOSE_THEN `M:((V->num)->A)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`powser_ring (r:A ring) {v:V}`; `M:((V->num)->A)->bool`;
                 `poly_var r (v:V):(V->num)->A`]
    KRULL_DIM_QUOTIENT_ELEMENT_GE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    SIMP_TAC[IN_IDEAL_GENERATED_SELF; POWSER_VAR; IN_SING];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`powser_ring (r:A ring) {v:V}`; `r:A ring`;
    `\p:(V->num)->A. poly_evaluate (r:A ring) p (\i:V. ring_0 r)`]
    FIRST_RING_EPIMORPHISM_THEOREM) THEN
  REWRITE_TAC[RING_EPIMORPHISM_POWSER_EVALUATE_AT_0;
              RING_KERNEL_POWSER_EVALUATE_AT_0_SING] THEN
  DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_RING_KRULL_DIM) THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN ARITH_TAC);;

let KRULL_DIM_POWSER_RING_LOCAL = prove
 (`!r:A ring.
        noetherian_ring r /\ local_ring r
        ==> !s:V->bool. FINITE s
                        ==> krull_dim(powser_ring r s) = krull_dim r + CARD s`,
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  CONJ_TAC THENL
   [REWRITE_TAC[CARD_CLAUSES; ADD_CLAUSES] THEN
    MP_TAC(ISPEC `r:A ring` (CONJUNCT1 ISOMORPHIC_POWSER_RING_TRIVIAL)) THEN
    DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_RING_KRULL_DIM) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`v:V`; `u:V->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `noetherian_ring(powser_ring (r:A ring) (u:V->bool)) /\
    local_ring(powser_ring r u) /\ ~trivial_ring(powser_ring r u)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NOETHERIAN_POWSER_RING; LOCAL_POWSER_RING;
                 TRIVIAL_POWSER_RING; LOCAL_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `u:V->bool`; `{v:V}`]
    ISOMORPHIC_RING_POWSER_POWSER) THEN
  ASM_REWRITE_TAC[DISJOINT_SING] THEN
  SUBGOAL_THEN `(u:V->bool) UNION {v} = v INSERT u` SUBST1_TAC THENL
   [SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_RING_KRULL_DIM) THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  ASM_SIMP_TAC[CARD_CLAUSES] THEN
  MP_TAC(ISPECL [`powser_ring (r:A ring) (u:V->bool)`; `{v:V}`; `v:V`]
    KRULL_DIM_POWSER_RING_GE) THEN
  MP_TAC(ISPECL [`powser_ring (r:A ring) (u:V->bool)`; `v:V`]
    KRULL_DIM_POWSER_RING_LE_SING) THEN
  ASM_REWRITE_TAC[IN_SING] THEN DISCH_TAC THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_KRULL_DIM_NOETHERIAN_LOCAL THEN
    ASM_SIMP_TAC[NOETHERIAN_POWSER_RING; LOCAL_POWSER_RING; FINITE_SING];
    STRIP_TAC THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Polynomial rings: as for power series, p[x] is prime when p is, chains of *)
(* r give chains of r[s] of the same length, and of length one more when v   *)
(* IN s, so dim r + 1 <= dim r[s]. A chain above j gives a chain in r/j, and *)
(* dropping the first term of a chain gives a chain.                         *)
(* ------------------------------------------------------------------------- *)

let PRIME_IDEAL_POLY_COEFFICIENTS = prove
 (`!r (s:V->bool) p:A->bool.
        prime_ideal r p
        ==> prime_ideal (poly_ring r s)
             {f | f IN ring_carrier(poly_ring r s) /\ !m. f m IN p}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_ring r (p:A->bool)`;
                 `ring_coset r (p:A->bool)`; `s:V->bool`]
    RING_HOMOMORPHISM_POLY_RINGS) THEN
  ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET;
               RING_EPIMORPHISM_IMP_HOMOMORPHISM] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`poly_ring (r:A ring) (s:V->bool)`;
    `poly_ring (quotient_ring r (p:A->bool)) (s:V->bool)`;
    `\f. ring_coset r (p:A->bool) o (f:(V->num)->A)`;
    `{ring_0(poly_ring (quotient_ring r (p:A->bool)) (s:V->bool))}`]
   PRIME_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
  ASM_SIMP_TAC[PRIME_IDEAL_0; INTEGRAL_DOMAIN_POLY_RING;
               INTEGRAL_DOMAIN_QUOTIENT_RING] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `f:(V->num)->A` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_CASES_TAC `(f:(V->num)->A) IN ring_carrier(poly_ring r s)` THEN
  ASM_REWRITE_TAC[IN_SING] THEN
  SUBGOAL_THEN `!m. (f:(V->num)->A) m IN ring_carrier r` ASSUME_TAC THENL
   [UNDISCH_TAC `(f:(V->num)->A) IN ring_carrier(poly_ring r s)` THEN
    REWRITE_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[POLY_RING; poly_0; poly_const; COND_ID] THEN
  GEN_REWRITE_TAC LAND_CONV [FUN_EQ_THM] THEN REWRITE_TAC[o_THM] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL]);;

let PRIME_CHAIN_POLY_COEFFICIENTS = prove
 (`!r (s:V->bool) (c:num->A->bool) n.
        prime_chain r c n
        ==> prime_chain (poly_ring r s)
             (\i. {f | f IN ring_carrier(poly_ring r s) /\ !m. f m IN c i})
             n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[prime_chain] THEN STRIP_TAC THEN
  CONJ_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THENL
   [MATCH_MP_TAC PRIME_IDEAL_POLY_COEFFICIENTS THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:num->A->bool) i PSUBSET c(SUC i)` MP_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `prime_ideal r ((c:num->A->bool)(SUC i))` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[PSUBSET_ALT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:A`
    STRIP_ASSUME_TAC)) THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `(c:num->A->bool) i SUBSET c(SUC i)` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  EXISTS_TAC `poly_const r (a:A):(V->num)->A` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; POLY_CONST; poly_const; NOT_FORALL_THM] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `m:V->num` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_RING_IDEAL_0 THEN ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    EXISTS_TAC `monomial_1:V->num` THEN ASM_REWRITE_TAC[]]);;

let PRIME_CHAIN_POLY_RING = prove
 (`!r (s:V->bool) v (c:num->A->bool) n.
        v IN s /\ prime_chain r c n
        ==> ?d. prime_chain (poly_ring r s) d (n + 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `prime_ideal r ((c:num->A->bool) n)` ASSUME_TAC THENL
   [ASM_MESON_TAC[prime_chain; LE_REFL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(c:num->A->bool) n`]
    MAXIMAL_SUPERIDEAL_EXISTS) THEN
  ASM_SIMP_TAC[PRIME_IMP_PROPER_IDEAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(monomial_1 = monomial_var (v:V))` ASSUME_TAC THENL
   [REWRITE_TAC[monomial_1; monomial_var; FUN_EQ_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `v:V`) THEN REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`poly_ring (r:A ring) (s:V->bool)`;
    `\i. {f | f IN ring_carrier(poly_ring (r:A ring) (s:V->bool)) /\
              !k. f k IN (c:num->A->bool) i}`;
    `n:num`;
    `{f | f IN ring_carrier(poly_ring (r:A ring) (s:V->bool)) /\
          f monomial_1 IN (m:A->bool)}`] PRIME_CHAIN_EXTEND) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC PRIME_CHAIN_POLY_COEFFICIENTS THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[PSUBSET_ALT] THEN CONJ_TAC THENL
       [UNDISCH_TAC `(c:num->A->bool) n SUBSET m` THEN SET_TAC[];
        EXISTS_TAC `poly_var r (v:V):(V->num)->A` THEN
        ASM_REWRITE_TAC[IN_ELIM_THM; POLY_VAR; poly_var] THEN
        REWRITE_TAC[NOT_FORALL_THM] THEN CONJ_TAC THENL
         [MATCH_MP_TAC IN_RING_IDEAL_0 THEN
          ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL; PRIME_IMP_RING_IDEAL];
          EXISTS_TAC `monomial_var (v:V)` THEN REWRITE_TAC[] THEN
          ASM_MESON_TAC[PRIME_IMP_PROPER_IDEAL; PROPER_IDEAL]]];
      MP_TAC(ISPECL
       [`poly_ring (r:A ring) (s:V->bool)`; `r:A ring`;
        `\p:(V->num)->A. poly_evaluate (r:A ring) p (\i:V. ring_0 r)`;
        `m:A->bool`]
        PRIME_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EVALUATE; MAXIMAL_IMP_PRIME_IDEAL;
                   SUBSET; FORALL_IN_IMAGE; RING_0] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `f:(V->num)->A` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_CASES_TAC `(f:(V->num)->A) IN ring_carrier(poly_ring r s)` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(f:(V->num)->A) IN ring_carrier(poly_ring r s)` THEN
      DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP POLY_EVALUATE_AT_0 th])];
    REWRITE_TAC[GSYM ADD1] THEN SMT_TAC[]]);;

let KRULL_DIM_POLY_RING_GE = prove
 (`!(r:A ring) (s:V->bool) v.
        ~trivial_ring r /\ v IN s /\ finite_krull_dim(poly_ring r s)
        ==> finite_krull_dim r /\
            krull_dim r + 1 <= krull_dim(poly_ring r s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c n. prime_chain r (c:num->A->bool) n
          ==> n + 1 <= krull_dim(poly_ring (r:A ring) (s:V->bool))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `v:V`; `c:num->A->bool`;
                   `n:num`] PRIME_CHAIN_POLY_RING) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num->((V->num)->A)->bool`
     (MP_TAC o MATCH_MP (CONJUNCT1(MATCH_MP KRULL_DIM
       (ASSUME `finite_krull_dim(poly_ring (r:A ring) (s:V->bool))`))))) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `finite_krull_dim(r:A ring)` ASSUME_TAC THENL
   [REWRITE_TAC[finite_krull_dim] THEN
    EXISTS_TAC `krull_dim(poly_ring (r:A ring) (s:V->bool))` THEN
    ASM_MESON_TAC[ARITH_RULE `n + 1 <= d ==> n:num <= d`];
    ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP KRULL_DIM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:num->A->bool` o CONJUNCT2) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `c:num->A->bool` THEN
  ASM_REWRITE_TAC[]);;

let PRIME_CHAIN_QUOTIENT_RING = prove
 (`!r j (c:num->A->bool) n.
        ring_ideal r j /\ prime_chain r c n /\ j SUBSET c 0
        ==> prime_chain (quotient_ring r j)
             (\i. IMAGE (ring_coset r j) (c i)) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i <= n
        ==> prime_ideal (quotient_ring r j) (IMAGE (ring_coset r j) (c i)) /\
            {x | x IN ring_carrier r /\
                 ring_coset r j x IN IMAGE (ring_coset r j) (c i)} =
            (c:num->A->bool) i`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC PRIME_IDEAL_QUOTIENT_RING_IMAGE THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[prime_chain];
      MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `(c:num->A->bool) 0` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC PRIME_CHAIN_SUBSET THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `n:num`] THEN ASM_REWRITE_TAC[LE_0]];
    ALL_TAC] THEN
  REWRITE_TAC[prime_chain] THEN CONJ_TAC THEN X_GEN_TAC `i:num` THEN
  DISCH_TAC THEN REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(c:num->A->bool) i PSUBSET c(SUC i)` MP_TAC THENL
   [ASM_SMT_TAC[prime_chain]; ALL_TAC] THEN
  REWRITE_TAC[PSUBSET] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC IMAGE_SUBSET THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o AP_TERM
     `\k. {x | x IN ring_carrier r /\ ring_coset r (j:A->bool) x IN k}`) THEN
    ASM_SIMP_TAC[LT_IMP_LE; ARITH_RULE `i < n ==> SUC i <= n`]]);;

let PRIME_CHAIN_SHIFT = prove
 (`!r (c:num->A->bool) n.
        prime_chain r c (SUC n) ==> prime_chain r (\i. c(SUC i)) n`,
  REWRITE_TAC[prime_chain] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* dim k[x_1,...,x_n] = n for a field k (Matsumura 5.6, there through the    *)
(* transcendence degree). For a nonzero prime P of k[x_1,...,x_{n+1}],       *)
(* Nagata's trick (NAGATA_INTEGRAL_ELEMENT in nullstellensatz.ml) makes the  *)
(* quotient integral over a ring generated by n elements, an image of        *)
(* k[x_1,...,x_n], so dim k[x_1,...,x_{n+1}]/P <= n and every chain has      *)
(* length at most n + 1; the lower bound adds one variable at a time.        *)
(* ------------------------------------------------------------------------- *)

let KRULL_DIM_POLY_RING_QUOTIENT_LE = prove
 (`!k:A ring n P.
        field k /\
        finite_krull_dim(poly_ring k (1..n)) /\
        krull_dim(poly_ring k (1..n)) <= n /\
        prime_ideal (poly_ring k (1..SUC n)) P /\
        ~(P SUBSET {ring_0(poly_ring k (1..SUC n))})
        ==> finite_krull_dim(quotient_ring (poly_ring k (1..SUC n)) P) /\
            krull_dim(quotient_ring (poly_ring k (1..SUC n)) P) <= n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN
   `?f. f IN P /\ ~(f = ring_0(poly_ring (k:A ring) (1..SUC n)))`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `f IN ring_carrier(poly_ring (k:A ring) (1..SUC n))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (1..SUC n)`; `P:((num->num)->A)->bool`]
    RING_EPIMORPHISM_RING_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(k,quotient_ring (poly_ring (k:A ring) (1..SUC n)) P)
     (ring_coset (poly_ring k (1..SUC n)) P o poly_const k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `poly_ring (k:A ring) (1..SUC n)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST;
                 RING_EPIMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring (k:A ring) (1..SUC n))
        ==> poly_extend (k,quotient_ring (poly_ring k (1..SUC n)) P)
             (ring_coset (poly_ring k (1..SUC n)) P o poly_const k)
             (ring_coset (poly_ring k (1..SUC n)) P o poly_var k) p =
            ring_coset (poly_ring k (1..SUC n)) P p`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:(num->num)->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `poly_ring (k:A ring) (1..SUC n)`;
      `quotient_ring (poly_ring (k:A ring) (1..SUC n)) P`;
      `poly_const (k:A ring):A->(num->num)->A`; `1..SUC n`;
      `poly_var (k:A ring):num->(num->num)->A`;
      `ring_coset (poly_ring (k:A ring) (1..SUC n)) P`;
      `p:(num->num)->A`] POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST;
                 RING_EPIMORPHISM_IMP_HOMOMORPHISM] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; POLY_VAR] THEN SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    AP_TERM_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `poly_ring (k:A ring) (1..SUC n)`; `1..SUC n`;
      `poly_const (k:A ring):A->(num->num)->A`;
      `poly_var (k:A ring):num->(num->num)->A`;
      `\q:(num->num)->A. q`; `p:(num->num)->A`] POLY_EXTEND_UNIQUE) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; RING_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~trivial_ring(quotient_ring (poly_ring (k:A ring) (1..SUC n)) P) /\
    (!i. i IN 1..SUC n
         ==> (ring_coset (poly_ring k (1..SUC n)) P o poly_var k) i IN
             ring_carrier(quotient_ring (poly_ring k (1..SUC n)) P)) /\
    poly_extend (k,quotient_ring (poly_ring k (1..SUC n)) P)
     (ring_coset (poly_ring k (1..SUC n)) P o poly_const k)
     (ring_coset (poly_ring k (1..SUC n)) P o poly_var k) f =
    ring_0(quotient_ring (poly_ring k (1..SUC n)) P)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TRIVIAL_QUOTIENT_RING; PRIME_IMP_PROPER_IDEAL] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[o_THM] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `poly_ring (k:A ring) (1..SUC n)` THEN
      ASM_SIMP_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM; POLY_VAR];
      ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `quotient_ring (poly_ring (k:A ring) (1..SUC n)) P`;
    `ring_coset (poly_ring (k:A ring) (1..SUC n)) P o poly_const k`;
    `ring_coset (poly_ring (k:A ring) (1..SUC n)) P o poly_var k`;
    `SUC n`; `poly_deg k (f:(num->num)->A) + 1`; `f:(num->num)->A`]
   NAGATA_INTEGRAL_ELEMENT) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= SUC n`] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`m:num->num`; `i:num`] THEN DISCH_TAC THEN
    REWRITE_TAC[ARITH_RULE `a < b + 1 <=> a <= b`] THEN
    SUBGOAL_THEN `ring_polynomial k (f:(num->num)->A)` ASSUME_TAC THENL
     [ASM_MESON_TAC[IN_POLY_RING_CARRIER]; ALL_TAC] THEN
    ASM_CASES_TAC `i IN monomial_vars(m:num->num)` THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `monomial_deg(m:num->num)` THEN
      ASM_SIMP_TAC[MONOMIAL_DEG_LE_POLY_DEG] THEN
      MP_TAC(ISPECL [`m:num->num`; `monomial_deg(m:num->num)`;
                     `monomial_vars(m:num->num)`] NSUM_POS_BOUND) THEN
      REWRITE_TAC[GSYM monomial_deg; LE_REFL] THEN
      ANTS_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
      UNDISCH_TAC `ring_polynomial k (f:(num->num)->A)` THEN
      REWRITE_TAC[ring_polynomial; ring_powerseries; INFINITE] THEN
      ASM_SMT_TAC[];
      FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[monomial_vars; IN_ELIM_THM]) THEN
      ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `e = poly_deg k (f:(num->num)->A) + 1` THEN
  ABBREV_TAC
   `x = ring_coset (poly_ring (k:A ring) (1..SUC n)) P o poly_var k` THEN
  ABBREV_TAC
   `h = ring_coset (poly_ring (k:A ring) (1..SUC n)) P o poly_const k` THEN
  ABBREV_TAC `Q = quotient_ring (poly_ring (k:A ring) (1..SUC n)) P` THEN
  ABBREV_TAC
   `z = \i. ring_sub Q ((x:num->((num->num)->A)->bool) i)
                       (ring_pow Q (x 1) (e EXP (i - 1)))` THEN
  SUBGOAL_THEN
   `IMAGE (z:num->((num->num)->A)->bool) (2..SUC n) =
    IMAGE (\i. z(i + 1)) (1..n)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `2..SUC n = IMAGE (\i. i + 1) (1..n)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM NUMSEG_OFFSET_IMAGE; ADD1] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
      REWRITE_TAC[GSYM IMAGE_o; o_DEF]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. i IN 1..SUC n
        ==> (z:num->((num->num)->A)->bool) i IN ring_carrier Q`
  ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_SUB THEN ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_POW THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_NUMSEG] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_NUMSEG]) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `u = IMAGE (\i. (z:num->((num->num)->A)->bool)(i + 1)) (1..n) UNION
        IMAGE (h:A->((num->num)->A)->bool) (ring_carrier k)` THEN
  SUBGOAL_THEN
   `ring_epimorphism (poly_ring (k:A ring) (1..n),subring_generated Q u)
      (poly_extend (k,Q) h (\i. (z:num->((num->num)->A)->bool)(i + 1)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN
    REWRITE_TAC[ring_epimorphism; RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN] THEN
    SUBGOAL_THEN `!i. i IN 1..n
                      ==> (z:num->((num->num)->A)->bool)(i + 1) IN
                          ring_carrier Q`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_NUMSEG]) THEN REWRITE_TAC[IN_NUMSEG] THEN
      ASM_ARITH_TAC;
      ASM_SIMP_TAC[IMAGE_POLY_EXTEND; RING_HOMOMORPHISM_POLY_EXTEND;
                   SUBSET_REFL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (1..n)`; `subring_generated Q
     (u:(((num->num)->A)->bool)->bool)`;
     `poly_extend (k:A ring,Q) h (\i. (z:num->((num->num)->A)->bool)(i + 1))`]
    KRULL_DIM_EPIMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t a b:((num->num)->A)->bool.
        a IN ring_carrier(subring_generated Q t) /\
        b IN ring_carrier(subring_generated Q t)
        ==> ring_sub Q a b IN ring_carrier(subring_generated Q t)`
  ASSUME_TAC THENL
   [MESON_TAC[RING_SUB; RING_SUB_SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!j. j IN 1..n ==> (z:num->((num->num)->A)->bool)(j + 1) IN u) /\
    (!c. c IN ring_carrier k ==> (h:A->((num->num)->A)->bool) c IN u)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[IN_UNION; IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(1:num) IN 1..SUC n` ASSUME_TAC THENL
   [REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k
        ==> (h:A->((num->num)->A)->bool) c IN ring_carrier Q`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subring_generated Q
     (IMAGE (x:num->((num->num)->A)->bool) (1..SUC n) UNION
      IMAGE (h:A->((num->num)->A)->bool) (ring_carrier k)) =
    subring_generated Q (x 1 INSERT u)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBRINGS_GENERATED_EQ THEN
    REWRITE_TAC[SUBSET; FORALL_IN_INSERT; FORALL_IN_UNION;
                FORALL_IN_IMAGE] THEN
    SUBGOAL_THEN
     `(x:num->((num->num)->A)->bool) 1 IN
      ring_carrier(subring_generated Q (x 1 INSERT u))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN ASM_SIMP_TAC[IN_INSERT];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_CASES_TAC `i = 1` THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `i - 1 IN 1..n /\ i - 1 + 1 IN 1..SUC n`
      STRIP_ASSUME_TAC THENL
       [RULE_ASSUM_TAC(REWRITE_RULE[IN_NUMSEG]) THEN
        REWRITE_TAC[IN_NUMSEG] THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(x:num->((num->num)->A)->bool) i =
        ring_add Q (z((i - 1) + 1)) (ring_pow Q (x 1) (e EXP (i - 1)))`
      SUBST1_TAC THENL
       [SUBGOAL_THEN `i - 1 + 1 = i` SUBST1_TAC THENL
         [RULE_ASSUM_TAC(REWRITE_RULE[IN_NUMSEG]) THEN ASM_ARITH_TAC;
          ALL_TAC] THEN
        EXPAND_TAC "z" THEN REWRITE_TAC[] THEN
        ASM_SIMP_TAC[RING_POW; RING_RULE
         `ring_add r (ring_sub r a b) b = (a:A)`];
        ALL_TAC] THEN
      MATCH_MP_TAC RING_ADD_IN_SUBRING_GENERATED THEN
      ASM_SIMP_TAC[RING_POW_IN_SUBRING_GENERATED] THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
      ASM_SIMP_TAC[IN_INSERT];
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN ASM_SIMP_TAC[IN_INSERT];
      MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
      ASM_SIMP_TAC[IN_UNION; FUN_IN_IMAGE];
      ALL_TAC] THEN
    UNDISCH_TAC
     `IMAGE (\i. (z:num->((num->num)->A)->bool)(i + 1)) (1..n) UNION
      IMAGE (h:A->((num->num)->A)->bool) (ring_carrier k) = u` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[FORALL_IN_UNION; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      EXPAND_TAC "z" THEN REWRITE_TAC[] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN
      SUBGOAL_THEN `i + 1 IN 1..SUC n` ASSUME_TAC THENL
       [RULE_ASSUM_TAC(REWRITE_RULE[IN_NUMSEG]) THEN
        REWRITE_TAC[IN_NUMSEG] THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!j. j IN 1..SUC n
            ==> (x:num->((num->num)->A)->bool) j IN
                ring_carrier(subring_generated Q
                  (IMAGE x (1..SUC n) UNION
                   IMAGE (h:A->((num->num)->A)->bool) (ring_carrier k)))`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
        ASM_SIMP_TAC[IN_UNION; FUN_IN_IMAGE];
        ASM_SIMP_TAC[RING_POW_IN_SUBRING_GENERATED]];
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
      ASM_SIMP_TAC[IN_UNION; FUN_IN_IMAGE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subring_generated Q
     (IMAGE (x:num->((num->num)->A)->bool) (1..SUC n) UNION
      IMAGE (h:A->((num->num)->A)->bool) (ring_carrier k)) = Q`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBRING_GENERATED_EQ] THEN
    MP_TAC(ISPECL [`h:A->((num->num)->A)->bool`; `k:A ring`;
                   `Q:(((num->num)->A)->bool)ring`; `1..SUC n`;
                   `x:num->((num->num)->A)->bool`] IMAGE_POLY_EXTEND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    TRANS_TAC EQ_TRANS
     `IMAGE (ring_coset (poly_ring (k:A ring) (1..SUC n)) P)
            (ring_carrier(poly_ring k (1..SUC n)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IMAGE_EQ THEN
      ASM_SIMP_TAC[];
      UNDISCH_TAC
       `ring_epimorphism (poly_ring (k:A ring) (1..SUC n),Q)
                         (ring_coset (poly_ring k (1..SUC n)) P)` THEN
      SIMP_TAC[ring_epimorphism]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subring_generated Q ((x:num->((num->num)->A)->bool) 1 INSERT u) = Q`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(MESON[]
     `!a b c:(((num->num)->A)->bool)ring. a = b /\ a = c ==> b = c`) THEN
    EXISTS_TAC
     `subring_generated Q
       (IMAGE (x:num->((num->num)->A)->bool) (1..SUC n) UNION
        IMAGE (h:A->((num->num)->A)->bool) (ring_carrier k))` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `integral_extension (subring_generated Q u,Q)
     (I:(((num->num)->A)->bool)->((num->num)->A)->bool)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV o RAND_CONV)
      [SYM th]) THEN
    MATCH_MP_TAC FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION THEN
    MATCH_MP_TAC FINITE_ALGEBRA_ADJOIN_INTEGRAL THEN
    ASM_SIMP_TAC[FINITE_ALGEBRA_EPIMORPHISM; RING_EPIMORPHISM_I];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated Q (u:(((num->num)->A)->bool)->bool)`;
                 `Q:(((num->num)->A)->bool)ring`;
                 `I:(((num->num)->A)->bool)->((num->num)->A)->bool`]
    KRULL_DIM_INTEGRAL_EXTENSION_LE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

let KRULL_DIM_POLY_RING_FIELD_LE = prove
 (`!k:A ring.
        field k
        ==> !n. finite_krull_dim(poly_ring k (1..n)) /\
                krull_dim(poly_ring k (1..n)) <= n`,
  GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [SUBGOAL_THEN `1..0 = {}` SUBST1_TAC THENL
     [REWRITE_TAC[NUMSEG_EMPTY] THEN ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPEC `k:A ring`
     (INST_TYPE [`:num`,`:V`] (CONJUNCT1 ISOMORPHIC_POLY_RING_TRIVIAL))) THEN
    DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_RING_KRULL_DIM) THEN
    ASM_SIMP_TAC[KRULL_DIM_FIELD; LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c r. prime_chain (poly_ring (k:A ring) (1..SUC n)) c r ==> r <= SUC n`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`c:num->((num->num)->A)->bool`; `r:num`] THEN
    DISCH_TAC THEN ASM_CASES_TAC `r = 0` THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
      MATCH_MP (MESON[num_CASES] `~(r = 0) ==> ?m. r = SUC m`)) THEN
    SUBGOAL_THEN
     `prime_ideal (poly_ring (k:A ring) (1..SUC n)) (c(SUC 0)) /\
      (c:num->((num->num)->A)->bool) 0 PSUBSET c(SUC 0) /\
      prime_ideal (poly_ring k (1..SUC n)) (c 0)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[prime_chain;
                    ARITH_RULE `0 < SUC m /\ SUC 0 <= SUC m /\ 0 <= SUC m`];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `n:num`;
                   `(c:num->((num->num)->A)->bool)(SUC 0)`]
      KRULL_DIM_POLY_RING_QUOTIENT_LE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      UNDISCH_TAC
       `(c:num->((num->num)->A)->bool)(SUC 0) SUBSET
        {ring_0(poly_ring (k:A ring) (1..SUC n))}` THEN
      UNDISCH_TAC `(c:num->((num->num)->A)->bool) 0 PSUBSET c(SUC 0)` THEN
      MP_TAC(ISPECL [`poly_ring (k:A ring) (1..SUC n)`;
                     `(c:num->((num->num)->A)->bool) 0`] IN_RING_IDEAL_0) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]; SET_TAC[]];
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`poly_ring (k:A ring) (1..SUC n)`;
                   `(c:num->((num->num)->A)->bool)(SUC 0)`;
                   `\i. (c:num->((num->num)->A)->bool)(SUC i)`; `m:num`]
      PRIME_CHAIN_QUOTIENT_RING) THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; PRIME_CHAIN_SHIFT; SUBSET_REFL] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (CONJUNCT1(MATCH_MP KRULL_DIM
      (ASSUME `finite_krull_dim(quotient_ring (poly_ring (k:A ring) (1..SUC n))
                                (c(SUC 0)))`)))) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `finite_krull_dim(poly_ring (k:A ring) (1..SUC n))`
  ASSUME_TAC THENL
   [REWRITE_TAC[finite_krull_dim] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[KRULL_DIM_LE]);;

let KRULL_DIM_POLY_RING_FIELD = prove
 (`!k:A ring n.
        field k
        ==> finite_krull_dim(poly_ring k (1..n)) /\
            krull_dim(poly_ring k (1..n)) = n`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  INDUCT_TAC THENL
   [MP_TAC(SPEC `0` (MATCH_MP KRULL_DIM_POLY_RING_FIELD_LE
     (ASSUME `field(k:A ring)`))) THEN SIMP_TAC[LE];
    ALL_TAC] THEN
  MP_TAC(SPEC `SUC n` (MATCH_MP KRULL_DIM_POLY_RING_FIELD_LE
     (ASSUME `field(k:A ring)`))) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[GSYM LE_ANTISYM] THEN
  MP_TAC(ISPECL [`k:A ring`; `1..n`; `{SUC n}`] ISOMORPHIC_RING_POLY_POLY) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[DISJOINT_SING; IN_NUMSEG] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(1..n) UNION {SUC n} = 1..SUC n` SUBST1_TAC THENL
   [REWRITE_TAC[NUMSEG_CLAUSES; ARITH_RULE `1 <= SUC n`] THEN SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_RING_KRULL_DIM) THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[GSYM(CONJUNCT2 th)] THEN ASSUME_TAC(CONJUNCT1 th)) THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (1..n)`; `{SUC n}`; `SUC n`]
    KRULL_DIM_POLY_RING_GE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_SING; TRIVIAL_POLY_RING] THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    STRIP_TAC THEN ASM_ARITH_TAC]);;

let KRULL_DIM_POLY_RING_FIELD_FINITE = prove
 (`!(k:A ring) (s:V->bool).
        field k /\ FINITE s
        ==> finite_krull_dim(poly_ring k s) /\
            krull_dim(poly_ring k s) = CARD s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) ({}:num->bool)`; `CARD(s:V->bool)`]
    KRULL_DIM_POLY_RING_FIELD) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPEC `k:A ring`
     (INST_TYPE [`:num`,`:V`] (CONJUNCT1 ISOMORPHIC_POLY_RING_TRIVIAL))) THEN
    DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_RING_FIELDNESS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `{}:num->bool`;
                 `1..CARD(s:V->bool)`; `s:V->bool`]
    ISOMORPHIC_RING_POLY_POLY_GEN) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ISOMORPHIC_RING_REFL] THEN
    ASM_SIMP_TAC[CARD_EQ_CARD; CARD_ADD_C; CARD_ADD_FINITE_EQ; FINITE_EMPTY;
                 FINITE_NUMSEG; CARD_CLAUSES; CARD_NUMSEG_1] THEN
    ARITH_TAC;
    DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_RING_KRULL_DIM) THEN
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Dimension drops of quotients. A regular element of m modulo (t) lowers    *)
(* the dimension of r/(t) by at least 1                                      *)
(* (KRULL_DIM_QUOTIENT_REGULAR_ELEMENT): it lies in no minimal prime over    *)
(* (t) (MINIMAL_PRIME_OVER_REGULAR_ELEMENT, primary.ml), so a chain of       *)
(* primes in r/(a,t) is extended by a minimal prime below its bottom. In     *)
(* general, for ideals j SUBSET k SUBSET m, if a IN k lies in no minimal     *)
(* prime over j then dim r/k + 1 <= dim r/j (KRULL_DIM_QUOTIENT_AVOIDING). A *)
(* proper nonzero ideal of a Noetherian local domain lowers the dimension    *)
(* (KRULL_DIM_QUOTIENT_DOMAIN_LT), so a surjection from such a domain onto a *)
(* nontrivial ring of at least its dimension is an isomorphism               *)
(* (RING_EPIMORPHISM_KRULL_DIM_ISOMORPHISM). And dim r/j <= dim r/k when     *)
(* every prime containing j contains k (KRULL_DIM_QUOTIENT_LE_PRIMES).       *)
(* ------------------------------------------------------------------------- *)

let KRULL_DIM_QUOTIENT_REGULAR_ELEMENT = prove
 (`!r m t (a:A).
        noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
        FINITE t /\ t SUBSET m /\ a IN m /\
        (!y. y IN ring_carrier r /\ ring_mul r a y IN ideal_generated r t
             ==> y IN ideal_generated r t)
        ==> krull_dim(quotient_ring r (ideal_generated r (a INSERT t))) + 1 <=
            krull_dim(quotient_ring r (ideal_generated r t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `(m:A->bool) SUBSET ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `P = ideal_generated r (t:A->bool)` THEN
  ABBREV_TAC `Q = ideal_generated r ((a:A) INSERT t)` THEN
  SUBGOAL_THEN
   `ring_ideal r (P:A->bool) /\ P SUBSET m /\ ring_ideal r (Q:A->bool) /\
    Q SUBSET m /\ P SUBSET Q /\ (a:A) IN Q`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["P"; "Q"] THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM SET_TAC[];
      MATCH_MP_TAC IDEAL_GENERATED_MONO THEN SET_TAC[];
      MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `P:A->bool`]
    NOETHERIAN_LOCAL_QUOTIENT_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `Q:A->bool`]
    NOETHERIAN_LOCAL_QUOTIENT_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `quotient_ring r (Q:A->bool)` KRULL_DIM) THEN
  ASM_SIMP_TAC[FINITE_KRULL_DIM_NOETHERIAN_LOCAL] THEN
  SUBGOAL_THEN `~trivial_ring(quotient_ring r (Q:A->bool))`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[GSYM MAXIMAL_IDEAL_EXISTS] THEN
    EXISTS_TAC `IMAGE (ring_coset r Q) (m:A->bool)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `c':num->(A->bool)->bool` o CONJUNCT2) THEN
  ABBREV_TAC `n = krull_dim(quotient_ring r (Q:A->bool))` THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_ring r (Q:A->bool)`;
                 `ring_coset r (Q:A->bool)`; `c':num->(A->bool)->bool`;
                 `n:num`] PRIME_CHAIN_EPIMORPHIC_PREIMAGE) THEN
  ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET] THEN
  ABBREV_TAC
   `c = \i. {x:A | x IN ring_carrier r /\
                   ring_coset r Q x IN (c':num->(A->bool)->bool) i}` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(Q:A->bool) SUBSET c 0` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier r` ASSUME_TAC THENL
     [UNDISCH_TAC `(x:A) IN Q` THEN SPEC_TAC(`x:A`,`x:A`) THEN
      REWRITE_TAC[GSYM SUBSET] THEN ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET];
      ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `ring_coset r Q (x:A) = ring_0(quotient_ring r Q)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL]; ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_0 THEN
    UNDISCH_TAC `prime_chain (quotient_ring r (Q:A->bool))
                  (c':num->(A->bool)->bool) n` THEN
    REWRITE_TAC[prime_chain] THEN
    DISCH_THEN(MP_TAC o SPEC `0` o CONJUNCT1) THEN
    SIMP_TAC[LE_0; PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `prime_ideal r ((c:num->A->bool) 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `prime_chain r (c:num->A->bool) n` THEN
    REWRITE_TAC[prime_chain] THEN
    DISCH_THEN(MP_TAC o SPEC `0` o CONJUNCT1) THEN REWRITE_TAC[LE_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `(c:num->A->bool) 0`]
    MINIMAL_PRIME_OVER_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(Q:A->bool) SUBSET c 0` THEN
    UNDISCH_TAC `(P:A->bool) SUBSET Q` THEN SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:A->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [minimal_prime_over] o
    check (fun th -> concl th = `minimal_prime_over r P (q:A->bool)`)) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
   [UNDISCH_TAC `(a:A) IN m` THEN
    UNDISCH_TAC `(m:A->bool) SUBSET ring_carrier r` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((a:A) IN q)` ASSUME_TAC THENL
   [MATCH_MP_TAC MINIMAL_PRIME_OVER_REGULAR_ELEMENT THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `P:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(q:A->bool) PSUBSET c 0` ASSUME_TAC THENL
   [UNDISCH_TAC `~((a:A) IN q)` THEN UNDISCH_TAC `(a:A) IN Q` THEN
    UNDISCH_TAC `(Q:A->bool) SUBSET c 0` THEN
    UNDISCH_TAC `(q:A->bool) SUBSET c 0` THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `\i:num. if i = 0 then q else (c:num->A->bool) 0`;
                 `c:num->A->bool`; `1`; `n:num`] PRIME_CHAIN_CONCAT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH_EQ; SUBSET_REFL] THEN
    REWRITE_TAC[prime_chain; ARITH_RULE `i < 1 <=> i = 0`;
                ARITH_RULE `i <= 1 <=> i = 0 \/ i = 1`] THEN
    CONJ_TAC THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ARITH_EQ; NOT_SUC];
    ALL_TAC] THEN
  ABBREV_TAC
   `d = \i. if i <= 1 then (\i. if i = 0 then q else (c:num->A->bool) 0) i
            else c(i - 1)` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `d:num->A->bool`; `1 + n`]
    PRIME_CHAIN_QUOTIENT_RING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "d" THEN REWRITE_TAC[LE_0] THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPEC `quotient_ring r (P:A->bool)` KRULL_DIM) THEN
  ASM_SIMP_TAC[FINITE_KRULL_DIM_NOETHERIAN_LOCAL] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`\i. IMAGE (ring_coset r P) ((d:num->A->bool) i)`; `1 + n`] o
   CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;
let KRULL_DIM_QUOTIENT_AVOIDING = prove
 (`!r m j k (a:A).
        noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
        ring_ideal r j /\ ring_ideal r k /\ j SUBSET k /\ k SUBSET m /\
        a IN k /\ (!q. minimal_prime_over r j q ==> ~(a IN q))
        ==> krull_dim(quotient_ring r k) + 1 <= krull_dim(quotient_ring r j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `(m:A->bool) SUBSET ring_carrier r /\ (j:A->bool) SUBSET m /\
                (a:A) IN m`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `j:A->bool`]
    NOETHERIAN_LOCAL_QUOTIENT_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `k:A->bool`]
    NOETHERIAN_LOCAL_QUOTIENT_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `quotient_ring r (k:A->bool)` KRULL_DIM) THEN
  ASM_SIMP_TAC[FINITE_KRULL_DIM_NOETHERIAN_LOCAL] THEN
  SUBGOAL_THEN `~trivial_ring(quotient_ring r (k:A->bool))`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[GSYM MAXIMAL_IDEAL_EXISTS] THEN
    EXISTS_TAC `IMAGE (ring_coset r k) (m:A->bool)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `c':num->(A->bool)->bool` o CONJUNCT2) THEN
  ABBREV_TAC `n = krull_dim(quotient_ring r (k:A->bool))` THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_ring r (k:A->bool)`;
                 `ring_coset r (k:A->bool)`; `c':num->(A->bool)->bool`;
                 `n:num`] PRIME_CHAIN_EPIMORPHIC_PREIMAGE) THEN
  ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET] THEN
  ABBREV_TAC
   `c = \i. {x:A | x IN ring_carrier r /\
                   ring_coset r k x IN (c':num->(A->bool)->bool) i}` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(k:A->bool) SUBSET c 0` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier r` ASSUME_TAC THENL
     [UNDISCH_TAC `(x:A) IN k` THEN SPEC_TAC(`x:A`,`x:A`) THEN
      REWRITE_TAC[GSYM SUBSET] THEN ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET];
      ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `ring_coset r k (x:A) = ring_0(quotient_ring r k)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL]; ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_0 THEN
    UNDISCH_TAC `prime_chain (quotient_ring r (k:A->bool))
                  (c':num->(A->bool)->bool) n` THEN
    REWRITE_TAC[prime_chain] THEN
    DISCH_THEN(MP_TAC o SPEC `0` o CONJUNCT1) THEN
    SIMP_TAC[LE_0; PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `prime_ideal r ((c:num->A->bool) 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `prime_chain r (c:num->A->bool) n` THEN
    REWRITE_TAC[prime_chain] THEN
    DISCH_THEN(MP_TAC o SPEC `0` o CONJUNCT1) THEN REWRITE_TAC[LE_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `(c:num->A->bool) 0`]
    MINIMAL_PRIME_OVER_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(k:A->bool) SUBSET c 0` THEN
    UNDISCH_TAC `(j:A->bool) SUBSET k` THEN SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:A->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [minimal_prime_over] o
    check (fun th -> concl th = `minimal_prime_over r j (q:A->bool)`)) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
   [UNDISCH_TAC `(a:A) IN m` THEN
    UNDISCH_TAC `(m:A->bool) SUBSET ring_carrier r` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((a:A) IN q)` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(q:A->bool) PSUBSET c 0` ASSUME_TAC THENL
   [UNDISCH_TAC `~((a:A) IN q)` THEN UNDISCH_TAC `(a:A) IN k` THEN
    UNDISCH_TAC `(k:A->bool) SUBSET c 0` THEN
    UNDISCH_TAC `(q:A->bool) SUBSET c 0` THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `\i:num. if i = 0 then q else (c:num->A->bool) 0`;
                 `c:num->A->bool`; `1`; `n:num`] PRIME_CHAIN_CONCAT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH_EQ; SUBSET_REFL] THEN
    REWRITE_TAC[prime_chain; ARITH_RULE `i < 1 <=> i = 0`;
                ARITH_RULE `i <= 1 <=> i = 0 \/ i = 1`] THEN
    CONJ_TAC THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ARITH_EQ; NOT_SUC];
    ALL_TAC] THEN
  ABBREV_TAC
   `d = \i. if i <= 1 then (\i. if i = 0 then q else (c:num->A->bool) 0) i
            else c(i - 1)` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `d:num->A->bool`; `1 + n`]
    PRIME_CHAIN_QUOTIENT_RING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "d" THEN REWRITE_TAC[LE_0] THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPEC `quotient_ring r (j:A->bool)` KRULL_DIM) THEN
  ASM_SIMP_TAC[FINITE_KRULL_DIM_NOETHERIAN_LOCAL] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`\i. IMAGE (ring_coset r j) ((d:num->A->bool) i)`; `1 + n`] o
   CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let KRULL_DIM_QUOTIENT_DOMAIN_LT = prove
 (`!r j:A->bool.
        noetherian_ring r /\ local_ring r /\ integral_domain r /\
        proper_ideal r j /\ ~(j = {ring_0 r})
        ==> krull_dim(quotient_ring r j) + 1 <= krull_dim r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [local_ring] o
    check (fun th -> concl th = `local_ring(r:A ring)`)) THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `m:A->bool`) ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_ideal r (j:A->bool) /\ j SUBSET m` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[proper_ideal]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MAXIMAL_SUPERIDEAL_EXISTS o
      check (fun th -> concl th = `proper_ideal r (j:A->bool)`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `m':A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `m':A->bool = m` (fun th -> ASM_MESON_TAC[th]) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?x:A. x IN j /\ ~(x = ring_0 r)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(j = {ring_0 r:A})` THEN
    UNDISCH_TAC `ring_ideal r (j:A->bool)` THEN
    REWRITE_TAC[EXTENSION; IN_SING] THEN
    MESON_TAC[IN_RING_IDEAL_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `{ring_0 r:A}`; `j:A->bool`; `x:A`]
    KRULL_DIM_QUOTIENT_AVOIDING) THEN
  ASM_REWRITE_TAC[RING_IDEAL_0; SING_SUBSET] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[IN_RING_IDEAL_0]; ALL_TAC] THEN
    X_GEN_TAC `q:A->bool` THEN REWRITE_TAC[minimal_prime_over] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `{ring_0 r:A} = q`
     (fun th -> ASM_REWRITE_TAC[GSYM th; IN_SING]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[PRIME_IDEAL_0; SUBSET_REFL];
    MP_TAC(ISPECL [`quotient_ring r {ring_0 r:A}`; `r:A ring`]
      ISOMORPHIC_RING_KRULL_DIM) THEN
    REWRITE_TAC[QUOTIENT_RING_ZERO_ISOMORPHIC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REWRITE_TAC[]]);;

let RING_EPIMORPHISM_KRULL_DIM_ISOMORPHISM = prove
 (`!r r' (f:A->B).
        noetherian_ring r /\ local_ring r /\ integral_domain r /\
        ring_epimorphism(r,r') f /\ ~trivial_ring r' /\
        krull_dim r <= krull_dim r'
        ==> ring_isomorphism(r,r') f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM RING_MONOMORPHISM_EPIMORPHISM] THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[ring_epimorphism]; ALL_TAC] THEN
  ABBREV_TAC `K = ring_kernel(r,r') (f:A->B)` THEN
  SUBGOAL_THEN `proper_ideal r (K:A->bool)` ASSUME_TAC THENL
   [REWRITE_TAC[PROPER_IDEAL] THEN CONJ_TAC THENL
     [EXPAND_TAC "K" THEN MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN
      ASM_MESON_TAC[ring_epimorphism];
      EXPAND_TAC "K" THEN REWRITE_TAC[ring_kernel; IN_ELIM_THM; RING_1] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1 o
        CONJUNCT1 o GEN_REWRITE_RULE I [ring_epimorphism]) THEN
      DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[TRIVIAL_RING_10]];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `K:A->bool`] KRULL_DIM_QUOTIENT_DOMAIN_LT) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`quotient_ring r (K:A->bool)`; `r':B ring`]
    ISOMORPHIC_RING_KRULL_DIM) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "K" THEN MATCH_MP_TAC FIRST_RING_EPIMORPHISM_THEOREM THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN ASM_ARITH_TAC]);;

let KRULL_DIM_QUOTIENT_LE_PRIMES = prove
 (`!r j k:A->bool.
        ring_ideal r j /\ ring_ideal r k /\
        finite_krull_dim(quotient_ring r k) /\
        (!p. prime_ideal r p /\ j SUBSET p ==> k SUBSET p)
        ==> finite_krull_dim(quotient_ring r j) /\
            krull_dim(quotient_ring r j) <= krull_dim(quotient_ring r k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC KRULL_DIM_LE_CHAINS THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`c:num->(A->bool)->bool`; `d:num`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_ring r (j:A->bool)`;
                 `ring_coset r (j:A->bool)`; `c:num->(A->bool)->bool`;
                 `d:num`] PRIME_CHAIN_EPIMORPHIC_PREIMAGE) THEN
  ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET] THEN DISCH_TAC THEN
  EXISTS_TAC
   `\i:num. IMAGE (ring_coset r k)
      {x:A | x IN ring_carrier r /\
             ring_coset r j x IN (c:num->(A->bool)->bool) i}` THEN
  MATCH_MP_TAC PRIME_CHAIN_QUOTIENT_RING THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `prime_chain r
       (\i:num. {x:A | x IN ring_carrier r /\
                       ring_coset r j x IN (c:num->(A->bool)->bool) i}) d`
    THEN
    REWRITE_TAC[prime_chain] THEN
    DISCH_THEN(MP_TAC o SPEC `0` o CONJUNCT1) THEN REWRITE_TAC[LE_0];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `ring_coset r j (a:A) = ring_0(quotient_ring r j)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL]; ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_0 THEN
    UNDISCH_TAC `prime_chain (quotient_ring r (j:A->bool))
                  (c:num->(A->bool)->bool) d` THEN
    REWRITE_TAC[prime_chain] THEN
    DISCH_THEN(MP_TAC o SPEC `0` o CONJUNCT1) THEN
    SIMP_TAC[LE_0; PRIME_IMP_RING_IDEAL]]);;
