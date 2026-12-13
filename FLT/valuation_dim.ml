(* ========================================================================= *)
(* Valuation subrings of algebraic extensions of Q have Krull dimension at   *)
(* most one. Let k be a field of characteristic 0 that is algebraic over its *)
(* prime subfield (Q-bar, or any algebraic extension of Q), v a valuation    *)
(* subring of k and m the maximal ideal of subring_generated k v. For x IN v *)
(* and y IN m, both nonzero, x divides some power of y in v                  *)
(* (ALGEBRAIC_VALUATION_SUBRING_DIVIDES_POW), so for x nonzero in k and y IN *)
(* m some power of y divided by x is in v                                    *)
(* (ALGEBRAIC_VALUATION_SUBRING_ARCHIMEDEAN); if the image of a prime p is   *)
(* in m, a nonzero power of a nonzero x is a unit of v times a quotient of   *)
(* two powers of the image of p                                              *)
(* (ALGEBRAIC_VALUATION_SUBRING_POW_UNIT_MUL_PRIME_POWER), and the same      *)
(* holds with any nonzero y IN m in place of the image of p                  *)
(* (ALGEBRAIC_VALUATION_SUBRING_POW_UNIT_MUL_POWER); for x nonzero and y IN  *)
(* m some power of y divided by x is in m                                    *)
(* (ALGEBRAIC_VALUATION_SUBRING_ARCHIMEDEAN_LT); if the image of a prime p   *)
(* is in m, every x IN v has x^(p^n) - x IN m for some nonzero n             *)
(* (ALGEBRAIC_VALUATION_SUBRING_RESIDUE_POW_PRIME_POWER: the residue field   *)
(* is a union of finite fields); then every finite field of characteristic p *)
(* maps into the residue field                                               *)
(* (VALUATION_SUBRING_RESIDUE_FINITE_FIELD_HOMOMORPHISM, for any             *)
(* algebraically closed k), and for k of characteristic 0 algebraic over its *)
(* prime field the image of p is nonzero and every x of k times some power   *)
(* of it is in v (ALGEBRAIC_VALUATION_SUBRING_PRIME_POW_DENOMINATOR: k is v  *)
(* localized away from p); the exponent can be chosen uniformly in v: for x  *)
(* nonzero in k there is one B such that p^B * x and p^B * x^-1 are in every *)
(* valuation subring whose maximal ideal contains the image of p             *)
(* (ALGEBRAIC_VALUATION_SUBRING_UNIFORM_PRIME_POW_MUL); for a Noetherian     *)
(* subring s of k inside v and a prime t of s such that an element of s is   *)
(* in m exactly when t divides it, a fraction f of s is in v iff it has a    *)
(* denominator in s not divisible by t                                       *)
(* (VALUATION_SUBRING_MEM_PRIME_DENOMINATOR); v has only finitely many prime *)
(* ideals when its Krull dimension is finite                                 *)
(* (VALUATION_SUBRING_FINITE_PRIME_IDEALS); if v is a DVR, every subring of  *)
(* k containing v is v or all of k (VALUATION_SUBRING_DVR_SUPERSET); an      *)
(* injective ring homomorphism into v whose image is v INTER l for a         *)
(* subfield l of k is an isomorphism onto the valuation subring v INTER l of *)
(* l (VALUATION_SUBRING_SUBFIELD_ISOMORPHISM); the value group of v is       *)
(* Archimedean (for x nonzero and y not in v some x / y^n is in v) exactly   *)
(* when for x nonzero and y IN m some y^n / x is in v                        *)
(* (VALUATION_SUBRING_ARCHIMEDEAN_POW_LE); for k of characteristic 0         *)
(* algebraic over its prime subfield the value group of every valuation      *)
(* subring v of k is Archimedean                                             *)
(* (ALGEBRAIC_VALUATION_SUBRING_VALUE_GROUP_ARCHIMEDEAN); for any valuation  *)
(* subring v of a field k, a ring homomorphism f from a finite r-algebra s   *)
(* to k maps s into v when f agrees on r with a ring homomorphism of r into  *)
(* v (VALUATION_SUBRING_FINITE_ALGEBRA_IMAGE); in a discrete valuation ring  *)
(* r with maximal ideal m, if a is not in m^(k+1) and a * v is in m^n then v *)
(* is in m^(n-k) (DVR_MUL_IN_MAXIMAL_IDEAL_POW_SUB); for valuation subrings  *)
(* a SUBSET s of k with maximal ideals ma and ms, an element x of a is in ma *)
(* iff its residue class in s/ms has no inverse among the residue classes of *)
(* a (VALUATION_SUBRING_RESIDUE_IMAGE_NONUNIT); for a valuation subring v of *)
(* k, a polynomial q over v with unit leading coefficient and x in k not in  *)
(* v, q(x)/x^(deg q) is a unit of v (VALUATION_SUBRING_POLY_EVAL_POW_UNIT);  *)
(* for a valuation subring v of an algebraically closed field k, every       *)
(* nonzero element of the maximal ideal is c1 * m1 and c2 * m2 with c1, c2,  *)
(* m1, m2 in the maximal ideal and c1/c2 not a unit of v                     *)
(* (VALUATION_SUBRING_MAXIMAL_IDEAL_TWO_DIVISORS); for a valuation subring v *)
(* of k, every nonzero polynomial q1 over k is c * q for a nonzero c in k    *)
(* and a polynomial q over v whose reduction modulo the maximal ideal is     *)
(* nonzero (VALUATION_SUBRING_POLY_SCALE_PRIMITIVE); for a Dedekind domain r *)
(* with field of fractions k, every valuation subring of k other than k that *)
(* contains r is the localization of r at a nonzero prime                    *)
(* (DEDEKIND_VALUATION_SUBRING_AT_PRIME); for a number field k, a valuation  *)
(* subring of k whose maximal ideal agrees on the integers with a maximal    *)
(* ideal Q of the ring of integers is the set where the Q-adic valuation is  *)
(* nonnegative, Q a nonzero prime                                            *)
(* (NUMBER_FIELD_VALUATION_SUBRING_HEIGHT_ONE); for a valuation subring v of *)
(* k, a set compact in the valuation topology and not containing 0 takes     *)
(* only finitely many values (VALUATION_SUBRING_COMPACT_FINITE_VALUES); for  *)
(* k algebraic over its prime field of characteristic 0, a prime q = w^ek *  *)
(* e with e a unit of v and a, b in m with a * b a unit times w^n, some      *)
(* power a^r is a unit times w^p with 1 <= p < r * n                         *)
(* (ALGEBRAIC_VALUATION_SUBRING_POW_UNIT_MUL_POWER_OF_MUL); for a field      *)
(* extension h: k -> l and a valuation subring w of l lying over v, every    *)
(* nonzero x of k gives a nonzero y of l with y / h x in w                   *)
(* (VALUATION_SUBRING_EXTENSION_EXISTS_NONZERO_VALUE_LE, the completion      *)
(* abstracted as any such extension); a prime ideal of v other than m is {0} *)
(* (ALGEBRAIC_VALUATION_SUBRING_PRIME_IDEAL); a ring homomorphism from v to  *)
(* a field of prime characteristic is zero on m                              *)
(* (ALGEBRAIC_VALUATION_SUBRING_HOMOMORPHISM_MAXIMAL), and it is zero at c   *)
(* IN v exactly when c IN m                                                  *)
(* (ALGEBRAIC_VALUATION_SUBRING_HOMOMORPHISM_EQ_ZERO); and v has finite      *)
(* Krull dimension at most 1 (ALGEBRAIC_VALUATION_SUBRING_KRULL_DIM). Two    *)
(* basic facts come first: every ring_of_num k n lies in v                   *)
(* (IN_VALUATION_SUBRING_NUM), and an algebraically closed k of              *)
(* characteristic 0 that is algebraic over its prime subfield is Galois over *)
(* it (ALGEBRAIC_CLOSURE_CHAR_0_GALOIS).                                     *)
(*                                                                           *)
(* No lying-over hypothesis is needed here: the residue characteristic is 0  *)
(* or a prime p with ring_of_int k n IN m <=> &p divides n                   *)
(* (VALUATION_SUBRING_RESIDUE_CHAR_CASES), and if it is 0 then v =           *)
(* ring_carrier k (ALGEBRAIC_VALUATION_SUBRING_EQ_CARRIER), so that m = {0}. *)
(*                                                                           *)
(* Routes. Over a prime p, ALGEBRAIC_VALUATION_SUBRING_RANK_ONE of           *)
(* ANT/valuation_rank_one.ml gives a real valuation w with unit ball v. For  *)
(* y IN m nonzero w(y) > 0, so w(x) < n w(y) for some n (REAL_ARCH), and     *)
(* then y^n * inv(x) IN v. So a nonzero x in a prime q puts every y IN m     *)
(* into q (RING_POW_IN_PRIME_IDEAL), and q = m; a chain of primes then takes *)
(* at most the two values {0} and m. Over 0, every nonzero integer is a unit *)
(* of v, so the prime subfield lies in v                                     *)
(* (PRIME_SUBFIELD_COMMON_DENOMINATOR), and v = ring_carrier k by            *)
(* VALUATION_SUBRING_ALGEBRAIC_EQ_CARRIER of FLT/valuationext.ml.            *)
(*                                                                           *)
(* Uses: ANT/valuation_rank_one.ml, ANT/valuation_residue.ml                 *)
(* (VALUATION_SUBRING_RING_OF_INTEGERS), ANT/numfield.ml                     *)
(* (NUMBER_FIELD_INTEGRAL_MULTIPLE), ANT/relative_split.ml                   *)
(* (RING_OF_INTEGERS_SUBFIELD_GENERATED), ANT/valuation_ring.ml              *)
(* (VALUATION_RING_IDEALS_TOTALLY_ORDERED,                                   *)
(* VALUATION_SUBRING_INV_MAXIMAL_IDEAL, VALUATION_SUBRING_SUBFIELD),         *)
(* ANT/dedekind_struct.ml (DVR, DVR_IDEAL_MAXIMAL_POW), ANT/ideal_arith.ml   *)
(* (RING_POW_IN_IDEAL_POW), Algebra/dimension.ml (prime_chain,               *)
(* finite_krull_dim, krull_dim), Library/fieldtheory.ml (subfield_of,        *)
(* subfield_generated), Library/galois.ml (galois_extension),                *)
(* Library/finite_fields.ml (FINITE_FIELD_ELEMENT_POW,                       *)
(* FINITE_FIELD_CARD_CHAR_POWER, FINITE_FIELD_HOMOMORPHISM_EXISTS),          *)
(* Library/prime.ml (INDEX_DECOMPOSITION_PRIME), Library/ringtheory.ml       *)
(* (ACCP_RING_PROPER_DIVISOR_INDUCT, RING_DIVIDES_WF) and                    *)
(* FLT/valuationext.ml.                                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 32 theorems of this file are kept.   *)

needs "ANT/valuation_rank_one.ml";;
needs "Algebra/dimension.ml";;
needs "Library/finite_fields.ml";;
needs "FLT/valuationext.ml";;

(* ------------------------------------------------------------------------- *)
(* The residue characteristic.                                               *)
(* ------------------------------------------------------------------------- *)

(* Q-bar is Galois over Q.                                                   *)
let ALGEBRAIC_CLOSURE_CHAR_0_GALOIS = prove
 (`!k:A ring.
        ring_char k = 0 /\ algebraically_closed_field k /\
        algebraic_extension(subfield_generated k {},k) I
        ==> galois_extension(subfield_generated k {},k) I`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[galois_extension] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
    ASM_REWRITE_TAC[RING_CHAR_SUBFIELD_GENERATED]]);;

(* If m contains no nonzero integer, the prime subfield lies in v and an     *)
(* algebraic k has no proper valuation subring above it.                     *)
let ALGEBRAIC_VALUATION_SUBRING_EQ_CARRIER = prove
 (`!(k:A ring) v m.
        algebraic_extension(subfield_generated k {},k) I /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> n = &0)
        ==> v = ring_carrier k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  MATCH_MP_TAC VALUATION_SUBRING_ALGEBRAIC_EQ_CARRIER THEN
  MAP_EVERY EXISTS_TAC [`I:A->A`; `subfield_generated (k:A ring) {}`] THEN
  ASM_REWRITE_TAC[I_THM] THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `{c:A}`; `\x:A. x`]
    PRIME_SUBFIELD_COMMON_DENOMINATOR) THEN
  ASM_REWRITE_TAC[FINITE_SING; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_TAC `e:int`))) THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `a = ring_of_int k d:A` THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k /\ ~(a IN m)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN ASM_REWRITE_TAC[RING_OF_INT]; ALL_TAC] THEN
  SUBGOAL_THEN `~(a:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~(ring_0 k:A IN m)` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`]
      IN_RING_IDEAL_0) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k (a:A) IN v` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `ring_inv k a:A`]
      VALUATION_SUBRING_INV_MAXIMAL_IDEAL) THEN
    ASM_SIMP_TAC[RING_INV; RING_INV_INV; FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN `c = ring_mul k (ring_inv k a) (ring_of_int k e:A)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `ring_of_int k e:A`)) THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV; RING_MUL_LID];
    ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_INT]]);;


(* ------------------------------------------------------------------------- *)
(* Divisibility and the prime ideals.                                        *)
(* ------------------------------------------------------------------------- *)

let ALGEBRAIC_VALUATION_SUBRING_DIVIDES_POW = prove
 (`!(k:A ring) v m x y.
        ring_char k = 0 /\
        algebraic_extension(subfield_generated k {},k) I /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        x IN v /\ ~(x = ring_0 k) /\ y IN m /\ ~(y = ring_0 k)
        ==> ?n. ring_divides (subring_generated k v) x (ring_pow k y n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `(y:A) IN v /\ ~(ring_inv k y IN v)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(y:A) IN m` THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (y:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_RESIDUE_CHAR_CASES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (CONJUNCTS_THEN2 DISJ_CASES_TAC
    ASSUME_TAC)) THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      ALGEBRAIC_VALUATION_SUBRING_EQ_CARRIER) THEN
    ASM_REWRITE_TAC[INTEGER_RULE `!x:int. &0 divides x <=> x = &0`] THEN
    DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[RING_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    ALGEBRAIC_VALUATION_SUBRING_RANK_ONE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A->real` (CONJUNCTS_THEN2 (LABEL_TAC "mul")
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "ball")
      (K ALL_TAC))))) THEN
  SUBGOAL_THEN `(w:A->real)(ring_1 k) = &0` ASSUME_TAC THENL
   [USE_THEN "mul" (MP_TAC o SPECL [`ring_1 k:A`; `ring_1 k:A`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_1 k:A`] RING_MUL_LID) THEN
    REWRITE_TAC[RING_1] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:A. z IN ring_carrier k /\ ~(z = ring_0 k)
          ==> (w:A->real)(ring_inv k z) = --(w z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "mul" (MP_TAC o SPECL [`z:A`; `ring_inv k z:A`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `z:A`] FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. (w:A->real)(ring_pow k y n) = &n * w y` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[ring_pow; REAL_MUL_LZERO] THEN
    USE_THEN "mul" (MP_TAC o SPECL [`y:A`; `ring_pow k y n:A`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (w:A->real) y` ASSUME_TAC THENL
   [USE_THEN "ball" (MP_TAC o SPEC `ring_inv k y:A`) THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `(w:A->real) x` o MATCH_MP REAL_ARCH) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ring_divides; CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[SUBRING_GENERATED] THEN ASM_SIMP_TAC[IN_SUBRING_POW] THEN
  EXISTS_TAC `ring_mul k (ring_inv k x) (ring_pow k y n):A` THEN
  SUBGOAL_THEN `~(ring_pow k y n:A = ring_0 k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_POW_EQ_0]; ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "ball" (fun th -> W(MP_TAC o PART_MATCH (lhand o rand) th o
      snd)) THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; RING_INV; FIELD_MUL_EQ_0;
                 FIELD_INV_EQ_0] THEN
    UNDISCH_TAC `(w:A->real) x < &n * w y` THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW; RING_INV; FIELD_MUL_RINV;
                 RING_MUL_LID]]);;

let ALGEBRAIC_VALUATION_SUBRING_ARCHIMEDEAN = prove
 (`!(k:A ring) v m x y.
        ring_char k = 0 /\
        algebraic_extension(subfield_generated k {},k) I /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        x IN ring_carrier k /\ ~(x = ring_0 k) /\ y IN m
        ==> ?n. ring_div k (ring_pow k y n) x IN v`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `!z:A. z IN m ==> z IN v` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!z:A. z IN v ==> z IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET; subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN `(y:A) IN v /\ y IN ring_carrier k` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `y = ring_0(k:A ring)` THENL
   [EXISTS_TAC `1` THEN ASM_SIMP_TAC[RING_POW_1; ring_div; RING_MUL_LZERO;
                                      RING_INV];
    ALL_TAC] THEN
  ASM_CASES_TAC `(x:A) IN v` THENL
   [ALL_TAC;
    EXISTS_TAC `0` THEN
    ASM_SIMP_TAC[ring_pow; ring_div; RING_MUL_LID; RING_INV] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `x:A` o last o CONJUNCTS) THEN
    ASM_SIMP_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `x:A`; `y:A`]
    ALGEBRAIC_VALUATION_SUBRING_DIVIDES_POW) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `n:num` THEN
  ASM_SIMP_TAC[ring_divides; CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[SUBRING_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[ring_div] THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`] FIELD_MUL_LINV) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`; `w:A`; `ring_inv k (x:A)`]
   (RING_RULE `!r a b c:A. ring_mul r c a = ring_1 r
                           ==> ring_mul r (ring_mul r a b) c = b`)) THEN
  ASM_SIMP_TAC[RING_INV]);;

let ALGEBRAIC_VALUATION_SUBRING_PRIME_IDEAL = prove
 (`!(k:A ring) v m q.
        ring_char k = 0 /\
        algebraic_extension(subfield_generated k {},k) I /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        prime_ideal (subring_generated k v) q /\ ~(q = m)
        ==> q = {ring_0 k}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_PROPER_IDEAL) THEN
  ASM_SIMP_TAC[PROPER_IDEAL; SUBRING_GENERATED] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(q:A->bool) SUBSET v` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_0 k IN (q:A->bool)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP IN_RING_IDEAL_0) THEN
    REWRITE_TAC[SUBRING_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `(q:A->bool) SUBSET m` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `x:A = ring_0 k` THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `~(ring_1 k IN (q:A->bool))` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_1 k = ring_mul k x (ring_inv k x):A` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_MUL_RINV THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[subring_of];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `q:A->bool`;
                   `x:A`; `ring_inv k x:A`] IN_RING_IDEAL_RMUL) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[SUBRING_GENERATED] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:A` THEN
  REWRITE_TAC[IN_SING; NOT_IN_EMPTY] THEN EQ_TAC THENL
   [DISCH_TAC; DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `x:A = ring_0 k` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(q:A->bool = m)` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[SUBSET] THEN
  X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  ASM_CASES_TAC `y:A = ring_0 k` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `x:A`; `y:A`]
    ALGEBRAIC_VALUATION_SUBRING_DIVIDES_POW) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ring_divides] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[SUBRING_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o
    CONJUNCT2 o CONJUNCT2)) THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `q:A->bool`; `y:A`;
                 `n:num`] RING_POW_IN_PRIME_IDEAL) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               RING_POW_SUBRING_GENERATED] THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `q:A->bool`;
                 `x:A`; `z:A`] IN_RING_IDEAL_RMUL) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[SUBRING_GENERATED] THEN ASM_SIMP_TAC[]);;

let ALGEBRAIC_VALUATION_SUBRING_HOMOMORPHISM_MAXIMAL = prove
 (`!(k:A ring) (l:B ring) v m f p x.
        ring_char k = 0 /\
        algebraic_extension(subfield_generated k {},k) I /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        field l /\ prime p /\ ring_char l = p /\
        ring_homomorphism(subring_generated k v,l) f /\ x IN m
        ==> f x = ring_0 l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `l:B ring`; `f:A->B`]
    PRIME_IDEAL_RING_KERNEL) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN DISCH_TAC THEN
  ASM_CASES_TAC `ring_kernel(subring_generated k v,l) (f:A->B) = m` THENL
   [UNDISCH_TAC `(x:A) IN m` THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    SIMP_TAC[ring_kernel; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `ring_kernel(subring_generated k v,l) (f:A->B)`]
    ALGEBRAIC_VALUATION_SUBRING_PRIME_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[EXTENSION; ring_kernel; IN_ELIM_THM; IN_SING; NOT_IN_EMPTY] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_of_num k p:A`) THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `l:B ring`; `f:A->B`]
    RING_HOMOMORPHISM_RING_OF_NUM) THEN
  ASM_REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_REFL; DIVIDES_ZERO] THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
  MESON_TAC[RING_OF_NUM; RING_OF_NUM_SUBRING_GENERATED]);;


let ALGEBRAIC_VALUATION_SUBRING_HOMOMORPHISM_EQ_ZERO = prove
 (`!(k:A ring) (l:B ring) v m f p c.
        ring_char k = 0 /\
        algebraic_extension(subfield_generated k {},k) I /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        field l /\ prime p /\ ring_char l = p /\
        ring_homomorphism(subring_generated k v,l) f /\ c IN v
        ==> (f c = ring_0 l <=> c IN m)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN
    MATCH_MP_TAC ALGEBRAIC_VALUATION_SUBRING_HOMOMORPHISM_MAXIMAL THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`] THEN
    ASM_REWRITE_TAC[]] THEN
  DISCH_TAC THEN ASM_CASES_TAC `(c:A) IN m` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `!z:A. z IN v ==> z IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET; subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN `~(c = ring_0(k:A ring)) /\ ring_inv k c IN v`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:A->B)(ring_1 k) = ring_1 l /\
    (!a b. a IN v /\ b IN v ==> f(ring_mul k a b) = ring_mul l (f a) (f b)) /\
    (!a. a IN v ==> f a IN ring_carrier l)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(subring_generated k v,l) (f:A->B)` THEN
    ASM_SIMP_TAC[ring_homomorphism; CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[SUBRING_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A`] FIELD_MUL_RINV) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `(f:A->B)(ring_mul k c (ring_inv k c)) = ring_mul l (f c) (f(ring_inv k c))`
  MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_LZERO; FIELD_NONTRIVIAL]);;
