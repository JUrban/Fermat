(* ========================================================================= *)
(* Levels of units in a discrete valuation ring of residue characteristic p: *)
(* the p-th power map on the filtration by principal units.                  *)
(*                                                                           *)
(* Let r be a discrete valuation ring with maximal ideal m, U l =            *)
(* principal_units r m l the units congruent to 1 modulo m^l                 *)
(* (FLT/localfield_units.ml), p a prime number and e its valuation:          *)
(* (p) = m^e, i.e. p = u t^e for a unit u and a uniformizer t. A unit has    *)
(* exact level l when it lies in U l and not in U (l + 1). The number        *)
(* p e/(p - 1) is the top: the conditions "below the top" are written        *)
(* (p - 1) * l < p * e, so that p - 1 need not divide e.                     *)
(*                                                                           *)
(*  - Uniformizers: m = (t), m^k = (t^k), (u t^e) = m^e, and the elements    *)
(*    of exact valuation k are the unit multiples of t^k                     *)
(*    (DVR_MAXIMAL_IDEAL_UNIFORMIZER, DVR_IN_IDEAL_POW_UNIFORMIZER,          *)
(*    DVR_IDEAL_GENERATED_EQ_IDEAL_POW, DVR_IDEAL_POW_EXACT_UNIFORMIZER);    *)
(*    exact valuations add under products and are kept by adding an element  *)
(*    of higher valuation (DVR_IDEAL_POW_EXACT_MUL, _POW,                    *)
(*    IDEAL_POW_EXACT_ADD); the units of level k and of exact level k        *)
(*    (PRINCIPAL_UNITS_UNIFORMIZER, PRINCIPAL_UNITS_EXACT_UNIFORMIZER).      *)
(*  - The p-th power on the levels. x^p - 1 = (x - 1)^p + p (x - 1) (1 +     *)
(*    (x - 1) g) (RING_PRIME_POW_SUB_ONE), so U n goes to U (min(p n,        *)
(*    n + e)) (PRINCIPAL_UNITS_PRIME_POW, in any ring). For n below          *)
(*    e/(p - 1) the exact level n goes to the exact level p n, above it to   *)
(*    the exact level n + e (PRINCIPAL_UNITS_PRIME_POW_LOW, _HIGH). Hence    *)
(*    the exact level of a p-th power is a multiple of p or lies above the   *)
(*    top (PRINCIPAL_UNITS_PRIME_POW_LEVEL): a unit of exact level l prime   *)
(*    to p, l at most the top, is no p-th power                              *)
(*    (PRINCIPAL_UNITS_NOT_PRIME_POW), and U l meets the product of          *)
(*    U (l + 1) and the p-th powers only in U (l + 1)                        *)
(*    (PRINCIPAL_UNITS_PRIME_POW_COSET): the piece U l / U (l + 1) embeds    *)
(*    in the units modulo p-th powers and U (l + 1).                         *)
(*  - p-th roots level by level, from (1 + b t^n)^p = 1 + b^p t^(n p) +      *)
(*    u b t^(e + n) + (higher terms) (PRINCIPAL_UNITS_PRIME_POW_EXPANSION).  *)
(*    Below e/(p - 1), for a perfect residue field, U (p n) lies in the      *)
(*    p-th powers of U n modulo m^(p n + 1) (PRINCIPAL_UNITS_PRIME_ROOT_LOW);*)
(*    above it U (n + e) lies in those of U n modulo m^(n + e + 1), for any  *)
(*    residue field (PRINCIPAL_UNITS_PRIME_ROOT_HIGH); at the top, e = (p -  *)
(*    1) e1, the same holds for U (p e1) and U e1 when every equation b^p +  *)
(*    u b = a has a solution modulo m (PRINCIPAL_UNITS_PRIME_ROOT_MID).      *)
(*    Iterating, the roots exist modulo every power of m                     *)
(*    (PRINCIPAL_UNITS_PRIME_ROOT_HIGH_APPROX, _MID_APPROX), and in a        *)
(*    complete ring exactly (PRINCIPAL_UNITS_PRIME_POW_SURJECTIVE,           *)
(*    _SURJECTIVE_MID: the sharp forms of PRINCIPAL_UNITS_POW_SURJECTIVE of  *)
(*    FLT/localfield_units.ml).                                              *)
(*  - Units modulo p-th powers: for a perfect residue field every unit is a  *)
(*    p-th power times a unit that lies in U l for all l up to the top, or   *)
(*    has an exact level prime to p below the top                            *)
(*    (DVR_UNIT_PRIME_POW_TIMES_LEVEL).                                      *)
(*  - Change of the uniformizer t |-> t (1 + c t^h), h >= 1, in a sum of     *)
(*    w i t^i: the sum changes by i0 (w i0) c t^(i0 + h) modulo              *)
(*    t^(i0 + h + 1) when the terms below i0 are divisible by t^(i0 + 1)     *)
(*    (RING_POWER_SUM_TWIST, any ring); in a discrete valuation ring the     *)
(*    sums for c and c' with c - c' a unit differ by a unit times            *)
(*    t^(i0 + h) (DVR_POWER_SUM_TWIST_DIFFERENCE), and their quotient is a   *)
(*    unit of exact level i0 + h, or h when the sums have valuation one      *)
(*    (DVR_POWER_SUM_TWIST_LEVEL, DVR_POWER_SUM_TWIST_LEVEL_ONE).            *)
(*                                                                           *)
(* These are the classical statements on the p-th power map of the unit      *)
(* filtration of a local field (Fesenko and Vostokov, Local Fields and       *)
(* Their Extensions, Chapter I, Section 5), without completeness where it    *)
(* is not needed.                                                            *)
(* ========================================================================= *)

let dvr_unit_levels_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/localfield_units.ml";;
type_invention_error := false;;
needs "Algebra/principal_unit_powers.ml";;
type_invention_error := true;;

let dvr_unit_levels_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Uniformizers: for an irreducible element t of a discrete valuation ring   *)
(* the maximal ideal is (t), its powers are the (t^k), and a principal ideal *)
(* (a) is m^e iff a is a unit times t^e.                                     *)
(* ------------------------------------------------------------------------- *)

let DVR_MAXIMAL_IDEAL_UNIFORMIZER = prove
 (`!(r:A ring) m t.
        DVR r /\ maximal_ideal r m /\ ring_irreducible r t
        ==> m = ideal_generated r {t}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DVR]) THEN
  MP_TAC(ISPECL [`r:A ring`; `t:A`] RING_IRREDUCIBLE_EQ_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `local_ring(r:A ring)` THEN
  REWRITE_TAC[local_ring; EXISTS_UNIQUE_THM] THEN ASM_MESON_TAC[]);;

let DVR_IN_IDEAL_POW_UNIFORMIZER = prove
 (`!(r:A ring) m t k x.
        DVR r /\ maximal_ideal r m /\ ring_irreducible r t
        ==> (x IN ideal_pow r m k <=> ring_divides r (ring_pow r t k) x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `m = ideal_generated r {t:A}` SUBST1_TAC THENL
   [ASM_MESON_TAC[DVR_MAXIMAL_IDEAL_UNIFORMIZER]; ALL_TAC] THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_irreducible]; ALL_TAC] THEN
  ASM_SIMP_TAC[IDEAL_POW_PRINCIPAL; IN_IDEAL_GENERATED_SING_EQ; RING_POW]);;

let DVR_IDEAL_GENERATED_EQ_IDEAL_POW = prove
 (`!(r:A ring) m t e a.
        DVR r /\ maximal_ideal r m /\ ring_irreducible r t /\
        a IN ring_carrier r
        ==> (ideal_generated r {a} = ideal_pow r m e <=>
             ?u. ring_unit r u /\ a = ring_mul r u (ring_pow r t e))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `m = ideal_generated r {t:A}` SUBST1_TAC THENL
   [ASM_MESON_TAC[DVR_MAXIMAL_IDEAL_UNIFORMIZER]; ALL_TAC] THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier r /\ integral_domain r`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_irreducible; DVR; PID_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IDEAL_POW_PRINCIPAL; IDEALS_GENERATED_SING_EQ; RING_POW;
               INTEGRAL_DOMAIN_ASSOCIATES] THEN
  EQ_TAC THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:A` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[RING_MUL_SYM; RING_POW; ring_unit]);;

let DVR_IDEAL_GENERATED_UNIFORMIZER_POW = prove
 (`!(r:A ring) m t u e a.
        DVR r /\ maximal_ideal r m /\ ring_irreducible r t /\
        ring_unit r u /\ a = ring_mul r u (ring_pow r t e)
        ==> ideal_generated r {a} = ideal_pow r m e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `t:A`; `e:num`; `a:A`]
    DVR_IDEAL_GENERATED_EQ_IDEAL_POW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[RING_MUL; RING_POW; ring_unit; ring_irreducible];
    DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[]]);;

let LOCAL_RING_UNIT_ADD_NONUNIT_UNIT = prove
 (`!(r:A ring) a z.
        local_ring r /\ ring_unit r a /\ z IN ring_carrier r /\
        ~ring_unit r z
        ==> ring_unit r (ring_add r a z)`,
  REWRITE_TAC[LOCAL_RING_IDEAL_NONUNITS] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `{x:A | x IN ring_carrier r /\ ~ring_unit r x}`;
                 `ring_add r a z:A`; `z:A`] IN_RING_IDEAL_SUB) THEN
  ASM_SIMP_TAC[IN_ELIM_THM; RING_ADD; RING_SUB; RING_RULE
   `ring_sub r (ring_add r a z) z:A = a`]);;

let DVR_IDEAL_POW_EXACT_UNIFORMIZER = prove
 (`!(r:A ring) m t k x.
        DVR r /\ maximal_ideal r m /\ ring_irreducible r t
        ==> (x IN ideal_pow r m k /\ ~(x IN ideal_pow r m (k + 1)) <=>
             ?a. ring_unit r a /\ x = ring_mul r a (ring_pow r t k))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP DVR_IN_IDEAL_POW_UNIFORMIZER
   (end_itlist CONJ [ASSUME `DVR(r:A ring)`;
                     ASSUME `maximal_ideal r (m:A->bool)`; th])]) THEN
  SUBGOAL_THEN
   `integral_domain(r:A ring) /\ (t:A) IN ring_carrier r /\
    ~(t = ring_0 r) /\ ~ring_unit r t`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_irreducible; DVR; PID_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM ADD1; ring_pow] THEN EQ_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [ring_divides] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC o
      CONJUNCT2 o CONJUNCT2) MP_TAC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "nd") THEN
    EXISTS_TAC `a:A` THEN
    ASM_SIMP_TAC[RING_MUL_SYM; RING_POW] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    REMOVE_THEN "nd" MP_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_mul r t (ring_pow r t k):A = ring_mul r (ring_pow r t k) t`
    SUBST1_TAC THENL [ASM_SIMP_TAC[RING_MUL_SYM; RING_POW]; ALL_TAC] THEN
    MATCH_MP_TAC RING_DIVIDES_LMUL2 THEN ASM_SIMP_TAC[RING_POW] THEN
    MATCH_MP_TAC DVR_NONUNIT_DIVISIBLE_IRREDUCIBLE THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `a:A`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_DIVIDES_LMUL THEN
      ASM_SIMP_TAC[RING_DIVIDES_REFL; RING_POW];
      SUBGOAL_THEN
       `ring_mul r t (ring_pow r t k):A = ring_mul r (ring_pow r t k) t /\
        ring_mul r a (ring_pow r t k) = ring_mul r (ring_pow r t k) a`
      (CONJUNCTS_THEN SUBST1_TAC) THENL
       [ASM_SIMP_TAC[RING_MUL_SYM; RING_POW]; ALL_TAC] THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_DIVIDES_LMUL2; RING_POW;
                   INTEGRAL_DOMAIN_POW_EQ_0] THEN
      MP_TAC(ISPECL [`r:A ring`; `a:A`; `t:A`] RING_DIVIDES_UNIT) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC TAUT]]);;

(* ------------------------------------------------------------------------- *)
(* Exact valuations: every nonzero element lies in some m^k and not in       *)
(* m^(k + 1); the exact valuations of products and powers add up, and an     *)
(* element of exact valuation k plus one of m^(k + 1) has exact valuation k. *)
(* The units of level k, and of exact level k, by a uniformizer.             *)
(* ------------------------------------------------------------------------- *)

let DVR_IDEAL_POW_EXACT_EXISTS = prove
 (`!(r:A ring) m x.
        DVR r /\ maximal_ideal r m /\ x IN ring_carrier r /\ ~(x = ring_0 r)
        ==> ?k. x IN ideal_pow r m k /\ ~(x IN ideal_pow r m (k + 1))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `t:A` o MATCH_MP DVR_EXISTS_IRREDUCIBLE) THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `t:A`]
    DVR_IDEAL_POW_EXACT_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`r:A ring`; `t:A`; `x:A`] DVR_IRREDUCIBLE_UNIT_POW) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `k:num` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[RING_MUL_SYM; RING_POW; ring_unit; ring_irreducible]);;

let DVR_IDEAL_POW_EXACT_MUL = prove
 (`!(r:A ring) m k l x y.
        DVR r /\ maximal_ideal r m /\
        x IN ideal_pow r m k /\ ~(x IN ideal_pow r m (k + 1)) /\
        y IN ideal_pow r m l /\ ~(y IN ideal_pow r m (l + 1))
        ==> ring_mul r x y IN ideal_pow r m (k + l) /\
            ~(ring_mul r x y IN ideal_pow r m ((k + l) + 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `t:A` o MATCH_MP DVR_EXISTS_IRREDUCIBLE) THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `t:A`; `l:num`; `y:A`]
    DVR_IDEAL_POW_EXACT_UNIFORMIZER) THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `t:A`; `k:num`; `x:A`]
    DVR_IDEAL_POW_EXACT_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `t:A`]
    DVR_IDEAL_POW_EXACT_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  EXISTS_TAC `ring_mul r a b:A` THEN ASM_SIMP_TAC[RING_UNIT_MUL] THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier r /\ b IN ring_carrier r /\ t IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_unit; ring_irreducible]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_ADD] THEN
  MATCH_MP_TAC(RING_RULE
   `ring_mul r (ring_mul r a tk) (ring_mul r b tl):A =
    ring_mul r (ring_mul r a b) (ring_mul r tk tl)`) THEN
  ASM_SIMP_TAC[RING_POW]);;

let DVR_IDEAL_POW_EXACT_POW = prove
 (`!(r:A ring) m k n x.
        DVR r /\ maximal_ideal r m /\
        x IN ideal_pow r m k /\ ~(x IN ideal_pow r m (k + 1))
        ==> ring_pow r x n IN ideal_pow r m (k * n) /\
            ~(ring_pow r x n IN ideal_pow r m (k * n + 1))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   MP_TAC)) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `t:A` o MATCH_MP DVR_EXISTS_IRREDUCIBLE) THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `t:A`]
    DVR_IDEAL_POW_EXACT_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_pow r a n:A` THEN ASM_SIMP_TAC[RING_UNIT_POW] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r /\ t IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_unit; ring_irreducible]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_POW; RING_POW; RING_POW_POW]);;

let IDEAL_POW_EXACT_ADD = prove
 (`!(r:A ring) m k x y.
        ring_ideal r m /\
        x IN ideal_pow r m k /\ ~(x IN ideal_pow r m (k + 1)) /\
        y IN ideal_pow r m (k + 1)
        ==> ring_add r x y IN ideal_pow r m k /\
            ~(ring_add r x y IN ideal_pow r m (k + 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(y:A) IN ideal_pow r m k` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `k:num`; `k + 1`]
      IDEAL_POW_ANTIMONO) THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; ARITH_RULE `k <= k + 1`] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IN_RING_IDEAL_ADD; RING_IDEAL_IDEAL_POW] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ideal_pow r (m:A->bool) (k + 1)`;
                 `ring_add r x y:A`; `y:A`] IN_RING_IDEAL_SUB) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier r /\ y IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IDEAL_POW; RING_IDEAL_IMP_SUBSET; SUBSET];
    ASM_SIMP_TAC[RING_RULE `ring_sub r (ring_add r x y) y:A = x`]]);;

let PRINCIPAL_UNITS_UNIFORMIZER = prove
 (`!(r:A ring) m t k x.
        DVR r /\ maximal_ideal r m /\ ring_irreducible r t
        ==> (x IN principal_units r m k <=>
             ring_unit r x /\
             ring_divides r (ring_pow r t k) (ring_sub r x (ring_1 r)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[principal_units; IN_ELIM_THM] THEN
  ASM_MESON_TAC[DVR_IN_IDEAL_POW_UNIFORMIZER]);;

let PRINCIPAL_UNITS_EXACT_UNIFORMIZER = prove
 (`!(r:A ring) m t k x.
        DVR r /\ maximal_ideal r m /\ ring_irreducible r t /\ ~(k = 0)
        ==> (x IN principal_units r m k /\
             ~(x IN principal_units r m (k + 1)) <=>
             ?a. ring_unit r a /\
                 x = ring_add r (ring_1 r) (ring_mul r a (ring_pow r t k)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[principal_units; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `local_ring(r:A ring) /\ (t:A) IN ring_carrier r /\ ~ring_unit r t`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_irreducible; DVR]; ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `t:A`; `k:num`;
                   `ring_sub r x (ring_1 r):A`]
      DVR_IDEAL_POW_EXACT_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `a:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(RING_RULE
     `x IN ring_carrier r
      ==> x:A = ring_add r (ring_1 r) (ring_sub r x (ring_1 r))`) THEN
    ASM_MESON_TAC[ring_unit];
    DISCH_THEN(X_CHOOSE_THEN `a:A`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub r (ring_add r (ring_1 r) (ring_mul r a (ring_pow r t k)))
                 (ring_1 r):A = ring_mul r a (ring_pow r t k)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `y IN ring_carrier r
        ==> ring_sub r (ring_add r (ring_1 r) y) (ring_1 r):A = y`) THEN
      ASM_SIMP_TAC[RING_MUL; RING_POW];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `t:A`; `k:num`;
                   `ring_mul r a (ring_pow r t k):A`]
      DVR_IDEAL_POW_EXACT_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT
     `q /\ u ==> (a /\ ~b <=> q) ==> (u /\ a) /\ ~(u /\ b)`) THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC LOCAL_RING_UNIT_ADD_NONUNIT THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; RING_UNIT_MUL_EQ; RING_UNIT_POW_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* The p-th power of a unit of level n. From the binomial theorem at a prime *)
(* exponent (1 + y)^p = 1 + p y (1 + y g) + y^p: for p in m^e the two        *)
(* summands lie in m^(e + n) and m^(p n). For a prime ideal m containing p   *)
(* the p-th power of a unit is congruent to 1 only if the unit is.           *)
(* ------------------------------------------------------------------------- *)

let RING_PRIME_POW_ONE_ADD = prove
 (`!(r:A ring) p y.
        prime p /\ y IN ring_carrier r
        ==> ?g. g IN ring_carrier r /\
                ring_pow r (ring_add r (ring_1 r) y) p =
                ring_add r
                 (ring_add r (ring_1 r)
                   (ring_mul r (ring_of_num r p)
                     (ring_mul r y
                       (ring_add r (ring_1 r) (ring_mul r y g)))))
                 (ring_pow r y p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `p:num`; `ring_1 r:A`; `y:A`]
    RING_PRIME_POW_ADD_SPLIT) THEN
  ASM_REWRITE_TAC[RING_1; RING_POW_ONE]);;

let PRINCIPAL_UNITS_PRIME_POW_GEN = prove
 (`!(r:A ring) m p e n k x.
        ring_ideal r m /\ prime p /\ ring_of_num r p IN ideal_pow r m e /\
        x IN principal_units r m n /\ k <= p * n /\ k <= n + e
        ==> ring_pow r x p IN principal_units r m k`,
  let lemma = prove
   (`!(r:A ring) j a b.
        ring_ideal r j /\ a IN j /\ b IN j
        ==> ring_sub r (ring_add r (ring_add r (ring_1 r) a) b) (ring_1 r)
            IN j`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r /\ b IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[IN_RING_IDEAL_ADD; RING_RULE
     `ring_sub r (ring_add r (ring_add r (ring_1 r) a) b) (ring_1 r):A =
      ring_add r a b`]) in
  REWRITE_TAC[principal_units; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_UNIT_POW] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i l (z:A). i <= l /\ z IN ideal_pow r m l ==> z IN ideal_pow r m i`
  (LABEL_TAC "mono") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `i:num`; `l:num`]
      IDEAL_POW_ANTIMONO) THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?y:A. y IN ring_carrier r /\ y IN ideal_pow r m n /\
          x = ring_add r (ring_1 r) y`
  (X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THENL
   [EXISTS_TAC `ring_sub r x (ring_1 r):A` THEN
    ASM_SIMP_TAC[RING_SUB; RING_1] THEN
    MATCH_MP_TAC(RING_RULE
     `x IN ring_carrier r
      ==> x:A = ring_add r (ring_1 r) (ring_sub r x (ring_1 r))`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `p:num`; `y:A`] RING_PRIME_POW_ONE_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MATCH_MP_TAC lemma THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  CONJ_TAC THENL
   [USE_THEN "mono" MATCH_MP_TAC THEN EXISTS_TAC `e + n:num` THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC RING_MUL_IN_IDEAL_POW THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_ADD; RING_1; RING_MUL];
    USE_THEN "mono" MATCH_MP_TAC THEN EXISTS_TAC `n * p:num` THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`n:num`; `p:num`] MULT_SYM) THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[IDEAL_POW_MUL; RING_IDEAL_IMP_SUBSET] THEN
    MATCH_MP_TAC RING_POW_IN_IDEAL_POW THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW]]);;

let PRINCIPAL_UNITS_PRIME_POW = prove
 (`!(r:A ring) m p e n x.
        ring_ideal r m /\ prime p /\ ring_of_num r p IN ideal_pow r m e /\
        x IN principal_units r m n
        ==> ring_pow r x p IN principal_units r m (MIN (p * n) (n + e))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PRINCIPAL_UNITS_PRIME_POW_GEN THEN
  MAP_EVERY EXISTS_TAC [`e:num`; `n:num`] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN ASM_ARITH_TAC);;

let PRINCIPAL_UNITS_PRIME_POW_1 = prove
 (`!(r:A ring) m p x.
        prime_ideal r m /\ prime p /\ ring_of_num r p IN m /\
        x IN ring_carrier r
        ==> (ring_pow r x p IN principal_units r m 1 <=>
             x IN principal_units r m 1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  EQ_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN MATCH_MP_TAC PRINCIPAL_UNITS_PRIME_POW_GEN THEN
    MAP_EVERY EXISTS_TAC [`1`; `1`] THEN
    ASM_SIMP_TAC[IDEAL_POW_1] THEN ASM_ARITH_TAC] THEN
  ASM_SIMP_TAC[principal_units; IN_ELIM_THM; IDEAL_POW_1] THEN
  ASM_SIMP_TAC[RING_UNIT_POW_EQ; ARITH_RULE `2 <= p ==> ~(p = 0)`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `?y:A. y IN ring_carrier r /\ x = ring_add r (ring_1 r) y`
  (X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THENL
   [EXISTS_TAC `ring_sub r x (ring_1 r):A` THEN
    ASM_SIMP_TAC[RING_SUB; RING_1] THEN
    MATCH_MP_TAC(RING_RULE
     `x IN ring_carrier r
      ==> x:A = ring_add r (ring_1 r) (ring_sub r x (ring_1 r))`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_RULE
   `ring_sub r (ring_add r (ring_1 r) y) (ring_1 r):A = y`] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `y:A`; `p:num`]
    RING_POW_IN_PRIME_IDEAL) THEN
  ASM_SIMP_TAC[ARITH_RULE `2 <= p ==> ~(p = 0)`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`; `p:num`; `y:A`] RING_PRIME_POW_ONE_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term ((=) `ring_pow r (ring_add r (ring_1 r) y:A) p`))
        (concl th) && not(is_eq(concl th)))) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `w:A = ring_mul r (ring_of_num r p)
            (ring_mul r y (ring_add r (ring_1 r) (ring_mul r y g)))` THEN
  SUBGOAL_THEN `(w:A) IN m` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
    ASM_SIMP_TAC[RING_MUL; RING_ADD; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`;
    `ring_sub r (ring_add r (ring_add r (ring_1 r) w) (ring_pow r y p))
                (ring_1 r):A`; `w:A`] IN_RING_IDEAL_SUB) THEN
  ASM_SIMP_TAC[RING_POW; RING_RULE
   `ring_sub r (ring_sub r (ring_add r (ring_add r (ring_1 r) w) q)
                           (ring_1 r)) w:A = q`]);;

(* ------------------------------------------------------------------------- *)
(* Exact levels under the p-th power in a discrete valuation ring with       *)
(* (p) = m^e. For x of exact level n >= 1 put y = x - 1: below e/(p - 1) the *)
(* term y^p of exact valuation p n dominates, above it the term p y (1 + y   *)
(* g) of exact valuation n + e.                                              *)
(* ------------------------------------------------------------------------- *)

let RING_PRIME_POW_SUB_ONE = prove
 (`!(r:A ring) p x.
        prime p /\ x IN ring_carrier r
        ==> ?g. g IN ring_carrier r /\
                ring_sub r (ring_pow r x p) (ring_1 r) =
                ring_add r
                 (ring_pow r (ring_sub r x (ring_1 r)) p)
                 (ring_mul r (ring_of_num r p)
                   (ring_mul r (ring_sub r x (ring_1 r))
                     (ring_add r (ring_1 r)
                        (ring_mul r (ring_sub r x (ring_1 r)) g))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `p:num`; `ring_sub r x (ring_1 r):A`]
    RING_PRIME_POW_ONE_ADD) THEN
  ASM_SIMP_TAC[RING_SUB; RING_1; RING_RULE
   `ring_add r (ring_1 r) (ring_sub r x (ring_1 r)):A = x`] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(RING_RULE
   `a IN ring_carrier r /\ b IN ring_carrier r
    ==> ring_sub r (ring_add r (ring_add r (ring_1 r) a) b) (ring_1 r):A =
        ring_add r b a`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_MUL THEN REWRITE_TAC[RING_OF_NUM] THEN
    MATCH_MP_TAC RING_MUL THEN
    ASM_SIMP_TAC[RING_SUB; RING_1; RING_MUL; RING_ADD];
    ASM_SIMP_TAC[RING_POW; RING_SUB; RING_1]]);;

let NUM_PRED_MUL_ADD = prove
 (`!p n. 2 <= p ==> p * n = (p - 1) * n + n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `p = SUC(p - 1)`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th])
  THENL [ASM_ARITH_TAC; REWRITE_TAC[MULT_CLAUSES]]);;

let PRINCIPAL_UNITS_PRIME_POW_LOW = prove
 (`!(r:A ring) m p e n x.
        DVR r /\ maximal_ideal r m /\ prime p /\
        ideal_generated r {ring_of_num r p} = ideal_pow r m e /\
        ~(n = 0) /\ (p - 1) * n < e /\ x IN principal_units r m n
        ==> ring_pow r x p IN principal_units r m (p * n) /\
            (ring_pow r x p IN principal_units r m (p * n + 1) <=>
             x IN principal_units r m (n + 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `ring_of_num r p:A IN ideal_pow r m e` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_IDEAL_GENERATED_SELF; RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `n:num`] NUM_PRED_MUL_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT
   `p /\ (b ==> a) /\ (a /\ ~b ==> F) ==> p /\ (a <=> b)`) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC PRINCIPAL_UNITS_PRIME_POW_GEN THEN
    MAP_EVERY EXISTS_TAC [`e:num`; `n:num`] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    DISCH_TAC THEN MATCH_MP_TAC PRINCIPAL_UNITS_PRIME_POW_GEN THEN
    MAP_EVERY EXISTS_TAC [`e:num`; `n + 1`] THEN
    ASM_REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `(x:A) IN principal_units r m n` THEN
  REWRITE_TAC[principal_units; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[RING_UNIT_POW] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `p:num`; `x:A`] RING_PRIME_POW_SUB_ONE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `y:A = ring_sub r x (ring_1 r)` THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier r` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN ASM_SIMP_TAC[RING_SUB; RING_1]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `n:num`; `p:num`; `y:A`]
    DVR_IDEAL_POW_EXACT_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `m:A->bool`; `n * p:num`; `ring_pow r y p:A`;
    `ring_mul r (ring_of_num r p)
       (ring_mul r y (ring_add r (ring_1 r) (ring_mul r y g))):A`]
   IDEAL_POW_EXACT_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `a /\ c ==> ~(a ==> b /\ ~c)`) THEN
  SUBGOAL_THEN `n * p + 1 = ((p - 1) * n + n) + 1` SUBST1_TAC THENL
   [MP_TAC(SPECL [`n:num`; `p:num`] MULT_SYM) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `((p - 1) * n + n) + 1`;
                 `e + n:num`] IDEAL_POW_ANTIMONO) THEN
  ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET;
               ARITH_RULE `x < e ==> (x + n) + 1 <= e + n`] THEN
  MATCH_MP_TAC(SET_RULE `(x:A) IN s ==> s SUBSET t ==> x IN t`) THEN
  MATCH_MP_TAC RING_MUL_IN_IDEAL_POW THEN
  ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN
  MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_ADD; RING_1; RING_MUL]);;

let PRINCIPAL_UNITS_PRIME_POW_HIGH = prove
 (`!(r:A ring) m p e n x.
        DVR r /\ maximal_ideal r m /\ prime p /\
        ideal_generated r {ring_of_num r p} = ideal_pow r m e /\
        e < (p - 1) * n /\ x IN principal_units r m n
        ==> ring_pow r x p IN principal_units r m (n + e) /\
            (ring_pow r x p IN principal_units r m (n + e + 1) <=>
             x IN principal_units r m (n + 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_PRIME_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `ring_of_num r p:A IN ideal_pow r m e` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    REWRITE_TAC[IN_IDEAL_GENERATED_SELF; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `e < (p - 1) * 0` THEN
    REWRITE_TAC[MULT_CLAUSES; LT];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `n:num`] NUM_PRED_MUL_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT
   `p /\ (b ==> a) /\ (a /\ ~b ==> F) ==> p /\ (a <=> b)`) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC PRINCIPAL_UNITS_PRIME_POW_GEN THEN
    MAP_EVERY EXISTS_TAC [`e:num`; `n:num`] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    DISCH_TAC THEN MATCH_MP_TAC PRINCIPAL_UNITS_PRIME_POW_GEN THEN
    MAP_EVERY EXISTS_TAC [`e:num`; `n + 1`] THEN
    ASM_REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `(x:A) IN principal_units r m n` THEN
  REWRITE_TAC[principal_units; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[RING_UNIT_POW] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `p:num`; `x:A`] RING_PRIME_POW_SUB_ONE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `y:A = ring_sub r x (ring_1 r)` THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier r` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN ASM_SIMP_TAC[RING_SUB; RING_1]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN
   `ring_add r (ring_1 r) (ring_mul r y g):A IN ring_carrier r`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_1; RING_MUL]; ALL_TAC] THEN
  ABBREV_TAC `z:A = ring_add r (ring_1 r) (ring_mul r y g)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(y:A) IN m` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `1`; `n:num`]
      IDEAL_POW_ANTIMONO) THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; IDEAL_POW_1; LE_1] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit r (z:A)` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN MATCH_MP_TAC LOCAL_RING_UNIT_ADD_NONUNIT THEN
    ASM_SIMP_TAC[RING_MUL] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[DVR]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `ring_mul r y g:A`]
      RING_UNIT_NOT_IN_PRIME_IDEAL) THEN
    ASM_SIMP_TAC[IN_RING_IDEAL_RMUL] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:A) IN ideal_pow r m 0 /\ ~(z IN ideal_pow r m (0 + 1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IDEAL_POW_0; ADD_CLAUSES; IDEAL_POW_1] THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `z:A`]
      RING_UNIT_NOT_IN_PRIME_IDEAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `n:num`; `0`; `y:A`; `z:A`]
    DVR_IDEAL_POW_EXACT_MUL) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_of_num r p:A IN ideal_pow r m (e + 1))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(X_CHOOSE_TAC `t:A` o MATCH_MP DVR_EXISTS_IRREDUCIBLE) THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `t:A`; `e:num`;
                   `ring_of_num r p:A`]
      DVR_IDEAL_GENERATED_EQ_IDEAL_POW) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `t:A`; `e:num`;
                   `ring_of_num r p:A`]
      DVR_IDEAL_POW_EXACT_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `q ==> (~b <=> q) ==> ~b`) THEN
    EXISTS_TAC `u:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `e:num`; `n:num`;
                 `ring_of_num r p:A`; `ring_mul r y z:A`]
    DVR_IDEAL_POW_EXACT_MUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_pow r y p:A IN ideal_pow r m ((e + n) + 1)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `(e + n) + 1`; `n * p:num`]
      IDEAL_POW_ANTIMONO) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN
      MP_TAC(SPECL [`n:num`; `p:num`] MULT_SYM) THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(SET_RULE `(x:A) IN s ==> s SUBSET t ==> x IN t`) THEN
    ASM_SIMP_TAC[IDEAL_POW_MUL; RING_IDEAL_IMP_SUBSET] THEN
    MATCH_MP_TAC RING_POW_IN_IDEAL_POW THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add r (ring_mul r (ring_of_num r p) (ring_mul r y z))
               (ring_pow r y p):A IN ideal_pow r m ((e + n) + 1)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_add r (ring_mul r (ring_of_num r p) (ring_mul r y z))
                 (ring_pow r y p):A =
      ring_add r (ring_pow r y p)
                 (ring_mul r (ring_of_num r p) (ring_mul r y z)) /\
      (e + n) + 1 = n + e + 1`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THENL [ALL_TAC; ARITH_TAC] THEN
      MATCH_MP_TAC RING_ADD_SYM THEN
      ASM_SIMP_TAC[RING_POW; RING_MUL; RING_OF_NUM];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `m:A->bool`; `e + n:num`;
    `ring_mul r (ring_of_num r p) (ring_mul r y z):A`;
    `ring_pow r y p:A`] IDEAL_POW_EXACT_ADD) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The exact level of a p-th power: a multiple of p, or above the top. If    *)
(* x^p has exact level l >= 1 then x is a principal unit, of some exact      *)
(* level n; the three cases (p - 1) n < e, > e, = e give l = p n, l = n + e, *)
(* l >= p n. So a unit of exact level l prime to p, l at most the top, is no *)
(* p-th power, also modulo U (l + 1).                                        *)
(* ------------------------------------------------------------------------- *)

let PRINCIPAL_UNITS_PRIME_POW_LEVEL = prove
 (`!(r:A ring) m p e l x.
        DVR r /\ maximal_ideal r m /\ prime p /\
        ideal_generated r {ring_of_num r p} = ideal_pow r m e /\
        x IN ring_carrier r /\
        ring_pow r x p IN principal_units r m l /\
        ~(ring_pow r x p IN principal_units r m (l + 1))
        ==> p divides l \/ p * e < (p - 1) * l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_PRIME_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  ASM_CASES_TAC `l = 0` THENL
   [ASM_REWRITE_TAC[DIVIDES_0]; ALL_TAC] THEN
  ASM_CASES_TAC `e = 0` THENL
   [DISJ2_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES; LT_MULT] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num r p:A IN ideal_pow r m e` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    REWRITE_TAC[IN_IDEAL_GENERATED_SELF; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b (z:A). z IN principal_units r m a /\
                ~(z IN principal_units r m (b + 1)) ==> a <= b`
  (LABEL_TAC "le") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `b + 1`; `a:num`]
      PRINCIPAL_UNITS_ANTIMONO) THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; ARITH_RULE `b < a ==> b + 1 <= a`] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN principal_units r m 1` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `p:num`; `x:A`]
      PRINCIPAL_UNITS_PRIME_POW_1) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `1`; `e:num`]
        IDEAL_POW_ANTIMONO) THEN
      ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; IDEAL_POW_1; LE_1] THEN
      ASM SET_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `1`; `l:num`]
      PRINCIPAL_UNITS_ANTIMONO) THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; LE_1] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_sub r x (ring_1 r):A = ring_0 r)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `~(ring_pow r (ring_1 r:A) p IN principal_units r m (l + 1))` THEN
    REWRITE_TAC[RING_POW_ONE; principal_units; IN_ELIM_THM] THEN
    SIMP_TAC[RING_UNIT_1; RING_SUB_REFL; RING_1; IN_RING_IDEAL_0;
             RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `ring_sub r x (ring_1 r):A`]
    DVR_IDEAL_POW_EXACT_EXISTS) THEN
  ASM_SIMP_TAC[RING_SUB; RING_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(x:A) IN principal_units r m n /\ ~(x IN principal_units r m (n + 1)) /\
    ~(n = 0)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(x:A) IN principal_units r m 1` THEN
    REWRITE_TAC[principal_units; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES]) THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `n:num`] NUM_PRED_MUL_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
   (ARITH_RULE `(p - 1) * n < e \/ e < (p - 1) * n \/ (p - 1) * n = e`)
  THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `p:num`; `e:num`; `n:num`; `x:A`]
      PRINCIPAL_UNITS_PRIME_POW_LOW) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISJ1_TAC THEN
    SUBGOAL_THEN `l = p * n` (fun th -> REWRITE_TAC[th]) THENL
     [ALL_TAC; REWRITE_TAC[divides] THEN EXISTS_TAC `n:num` THEN REFL_TAC] THEN
    ASM_REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THEN
    USE_THEN "le" MATCH_MP_TAC THEN
    EXISTS_TAC `ring_pow r x p:A` THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `p:num`; `e:num`; `n:num`; `x:A`]
      PRINCIPAL_UNITS_PRIME_POW_HIGH) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISJ2_TAC THEN
    SUBGOAL_THEN `l = n + e` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THEN
      USE_THEN "le" MATCH_MP_TAC THEN
      EXISTS_TAC `ring_pow r x p:A` THEN ASM_REWRITE_TAC[] THEN
      ASM_REWRITE_TAC[GSYM ADD_ASSOC];
      MP_TAC(SPECL [`p:num`; `e:num`] NUM_PRED_MUL_ADD) THEN
      ASM_REWRITE_TAC[LEFT_ADD_DISTRIB] THEN ASM_ARITH_TAC];
    SUBGOAL_THEN `ring_pow r x p:A IN principal_units r m (p * n)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC PRINCIPAL_UNITS_PRIME_POW_GEN THEN
      MAP_EVERY EXISTS_TAC [`e:num`; `n:num`] THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `p * n <= l` MP_TAC THENL
     [USE_THEN "le" MATCH_MP_TAC THEN
      EXISTS_TAC `ring_pow r x p:A` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[LE_LT] THEN STRIP_TAC THENL
     [DISJ2_TAC THEN
      SUBGOAL_THEN `p * e = (p - 1) * (p * n)` SUBST1_TAC THENL
       [EXPAND_TAC "e" THEN REWRITE_TAC[MULT_AC]; ALL_TAC] THEN
      REWRITE_TAC[LT_MULT_LCANCEL] THEN ASM_ARITH_TAC;
      DISJ1_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[divides] THEN EXISTS_TAC `n:num` THEN REFL_TAC]]);;

let PRINCIPAL_UNITS_NOT_PRIME_POW = prove
 (`!(r:A ring) m p e l u.
        DVR r /\ maximal_ideal r m /\ prime p /\
        ideal_generated r {ring_of_num r p} = ideal_pow r m e /\
        ~(p divides l) /\ (p - 1) * l <= p * e /\
        u IN principal_units r m l /\ ~(u IN principal_units r m (l + 1))
        ==> ~(?x. x IN ring_carrier r /\ ring_pow r x p = u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (SUBST_ALL_TAC o SYM))) THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `p:num`; `e:num`; `l:num`; `x:A`]
    PRINCIPAL_UNITS_PRIME_POW_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let PRINCIPAL_UNITS_PRIME_POW_COSET = prove
 (`!(r:A ring) m p e l u y.
        DVR r /\ maximal_ideal r m /\ prime p /\
        ideal_generated r {ring_of_num r p} = ideal_pow r m e /\
        ~(p divides l) /\ (p - 1) * l <= p * e /\
        u IN principal_units r m l /\ y IN ring_carrier r /\
        ring_mul r u (ring_pow r y p) IN principal_units r m (l + 1)
        ==> u IN principal_units r m (l + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN
   `!k a b:A. a IN principal_units r m k /\ b IN principal_units r m k
              ==> ring_mul r a b IN principal_units r m k /\
                  ring_inv r a IN principal_units r m k`
  (LABEL_TAC "grp") THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `k:num`]
      PRINCIPAL_UNITS_SUBGROUP) THEN
    REWRITE_TAC[subgroup_of; UNIT_GROUP] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k a:A. a IN principal_units r m k ==> ring_unit r a`
  (LABEL_TAC "un") THENL
   [REWRITE_TAC[principal_units; IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!a:A. ring_unit r a ==> a IN ring_carrier r`
  (LABEL_TAC "uc") THENL [SIMP_TAC[ring_unit]; ALL_TAC] THEN
  ABBREV_TAC `q:A = ring_pow r y p` THEN
  ABBREV_TAC `w:A = ring_mul r u q` THEN
  SUBGOAL_THEN `(w:A) IN principal_units r m l` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `l:num`; `l + 1`]
      PRINCIPAL_UNITS_ANTIMONO) THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; ARITH_RULE `l <= l + 1`] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit r (u:A) /\ ring_unit r (w:A)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "un" MATCH_MP_TAC THEN
    EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(u:A) IN ring_carrier r /\ w IN ring_carrier r /\
    q IN ring_carrier r /\ ring_inv r u IN ring_carrier r /\
    ring_mul r (ring_inv r u) u = ring_1 r`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_MUL_LINV] THEN EXPAND_TAC "q" THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `(q:A) IN principal_units r m l` ASSUME_TAC THENL
   [SUBGOAL_THEN `q:A = ring_mul r (ring_inv r u) w` SUBST1_TAC THENL
     [EXPAND_TAC "w" THEN
      MATCH_MP_TAC(RING_RULE
       `u IN ring_carrier r /\ q IN ring_carrier r /\
        ui IN ring_carrier r /\ ring_mul r ui u = ring_1 r
        ==> q:A = ring_mul r ui (ring_mul r u q)`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "grp" (MP_TAC o SPECL [`l:num`; `u:A`; `u:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "grp" (MP_TAC o SPECL [`l:num`; `ring_inv r u:A`; `w:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((q:A) IN principal_units r m (l + 1))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~((u:A) IN principal_units r m (l + 1))` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_unit r (q:A)` ASSUME_TAC THENL
     [USE_THEN "un" MATCH_MP_TAC THEN EXISTS_TAC `l:num` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `u:A = ring_mul r w (ring_inv r q)` SUBST1_TAC THENL
     [EXPAND_TAC "w" THEN
      MATCH_MP_TAC(RING_RULE
       `u IN ring_carrier r /\ q IN ring_carrier r /\
        qi IN ring_carrier r /\ ring_mul r q qi = ring_1 r
        ==> u:A = ring_mul r (ring_mul r u q) qi`) THEN
      ASM_SIMP_TAC[RING_INV; RING_MUL_RINV];
      ALL_TAC] THEN
    USE_THEN "grp" (MP_TAC o SPECL [`l + 1`; `q:A`; `q:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "grp" (MP_TAC o SPECL [`l + 1`; `w:A`; `ring_inv r q:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `p:num`; `e:num`; `l:num`; `y:A`]
    PRINCIPAL_UNITS_PRIME_POW_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* p-th roots level by level. For x = 1 + b t^n, n >= 1, and p = u t^e:      *)
(* x^p = 1 + b^p t^(n p) + u b t^(e + n) + w with w in m^(e + 2 n).          *)
(* ------------------------------------------------------------------------- *)

let PRINCIPAL_UNITS_PRIME_POW_EXPANSION = prove
 (`!(r:A ring) m t p u e n b.
        DVR r /\ maximal_ideal r m /\ ring_irreducible r t /\ prime p /\
        ring_unit r u /\
        ring_of_num r p = ring_mul r u (ring_pow r t e) /\
        ~(n = 0) /\ b IN ring_carrier r
        ==> ring_add r (ring_1 r) (ring_mul r b (ring_pow r t n)) IN
            principal_units r m n /\
            ?w. w IN ideal_pow r m (e + n + n) /\
                ring_pow r
                 (ring_add r (ring_1 r) (ring_mul r b (ring_pow r t n))) p =
                ring_add r
                 (ring_add r
                   (ring_add r (ring_1 r)
                     (ring_mul r (ring_pow r b p) (ring_pow r t (n * p))))
                   (ring_mul r (ring_mul r u b) (ring_pow r t (e + n))))
                 w`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pu" o SYM)
     STRIP_ASSUME_TAC)))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN
   `(t:A) IN ring_carrier r /\ u IN ring_carrier r /\ local_ring r`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[ring_irreducible];
      UNDISCH_TAC `ring_unit r (u:A)` THEN SIMP_TAC[ring_unit];
      ASM_MESON_TAC[DVR]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:A) IN m` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `t:A`]
      DVR_MAXIMAL_IDEAL_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[IN_IDEAL_GENERATED_SELF];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num r p:A IN ideal_pow r m e` ASSUME_TAC THENL
   [USE_THEN "pu" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_POW_IN_IDEAL_POW];
    ALL_TAC] THEN
  ABBREV_TAC `y:A = ring_mul r b (ring_pow r t n)` THEN
  SUBGOAL_THEN `(y:A) IN ideal_pow r m n /\ y IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_POW_IN_IDEAL_POW];
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_POW]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PRINCIPAL_UNITS_ONE_ADD THEN
    ASM_SIMP_TAC[LE_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `p:num`; `y:A`] RING_PRIME_POW_ONE_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  EXISTS_TAC
   `ring_mul r (ring_of_num r p) (ring_mul r y (ring_mul r y g)):A` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_MUL_IN_IDEAL_POW THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN
    MATCH_MP_TAC RING_MUL_IN_IDEAL_POW THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `y:A`)) THEN
  SUBGOAL_THEN
   `ring_pow r (ring_mul r b (ring_pow r t n)) p:A =
    ring_mul r (ring_pow r b p) (ring_pow r t (n * p)) /\
    ring_mul r (ring_of_num r p) (ring_mul r b (ring_pow r t n)) =
    ring_mul r (ring_mul r u b) (ring_pow r t (e + n))`
  (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THENL
   [ASM_SIMP_TAC[RING_MUL_POW; RING_POW; RING_POW_POW; RING_POW_ADD] THEN
    USE_THEN "pu" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul r (ring_mul r u te) (ring_mul r b tn):A =
      ring_mul r (ring_mul r u b) (ring_mul r te tn)`) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(RING_RULE
   `ring_add r (ring_add r (ring_1 r)
      (ring_mul r pp (ring_mul r y (ring_add r (ring_1 r) (ring_mul r y g)))))
      q:A =
    ring_add r (ring_add r (ring_add r (ring_1 r) q) (ring_mul r pp y))
               (ring_mul r pp (ring_mul r y (ring_mul r y g)))`) THEN
  ASM_SIMP_TAC[RING_OF_NUM; RING_MUL; RING_POW]);;

let PRINCIPAL_UNITS_PRIME_ROOT_LEMMA = prove
 (`!(r:A ring) j a b w v.
        ring_ideal r j /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        v IN ring_carrier r /\ w IN j /\
        ring_sub r (ring_add r a b) (ring_sub r v (ring_1 r)) IN j
        ==> ring_sub r
             (ring_add r (ring_add r (ring_add r (ring_1 r) a) b) w) v IN j`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub r (ring_add r (ring_add r (ring_add r (ring_1 r) a) b) w) v:A =
    ring_add r (ring_sub r (ring_add r a b) (ring_sub r v (ring_1 r))) w`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_sub r (ring_add r (ring_add r (ring_add r (ring_1 r) a) b) w) v:A =
      ring_add r (ring_sub r (ring_add r a b) (ring_sub r v (ring_1 r)))
                 w`) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[IN_RING_IDEAL_ADD]]);;

let DVR_PRIME_UNIFORMIZER = prove
 (`!(r:A ring) m p e.
        DVR r /\ maximal_ideal r m /\
        ideal_generated r {ring_of_num r p} = ideal_pow r m e
        ==> ?t u. ring_irreducible r t /\ ring_unit r u /\
                  ring_of_num r p = ring_mul r u (ring_pow r t e) /\
                  t IN ring_carrier r /\ u IN ring_carrier r /\ t IN m /\
                  (!k. ring_pow r t k IN ideal_pow r m k) /\
                  (!k z. z IN ideal_pow r m k
                         ==> ?a. a IN ring_carrier r /\
                                 z = ring_mul r (ring_pow r t k) a)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `t:A` o MATCH_MP DVR_EXISTS_IRREDUCIBLE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_irreducible]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `t:A`; `e:num`;
                 `ring_of_num r p:A`] DVR_IDEAL_GENERATED_EQ_IDEAL_POW) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`t:A`; `u:A`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(t:A) IN m` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `t:A`]
      DVR_MAXIMAL_IDEAL_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[IN_IDEAL_GENERATED_SELF];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_IN_IDEAL_POW] THEN CONJ_TAC THENL
   [UNDISCH_TAC `ring_unit r (u:A)` THEN SIMP_TAC[ring_unit]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `t:A`]
    DVR_IN_IDEAL_POW_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[ring_divides] THEN MESON_TAC[]);;

(* Below e/(p - 1): the coefficient a of t^(p n) in v is b^p modulo m for    *)
(* some b (perfect residue field), and x = 1 + b t^n does.                   *)

let PRINCIPAL_UNITS_PRIME_ROOT_LOW = prove
 (`!(r:A ring) m p e n v.
        DVR r /\ maximal_ideal r m /\ prime p /\
        ideal_generated r {ring_of_num r p} = ideal_pow r m e /\
        (!a. a IN ring_carrier r
             ==> ?b. b IN ring_carrier r /\
                     ring_sub r (ring_pow r b p) a IN m) /\
        ~(n = 0) /\ (p - 1) * n < e /\ v IN principal_units r m (p * n)
        ==> ?x. x IN principal_units r m n /\
                ring_sub r (ring_pow r x p) v IN ideal_pow r m (p * n + 1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "perf") STRIP_ASSUME_TAC))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `p:num`; `e:num`]
    DVR_PRIME_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`t:A`; `u:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "pu" o SYM) (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "tk") (LABEL_TAC "cof")))))))) THEN
  SUBGOAL_THEN
   `!i l (z:A). i <= l /\ z IN ideal_pow r m l ==> z IN ideal_pow r m i`
  (LABEL_TAC "mono") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `i:num`; `l:num`]
      IDEAL_POW_ANTIMONO) THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit r (v:A) /\ v IN ring_carrier r /\
    ring_sub r v (ring_1 r) IN ideal_pow r m (p * n)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(v:A) IN principal_units r m (p * n)` THEN
    REWRITE_TAC[principal_units; IN_ELIM_THM] THEN SIMP_TAC[ring_unit];
    ALL_TAC] THEN
  USE_THEN "cof" (MP_TAC o SPECL
   [`p * n:num`; `ring_sub r v (ring_1 r):A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  USE_THEN "perf" (MP_TAC o SPEC `a:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_add r (ring_1 r) (ring_mul r b (ring_pow r t n)):A` THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `t:A`; `p:num`; `u:A`; `e:num`;
                 `n:num`; `b:A`] PRINCIPAL_UNITS_PRIME_POW_EXPANSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `w:A`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`p:num`; `n:num`] NUM_PRED_MUL_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `n * p = p * n` SUBST_ALL_TAC THENL
   [MATCH_ACCEPT_TAC MULT_SYM; ALL_TAC] THEN
  MATCH_MP_TAC PRINCIPAL_UNITS_PRIME_ROOT_LEMMA THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_MUL; RING_POW] THEN
  CONJ_TAC THENL
   [USE_THEN "mono" MATCH_MP_TAC THEN EXISTS_TAC `e + n + n:num` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub r
     (ring_add r (ring_mul r (ring_pow r b p) (ring_pow r t (p * n)))
                 (ring_mul r (ring_mul r u b) (ring_pow r t (e + n))))
     (ring_mul r (ring_pow r t (p * n)) a):A =
    ring_add r
     (ring_mul r (ring_sub r (ring_pow r b p) a) (ring_pow r t (p * n)))
     (ring_mul r (ring_mul r u b) (ring_pow r t (e + n)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_sub r (ring_add r (ring_mul r bp tq) c) (ring_mul r tq a):A =
      ring_add r (ring_mul r (ring_sub r bp a) tq) c`) THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[ADD_SYM] THEN MATCH_MP_TAC RING_MUL_IN_IDEAL_POW THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; IDEAL_POW_1];
    USE_THEN "mono" MATCH_MP_TAC THEN EXISTS_TAC `e + n:num` THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_MUL]]);;

(* Above e/(p - 1): for v = 1 + a t^(n + e) take b with u b = a.             *)

let PRINCIPAL_UNITS_PRIME_ROOT_HIGH = prove
 (`!(r:A ring) m p e n v.
        DVR r /\ maximal_ideal r m /\ prime p /\
        ideal_generated r {ring_of_num r p} = ideal_pow r m e /\
        e < (p - 1) * n /\ v IN principal_units r m (n + e)
        ==> ?x. x IN principal_units r m n /\
                ring_sub r (ring_pow r x p) v IN ideal_pow r m (n + e + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `e < (p - 1) * 0` THEN
    REWRITE_TAC[MULT_CLAUSES; LT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `p:num`; `e:num`]
    DVR_PRIME_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`t:A`; `u:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "pu" o SYM) (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "tk") (LABEL_TAC "cof")))))))) THEN
  SUBGOAL_THEN
   `!i l (z:A). i <= l /\ z IN ideal_pow r m l ==> z IN ideal_pow r m i`
  (LABEL_TAC "mono") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `i:num`; `l:num`]
      IDEAL_POW_ANTIMONO) THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit r (v:A) /\ v IN ring_carrier r /\
    ring_sub r v (ring_1 r) IN ideal_pow r m (n + e)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(v:A) IN principal_units r m (n + e)` THEN
    REWRITE_TAC[principal_units; IN_ELIM_THM] THEN SIMP_TAC[ring_unit];
    ALL_TAC] THEN
  USE_THEN "cof" (MP_TAC o SPECL
   [`n + e:num`; `ring_sub r v (ring_1 r):A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?b:A. b IN ring_carrier r /\ ring_mul r u b = a`
  (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `ring_mul r (ring_inv r u) a:A` THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; RING_MUL_ASSOC; RING_MUL_RINV;
                 RING_MUL_LID];
    ALL_TAC] THEN
  EXISTS_TAC `ring_add r (ring_1 r) (ring_mul r b (ring_pow r t n)):A` THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `t:A`; `p:num`; `u:A`; `e:num`;
                 `n:num`; `b:A`] PRINCIPAL_UNITS_PRIME_POW_EXPANSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `w:A`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`p:num`; `n:num`] NUM_PRED_MUL_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `n * p = p * n /\ e + n = n + e`
  (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [CONJ_TAC THENL [MATCH_ACCEPT_TAC MULT_SYM; ARITH_TAC]; ALL_TAC] THEN
  MATCH_MP_TAC PRINCIPAL_UNITS_PRIME_ROOT_LEMMA THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_MUL; RING_POW] THEN
  CONJ_TAC THENL
   [USE_THEN "mono" MATCH_MP_TAC THEN EXISTS_TAC `e + n + n:num` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub r
     (ring_add r (ring_mul r (ring_pow r b p) (ring_pow r t (p * n)))
                 (ring_mul r a (ring_pow r t (n + e))))
     (ring_mul r (ring_pow r t (n + e)) a):A =
    ring_mul r (ring_pow r b p) (ring_pow r t (p * n))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_sub r (ring_add r c (ring_mul r a tq)) (ring_mul r tq a):A =
      c`) THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW];
    ALL_TAC] THEN
  USE_THEN "mono" MATCH_MP_TAC THEN EXISTS_TAC `p * n:num` THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_POW]);;

(* At the top, e = (p - 1) e1 and n = e1: both terms b^p t^(p e1) and        *)
(* u b t^(p e1) count, and b must solve b^p + u b = a modulo m.              *)

let DVR_UNIFORMIZER_FACTS = prove
 (`!(r:A ring) m t.
        DVR r /\ maximal_ideal r m /\ ring_irreducible r t
        ==> t IN ring_carrier r /\ t IN m /\
            (!k. ring_pow r t k IN ideal_pow r m k) /\
            (!k z. z IN ideal_pow r m k
                   ==> ?a. a IN ring_carrier r /\
                           z = ring_mul r (ring_pow r t k) a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_irreducible]; ALL_TAC] THEN
  SUBGOAL_THEN `(t:A) IN m` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `t:A`]
      DVR_MAXIMAL_IDEAL_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[IN_IDEAL_GENERATED_SELF];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_IN_IDEAL_POW] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `t:A`]
    DVR_IN_IDEAL_POW_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[ring_divides] THEN MESON_TAC[]);;

let PRINCIPAL_UNITS_PRIME_ROOT_MID = prove
 (`!(r:A ring) m p e1 t u v.
        DVR r /\ maximal_ideal r m /\ prime p /\
        ring_irreducible r t /\ ring_unit r u /\
        ring_of_num r p = ring_mul r u (ring_pow r t ((p - 1) * e1)) /\
        ~(e1 = 0) /\
        (!a. a IN ring_carrier r
             ==> ?b. b IN ring_carrier r /\
                     ring_sub r (ring_add r (ring_pow r b p)
                                            (ring_mul r u b)) a IN m) /\
        v IN principal_units r m (p * e1)
        ==> ?x. x IN principal_units r m e1 /\
                ring_sub r (ring_pow r x p) v IN ideal_pow r m (p * e1 + 1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pu" o SYM)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "as")
     ASSUME_TAC)))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `t:A`] DVR_UNIFORMIZER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "tk") (LABEL_TAC "cof")))) THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier r` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit r (u:A)` THEN SIMP_TAC[ring_unit]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i l (z:A). i <= l /\ z IN ideal_pow r m l ==> z IN ideal_pow r m i`
  (LABEL_TAC "mono") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `i:num`; `l:num`]
      IDEAL_POW_ANTIMONO) THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit r (v:A) /\ v IN ring_carrier r /\
    ring_sub r v (ring_1 r) IN ideal_pow r m (p * e1)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(v:A) IN principal_units r m (p * e1)` THEN
    REWRITE_TAC[principal_units; IN_ELIM_THM] THEN SIMP_TAC[ring_unit];
    ALL_TAC] THEN
  USE_THEN "cof" (MP_TAC o SPECL
   [`p * e1:num`; `ring_sub r v (ring_1 r):A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  USE_THEN "as" (MP_TAC o SPEC `a:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_add r (ring_1 r) (ring_mul r b (ring_pow r t e1)):A` THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `t:A`; `p:num`; `u:A`;
                 `(p - 1) * e1`; `e1:num`; `b:A`]
    PRINCIPAL_UNITS_PRIME_POW_EXPANSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `w:A`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`p:num`; `e1:num`] NUM_PRED_MUL_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `e1 * p = p * e1` SUBST_ALL_TAC THENL
   [MATCH_ACCEPT_TAC MULT_SYM; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC PRINCIPAL_UNITS_PRIME_ROOT_LEMMA THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_MUL; RING_POW] THEN
  CONJ_TAC THENL
   [USE_THEN "mono" MATCH_MP_TAC THEN
    EXISTS_TAC `(p - 1) * e1 + e1 + e1` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub r
     (ring_add r (ring_mul r (ring_pow r b p) (ring_pow r t (p * e1)))
                 (ring_mul r (ring_mul r u b) (ring_pow r t (p * e1))))
     (ring_mul r (ring_pow r t (p * e1)) a):A =
    ring_mul r
     (ring_sub r (ring_add r (ring_pow r b p) (ring_mul r u b)) a)
     (ring_pow r t (p * e1))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_sub r (ring_add r (ring_mul r bp tq) (ring_mul r ub tq))
                 (ring_mul r tq a):A =
      ring_mul r (ring_sub r (ring_add r bp ub) a) tq`) THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN MATCH_MP_TAC RING_MUL_IN_IDEAL_POW THEN
  ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; IDEAL_POW_1]);;

(* ------------------------------------------------------------------------- *)
(* The groups U k: products, inverses, monotonicity; x / y lies in U k when  *)
(* x - y lies in m^k; a root to precision n of v / x^p in a deeper level     *)
(* improves the root x of v.                                                 *)
(* ------------------------------------------------------------------------- *)

let PRINCIPAL_UNITS_IMP_UNIT = prove
 (`!(r:A ring) m k x. x IN principal_units r m k ==> ring_unit r x`,
  REWRITE_TAC[principal_units; IN_ELIM_THM] THEN SIMP_TAC[]);;

let PRINCIPAL_UNITS_MUL = prove
 (`!(r:A ring) m k x y.
        x IN principal_units r m k /\ y IN principal_units r m k
        ==> ring_mul r x y IN principal_units r m k`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `k:num`]
    PRINCIPAL_UNITS_SUBGROUP) THEN
  REWRITE_TAC[subgroup_of; UNIT_GROUP] THEN MESON_TAC[]);;

let PRINCIPAL_UNITS_INV = prove
 (`!(r:A ring) m k x.
        x IN principal_units r m k
        ==> ring_inv r x IN principal_units r m k`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `k:num`]
    PRINCIPAL_UNITS_SUBGROUP) THEN
  REWRITE_TAC[subgroup_of; UNIT_GROUP] THEN MESON_TAC[]);;

let PRINCIPAL_UNITS_RING_1 = prove
 (`!(r:A ring) m k. ring_1 r IN principal_units r m k`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `k:num`]
    PRINCIPAL_UNITS_SUBGROUP) THEN
  REWRITE_TAC[subgroup_of; UNIT_GROUP] THEN MESON_TAC[]);;

let PRINCIPAL_UNITS_MONO = prove
 (`!(r:A ring) m k l x.
        ring_ideal r m /\ k <= l /\ x IN principal_units r m l
        ==> x IN principal_units r m k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `k:num`; `l:num`]
    PRINCIPAL_UNITS_ANTIMONO) THEN
  ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN ASM SET_TAC[]);;

let PRINCIPAL_UNITS_CONGRUENT = prove
 (`!(r:A ring) m k x y.
        ring_unit r x /\ ring_unit r y /\
        ring_sub r x y IN ideal_pow r m k
        ==> ring_mul r x (ring_inv r y) IN principal_units r m k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `k:num`; `x:A`; `y:A`]
    PRINCIPAL_UNITS_DIV) THEN
  ASM_REWRITE_TAC[group_div; UNIT_GROUP]);;

let PRINCIPAL_UNITS_PRIME_ROOT_COMBINE = prove
 (`!(r:A ring) m p k k' n x z v.
        ring_ideal r m /\ k <= k' /\
        x IN principal_units r m k /\ z IN principal_units r m k' /\
        v IN ring_carrier r /\
        ring_sub r (ring_pow r z p)
                   (ring_mul r v (ring_inv r (ring_pow r x p))) IN
        ideal_pow r m n
        ==> ring_mul r x z IN principal_units r m k /\
            ring_sub r (ring_pow r (ring_mul r x z) p) v IN ideal_pow r m n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC PRINCIPAL_UNITS_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC PRINCIPAL_UNITS_MONO THEN EXISTS_TAC `k':num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit r (x:A) /\ ring_unit r (z:A)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRINCIPAL_UNITS_IMP_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier r /\ z IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `ring_unit r (x:A)`; UNDISCH_TAC `ring_unit r (z:A)`] THEN
    SIMP_TAC[ring_unit];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit r (ring_pow r x p:A) /\ ring_pow r x p IN ring_carrier r /\
    ring_inv r (ring_pow r x p) IN ring_carrier r /\
    ring_mul r (ring_pow r x p) (ring_inv r (ring_pow r x p)) = ring_1 r`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_POW; RING_POW; RING_INV; RING_MUL_RINV];
    ALL_TAC] THEN
  ABBREV_TAC `q:A = ring_pow r x p` THEN
  ASM_SIMP_TAC[RING_MUL_POW] THEN
  SUBGOAL_THEN
   `ring_sub r (ring_mul r q (ring_pow r z p)) v:A =
    ring_mul r q (ring_sub r (ring_pow r z p) (ring_mul r v (ring_inv r q)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `ring_mul r q qi = ring_1 r
      ==> ring_sub r (ring_mul r q zp) v:A =
          ring_mul r q (ring_sub r zp (ring_mul r v qi))`)) THEN
    ASM_SIMP_TAC[RING_POW];
    MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW]]);;

(* ------------------------------------------------------------------------- *)
(* Roots to every precision, by induction on the precision with the step     *)
(* above e/(p - 1); and exact roots in a complete ring, where the levels     *)
(* above 2 e are p-th powers (PRINCIPAL_UNITS_POW_SURJECTIVE).               *)
(* ------------------------------------------------------------------------- *)

let PRINCIPAL_UNITS_PRIME_ROOT_HIGH_APPROX = prove
 (`!(r:A ring) m p e k v n.
        DVR r /\ maximal_ideal r m /\ prime p /\
        ideal_generated r {ring_of_num r p} = ideal_pow r m e /\
        e < (p - 1) * k /\ v IN principal_units r m (k + e)
        ==> ?x. x IN principal_units r m k /\
                ring_sub r (ring_pow r x p) v IN ideal_pow r m n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRINCIPAL_UNITS_IMP_UNIT) THEN
  SUBGOAL_THEN `(v:A) IN ring_carrier r` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit r (v:A)` THEN SIMP_TAC[ring_unit]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. ?x:A. x IN principal_units r m k /\
              ring_sub r (ring_pow r x p) v IN ideal_pow r m ((k + e) + j)`
  MP_TAC THENL
   [INDUCT_TAC THENL
     [EXISTS_TAC `ring_1 r:A` THEN
      REWRITE_TAC[PRINCIPAL_UNITS_RING_1; RING_POW_ONE; ADD_CLAUSES] THEN
      MP_TAC(ISPECL [`r:A ring`; `ideal_pow r (m:A->bool) (k + e)`;
                     `v:A`; `ring_1 r:A`] IN_RING_IDEAL_SUB_SYM) THEN
      ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW; RING_1] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `(v:A) IN principal_units r m (k + e)` THEN
      REWRITE_TAC[principal_units; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_unit r (ring_pow r x p:A)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_UNIT_POW THEN
      MATCH_MP_TAC PRINCIPAL_UNITS_IMP_UNIT THEN
      MAP_EVERY EXISTS_TAC [`m:A->bool`; `k:num`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul r v (ring_inv r (ring_pow r x p)):A IN
      principal_units r m ((k + j) + e)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC PRINCIPAL_UNITS_CONGRUENT THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(k + j) + e = (k + e) + j` SUBST1_TAC THENL
       [ARITH_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `ideal_pow r (m:A->bool) ((k + e) + j)`;
                     `ring_pow r x p:A`; `v:A`] IN_RING_IDEAL_SUB_SYM) THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_POW] THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `ring_unit r (ring_pow r x p:A)` THEN
        SIMP_TAC[ring_unit];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `m:A->bool`; `p:num`; `e:num`; `k + j:num`;
      `ring_mul r v (ring_inv r (ring_pow r x p)):A`]
     PRINCIPAL_UNITS_PRIME_ROOT_HIGH) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[LEFT_ADD_DISTRIB] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_mul r x z:A` THEN
    SUBGOAL_THEN `(k + e) + SUC j = (k + j) + e + 1` SUBST1_TAC THENL
     [ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC PRINCIPAL_UNITS_PRIME_ROOT_COMBINE THEN
    EXISTS_TAC `k + j:num` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    DISCH_THEN(MP_TAC o SPEC `n:num`) THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `n:num`; `(k + e) + n`]
      IDEAL_POW_ANTIMONO) THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; ARITH_RULE `n <= (k + e) + n`] THEN
    ASM SET_TAC[]]);;

let PRINCIPAL_UNITS_PRIME_ROOT_MID_APPROX = prove
 (`!(r:A ring) m p e1 t u v n.
        DVR r /\ maximal_ideal r m /\ prime p /\
        ring_irreducible r t /\ ring_unit r u /\
        ring_of_num r p = ring_mul r u (ring_pow r t ((p - 1) * e1)) /\
        ~(e1 = 0) /\
        (!a. a IN ring_carrier r
             ==> ?b. b IN ring_carrier r /\
                     ring_sub r (ring_add r (ring_pow r b p)
                                            (ring_mul r u b)) a IN m) /\
        v IN principal_units r m (p * e1)
        ==> ?x. x IN principal_units r m e1 /\
                ring_sub r (ring_pow r x p) v IN ideal_pow r m n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRINCIPAL_UNITS_IMP_UNIT) THEN
  SUBGOAL_THEN `(v:A) IN ring_carrier r` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit r (v:A)` THEN SIMP_TAC[ring_unit]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `p:num`; `e1:num`; `t:A`; `u:A`;
                 `v:A`] PRINCIPAL_UNITS_PRIME_ROOT_MID) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ideal_generated r {ring_of_num r p:A} = ideal_pow r m ((p - 1) * e1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DVR_IDEAL_GENERATED_UNIFORMIZER_POW THEN
    MAP_EVERY EXISTS_TAC [`t:A`; `u:A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit r (ring_pow r x p:A)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_POW THEN
    MATCH_MP_TAC PRINCIPAL_UNITS_IMP_UNIT THEN
    MAP_EVERY EXISTS_TAC [`m:A->bool`; `e1:num`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `e1:num`] NUM_PRED_MUL_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul r v (ring_inv r (ring_pow r x p)):A IN
    principal_units r m ((e1 + 1) + (p - 1) * e1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PRINCIPAL_UNITS_CONGRUENT THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(e1 + 1) + (p - 1) * e1 = p * e1 + 1` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `ideal_pow r (m:A->bool) (p * e1 + 1)`;
                   `ring_pow r x p:A`; `v:A`] IN_RING_IDEAL_SUB_SYM) THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_POW] THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `ring_unit r (ring_pow r x p:A)` THEN
      SIMP_TAC[ring_unit];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `m:A->bool`; `p:num`; `(p - 1) * e1`; `e1 + 1`;
    `ring_mul r v (ring_inv r (ring_pow r x p)):A`; `n:num`]
   PRINCIPAL_UNITS_PRIME_ROOT_HIGH_APPROX) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_mul r x z:A` THEN
  MATCH_MP_TAC PRINCIPAL_UNITS_PRIME_ROOT_COMBINE THEN
  EXISTS_TAC `e1 + 1` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let PRINCIPAL_UNITS_PRIME_ROOT_LIMIT = prove
 (`!(r:A ring) m p e k v.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\ prime p /\
        ideal_generated r {ring_of_num r p} = ideal_pow r m e /\
        ring_unit r v /\
        (!n. ?x. x IN principal_units r m k /\
                 ring_sub r (ring_pow r x p) v IN ideal_pow r m n)
        ==> ?x. x IN principal_units r m k /\ ring_pow r x p = v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `(v:A) IN ring_carrier r` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit r (v:A)` THEN SIMP_TAC[ring_unit]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(k + e + 1) + e`) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_unit r (x:A)` ASSUME_TAC THENL
   [MATCH_MP_TAC PRINCIPAL_UNITS_IMP_UNIT THEN
    MAP_EVERY EXISTS_TAC [`m:A->bool`; `k:num`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:A) IN ring_carrier r /\ ring_unit r (ring_pow r x p) /\
    ring_pow r x p IN ring_carrier r /\
    ring_inv r (ring_pow r x p) IN ring_carrier r /\
    ring_mul r (ring_pow r x p) (ring_inv r (ring_pow r x p)) = ring_1 r`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(x:A) IN ring_carrier r` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_unit r (x:A)` THEN SIMP_TAC[ring_unit]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_UNIT_POW; RING_POW; RING_INV; RING_MUL_RINV];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `m:A->bool`; `p:num`; `e:num`; `k + e + 1`;
    `ring_mul r v (ring_inv r (ring_pow r x p)):A`]
   PRINCIPAL_UNITS_POW_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC PRINCIPAL_UNITS_CONGRUENT THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `ideal_pow r (m:A->bool) ((k + e + 1) + e)`;
      `ring_pow r x p:A`; `v:A`] IN_RING_IDEAL_SUB_SYM) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_mul r x z:A` THEN CONJ_TAC THENL
   [MATCH_MP_TAC PRINCIPAL_UNITS_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC PRINCIPAL_UNITS_MONO THEN EXISTS_TAC `k + e + 1` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier r` ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_unit r (z:A)` MP_TAC THENL
     [MATCH_MP_TAC PRINCIPAL_UNITS_IMP_UNIT THEN
      MAP_EVERY EXISTS_TAC [`m:A->bool`; `k + e + 1`] THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[ring_unit]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_POW] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
   `ring_mul r q qi = ring_1 r
    ==> ring_mul r q (ring_mul r v qi):A = v`)) THEN
  ASM_REWRITE_TAC[]);;

let PRINCIPAL_UNITS_PRIME_POW_SURJECTIVE = prove
 (`!(r:A ring) m p e k v.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\ prime p /\
        ideal_generated r {ring_of_num r p} = ideal_pow r m e /\
        e < (p - 1) * k /\ v IN principal_units r m (k + e)
        ==> ?x. x IN principal_units r m k /\ ring_pow r x p = v`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PRINCIPAL_UNITS_PRIME_ROOT_LIMIT THEN
  EXISTS_TAC `e:num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[PRINCIPAL_UNITS_IMP_UNIT];
    GEN_TAC THEN MATCH_MP_TAC PRINCIPAL_UNITS_PRIME_ROOT_HIGH_APPROX THEN
    EXISTS_TAC `e:num` THEN ASM_REWRITE_TAC[]]);;

let PRINCIPAL_UNITS_PRIME_POW_SURJECTIVE_MID = prove
 (`!(r:A ring) m p e1 t u v.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\ prime p /\
        ring_irreducible r t /\ ring_unit r u /\
        ring_of_num r p = ring_mul r u (ring_pow r t ((p - 1) * e1)) /\
        ~(e1 = 0) /\
        (!a. a IN ring_carrier r
             ==> ?b. b IN ring_carrier r /\
                     ring_sub r (ring_add r (ring_pow r b p)
                                            (ring_mul r u b)) a IN m) /\
        v IN principal_units r m (p * e1)
        ==> ?x. x IN principal_units r m e1 /\ ring_pow r x p = v`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PRINCIPAL_UNITS_PRIME_ROOT_LIMIT THEN
  EXISTS_TAC `(p - 1) * e1` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC DVR_IDEAL_GENERATED_UNIFORMIZER_POW THEN
    MAP_EVERY EXISTS_TAC [`t:A`; `u:A`] THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[PRINCIPAL_UNITS_IMP_UNIT];
    GEN_TAC THEN MATCH_MP_TAC PRINCIPAL_UNITS_PRIME_ROOT_MID_APPROX THEN
    MAP_EVERY EXISTS_TAC [`t:A`; `u:A`] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Units modulo p-th powers, for a perfect residue field. A unit of level    *)
(* l >= 1 that is neither at the top nor of exact level prime to p has       *)
(* exact level p n with n below e/(p - 1), and dividing by a p-th power      *)
(* raises its level; the top is reached after at most p e steps. A unit is   *)
(* a p-th power times a principal unit.                                      *)
(* ------------------------------------------------------------------------- *)

let PRINCIPAL_UNITS_PRIME_POW_TIMES_LEVEL = prove
 (`!(r:A ring) m p e.
        DVR r /\ maximal_ideal r m /\ prime p /\
        ideal_generated r {ring_of_num r p} = ideal_pow r m e /\
        (!a. a IN ring_carrier r
             ==> ?b. b IN ring_carrier r /\
                     ring_sub r (ring_pow r b p) a IN m)
        ==> !k l v.
                p * e <= l + k /\ ~(l = 0) /\ v IN principal_units r m l
                ==> ?y w. ring_unit r y /\
                          v = ring_mul r (ring_pow r y p) w /\
                          ((!l. (p - 1) * l <= p * e
                                ==> w IN principal_units r m l) \/
                           (?l. ~(p divides l) /\ (p - 1) * l < p * e /\
                                w IN principal_units r m l /\
                                ~(w IN principal_units r m (l + 1))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `!l. l <= (p - 1) * l` (LABEL_TAC "le1") THENL
   [GEN_TAC THEN
    MP_TAC(SPECL [`1`; `p - 1`; `l:num`; `l:num`] LE_MULT2) THEN
    REWRITE_TAC[MULT_CLAUSES; LE_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l (v:A). v IN principal_units r m l ==> v IN ring_carrier r`
  (LABEL_TAC "car") THENL
   [REWRITE_TAC[principal_units; IN_ELIM_THM] THEN SIMP_TAC[ring_unit];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [MAP_EVERY X_GEN_TAC [`l:num`; `v:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(v:A) IN ring_carrier r` ASSUME_TAC THENL
     [USE_THEN "car" MATCH_MP_TAC THEN EXISTS_TAC `l:num` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`ring_1 r:A`; `v:A`] THEN
    ASM_SIMP_TAC[RING_UNIT_1; RING_POW_ONE; RING_MUL_LID] THEN
    DISJ1_TAC THEN X_GEN_TAC `l':num` THEN DISCH_TAC THEN
    MATCH_MP_TAC PRINCIPAL_UNITS_MONO THEN EXISTS_TAC `l:num` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "le1" (MP_TAC o SPEC `l':num`) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `v:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v:A) IN ring_carrier r` ASSUME_TAC THENL
   [USE_THEN "car" MATCH_MP_TAC THEN EXISTS_TAC `l:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `p * e <= (p - 1) * l` THENL
   [MAP_EVERY EXISTS_TAC [`ring_1 r:A`; `v:A`] THEN
    ASM_SIMP_TAC[RING_UNIT_1; RING_POW_ONE; RING_MUL_LID] THEN
    DISJ1_TAC THEN X_GEN_TAC `l':num` THEN DISCH_TAC THEN
    MATCH_MP_TAC PRINCIPAL_UNITS_MONO THEN EXISTS_TAC `l:num` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`p - 1`; `l':num`; `l:num`] LE_MULT_LCANCEL) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `(v:A) IN principal_units r m (l + 1)` THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`l + 1`; `v:A`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `p divides l` THENL
   [ALL_TAC;
    MAP_EVERY EXISTS_TAC [`ring_1 r:A`; `v:A`] THEN
    ASM_SIMP_TAC[RING_UNIT_1; RING_POW_ONE; RING_MUL_LID] THEN
    DISJ2_TAC THEN EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [divides]) THEN
  SUBGOAL_THEN `~(n = 0) /\ (p - 1) * n < e` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(p * 0 = 0)` THEN REWRITE_TAC[MULT_CLAUSES];
      UNDISCH_TAC `~(p * e <= (p - 1) * p * n)` THEN
      SUBGOAL_THEN `(p - 1) * p * n = p * (p - 1) * n` SUBST1_TAC THENL
       [REWRITE_TAC[MULT_AC]; ALL_TAC] THEN
      REWRITE_TAC[LE_MULT_LCANCEL] THEN ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `p:num`; `e:num`; `n:num`; `v:A`]
    PRINCIPAL_UNITS_PRIME_ROOT_LOW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_unit r (x:A) /\ ring_unit r (v:A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PRINCIPAL_UNITS_IMP_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:A) IN ring_carrier r /\ ring_unit r (ring_pow r x p) /\
    ring_pow r x p IN ring_carrier r /\
    ring_inv r (ring_pow r x p) IN ring_carrier r /\
    ring_mul r (ring_pow r x p) (ring_inv r (ring_pow r x p)) = ring_1 r`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(x:A) IN ring_carrier r` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_unit r (x:A)` THEN SIMP_TAC[ring_unit];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_UNIT_POW; RING_POW; RING_INV; RING_MUL_RINV];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`p * n + 1`; `ring_mul r v (ring_inv r (ring_pow r x p)):A`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      ARITH_TAC;
      MATCH_MP_TAC PRINCIPAL_UNITS_CONGRUENT THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`r:A ring`; `ideal_pow r (m:A->bool) (p * n + 1)`;
        `ring_pow r x p:A`; `v:A`] IN_RING_IDEAL_SUB_SYM) THEN
      ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` (X_CHOOSE_THEN `w:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`ring_mul r x y:A`; `w:A`] THEN
  ASM_SIMP_TAC[RING_UNIT_MUL] THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier r` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit r (y:A)` THEN SIMP_TAC[ring_unit]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_POW] THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier r` ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN MP_TAC) THENL
     [DISCH_THEN(MP_TAC o SPEC `0`) THEN
      REWRITE_TAC[MULT_CLAUSES; LE_0];
      STRIP_TAC] THEN
    ASM_SMT_TAC[PRINCIPAL_UNITS_IMP_UNIT; ring_unit];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (GEN_ALL(RING_RULE
   `ring_mul r q qi = ring_1 r
    ==> ring_mul r v qi = ring_mul r yp w
        ==> v:A = ring_mul r (ring_mul r q yp) w`))) THEN
  EXISTS_TAC `ring_inv r (ring_pow r x p):A` THEN
  ASM_SIMP_TAC[RING_POW]);;

let DVR_UNIT_PRIME_POW_TIMES_LEVEL = prove
 (`!(r:A ring) m p e u.
        DVR r /\ maximal_ideal r m /\ prime p /\
        ideal_generated r {ring_of_num r p} = ideal_pow r m e /\
        (!a. a IN ring_carrier r
             ==> ?b. b IN ring_carrier r /\
                     ring_sub r (ring_pow r b p) a IN m) /\
        ring_unit r u
        ==> ?y v. ring_unit r y /\ u = ring_mul r (ring_pow r y p) v /\
                  ((!l. (p - 1) * l <= p * e
                        ==> v IN principal_units r m l) \/
                   (?l. ~(p divides l) /\ (p - 1) * l < p * e /\
                        v IN principal_units r m l /\
                        ~(v IN principal_units r m (l + 1))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "perf") ASSUME_TAC))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_PRIME_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier r` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit r (u:A)` THEN SIMP_TAC[ring_unit]; ALL_TAC] THEN
  USE_THEN "perf" (MP_TAC o SPEC `u:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_unit r (ring_pow r b p:A)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `u:A`; `ring_sub r (ring_pow r b p) u:A`]
      LOCAL_RING_UNIT_ADD_NONUNIT_UNIT) THEN
    ASM_SIMP_TAC[RING_SUB; RING_POW; RING_RULE
     `ring_add r u (ring_sub r bp u):A = bp`] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[DVR]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`;
                   `ring_sub r (ring_pow r b p) u:A`]
      RING_UNIT_NOT_IN_PRIME_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit r (b:A) /\ ring_pow r b p IN ring_carrier r /\
    ring_inv r (ring_pow r b p) IN ring_carrier r /\
    ring_mul r (ring_pow r b p) (ring_inv r (ring_pow r b p)) = ring_1 r`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_INV; RING_MUL_RINV] THEN
    MP_TAC(ISPECL [`r:A ring`; `b:A`; `p:num`] RING_UNIT_POW_EQ) THEN
    ASM_SIMP_TAC[ARITH_RULE `2 <= p ==> ~(p = 0)`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul r u (ring_inv r (ring_pow r b p)):A IN principal_units r m 1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PRINCIPAL_UNITS_CONGRUENT THEN
    ASM_SIMP_TAC[IDEAL_POW_1] THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `ring_pow r b p:A`; `u:A`]
      IN_RING_IDEAL_SUB_SYM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `p:num`; `e:num`]
    PRINCIPAL_UNITS_PRIME_POW_TIMES_LEVEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`p * e:num`; `1`; `ring_mul r u (ring_inv r (ring_pow r b p)):A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` (X_CHOOSE_THEN `w:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC [`ring_mul r b y:A`; `w:A`] THEN
  ASM_SIMP_TAC[RING_UNIT_MUL] THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier r` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit r (y:A)` THEN SIMP_TAC[ring_unit]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_POW] THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier r` ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN MP_TAC) THENL
     [DISCH_THEN(MP_TAC o SPEC `0`) THEN
      REWRITE_TAC[MULT_CLAUSES; LE_0];
      STRIP_TAC] THEN
    ASM_SMT_TAC[PRINCIPAL_UNITS_IMP_UNIT; ring_unit];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (GEN_ALL(RING_RULE
   `ring_mul r q qi = ring_1 r
    ==> ring_mul r v qi = ring_mul r yp w
        ==> v:A = ring_mul r (ring_mul r q yp) w`))) THEN
  EXISTS_TAC `ring_inv r (ring_pow r b p):A` THEN
  ASM_SIMP_TAC[RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* Change of the uniformizer. (z (1 + c z^h))^i = z^i + z^(i + h) c (i +     *)
(* c z^h k) for some k; summing over i, the terms above i0 are divisible by  *)
(* z^(i0 + h + 1), as are those below i0 when z^(i0 + 1) divides w i z^i,    *)
(* and the term at i0 gives i0 (w i0) c z^(i0 + h) modulo z^(i0 + 2 h).      *)
(* ------------------------------------------------------------------------- *)

let RING_POW_TWIST_TERM = prove
 (`!(r:A ring) z c h i.
        z IN ring_carrier r /\ c IN ring_carrier r
        ==> ?k. k IN ring_carrier r /\
                ring_pow r
                 (ring_mul r z
                   (ring_add r (ring_1 r) (ring_mul r c (ring_pow r z h)))) i =
                ring_add r (ring_pow r z i)
                 (ring_mul r (ring_pow r z (i + h))
                   (ring_mul r c
                     (ring_add r (ring_of_num r i)
                       (ring_mul r (ring_mul r c (ring_pow r z h)) k))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_mul r c (ring_pow r z h):A IN ring_carrier r`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_POW]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_mul r c (ring_pow r z h):A`; `i:num`]
    RING_POW_ONE_ADD_EXPANSION) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `k:A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `z:A`;
    `ring_add r (ring_1 r) (ring_mul r c (ring_pow r z h)):A`; `i:num`]
   RING_MUL_POW) THEN
  ASM_SIMP_TAC[RING_ADD; RING_1] THEN DISCH_THEN(K ALL_TAC) THEN
  ASM_SIMP_TAC[RING_POW_2; RING_POW_ADD] THEN
  MATCH_MP_TAC(RING_RULE
   `ring_mul r zi
      (ring_add r (ring_add r (ring_1 r) (ring_mul r ni (ring_mul r c zh)))
                  (ring_mul r (ring_mul r (ring_mul r c zh) (ring_mul r c zh))
                              k)):A =
    ring_add r zi
     (ring_mul r (ring_mul r zi zh)
       (ring_mul r c (ring_add r ni (ring_mul r (ring_mul r c zh) k))))`) THEN
  ASM_SIMP_TAC[RING_POW; RING_OF_NUM]);;

let RING_POWER_SUM_TWIST = prove
 (`!(r:A ring) z c h n i0 w.
        z IN ring_carrier r /\ c IN ring_carrier r /\
        (!i. i < n ==> w i IN ring_carrier r) /\
        i0 < n /\ ~(h = 0) /\
        (!i. 0 < i /\ i < i0
             ==> ring_divides r (ring_pow r z (i0 + 1))
                                (ring_mul r (w i) (ring_pow r z i)))
        ==> ring_divides r (ring_pow r z (i0 + h + 1))
             (ring_sub r
               (ring_sub r
                 (ring_sum r {i | i < n}
                   (\i. ring_mul r (w i)
                          (ring_pow r
                            (ring_mul r z
                              (ring_add r (ring_1 r)
                                 (ring_mul r c (ring_pow r z h)))) i)))
                 (ring_sum r {i | i < n}
                   (\i. ring_mul r (w i) (ring_pow r z i))))
               (ring_mul r (ring_of_num r i0)
                 (ring_mul r (w i0)
                   (ring_mul r c (ring_pow r z (i0 + h))))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "low")))))) THEN
  SUBGOAL_THEN
   `ring_mul r z (ring_add r (ring_1 r) (ring_mul r c (ring_pow r z h))):A
    IN ring_carrier r`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MUL THEN
    ASM_SIMP_TAC[RING_ADD; RING_1; RING_MUL; RING_POW];
    ALL_TAC] THEN
  ABBREV_TAC
   `zt:A = ring_mul r z
            (ring_add r (ring_1 r) (ring_mul r c (ring_pow r z h)))` THEN
  ABBREV_TAC
   `mm:A = ring_mul r (ring_of_num r i0)
            (ring_mul r (w(i0:num))
                (ring_mul r c (ring_pow r z (i0 + h))))` THEN
  SUBGOAL_THEN `(mm:A) IN ring_carrier r` ASSUME_TAC THENL
   [EXPAND_TAC "mm" THEN MATCH_MP_TAC RING_MUL THEN
    REWRITE_TAC[RING_OF_NUM] THEN MATCH_MP_TAC RING_MUL THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW];
    ALL_TAC] THEN
  ABBREV_TAC
   `df = \i. ring_sub r (ring_mul r ((w:num->A) i) (ring_pow r zt i))
                        (ring_mul r (w i) (ring_pow r z i))` THEN
  SUBGOAL_THEN `!i. i < n ==> (df:num->A) i IN ring_carrier r`
  ASSUME_TAC THENL
   [EXPAND_TAC "df" THEN ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_POW];
    ALL_TAC] THEN
  ABBREV_TAC `jd = ideal_generated r {ring_pow r (z:A) (i0 + h + 1)}` THEN
  SUBGOAL_THEN
   `ring_ideal r (jd:A->bool) /\
    (!x. ring_divides r (ring_pow r z (i0 + h + 1)) x ==> x IN jd) /\
    (!x. x IN jd ==> ring_divides r (ring_pow r z (i0 + h + 1)) x)`
  (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (LABEL_TAC "J2") (LABEL_TAC "J3"))) THENL
   [EXPAND_TAC "jd" THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; IN_IDEAL_GENERATED_SING_EQ;
                 RING_POW];
    ALL_TAC] THEN
  USE_THEN "J3" MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `ring_sub r
     (ring_sum r {i | i < n} (\i. ring_mul r ((w:num->A) i) (ring_pow r zt i)))
     (ring_sum r {i | i < n} (\i. ring_mul r (w i) (ring_pow r z i))) =
    ring_sum r {i | i < n} df`
  SUBST1_TAC THENL
   [W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[RING_MUL; RING_POW];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    EXPAND_TAC "df" THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub r (ring_sum r {i | i < n} (df:num->A)) mm =
    ring_add r (ring_sub r (df i0) mm)
               (ring_sum r ({i | i < n} DELETE i0) df)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `df:num->A`; `{i:num | i < n}`; `i0:num`]
      RING_SUM_DELETE) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(RING_RULE
     `ring_sub r s mm:A =
      ring_add r (ring_sub r d mm) (ring_sub r s d)`) THEN
    ASM_SIMP_TAC[RING_SUM];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `z:A`; `c:A`; `h:num`; `i0:num`]
      RING_POW_TWIST_TERM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:A` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `mm:A`)) THEN
    EXPAND_TAC "df" THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "J2" MATCH_MP_TAC THEN
    SUBGOAL_THEN
     `ring_sub r
      (ring_sub r
       (ring_mul r (w i0)
         (ring_add r (ring_pow r z i0)
           (ring_mul r (ring_pow r z (i0 + h))
             (ring_mul r c
               (ring_add r (ring_of_num r i0)
                 (ring_mul r (ring_mul r c (ring_pow r z h)) k))))))
       (ring_mul r (w i0) (ring_pow r z i0)))
      (ring_mul r (ring_of_num r i0)
        (ring_mul r (w i0) (ring_mul r c (ring_pow r z (i0 + h))))):A =
      ring_mul r (ring_mul r (w i0) (ring_mul r c (ring_mul r c k)))
                 (ring_pow r z ((i0 + h) + h))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_POW_ADD; RING_POW] THEN
      MATCH_MP_TAC(RING_RULE
       `ring_sub r
         (ring_sub r
           (ring_mul r wi
             (ring_add r zi
               (ring_mul r (ring_mul r zi zh)
                 (ring_mul r c
                   (ring_add r ni (ring_mul r (ring_mul r c zh) k))))))
           (ring_mul r wi zi))
         (ring_mul r ni (ring_mul r wi (ring_mul r c (ring_mul r zi zh)))):A =
        ring_mul r (ring_mul r wi (ring_mul r c (ring_mul r c k)))
                   (ring_mul r (ring_mul r zi zh) zh)`) THEN
      ASM_SIMP_TAC[RING_POW; RING_OF_NUM];
      MATCH_MP_TAC RING_DIVIDES_LMUL THEN
      ASM_SIMP_TAC[RING_MUL] THEN MATCH_MP_TAC RING_DIVIDES_POW_LE THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_SUM THEN
  ASM_REWRITE_TAC[IN_DELETE; IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ASM_CASES_TAC `i = 0` THENL
   [EXPAND_TAC "df" THEN ASM_REWRITE_TAC[ring_pow] THEN
    SUBGOAL_THEN `(w:num->A) 0 IN ring_carrier r` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_MUL; RING_1; IN_RING_IDEAL_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `z:A`; `c:A`; `h:num`; `i:num`]
    RING_POW_TWIST_TERM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_mul r c
     (ring_add r (ring_of_num r i)
       (ring_mul r (ring_mul r c (ring_pow r z h)) k)):A IN ring_carrier r`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_ADD THEN REWRITE_TAC[RING_OF_NUM] THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW];
    ALL_TAC] THEN
  EXPAND_TAC "df" THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "J2" MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `ring_sub r
     (ring_mul r (w i)
       (ring_add r (ring_pow r z i)
         (ring_mul r (ring_pow r z (i + h))
           (ring_mul r c
             (ring_add r (ring_of_num r i)
               (ring_mul r (ring_mul r c (ring_pow r z h)) k))))))
     (ring_mul r (w i) (ring_pow r z i)):A =
    ring_mul r (ring_mul r (w i) (ring_pow r z i))
     (ring_mul r (ring_pow r z h)
       (ring_mul r c
         (ring_add r (ring_of_num r i)
           (ring_mul r (ring_mul r c (ring_pow r z h)) k))))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_POW_ADD; RING_POW] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_sub r
       (ring_mul r wi (ring_add r zi (ring_mul r (ring_mul r zi zh) x)))
       (ring_mul r wi zi):A =
      ring_mul r (ring_mul r wi zi) (ring_mul r zh x)`) THEN
    ASM_SIMP_TAC[RING_POW; RING_OF_NUM; RING_MUL; RING_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN `i0 + h + 1 = (i0 + 1) + h` SUBST1_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `z:A`; `i0 + 1`; `h:num`] RING_POW_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_DIVIDES_MUL2 THEN
  CONJ_TAC THENL
   [ASM_CASES_TAC `i:num < i0` THENL
     [USE_THEN "low" MATCH_MP_TAC THEN ASM_ARITH_TAC;
      MATCH_MP_TAC RING_DIVIDES_LMUL THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC RING_DIVIDES_POW_LE THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC];
    MATCH_MP_TAC RING_DIVIDES_RMUL THEN
    ASM_SIMP_TAC[RING_DIVIDES_REFL; RING_POW]]);;

(* ------------------------------------------------------------------------- *)
(* In a discrete valuation ring with uniformizer t and (p) = m^e: if p       *)
(* divides w i for 0 < i < i0, w i0 is a unit and i0 < e is prime to p, the  *)
(* sums for c and c' differ by t^(i0 + h) times i0 (w i0) (c - c') + t q, a  *)
(* unit when c - c' is one. If a - b is a unit times t^(k + l) and b a unit  *)
(* times t^k, then a = q b with q of exact level l. This gives the quotient  *)
(* of the two sums when w 0 is a unit (the sums are units), and when p       *)
(* divides w 0 and w 1 is a unit (the sums are units times t).               *)
(* ------------------------------------------------------------------------- *)

let DVR_POWER_SUM_TWIST_DIFFERENCE = prove
 (`!(r:A ring) m t p e n i0 h w c c'.
        DVR r /\ maximal_ideal r m /\ ring_irreducible r t /\ prime p /\
        ideal_generated r {ring_of_num r p} = ideal_pow r m e /\
        i0 < n /\ i0 < e /\ ~(p divides i0) /\ ~(h = 0) /\
        (!i. i < n ==> w i IN ring_carrier r) /\
        (!i. 0 < i /\ i < i0 ==> ring_divides r (ring_of_num r p) (w i)) /\
        ring_unit r (w i0) /\
        c IN ring_carrier r /\ c' IN ring_carrier r /\
        ring_unit r (ring_sub r c c')
        ==> ?v. ring_unit r v /\
                ring_sub r
                 (ring_sum r {i | i < n}
                   (\i. ring_mul r (w i)
                          (ring_pow r
                            (ring_mul r t
                              (ring_add r (ring_1 r)
                                 (ring_mul r c (ring_pow r t h)))) i)))
                 (ring_sum r {i | i < n}
                   (\i. ring_mul r (w i)
                          (ring_pow r
                            (ring_mul r t
                              (ring_add r (ring_1 r)
                                 (ring_mul r c' (ring_pow r t h)))) i))) =
                ring_mul r v (ring_pow r t (i0 + h))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "pw") STRIP_ASSUME_TAC))))))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_PRIME_IDEAL) THEN
  SUBGOAL_THEN
   `(t:A) IN ring_carrier r /\ ~ring_unit r t /\ local_ring r /\
    integral_domain r`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_irreducible; DVR; PID_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_divides r (ring_pow r t e) (ring_of_num r p:A)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `t:A`; `e:num`;
                   `ring_of_num r p:A`] DVR_IN_IDEAL_POW_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    REWRITE_TAC[IN_IDEAL_GENERATED_SELF; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. 0 < i /\ i < i0
        ==> ring_divides r (ring_pow r t (i0 + 1))
                           (ring_mul r ((w:num->A) i) (ring_pow r t i))`
  (LABEL_TAC "low") THENL
   [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC RING_DIVIDES_RMUL THEN ASM_SIMP_TAC[RING_POW] THEN
    TRANS_TAC RING_DIVIDES_TRANS `ring_pow r (t:A) e` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_DIVIDES_POW_LE THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC;
      TRANS_TAC RING_DIVIDES_TRANS `ring_of_num r p:A` THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "pw" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `t:A`; `c':A`; `h:num`; `n:num`; `i0:num`;
                 `w:num->A`] RING_POWER_SUM_TWIST) THEN
  MP_TAC(ISPECL [`r:A ring`; `t:A`; `c:A`; `h:num`; `n:num`; `i0:num`;
                 `w:num->A`] RING_POWER_SUM_TWIST) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `xc:A = ring_sum r {i | i < n}
            (\i. ring_mul r (w i)
                   (ring_pow r
                     (ring_mul r t
                       (ring_add r (ring_1 r)
                          (ring_mul r c (ring_pow r t h)))) i))` THEN
  ABBREV_TAC
   `xd:A = ring_sum r {i | i < n}
            (\i. ring_mul r (w i)
                   (ring_pow r
                     (ring_mul r t
                       (ring_add r (ring_1 r)
                          (ring_mul r c' (ring_pow r t h)))) i))` THEN
  ABBREV_TAC
   `s:A = ring_sum r {i | i < n} (\i. ring_mul r (w i) (ring_pow r t i))` THEN
  SUBGOAL_THEN
   `(xc:A) IN ring_carrier r /\ xd IN ring_carrier r /\ s IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["xc"; "xd"; "s"] THEN REWRITE_TAC[RING_SUM];
    ALL_TAC] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(w:num->A) i0 IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `ring_sub r (ring_sub r xc s)
       (ring_mul r (ring_of_num r i0)
         (ring_mul r (w(i0:num)) (ring_mul r c (ring_pow r t (i0 + h))))):A`;
    `ring_sub r (ring_sub r xd s)
       (ring_mul r (ring_of_num r i0)
         (ring_mul r (w(i0:num)) (ring_mul r c' (ring_pow r t (i0 + h))))):A`;
    `ring_pow r (t:A) (i0 + h + 1)`] RING_DIVIDES_SUB) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `i0 + h + 1 = (i0 + h) + 1` SUBST1_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_ADD; RING_POW_1] THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC o
    CONJUNCT2 o CONJUNCT2) THEN
  EXISTS_TAC
   `ring_add r
     (ring_mul r (ring_of_num r i0)
        (ring_mul r (w(i0:num)) (ring_sub r c c')))
     (ring_mul r t q):A` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LOCAL_RING_UNIT_ADD_NONUNIT_UNIT THEN
    ASM_SIMP_TAC[RING_MUL; RING_UNIT_MUL_EQ; RING_OF_NUM; RING_SUB] THEN
    MP_TAC(ISPECL [`r:A ring`; `p:num`; `i0:num`]
      LOCAL_RING_UNIT_OF_NUM_COPRIME) THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN
    MATCH_MP_TAC(TAUT `~a ==> a \/ b ==> b`) THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `ring_of_num r p:A`]
      RING_UNIT_NOT_IN_PRIME_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `b ==> (a ==> ~b) ==> ~a`) THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `1`; `e:num`]
      IDEAL_POW_ANTIMONO) THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; IDEAL_POW_1;
                 ARITH_RULE `i0 < e ==> 1 <= e`] THEN
    MATCH_MP_TAC(SET_RULE `(x:A) IN s ==> s SUBSET t ==> x IN t`) THEN
    UNDISCH_TAC
     `ideal_generated r {ring_of_num r p:A} = ideal_pow r m e` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_IDEAL_GENERATED_SELF; RING_OF_NUM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && can (find_term ((=) `q:A`)) (concl th))) THEN
  MATCH_MP_TAC(RING_RULE
   `ring_sub r
     (ring_sub r (ring_sub r xc s)
        (ring_mul r ni (ring_mul r wi (ring_mul r c tq))))
     (ring_sub r (ring_sub r xd s)
        (ring_mul r ni (ring_mul r wi (ring_mul r d tq)))):A =
    ring_mul r (ring_mul r tq t) q
    ==> ring_sub r xc xd =
        ring_mul r
         (ring_add r (ring_mul r ni (ring_mul r wi (ring_sub r c d)))
                     (ring_mul r t q)) tq`) THEN
  ASM_SIMP_TAC[RING_POW; RING_OF_NUM; RING_MUL]);;

let DVR_EXACT_LEVEL_QUOTIENT = prove
 (`!(r:A ring) m t k l v v' a b.
        DVR r /\ maximal_ideal r m /\ ring_irreducible r t /\
        ring_unit r v /\ ring_unit r v' /\ ~(l = 0) /\
        a IN ring_carrier r /\ b = ring_mul r v' (ring_pow r t k) /\
        ring_sub r a b = ring_mul r v (ring_pow r t (k + l))
        ==> ?q. q IN principal_units r m l /\
                ~(q IN principal_units r m (l + 1)) /\
                a = ring_mul r q b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC
   `ring_add r (ring_1 r)
     (ring_mul r (ring_mul r v (ring_inv r v')) (ring_pow r t l)):A` THEN
  REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `m:A->bool`; `t:A`; `l:num`;
      `ring_add r (ring_1 r)
        (ring_mul r (ring_mul r v (ring_inv r v')) (ring_pow r t l)):A`]
     PRINCIPAL_UNITS_EXACT_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `ring_mul r v (ring_inv r v'):A` THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(v:A) IN ring_carrier r /\ v' IN ring_carrier r /\ t IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `ring_unit r (v:A)` THEN SIMP_TAC[ring_unit];
      UNDISCH_TAC `ring_unit r (v':A)` THEN SIMP_TAC[ring_unit];
      UNDISCH_TAC `ring_irreducible r (t:A)` THEN
      SIMP_TAC[ring_irreducible]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv r v':A IN ring_carrier r /\
    ring_mul r v' (ring_inv r v') = ring_1 r`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_MUL_RINV]; ALL_TAC] THEN
  UNDISCH_TAC
   `ring_sub r a b:A = ring_mul r v (ring_pow r t (k + l))` THEN
  ASM_SIMP_TAC[RING_POW_ADD] THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_IMP] (RING_RULE
   `ring_mul r v' vi = ring_1 r
    ==> ring_sub r a (ring_mul r v' tk) = ring_mul r v (ring_mul r tk tl)
        ==> a:A =
            ring_mul r
             (ring_add r (ring_1 r) (ring_mul r (ring_mul r v vi) tl))
             (ring_mul r v' tk)`)) THEN
  ASM_SIMP_TAC[RING_POW]);;

let DVR_POWER_SUM_TWIST_UNIT = prove
 (`!(r:A ring) m t n h w c.
        DVR r /\ maximal_ideal r m /\ ring_irreducible r t /\
        0 < n /\ (!i. i < n ==> w i IN ring_carrier r) /\
        ring_unit r (w 0) /\ c IN ring_carrier r
        ==> ring_unit r
             (ring_sum r {i | i < n}
               (\i. ring_mul r (w i)
                      (ring_pow r
                        (ring_mul r t
                          (ring_add r (ring_1 r)
                             (ring_mul r c (ring_pow r t h)))) i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_PRIME_IDEAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `t:A`] DVR_UNIFORMIZER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul r t (ring_add r (ring_1 r) (ring_mul r c (ring_pow r t h))):A
    IN m`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
    ASM_SIMP_TAC[RING_ADD; RING_1; RING_MUL; RING_POW];
    ALL_TAC] THEN
  ABBREV_TAC
   `zt:A = ring_mul r t
            (ring_add r (ring_1 r) (ring_mul r c (ring_pow r t h)))` THEN
  SUBGOAL_THEN `(zt:A) IN ring_carrier r` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] RING_IDEAL_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `tm = \i. ring_mul r ((w:num->A) i) (ring_pow r zt i)` THEN
  SUBGOAL_THEN `!i. i < n ==> (tm:num->A) i IN ring_carrier r`
  ASSUME_TAC THENL
   [EXPAND_TAC "tm" THEN ASM_SIMP_TAC[RING_MUL; RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `(tm:num->A) 0 = w 0` ASSUME_TAC THENL
   [EXPAND_TAC "tm" THEN REWRITE_TAC[ring_pow] THEN
    ASM_SIMP_TAC[RING_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `tm:num->A`; `{i:num | i < n}`; `0`]
    RING_SUM_DELETE) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(w:num->A) 0`;
    `ring_sub r (ring_sum r {i:num | i < n} (tm:num->A)) (w 0)`]
   LOCAL_RING_UNIT_ADD_NONUNIT_UNIT) THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUM; RING_RULE
   `ring_add r w0 (ring_sub r s w0):A = s`] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [UNDISCH_TAC `DVR(r:A ring)` THEN SIMP_TAC[DVR]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `m:A->bool`;
    `ring_sub r (ring_sum r {i:num | i < n} (tm:num->A)) (w 0)`]
   RING_UNIT_NOT_IN_PRIME_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `b ==> (a ==> ~b) ==> ~a`) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC IN_RING_IDEAL_SUM THEN
  ASM_REWRITE_TAC[IN_DELETE; IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN EXPAND_TAC "tm" THEN
  MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
  ASM_SIMP_TAC[RING_POW_IN_PRIME_IDEAL]);;

let DVR_POWER_SUM_TWIST_VALUATION_ONE = prove
 (`!(r:A ring) m t n h w c.
        DVR r /\ maximal_ideal r m /\ ring_irreducible r t /\
        1 < n /\ ~(h = 0) /\ (!i. i < n ==> w i IN ring_carrier r) /\
        ring_divides r (ring_pow r t 2) (w 0) /\ ring_unit r (w 1) /\
        c IN ring_carrier r
        ==> ?v. ring_unit r v /\
                ring_sum r {i | i < n}
                  (\i. ring_mul r (w i)
                         (ring_pow r
                           (ring_mul r t
                             (ring_add r (ring_1 r)
                                (ring_mul r c (ring_pow r t h)))) i)) =
                ring_mul r v (ring_pow r t 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(t:A) IN ring_carrier r /\ ~ring_unit r t /\ local_ring r`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `ring_irreducible r (t:A)` THEN SIMP_TAC[ring_irreducible];
      UNDISCH_TAC `ring_irreducible r (t:A)` THEN SIMP_TAC[ring_irreducible];
      UNDISCH_TAC `DVR(r:A ring)` THEN SIMP_TAC[DVR]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add r (ring_1 r) (ring_mul r c (ring_pow r t h)):A
    IN ring_carrier r /\
    ring_unit r (ring_add r (ring_1 r) (ring_mul r c (ring_pow r t h)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_ADD; RING_1; RING_MUL; RING_POW] THEN
    MATCH_MP_TAC LOCAL_RING_UNIT_ADD_NONUNIT THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; RING_UNIT_MUL_EQ; RING_UNIT_POW_EQ];
    ALL_TAC] THEN
  ABBREV_TAC
   `u0:A = ring_add r (ring_1 r) (ring_mul r c (ring_pow r t h))` THEN
  SUBGOAL_THEN `(w:num->A) 0 IN ring_carrier r /\ w 1 IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `tm = \i. ring_mul r ((w:num->A) i) (ring_pow r (ring_mul r t u0) i)` THEN
  SUBGOAL_THEN `!i. i < n ==> (tm:num->A) i IN ring_carrier r`
  ASSUME_TAC THENL
   [EXPAND_TAC "tm" THEN ASM_SIMP_TAC[RING_MUL; RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_divides r (ring_pow r t 2)
     (ring_sub r (ring_sum r {i:num | i < n} (tm:num->A)) (tm 1))`
  MP_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `tm:num->A`; `{i:num | i < n}`; `1`]
      RING_SUM_DELETE) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `ideal_generated r {ring_pow r (t:A) 2}`;
      `{i:num | i < n} DELETE 1`; `tm:num->A`] IN_RING_IDEAL_SUM) THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; IN_IDEAL_GENERATED_SING_EQ;
                 RING_POW] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_DELETE; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN EXPAND_TAC "tm" THEN
    ASM_CASES_TAC `i = 0` THENL
     [ASM_REWRITE_TAC[ring_pow] THEN ASM_SIMP_TAC[RING_MUL_RID];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_DIVIDES_LMUL THEN ASM_SIMP_TAC[] THEN
    ASM_SIMP_TAC[RING_MUL_POW] THEN MATCH_MP_TAC RING_DIVIDES_RMUL THEN
    ASM_SIMP_TAC[RING_POW] THEN MATCH_MP_TAC RING_DIVIDES_POW_LE THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `s2:A` STRIP_ASSUME_TAC o
    CONJUNCT2 o CONJUNCT2) THEN
  EXISTS_TAC
   `ring_add r (ring_mul r (w 1) u0) (ring_mul r t s2):A` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LOCAL_RING_UNIT_ADD_NONUNIT_UNIT THEN
    ASM_SIMP_TAC[RING_MUL; RING_UNIT_MUL_EQ; RING_UNIT_MUL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && can (find_term ((=) `s2:A`)) (concl th))) THEN
  EXPAND_TAC "tm" THEN ASM_SIMP_TAC[RING_POW_1; RING_POW_2; RING_MUL] THEN
  MATCH_MP_TAC(RING_RULE
   `ring_sub r x (ring_mul r w1 (ring_mul r t u0)):A =
    ring_mul r (ring_mul r t t) s2
    ==> x = ring_mul r (ring_add r (ring_mul r w1 u0) (ring_mul r t s2))
                       t`) THEN
  ASM_REWRITE_TAC[RING_SUM]);;

let DVR_POWER_SUM_TWIST_LEVEL = prove
 (`!(r:A ring) m t p e n i0 h w c c'.
        DVR r /\ maximal_ideal r m /\ ring_irreducible r t /\ prime p /\
        ideal_generated r {ring_of_num r p} = ideal_pow r m e /\
        i0 < n /\ i0 < e /\ ~(p divides i0) /\ ~(h = 0) /\
        (!i. i < n ==> w i IN ring_carrier r) /\
        (!i. 0 < i /\ i < i0 ==> ring_divides r (ring_of_num r p) (w i)) /\
        ring_unit r (w 0) /\ ring_unit r (w i0) /\
        c IN ring_carrier r /\ c' IN ring_carrier r /\
        ring_unit r (ring_sub r c c')
        ==> ?q. q IN principal_units r m (i0 + h) /\
                ~(q IN principal_units r m (i0 + h + 1)) /\
                ring_sum r {i | i < n}
                  (\i. ring_mul r (w i)
                         (ring_pow r
                           (ring_mul r t
                             (ring_add r (ring_1 r)
                                (ring_mul r c (ring_pow r t h)))) i)) =
                ring_mul r q
                 (ring_sum r {i | i < n}
                   (\i. ring_mul r (w i)
                          (ring_pow r
                            (ring_mul r t
                              (ring_add r (ring_1 r)
                                 (ring_mul r c' (ring_pow r t h)))) i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `m:A->bool`; `t:A`; `p:num`; `e:num`; `n:num`; `i0:num`;
    `h:num`; `w:num->A`; `c:A`; `c':A`] DVR_POWER_SUM_TWIST_DIFFERENCE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `m:A->bool`; `t:A`; `n:num`; `h:num`; `w:num->A`; `c':A`]
   DVR_POWER_SUM_TWIST_UNIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `xc:A = ring_sum r {i | i < n}
            (\i. ring_mul r (w i)
                   (ring_pow r
                     (ring_mul r t
                       (ring_add r (ring_1 r)
                          (ring_mul r c (ring_pow r t h)))) i))` THEN
  ABBREV_TAC
   `xd:A = ring_sum r {i | i < n}
            (\i. ring_mul r (w i)
                   (ring_pow r
                     (ring_mul r t
                       (ring_add r (ring_1 r)
                          (ring_mul r c' (ring_pow r t h)))) i))` THEN
  SUBGOAL_THEN `(xc:A) IN ring_carrier r /\ xd IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["xc"; "xd"] THEN REWRITE_TAC[RING_SUM];
    ALL_TAC] THEN
  DISCH_TAC THEN DISCH_THEN(X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `i0 + h + 1 = (i0 + h) + 1` SUBST1_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC DVR_EXACT_LEVEL_QUOTIENT THEN
  MAP_EVERY EXISTS_TAC [`t:A`; `0`; `v:A`; `xd:A`] THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; ring_pow] THEN
  ASM_SIMP_TAC[RING_MUL_RID] THEN ASM_ARITH_TAC);;

let DVR_POWER_SUM_TWIST_LEVEL_ONE = prove
 (`!(r:A ring) m t p e n h w c c'.
        DVR r /\ maximal_ideal r m /\ ring_irreducible r t /\ prime p /\
        ideal_generated r {ring_of_num r p} = ideal_pow r m e /\
        2 <= e /\ 1 < n /\ ~(h = 0) /\
        (!i. i < n ==> w i IN ring_carrier r) /\
        ring_divides r (ring_of_num r p) (w 0) /\ ring_unit r (w 1) /\
        c IN ring_carrier r /\ c' IN ring_carrier r /\
        ring_unit r (ring_sub r c c')
        ==> ?q. q IN principal_units r m h /\
                ~(q IN principal_units r m (h + 1)) /\
                ring_sum r {i | i < n}
                  (\i. ring_mul r (w i)
                         (ring_pow r
                           (ring_mul r t
                             (ring_add r (ring_1 r)
                                (ring_mul r c (ring_pow r t h)))) i)) =
                ring_mul r q
                 (ring_sum r {i | i < n}
                   (\i. ring_mul r (w i)
                          (ring_pow r
                            (ring_mul r t
                              (ring_add r (ring_1 r)
                                 (ring_mul r c' (ring_pow r t h)))) i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier r` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_irreducible r (t:A)` THEN SIMP_TAC[ring_irreducible];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_divides r (ring_pow r t 2) ((w:num->A) 0)`
  ASSUME_TAC THENL
   [TRANS_TAC RING_DIVIDES_TRANS `ring_of_num r p:A` THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC RING_DIVIDES_TRANS `ring_pow r (t:A) e` THEN
    ASM_SIMP_TAC[RING_DIVIDES_POW_LE] THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `t:A`; `e:num`;
                   `ring_of_num r p:A`] DVR_IN_IDEAL_POW_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC
     `ideal_generated r {ring_of_num r p:A} = ideal_pow r m e` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_IDEAL_GENERATED_SELF; RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `m:A->bool`; `t:A`; `p:num`; `e:num`; `n:num`; `1`;
    `h:num`; `w:num->A`; `c:A`; `c':A`] DVR_POWER_SUM_TWIST_DIFFERENCE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH_RULE `~(0 < i /\ i < 1)`] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[DIVIDES_ONE] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `prime 1` THEN REWRITE_TAC[PRIME_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `m:A->bool`; `t:A`; `n:num`; `h:num`; `w:num->A`; `c':A`]
   DVR_POWER_SUM_TWIST_VALUATION_ONE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `xc:A = ring_sum r {i | i < n}
            (\i. ring_mul r (w i)
                   (ring_pow r
                     (ring_mul r t
                       (ring_add r (ring_1 r)
                          (ring_mul r c (ring_pow r t h)))) i))` THEN
  ABBREV_TAC
   `xd:A = ring_sum r {i | i < n}
            (\i. ring_mul r (w i)
                   (ring_pow r
                     (ring_mul r t
                       (ring_add r (ring_1 r)
                          (ring_mul r c' (ring_pow r t h)))) i))` THEN
  SUBGOAL_THEN `(xc:A) IN ring_carrier r` ASSUME_TAC THENL
   [EXPAND_TAC "xc" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v':A` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC DVR_EXACT_LEVEL_QUOTIENT THEN
  MAP_EVERY EXISTS_TAC [`t:A`; `1`; `v:A`; `v':A`] THEN
  ASM_REWRITE_TAC[]);;

the_interface := dvr_unit_levels_saved_interface;;
type_invention_error := dvr_unit_levels_saved_tie;;
