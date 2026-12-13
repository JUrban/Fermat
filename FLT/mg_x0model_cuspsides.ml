(* ========================================================================= *)
(* The model of X_0(N q) at a prime q not dividing N: the two sides of a     *)
(* cusp. Every cuspidal place of the function field of level N q lies on     *)
(* the infinity side or on the zero side.                                    *)
(*                                                                           *)
(* W is a place of modular_function_field_bar k0 hq (N * q) over an          *)
(* algebraically closed field k0 algebraic over the rationals, v a valuation *)
(* subring of k0 over q with a homomorphism red into a field k of            *)
(* characteristic q. W is cuspidal when j - a has no zero at W for a in v:   *)
(* j has a pole at W, or a value outside v. Then j(q^q) / j^q or             *)
(* j / j(q^q)^q has at W a value in v that red maps to 1.                    *)
(*                                                                           *)
(* The proof is the Newton polygon of the modular equation. The modular      *)
(* polynomial of prime level q is                                            *)
(*   X^(q+1) + Y^(q+1) + c X^q Y^q + (terms X^b Y^a, a, b <= q, not both q)  *)
(* with integer coefficients, and c = -1 modulo q by Kronecker's congruence  *)
(* (FLT/modcurve_kronecker.ml). For x, y in a field with a valuation         *)
(* subring v that does not contain x and with Phi(x,y) = 0, y is not in v    *)
(* and x / y^q + c or y / x^q + c lies in the maximal ideal of v             *)
(* (VALUATION_SUBRING_ZPOLY2_POLE_SIDES): divide the equation by x^q y^q;    *)
(* all terms but three become nonunits. This is used twice                   *)
(* (CURVE_PLACE_ZPOLY2_POLE_SIDES): at a pole of j with the valuation ring   *)
(* of the place, and at a place where j is regular with v itself, on the     *)
(* values of j and j(q^q).                                                   *)
(*                                                                           *)
(* General lemmas:                                                           *)
(*   RING_ZPOLY2_SUM_ENTRY, RING_ZPOLY2_SUM_MUL_CLOSED, RING_ZPOLY2_SUM_     *)
(*   SPLIT_TOP (double sums of an integer array in a ring),                  *)
(*   VALUATION_SUBRING_POW_DIV_POW, VALUATION_SUBRING_ZPOLY2_POLE_SIDES,     *)
(*   CURVE_PLACE_ZPOLY2_POLE_SIDES.                                          *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0model_cuspsides_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_kronecker.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_sides.ml";;
type_invention_error := true;;

let mg_x0model_cuspsides_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Double sums of an integer array in a ring.                                *)
(* ------------------------------------------------------------------------- *)

(* The double sum of the array with one entry z at (i,j).                    *)
let RING_ZPOLY2_SUM_ENTRY = prove
 (`!(r:A ring) m s t i j z.
        s IN ring_carrier r /\ t IN ring_carrier r /\ i <= m /\ j <= m
        ==> ring_sum r (0..m)
             (\a. ring_mul r
                   (ring_sum r (0..m)
                     (\b. ring_mul r
                           (ring_of_int r
                             (if a = i /\ b = j then z else &0))
                           (ring_pow r s b)))
                   (ring_pow r t a)) =
            ring_mul r (ring_mul r (ring_of_int r z) (ring_pow r s j))
                       (ring_pow r t i)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!a:num.
        ring_sum r (0..m)
         (\b. ring_mul r
               (ring_of_int r (if a = i /\ b = j then z else &0))
               (ring_pow r (s:A) b)) =
        if a = i then ring_mul r (ring_of_int r z) (ring_pow r s j)
        else ring_0 r`
   (fun th -> REWRITE_TAC[th])
  THENL
   [X_GEN_TAC `a:num` THEN ASM_CASES_TAC `a:num = i` THEN
    ASM_REWRITE_TAC[] THENL
     [TRANS_TAC EQ_TRANS
       `ring_sum r (0..m)
         (\b. if b = j
              then ring_mul r (ring_of_int r z) (ring_pow r (s:A) j)
              else ring_0 r)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:num` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_0; RING_MUL_LZERO;
                     RING_POW];
        ASM_SIMP_TAC[RING_SUM_DELTA; IN_NUMSEG; LE_0; RING_POW; RING_MUL;
                     RING_OF_INT]];
      MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `b:num` THEN
      REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_0] THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW]];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (0..m)
     (\a. if a = i
          then ring_mul r
                (ring_mul r (ring_of_int r z) (ring_pow r (s:A) j))
                (ring_pow r t i)
          else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW];
    ASM_SIMP_TAC[RING_SUM_DELTA; IN_NUMSEG; LE_0; RING_POW; RING_MUL;
                 RING_OF_INT]]);;

(* If every term c a b s^b t^a u with a nonzero coefficient lies in a set J  *)
(* that contains 0 and is closed under addition, the double sum times u      *)
(* lies in J.                                                                *)
let RING_ZPOLY2_SUM_MUL_CLOSED = prove
 (`!(r:A ring) J (c:num->num->int) m s t u.
        s IN ring_carrier r /\ t IN ring_carrier r /\ u IN ring_carrier r /\
        ring_0 r IN J /\
        (!x y. x IN J /\ y IN J ==> ring_add r x y IN J) /\
        (!a b. a <= m /\ b <= m /\ ~(c a b = &0)
               ==> ring_mul r (ring_of_int r (c a b))
                     (ring_mul r
                       (ring_mul r (ring_pow r s b) (ring_pow r t a)) u)
                   IN J)
        ==> ring_mul r
             (ring_sum r (0..m)
               (\a. ring_mul r
                     (ring_sum r (0..m)
                       (\b. ring_mul r (ring_of_int r (c a b))
                                       (ring_pow r s b)))
                     (ring_pow r t a))) u IN J`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `\z:A. ring_mul r z u IN (J:A->bool)`;
    `\a:num. ring_mul r
              (ring_sum r (0..m)
                (\b. ring_mul r (ring_of_int r ((c:num->num->int) a b))
                                (ring_pow r (s:A) b)))
              (ring_pow r t a)`;
    `0..m`] RING_SUM_CLOSED) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RDISTRIB; RING_MUL] THEN
  X_GEN_TAC `a:num` THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\z:A. ring_mul r (ring_mul r z (ring_pow r t a)) u IN (J:A->bool)`;
    `\b:num. ring_mul r (ring_of_int r ((c:num->num->int) a b))
                        (ring_pow r (s:A) b)`;
    `0..m`] RING_SUM_CLOSED) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RDISTRIB; RING_MUL; RING_POW] THEN
  X_GEN_TAC `b:num` THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
  ASM_CASES_TAC `(c:num->num->int) a b = &0` THENL
   [ASM_SIMP_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_0; RING_MUL_LZERO;
                 RING_POW];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a:num`; `b:num`]) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL; RING_POW; RING_OF_INT]);;

(* An array that is monic of degree n + 1 in both variables: its double sum  *)
(* is s^(n+1) + t^(n+1) + c n n s^n t^n plus the double sum of the entries   *)
(* (a,b) with a, b <= n other than (n,n).                                    *)
let RING_ZPOLY2_SUM_SPLIT_TOP = prove
 (`!(r:A ring) (c:num->num->int) m n s t.
        n + 1 <= m /\
        (!a b. n + 1 < a \/ n + 1 < b ==> c a b = &0) /\
        (!b. c (n + 1) b = if b = 0 then &1 else &0) /\
        (!a. c a (n + 1) = if a = 0 then &1 else &0) /\
        s IN ring_carrier r /\ t IN ring_carrier r
        ==> ring_sum r (0..m)
             (\a. ring_mul r
                   (ring_sum r (0..m)
                     (\b. ring_mul r (ring_of_int r (c a b))
                                     (ring_pow r s b)))
                   (ring_pow r t a)) =
            ring_add r
             (ring_add r (ring_pow r s (n + 1)) (ring_pow r t (n + 1)))
             (ring_add r
               (ring_mul r (ring_mul r (ring_of_int r (c n n))
                                       (ring_pow r s n))
                           (ring_pow r t n))
               (ring_sum r (0..m)
                 (\a. ring_mul r
                       (ring_sum r (0..m)
                         (\b. ring_mul r
                               (ring_of_int r
                                 (if a <= n /\ b <= n /\ ~(a = n /\ b = n)
                                  then c a b else &0))
                               (ring_pow r s b)))
                       (ring_pow r t a))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!a b. (c:num->num->int) a b =
          ((if a = 0 /\ b = n + 1 then &1 else &0) +
           (if a = n + 1 /\ b = 0 then &1 else &0)) +
          ((if a = n /\ b = n then c n n else &0) +
           (if a <= n /\ b <= n /\ ~(a = n /\ b = n) then c a b else &0))`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [th])
  THENL
   [REPEAT GEN_TAC THEN
    ASM_CASES_TAC `n + 1 < a \/ n + 1 < b` THENL
     [ASM_SIMP_TAC[] THEN
      REPEAT(COND_CASES_TAC THENL
       [MATCH_MP_TAC(TAUT `F ==> p`) THEN ASM_ARITH_TAC; ALL_TAC]) THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `a = n + 1` THENL
     [ASM_REWRITE_TAC[ARITH_RULE
       `~(n + 1 = 0) /\ ~(n + 1 = n) /\ ~(n + 1 <= n)`] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `b = n + 1` THENL
     [ASM_REWRITE_TAC[ARITH_RULE
       `~(n + 1 = 0) /\ ~(n + 1 = n) /\ ~(n + 1 <= n)`] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `a <= n /\ b <= n` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(a:num) = n /\ (b:num) = n` THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `m:num`; `s:A`; `t:A`;
    `\(a:num) (b:num). (if a = 0 /\ b = n + 1 then &1 else &0) +
                       (if a = n + 1 /\ b = 0 then &1 else &0):int`;
    `\(a:num) (b:num).
        (if a = n /\ b = n then (c:num->num->int) n n else &0) +
        (if a <= n /\ b <= n /\ ~(a = n /\ b = n) then c a b else &0)`]
   RING_ZPOLY2_SUM_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `m:num`; `s:A`; `t:A`;
    `\(a:num) (b:num). if a = 0 /\ b = n + 1 then &1:int else &0`;
    `\(a:num) (b:num). if a = n + 1 /\ b = 0 then &1:int else &0`]
   RING_ZPOLY2_SUM_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `m:num`; `s:A`; `t:A`;
    `\(a:num) (b:num).
        if a = n /\ b = n then (c:num->num->int) n n else &0`;
    `\(a:num) (b:num).
        if a <= n /\ b <= n /\ ~(a = n /\ b = n)
        then (c:num->num->int) a b else &0`]
   RING_ZPOLY2_SUM_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `n <= m` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ZPOLY2_SUM_ENTRY; LE_0] THEN
  ASM_SIMP_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_1; RING_POW_0; RING_MUL_LID;
               RING_MUL_RID; RING_POW; RING_1]);;

(* ------------------------------------------------------------------------- *)
(* The Newton polygon of a relation that is monic of the same degree in      *)
(* both variables, at a valuation subring.                                   *)
(* ------------------------------------------------------------------------- *)

(* For x outside a valuation subring v and b <= n the quotient x^b / x^n     *)
(* lies in v, and in the maximal ideal of v when b < n.                      *)
let VALUATION_SUBRING_POW_DIV_POW = prove
 (`!(r:A ring) v mm x b n.
        valuation_subring r v /\
        maximal_ideal (subring_generated r v) mm /\
        x IN ring_carrier r /\ ~(x IN v) /\ b <= n
        ==> ring_mul r (ring_pow r x b) (ring_inv r (ring_pow r x n)) IN v /\
            (b < n
             ==> ring_mul r (ring_pow r x b) (ring_inv r (ring_pow r x n))
                 IN mm)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  MP_TAC(ISPECL [`r:A ring`; `v:A->bool`; `mm:A->bool`; `x:A`]
    VALUATION_SUBRING_INV_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(mm:A->bool) SUBSET v` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP MAXIMAL_IDEAL_IMP_SUBSET) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [LE_EXISTS]) THEN
  SUBGOAL_THEN
   `ring_mul r (ring_pow r x b) (ring_inv r (ring_pow r (x:A) (b + d))) =
    ring_pow r (ring_inv r x) d`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `ring_unit r (ring_pow r (x:A) b)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_UNIT_POW THEN ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW_ADD; RING_INV_MUL; RING_POW] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW; RING_INV; RING_MUL_RINV;
                 RING_MUL_LID] THEN
    ASM_SIMP_TAC[RING_INV_POW];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[ARITH_RULE `b < b + d <=> ~(d = 0)`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`subring_generated r (v:A->bool)`; `mm:A->bool`;
                   `ring_inv r (x:A)`; `d:num`] RING_POW_IN_IDEAL) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; RING_POW_SUBRING_GENERATED]]);;

(* The Newton polygon. Let c be an integer array that is monic of degree     *)
(* n + 1 in both variables, n >= 2, and x, y elements of a field with        *)
(* sum_a (sum_b c a b x^b) y^a = 0. If x lies outside a valuation subring v  *)
(* then so does y, and x / y^n + c n n or y / x^n + c n n lies in the        *)
(* maximal ideal of v.                                                       *)
let VALUATION_SUBRING_ZPOLY2_POLE_SIDES =
  let lemA = RING_RULE
   `!r (x:A) y xn yn u cn L.
        x IN ring_carrier r /\ y IN ring_carrier r /\
        xn IN ring_carrier r /\ yn IN ring_carrier r /\
        u IN ring_carrier r /\ cn IN ring_carrier r /\
        L IN ring_carrier r /\
        ring_mul r xn u = ring_1 r /\
        ring_add r (ring_add r (ring_mul r x xn) (ring_mul r y yn))
                   (ring_add r (ring_mul r (ring_mul r cn xn) yn) L) =
        ring_0 r
        ==> x = ring_neg r
                 (ring_add r
                   (ring_add r (ring_mul r (ring_mul r y yn) u)
                               (ring_mul r cn yn))
                   (ring_mul r L u))`
  and lemN = RING_RULE
   `!r (x:A) y xn yn u1 u2 cn L.
        x IN ring_carrier r /\ y IN ring_carrier r /\
        xn IN ring_carrier r /\ yn IN ring_carrier r /\
        u1 IN ring_carrier r /\ u2 IN ring_carrier r /\
        cn IN ring_carrier r /\ L IN ring_carrier r /\
        ring_mul r xn u1 = ring_1 r /\ ring_mul r yn u2 = ring_1 r /\
        ring_add r (ring_add r (ring_mul r x xn) (ring_mul r y yn))
                   (ring_add r (ring_mul r (ring_mul r cn xn) yn) L) =
        ring_0 r
        ==> ring_add r (ring_add r (ring_mul r x u2) (ring_mul r y u1))
                       (ring_add r cn (ring_mul r L (ring_mul r u1 u2))) =
            ring_0 r`
  and lemS1 = RING_RULE
   `!r (s:A) t cn l.
        s IN ring_carrier r /\ t IN ring_carrier r /\
        cn IN ring_carrier r /\ l IN ring_carrier r /\
        ring_add r (ring_add r s t) (ring_add r cn l) = ring_0 r
        ==> ring_add r s cn = ring_neg r (ring_add r t l)`
  and lemS2 = RING_RULE
   `!r (s:A) t cn l.
        s IN ring_carrier r /\ t IN ring_carrier r /\
        cn IN ring_carrier r /\ l IN ring_carrier r /\
        ring_add r (ring_add r s t) (ring_add r cn l) = ring_0 r
        ==> ring_add r t cn = ring_neg r (ring_add r s l)`
  and lemS3 = RING_RULE
   `!r (s:A) t cn l.
        s IN ring_carrier r /\ t IN ring_carrier r /\
        cn IN ring_carrier r /\ l IN ring_carrier r /\
        ring_add r (ring_add r s t) (ring_add r cn l) = ring_0 r
        ==> s = ring_neg r (ring_add r (ring_add r t cn) l)`
  and lemS4 = RING_RULE
   `!r (s:A) t cn l.
        s IN ring_carrier r /\ t IN ring_carrier r /\
        cn IN ring_carrier r /\ l IN ring_carrier r /\
        ring_add r (ring_add r s t) (ring_add r cn l) = ring_0 r
        ==> t = ring_neg r (ring_add r (ring_add r s cn) l)`
  and lemC = RING_RULE
   `!r (p:A) q w.
        p IN ring_carrier r /\ q IN ring_carrier r /\ w IN ring_carrier r
        ==> ring_mul r (ring_mul r p q) w = ring_mul r (ring_mul r p w) q`
  and lemD = RING_RULE
   `!r (k:A) p q w1 w2.
        k IN ring_carrier r /\ p IN ring_carrier r /\
        q IN ring_carrier r /\ w1 IN ring_carrier r /\
        w2 IN ring_carrier r
        ==> ring_mul r k (ring_mul r (ring_mul r p q) (ring_mul r w1 w2)) =
            ring_mul r (ring_mul r k (ring_mul r q w2)) (ring_mul r p w1)`
  and lemE = RING_RULE
   `!r (k:A) p q w1 w2.
        k IN ring_carrier r /\ p IN ring_carrier r /\
        q IN ring_carrier r /\ w1 IN ring_carrier r /\
        w2 IN ring_carrier r
        ==> ring_mul r k (ring_mul r (ring_mul r p q) (ring_mul r w1 w2)) =
            ring_mul r (ring_mul r k (ring_mul r p w1)) (ring_mul r q w2)`
  and lemF = RING_RULE
   `!r (x:A) y u1 u2.
        x IN ring_carrier r /\ y IN ring_carrier r /\
        u1 IN ring_carrier r /\ u2 IN ring_carrier r
        ==> ring_mul r (ring_mul r x u2) (ring_mul r y u1) =
            ring_mul r (ring_mul r x u1) (ring_mul r y u2)`
  and lemG = RING_RULE
   `!r (s:A) t i.
        s IN ring_carrier r /\ t IN ring_carrier r /\ i IN ring_carrier r /\
        ring_mul r s i = ring_1 r
        ==> t = ring_mul r (ring_mul r s t) i`
  and lemH = RING_RULE
   `!r (s:A) t i.
        s IN ring_carrier r /\ t IN ring_carrier r /\ i IN ring_carrier r /\
        ring_mul r t i = ring_1 r
        ==> s = ring_mul r (ring_mul r s t) i` in
  let sargs =
   [`r:A ring`;
    `ring_mul r x (ring_inv r (ring_pow r (y:A) n))`;
    `ring_mul r y (ring_inv r (ring_pow r (x:A) n))`;
    `ring_of_int r ((c:num->num->int) n n):A`;
    `ring_mul r (L:A)
      (ring_mul r (ring_inv r (ring_pow r (x:A) n))
                  (ring_inv r (ring_pow r (y:A) n)))`]
  and CARR_TAC = ASM_SIMP_TAC[RING_MUL; RING_POW; RING_INV; RING_OF_INT]
  and IN_SUB_TAC =
    REPEAT((MATCH_MP_TAC IN_SUBRING_NEG ORELSE
            MATCH_MP_TAC IN_SUBRING_ADD ORELSE
            MATCH_MP_TAC IN_SUBRING_MUL) THEN
           ASM_SIMP_TAC[IN_SUBRING_POW; IN_SUBRING_INT] THEN
           TRY CONJ_TAC) in
  prove
 (`!(r:A ring) v mm (c:num->num->int) m n x y.
        valuation_subring r v /\
        maximal_ideal (subring_generated r v) mm /\
        2 <= n /\ n + 1 <= m /\
        (!a b. n + 1 < a \/ n + 1 < b ==> c a b = &0) /\
        (!b. c (n + 1) b = if b = 0 then &1 else &0) /\
        (!a. c a (n + 1) = if a = 0 then &1 else &0) /\
        x IN ring_carrier r /\ y IN ring_carrier r /\ ~(x IN v) /\
        ring_sum r (0..m)
         (\a. ring_mul r
               (ring_sum r (0..m)
                 (\b. ring_mul r (ring_of_int r (c a b)) (ring_pow r x b)))
               (ring_pow r y a)) = ring_0 r
        ==> ~(y IN v) /\
            (ring_add r (ring_div r x (ring_pow r y n))
                        (ring_of_int r (c n n)) IN mm \/
             ring_add r (ring_div r y (ring_pow r x n))
                        (ring_of_int r (c n n)) IN mm)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `ring_carrier(subring_generated r (v:A->bool)) = v`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z:A. z IN mm ==> z IN v) /\
    (ring_0 r:A) IN mm /\
    (!z w:A. z IN mm /\ w IN mm ==> ring_add r z w IN mm) /\
    (!z:A. z IN mm ==> ring_neg r z IN mm) /\
    (!w z:A. w IN v /\ z IN mm ==> ring_mul r w z IN mm) /\
    (!z w:A. z IN v /\ w IN v /\ ring_mul r z w IN mm
             ==> z IN mm \/ w IN mm)`
  (CONJUNCTS_THEN2 (LABEL_TAC "SUB") (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ADD") (CONJUNCTS_THEN2 (LABEL_TAC "NEG")
      (CONJUNCTS_THEN2 (LABEL_TAC "MUL") (LABEL_TAC "PRIME")))))) THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP MAXIMAL_IMP_PRIME_IDEAL) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
    ASM_REWRITE_TAC[ring_ideal; prime_ideal; SUBSET;
                    CONJUNCT2 SUBRING_GENERATED] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow r (x:A) n IN ring_carrier r /\
    ring_pow r (y:A) n IN ring_carrier r /\
    ring_inv r (ring_pow r (x:A) n) IN ring_carrier r /\
    ring_inv r (ring_pow r (y:A) n) IN ring_carrier r /\
    (ring_of_int r ((c:num->num->int) n n):A) IN v`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_INV; IN_SUBRING_INT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?L:A. L IN ring_carrier r /\
          ring_add r
           (ring_add r (ring_mul r x (ring_pow r x n))
                       (ring_mul r y (ring_pow r y n)))
           (ring_add r
             (ring_mul r
               (ring_mul r (ring_of_int r ((c:num->num->int) n n))
                           (ring_pow r x n))
               (ring_pow r y n)) L) = ring_0 r /\
          (y IN v ==> ring_mul r L (ring_inv r (ring_pow r x n)) IN v) /\
          (~(y IN v)
           ==> ring_mul r L
                (ring_mul r (ring_inv r (ring_pow r x n))
                            (ring_inv r (ring_pow r y n))) IN mm)`
  (X_CHOOSE_THEN `L:A` (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "BA") (LABEL_TAC "BB"))))) THENL
   [EXISTS_TAC
     `ring_sum r (0..m)
       (\a. ring_mul r
             (ring_sum r (0..m)
               (\b. ring_mul r
                     (ring_of_int r
                       (if a <= n /\ b <= n /\ ~(a = n /\ b = n)
                        then (c:num->num->int) a b else &0))
                     (ring_pow r (x:A) b)))
             (ring_pow r y a))` THEN
    REWRITE_TAC[RING_SUM] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `c:num->num->int`; `m:num`; `n:num`;
                     `x:A`; `y:A`] RING_ZPOLY2_SUM_SPLIT_TOP) THEN
      ASM_REWRITE_TAC[GSYM ADD1; ring_pow] THEN
      DISCH_THEN(ACCEPT_TAC o SYM);
      DISCH_TAC THEN
      MP_TAC(ISPECL
       [`r:A ring`; `v:A->bool`;
        `\(a:num) (b:num). if a <= n /\ b <= n /\ ~(a = n /\ b = n)
                           then (c:num->num->int) a b else &0`;
        `m:num`; `x:A`; `y:A`; `ring_inv r (ring_pow r (x:A) n)`]
       RING_ZPOLY2_SUM_MUL_CLOSED) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_ADD] THEN
      MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN
      ASM_CASES_TAC `a <= n /\ b <= n /\ ~(a = n /\ b = n)` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN ASSUME_TAC)) THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_mul r (ring_mul r (ring_pow r x b) (ring_pow r y a))
                   (ring_inv r (ring_pow r (x:A) n)) =
        ring_mul r (ring_mul r (ring_pow r x b)
                               (ring_inv r (ring_pow r x n)))
                   (ring_pow r y a)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC lemC THEN ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[IN_SUBRING_INT] THEN
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[IN_SUBRING_POW] THEN
      MP_TAC(ISPECL [`r:A ring`; `v:A->bool`; `mm:A->bool`; `x:A`; `b:num`;
                     `n:num`] VALUATION_SUBRING_POW_DIV_POW) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      DISCH_TAC THEN
      MP_TAC(ISPECL
       [`r:A ring`; `mm:A->bool`;
        `\(a:num) (b:num). if a <= n /\ b <= n /\ ~(a = n /\ b = n)
                           then (c:num->num->int) a b else &0`;
        `m:num`; `x:A`; `y:A`;
        `ring_mul r (ring_inv r (ring_pow r (x:A) n))
                    (ring_inv r (ring_pow r (y:A) n))`]
       RING_ZPOLY2_SUM_MUL_CLOSED) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_MUL] THEN
      MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN
      ASM_CASES_TAC `a <= n /\ b <= n /\ ~(a = n /\ b = n)` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN ASSUME_TAC)) THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `v:A->bool`; `mm:A->bool`; `x:A`; `b:num`;
                     `n:num`] VALUATION_SUBRING_POW_DIV_POW) THEN
      MP_TAC(ISPECL [`r:A ring`; `v:A->bool`; `mm:A->bool`; `y:A`; `a:num`;
                     `n:num`] VALUATION_SUBRING_POW_DIV_POW) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "YM")) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "XM")) THEN
      ASM_CASES_TAC `b < n` THENL
       [REMOVE_THEN "XM" MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `ring_mul r (ring_of_int r ((c:num->num->int) a b))
           (ring_mul r (ring_mul r (ring_pow r x b) (ring_pow r y a))
             (ring_mul r (ring_inv r (ring_pow r (x:A) n))
                         (ring_inv r (ring_pow r y n)))) =
          ring_mul r
           (ring_mul r (ring_of_int r (c a b))
             (ring_mul r (ring_pow r y a) (ring_inv r (ring_pow r y n))))
           (ring_mul r (ring_pow r x b) (ring_inv r (ring_pow r x n)))`
        SUBST1_TAC THENL
         [MATCH_MP_TAC lemD THEN ASM_SIMP_TAC[RING_POW; RING_OF_INT];
          ALL_TAC] THEN
        USE_THEN "MUL" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[IN_SUBRING_INT];
        SUBGOAL_THEN `a < n` ASSUME_TAC THENL
         [MAP_EVERY UNDISCH_TAC
           [`~(b < n)`; `~((a:num) = n /\ (b:num) = n)`; `b <= n`;
            `a <= n`] THEN
          ARITH_TAC;
          ALL_TAC] THEN
        REMOVE_THEN "YM" MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `ring_mul r (ring_of_int r ((c:num->num->int) a b))
           (ring_mul r (ring_mul r (ring_pow r x b) (ring_pow r y a))
             (ring_mul r (ring_inv r (ring_pow r (x:A) n))
                         (ring_inv r (ring_pow r y n)))) =
          ring_mul r
           (ring_mul r (ring_of_int r (c a b))
             (ring_mul r (ring_pow r x b) (ring_inv r (ring_pow r x n))))
           (ring_mul r (ring_pow r y a) (ring_inv r (ring_pow r y n)))`
        SUBST1_TAC THENL
         [MATCH_MP_TAC lemE THEN ASM_SIMP_TAC[RING_POW; RING_OF_INT];
          ALL_TAC] THEN
        USE_THEN "MUL" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[IN_SUBRING_INT]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:A. z IN ring_carrier r /\ ~(z IN v)
          ==> ring_mul r z (ring_inv r (ring_pow r z n)) IN mm /\
              ring_inv r (ring_pow r z n) IN v /\
              ring_mul r (ring_pow r z n) (ring_inv r (ring_pow r z n)) =
              ring_1 r`
  (LABEL_TAC "OUT") THENL
   [X_GEN_TAC `z:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(z:A = ring_0 r)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~((ring_0 r:A) IN v)` THEN
      ASM_SIMP_TAC[IN_SUBRING_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `v:A->bool`; `mm:A->bool`; `z:A`; `1`;
                   `n:num`] VALUATION_SUBRING_POW_DIV_POW) THEN
    MP_TAC(ISPECL [`r:A ring`; `v:A->bool`; `mm:A->bool`; `z:A`; `0`;
                   `n:num`] VALUATION_SUBRING_POW_DIV_POW) THEN
    ASM_SIMP_TAC[LE_0; RING_POW_0; RING_POW_1; RING_MUL_LID; RING_INV;
                 RING_POW; ARITH_RULE `2 <= n ==> 1 <= n /\ 1 < n`] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FIELD_MUL_RINV THEN
    ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0];
    ALL_TAC] THEN
  REWRITE_TAC[ring_div] THEN
  USE_THEN "OUT" (MP_TAC o SPEC `x:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_CASES_TAC `(y:A) IN v` THEN ASM_REWRITE_TAC[] THENL
   [REMOVE_THEN "BA" MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~((x:A) IN v)` THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `x:A`; `y:A`; `ring_pow r (x:A) n`; `ring_pow r (y:A) n`;
      `ring_inv r (ring_pow r (x:A) n)`;
      `ring_of_int r ((c:num->num->int) n n):A`; `L:A`] lemA) THEN
    ANTS_TAC THENL [CARR_TAC; DISCH_THEN SUBST1_TAC] THEN
    IN_SUB_TAC;
    ALL_TAC] THEN
  USE_THEN "OUT" (MP_TAC o SPEC `y:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REMOVE_THEN "BB" MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `x:A`; `y:A`; `ring_pow r (x:A) n`; `ring_pow r (y:A) n`;
    `ring_inv r (ring_pow r (x:A) n)`; `ring_inv r (ring_pow r (y:A) n)`;
    `ring_of_int r ((c:num->num->int) n n):A`; `L:A`] lemN) THEN
  ANTS_TAC THENL [CARR_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `ring_mul r (ring_mul r x (ring_inv r (ring_pow r (y:A) n)))
               (ring_mul r y (ring_inv r (ring_pow r (x:A) n))) IN mm`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul r (ring_mul r x (ring_inv r (ring_pow r (y:A) n)))
                 (ring_mul r y (ring_inv r (ring_pow r (x:A) n))) =
      ring_mul r (ring_mul r x (ring_inv r (ring_pow r x n)))
                 (ring_mul r y (ring_inv r (ring_pow r y n)))`
    SUBST1_TAC THENL [MATCH_MP_TAC lemF THEN CARR_TAC; ALL_TAC] THEN
    USE_THEN "MUL" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul r x (ring_inv r (ring_pow r (y:A) n)) IN v /\
    ring_mul r y (ring_inv r (ring_pow r (x:A) n)) IN v`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_TAC THENL
     [SUBGOAL_THEN
       `~(ring_mul r x (ring_inv r (ring_pow r (y:A) n)) = ring_0 r) /\
        ring_inv r (ring_mul r x (ring_inv r (ring_pow r (y:A) n))) IN mm`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `v:A->bool`; `mm:A->bool`;
                       `ring_mul r x (ring_inv r (ring_pow r (y:A) n))`]
          VALUATION_SUBRING_INV_MAXIMAL_IDEAL) THEN
        ASM_SIMP_TAC[RING_MUL] THEN CONV_TAC TAUT;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul r y (ring_inv r (ring_pow r (x:A) n)) IN mm`
      ASSUME_TAC THENL
       [SUBGOAL_THEN
         `ring_mul r y (ring_inv r (ring_pow r (x:A) n)) =
          ring_mul r
           (ring_mul r (ring_mul r x (ring_inv r (ring_pow r y n)))
                       (ring_mul r y (ring_inv r (ring_pow r x n))))
           (ring_inv r (ring_mul r x (ring_inv r (ring_pow r y n))))`
        SUBST1_TAC THENL
         [MATCH_MP_TAC lemG THEN
          ASM_SIMP_TAC[RING_MUL; RING_INV; FIELD_MUL_RINV];
          USE_THEN "MUL" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      UNDISCH_TAC
       `~(ring_mul r x (ring_inv r (ring_pow r (y:A) n)) IN v)` THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL sargs lemS3) THEN
      ANTS_TAC THENL [CARR_TAC; DISCH_THEN SUBST1_TAC] THEN
      IN_SUB_TAC;
      SUBGOAL_THEN
       `~(ring_mul r y (ring_inv r (ring_pow r (x:A) n)) = ring_0 r) /\
        ring_inv r (ring_mul r y (ring_inv r (ring_pow r (x:A) n))) IN mm`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `v:A->bool`; `mm:A->bool`;
                       `ring_mul r y (ring_inv r (ring_pow r (x:A) n))`]
          VALUATION_SUBRING_INV_MAXIMAL_IDEAL) THEN
        ASM_SIMP_TAC[RING_MUL] THEN CONV_TAC TAUT;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul r x (ring_inv r (ring_pow r (y:A) n)) IN mm`
      ASSUME_TAC THENL
       [SUBGOAL_THEN
         `ring_mul r x (ring_inv r (ring_pow r (y:A) n)) =
          ring_mul r
           (ring_mul r (ring_mul r x (ring_inv r (ring_pow r y n)))
                       (ring_mul r y (ring_inv r (ring_pow r x n))))
           (ring_inv r (ring_mul r y (ring_inv r (ring_pow r x n))))`
        SUBST1_TAC THENL
         [MATCH_MP_TAC lemH THEN
          ASM_SIMP_TAC[RING_MUL; RING_INV; FIELD_MUL_RINV];
          USE_THEN "MUL" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      UNDISCH_TAC
       `~(ring_mul r y (ring_inv r (ring_pow r (x:A) n)) IN v)` THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL sargs lemS4) THEN
      ANTS_TAC THENL [CARR_TAC; DISCH_THEN SUBST1_TAC] THEN
      IN_SUB_TAC];
    ALL_TAC] THEN
  USE_THEN "PRIME" (MP_TAC o SPECL
   [`ring_mul r x (ring_inv r (ring_pow r (y:A) n))`;
    `ring_mul r y (ring_inv r (ring_pow r (x:A) n))`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THENL
   [DISJ2_TAC THEN MP_TAC(ISPECL sargs lemS2) THEN
    ANTS_TAC THENL [CARR_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "NEG" MATCH_MP_TAC THEN USE_THEN "ADD" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    DISJ1_TAC THEN MP_TAC(ISPECL sargs lemS1) THEN
    ANTS_TAC THENL [CARR_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "NEG" MATCH_MP_TAC THEN USE_THEN "ADD" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The two sides at a place of degree one.                                   *)
(* ------------------------------------------------------------------------- *)

(* Let P be a place of degree one of a function field l over k, v a          *)
(* valuation subring of k with maximal ideal mm, and x, y in l related by an *)
(* integer array that is monic of degree n + 1 in both variables, n >= 2,    *)
(* x not constant. If x - a has no zero at P for a in v, the same holds for  *)
(* y, and y / x^n or x / y^n has at P a value t0 in v with t0 + c n n in mm. *)
(* At a pole of x the Newton polygon is taken at the valuation ring P, at a  *)
(* regular point at v, on the values of x and y.                             *)
let CURVE_PLACE_ZPOLY2_POLE_SIDES =
  let lemP = RING_RULE
   `!r (y:B) a.
        y IN ring_carrier r /\ a IN ring_carrier r
        ==> y = ring_add r (ring_sub r y a) a`
  and lemQ = RING_RULE
   `!r (s:B) cn.
        s IN ring_carrier r /\ cn IN ring_carrier r
        ==> s = ring_sub r (ring_add r s cn) cn`
  and lemR = RING_RULE
   `!r (s:B) cn.
        s IN ring_carrier r /\ cn IN ring_carrier r
        ==> ring_sub r s (ring_neg r cn) = ring_add r s cn`
  and lemT = RING_RULE
   `!r (s:B) cn.
        s IN ring_carrier r /\ cn IN ring_carrier r /\
        ring_add r s cn = ring_0 r
        ==> s = ring_neg r cn` in
  prove
 (`!k l (h:A->B) v mm P (c:num->num->int) m n x y.
        field_extension (k,l) h /\ valuation_subring k v /\
        maximal_ideal (subring_generated k v) mm /\
        curve_place (k,l) h P /\ curve_place_degree (k,l) h P = 1 /\
        2 <= n /\ n + 1 <= m /\
        (!a b. n + 1 < a \/ n + 1 < b ==> c a b = &0) /\
        (!b. c (n + 1) b = if b = 0 then &1 else &0) /\
        (!a. c a (n + 1) = if a = 0 then &1 else &0) /\
        x IN ring_carrier l /\ y IN ring_carrier l /\
        (!a. a IN ring_carrier k ==> ~(x = h a)) /\
        ring_sum l (0..m)
         (\a. ring_mul l
               (ring_sum l (0..m)
                 (\b. ring_mul l (ring_of_int l (c a b)) (ring_pow l x b)))
               (ring_pow l y a)) = ring_0 l /\
        (!a. a IN v ==> curve_ord l P (ring_sub l x (h a)) <= &0)
        ==> (!a. a IN v ==> curve_ord l P (ring_sub l y (h a)) <= &0) /\
            ((?t0. t0 IN v /\
                   ring_add k t0 (ring_of_int k (c n n)) IN mm /\
                   ring_div l y (ring_pow l x n) IN P /\
                   (ring_div l y (ring_pow l x n) = h t0 \/
                    &0 < curve_ord l P
                           (ring_sub l (ring_div l y (ring_pow l x n))
                                       (h t0)))) \/
             (?t0. t0 IN v /\
                   ring_add k t0 (ring_of_int k (c n n)) IN mm /\
                   ring_div l x (ring_pow l y n) IN P /\
                   (ring_div l x (ring_pow l y n) = h t0 \/
                    &0 < curve_ord l P
                           (ring_sub l (ring_div l x (ring_pow l y n))
                                       (h t0)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `field (k:A ring) /\ (v:A->bool) subring_of k`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] valuation_subring) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a:A. a IN v ==> a IN ring_carrier k) /\
    (!z:B. z IN P ==> z IN ring_carrier l) /\
    (!a:A. a IN ring_carrier k ==> (h:A->B) a IN ring_carrier l) /\
    (!z:A. z IN mm ==> z IN v) /\
    (ring_0 k:A) IN mm`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL o check
     (fun th -> free_in `mm:A->bool` (concl th))) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET o check
     (fun th -> free_in `v:A->bool` (concl th))) THEN
    UNDISCH_TAC `(P:B->bool) SUBSET ring_carrier l` THEN
    ASM_SIMP_TAC[ring_ideal; SUBSET; CONJUNCT2 SUBRING_GENERATED;
                 CARRIER_SUBRING_GENERATED_SUBRING] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?mP. maximal_ideal (subring_generated l (P:B->bool)) mP`
  (X_CHOOSE_TAC `mP:B->bool`) THENL
   [EXISTS_TAC
     `{z:B | z IN P /\ (z = ring_0 l \/ ~(ring_inv l z IN P))}` THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
      `{z:B | z IN P /\ (z = ring_0 l \/ ~(ring_inv l z IN P))}`]
     CURVE_PLACE_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:B. z IN mP ==> z IN P` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP MAXIMAL_IDEAL_IMP_SUBSET o check
     (fun th -> free_in `mP:B->bool` (concl th))) THEN
    ASM_SIMP_TAC[SUBSET; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_of_int k ((c:num->num->int) n n):A) IN v /\
    (h:A->B) (ring_of_int k (c n n)) = ring_of_int l (c n n)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_INT] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:B. f IN P
          ==> f = (h:A->B) (curve_eval (k,l) h P f) \/
              &0 < curve_ord l P
                     (ring_sub l f (h (curve_eval (k,l) h P f)))`
  (LABEL_TAC "VP") THENL
   [X_GEN_TAC `f:B` THEN DISCH_TAC THEN
    ASM_CASES_TAC `f = (h:A->B) (curve_eval (k,l) h P f)` THENL
     [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISJ2_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `f:B`;
      `curve_eval (k,l) (h:A->B) P f`] CURVE_EVAL_EQ_CONST) THEN
    ASM_SIMP_TAC[CURVE_EVAL_IN_CARRIER];
    ALL_TAC] THEN
  DISJ_CASES_TAC(TAUT `~((x:B) IN P) \/ x IN P`) THENL
   [MP_TAC(ISPECL
     [`l:B ring`; `P:B->bool`; `mP:B->bool`; `c:num->num->int`; `m:num`;
      `n:num`; `x:B`; `y:B`] VALUATION_SUBRING_ZPOLY2_POLE_SIDES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "DD")) THEN
    CONJ_TAC THENL
     [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(ring_sub l y ((h:A->B) a) IN P)` ASSUME_TAC THENL
       [DISCH_TAC THEN UNDISCH_TAC `~((y:B) IN P)` THEN REWRITE_TAC[] THEN
        SUBGOAL_THEN `y = ring_add l (ring_sub l y ((h:A->B) a)) (h a)`
        SUBST1_TAC THENL
         [MATCH_MP_TAC lemP THEN ASM_SIMP_TAC[];
          MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
        `ring_sub l y ((h:A->B) a)`] CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
      ASM_SIMP_TAC[RING_SUB] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!s:B. s IN ring_carrier l /\
            ring_add l s (ring_of_int l ((c:num->num->int) n n)) IN mP
            ==> ?t0:A. t0 IN v /\
                       ring_add k t0 (ring_of_int k (c n n)) IN mm /\
                       s IN P /\
                       (s = (h:A->B) t0 \/
                        &0 < curve_ord l P (ring_sub l s (h t0)))`
    (LABEL_TAC "H1") THENL
     [X_GEN_TAC `s:B` THEN STRIP_TAC THEN
      EXISTS_TAC `ring_neg k (ring_of_int k ((c:num->num->int) n n)):A` THEN
      ASM_SIMP_TAC[IN_SUBRING_NEG; RING_ADD_LNEG; RING_OF_INT] THEN
      SUBGOAL_THEN
       `(h:A->B) (ring_neg k (ring_of_int k ((c:num->num->int) n n))) =
        ring_neg l (ring_of_int l (c n n))`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
          RING_HOMOMORPHISM_NEG) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPEC
         `ring_of_int k ((c:num->num->int) n n):A`) THEN
        ASM_REWRITE_TAC[RING_OF_INT];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_sub l s (ring_neg l (ring_of_int l ((c:num->num->int) n n))) =
        ring_add l (s:B) (ring_of_int l (c n n))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC lemR THEN ASM_REWRITE_TAC[RING_OF_INT]; ALL_TAC] THEN
      SUBGOAL_THEN `(s:B) IN P` ASSUME_TAC THENL
       [SUBGOAL_THEN
         `s = ring_sub l
               (ring_add l (s:B) (ring_of_int l ((c:num->num->int) n n)))
               (ring_of_int l (c n n))`
        SUBST1_TAC THENL
         [MATCH_MP_TAC lemQ THEN ASM_REWRITE_TAC[RING_OF_INT];
          MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SIMP_TAC[IN_SUBRING_INT]];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `mP:B->bool`;
        `ring_add l (s:B) (ring_of_int l ((c:num->num->int) n n))`]
       CURVE_PLACE_IDEAL_ORD) THEN
      ASM_SIMP_TAC[] THEN
      DISCH_THEN(DISJ_CASES_THEN2
       (fun th -> DISJ1_TAC THEN MP_TAC th)
       (fun th -> DISJ2_TAC THEN ACCEPT_TAC th)) THEN
      DISCH_TAC THEN MATCH_MP_TAC lemT THEN ASM_REWRITE_TAC[RING_OF_INT];
      ALL_TAC] THEN
    REMOVE_THEN "DD" DISJ_CASES_TAC THENL
     [DISJ2_TAC THEN USE_THEN "H1" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_DIV; RING_POW];
      DISJ1_TAC THEN USE_THEN "H1" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_DIV; RING_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(curve_eval (k,l) (h:A->B) P x IN v)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `!a:A. a IN v
            ==> curve_ord l P (ring_sub l x ((h:A->B) a)) <= &0` THEN
    DISCH_THEN(MP_TAC o SPEC `curve_eval (k,l) (h:A->B) P x`) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `x:B`;
      `curve_eval (k,l) (h:A->B) P x`] CURVE_EVAL_EQ_CONST) THEN
    ASM_SIMP_TAC[CURVE_EVAL_IN_CARRIER] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:B) IN P` ASSUME_TAC THENL
   [MATCH_MP_TAC VALUATION_SUBRING_ZPOLY2_ROOT_MEM THEN
    MAP_EVERY EXISTS_TAC
     [`l:B ring`; `c:num->num->int`; `m:num`; `n + 1`; `x:B`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `c:num->num->int`;
    `m:num`; `x:B`; `y:B`] CURVE_EVAL_ZPOLY2) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `curve_eval (k,l) (h:A->B) P (ring_0 l) = ring_0 k`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `ring_0 l = (h:A->B) (ring_0 k)` SUBST1_TAC THENL
     [FIRST_ASSUM(fun th ->
        REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]);
      MATCH_MP_TAC CURVE_EVAL_CONST THEN ASM_REWRITE_TAC[RING_0]];
    ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `mm:A->bool`; `c:num->num->int`; `m:num`;
    `n:num`; `curve_eval (k,l) (h:A->B) P x`;
    `curve_eval (k,l) (h:A->B) P y`]
   VALUATION_SUBRING_ZPOLY2_POLE_SIDES) THEN
  ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "DD")) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC(INT_ARITH `~(&0 < (z:int)) ==> z <= &0`) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `curve_eval (k,l) (h:A->B) P y = a` ASSUME_TAC THENL
     [ASM_CASES_TAC `y = (h:A->B) a` THENL
       [ASM_SIMP_TAC[CURVE_EVAL_CONST];
        MP_TAC(ISPECL
         [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `y:B`; `a:A`]
         CURVE_EVAL_EQ_CONST) THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    UNDISCH_TAC `~(curve_eval (k,l) (h:A->B) P y IN v)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p q:B.
        p IN P /\ q IN P /\ ~(curve_eval (k,l) (h:A->B) P q IN v) /\
        ring_add k
         (ring_div k (curve_eval (k,l) h P p)
                     (ring_pow k (curve_eval (k,l) h P q) n))
         (ring_of_int k ((c:num->num->int) n n)) IN mm
        ==> ?t0:A. t0 IN v /\
                   ring_add k t0 (ring_of_int k (c n n)) IN mm /\
                   ring_div l p (ring_pow l q n) IN P /\
                   (ring_div l p (ring_pow l q n) = h t0 \/
                    &0 < curve_ord l P
                           (ring_sub l (ring_div l p (ring_pow l q n))
                                       (h t0)))`
  (LABEL_TAC "H2") THENL
   [MAP_EVERY X_GEN_TAC [`p:B`; `q:B`] THEN STRIP_TAC THEN
    EXISTS_TAC
     `ring_div k (curve_eval (k,l) (h:A->B) P p)
                 (ring_pow k (curve_eval (k,l) h P q) n)` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(curve_eval (k,l) (h:A->B) P q = ring_0 k)`
    ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~(curve_eval (k,l) (h:A->B) P q IN v)` THEN
      ASM_SIMP_TAC[IN_SUBRING_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `q:B`;
      `curve_eval (k,l) (h:A->B) P q`] CURVE_PLACE_UNIT_VALUE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER] THEN
      USE_THEN "VP" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      STRIP_TAC] THEN
    SUBGOAL_THEN
     `ring_div l p (ring_pow l (q:B) n) IN P /\
      curve_eval (k,l) (h:A->B) P (ring_div l p (ring_pow l q n)) =
      ring_div k (curve_eval (k,l) h P p)
                 (ring_pow k (curve_eval (k,l) h P q) n)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[ring_div] THEN
      SUBGOAL_THEN
       `ring_inv l (ring_pow l (q:B) n) = ring_pow l (ring_inv l q) n /\
        ring_inv k (ring_pow k (curve_eval (k,l) (h:A->B) P q) n) =
        ring_pow k (ring_inv k (curve_eval (k,l) h P q)) n`
      (CONJUNCTS_THEN SUBST1_TAC) THENL
       [ASM_SIMP_TAC[RING_INV_POW; CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_pow l (ring_inv l (q:B)) n IN P` ASSUME_TAC THENL
       [ASM_SIMP_TAC[IN_SUBRING_POW]; ALL_TAC] THEN
      ASM_SIMP_TAC[IN_SUBRING_MUL; CURVE_EVAL_MUL; CURVE_EVAL_POW];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `ring_div k (curve_eval (k,l) (h:A->B) P p)
                   (ring_pow k (curve_eval (k,l) h P q) n) =
        ring_sub k
         (ring_add k
           (ring_div k (curve_eval (k,l) h P p)
                       (ring_pow k (curve_eval (k,l) h P q) n))
           (ring_of_int k ((c:num->num->int) n n)))
         (ring_of_int k (c n n))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC lemQ THEN
        ASM_SIMP_TAC[RING_DIV; RING_POW; CURVE_EVAL_IN_CARRIER;
                     RING_OF_INT];
        MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "VP" (MP_TAC o SPEC `ring_div l p (ring_pow l (q:B) n)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "DD" DISJ_CASES_TAC THENL
   [DISJ2_TAC THEN USE_THEN "H2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISJ1_TAC THEN USE_THEN "H2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A cuspidal place is on the infinity side or on the zero side.             *)
(* ------------------------------------------------------------------------- *)

let X0NQ_INFTY_OR_ZERO_SIDE_OF_CUSPIDAL =
  let lemU = RING_RULE
   `!r (a:A).
        a IN ring_carrier r /\
        ring_add r a (ring_neg r (ring_1 r)) = ring_0 r
        ==> a = ring_1 r` in
  prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
     (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) W.
    field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
        valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
        N q /\ place_specialization k k0 hq N q v m red sp sppic /\ ~(q
        divides N) /\ curve_place (k0,modular_function_field_bar k0 hq (N *
        q)) (laurent_const k0) W /\
    prolong_tuple_is_cuspidal k0 hq N q v W
    ==> prolong_tuple_is_infty_side k k0 hq N q v red W \/
        prolong_tuple_is_zero_side k k0 hq N q v red W`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[PROLONG_TUPLE_IS_ZERO_SIDE; PROLONG_TUPLE_IS_INFTY_SIDE;
              PROLONG_TUPLE_IS_CUSPIDAL; PROLONG_TUPLE_IS_CUSPIDAL_SND;
              PROLONG_TUPLE_T_INFTY; PROLONG_TUPLE_T_ZERO] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0) (hq:real->B)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `algebraic_extension(rational_field,k0) (hq:real->B)` THEN
    REWRITE_TAC[algebraic_extension; field_extension; ring_monomorphism] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_SIDE_FUNCTIONS) THEN
  ASM_REWRITE_TAC[PROLONG_TUPLE_T_INFTY; PROLONG_TUPLE_T_ZERO] THEN
  ABBREV_TAC `FNQ = modular_function_field_bar (k0:B ring) hq (N * q)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_place_degree (k0:B ring,FNQ) (laurent_const k0) W = 1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
      CURVE_OVER_MODULAR_FUNCTION_FIELD_BAR) THEN
    ASM_SIMP_TAC[MULT_EQ_0; PRIME_IMP_NZ] THEN
    DISCH_THEN(MP_TAC o MATCH_MP CURVE_OVER_IMP) THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
                 `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
    X0NQ_KRONECKER_SETUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->num->int`
   (X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `modular_jq (k0:B ring)`) THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `c:num->num->int`; `d:num`]
    MODULAR_POLYNOMIAL_DATA_COEFF_SWAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(fun sym ->
    SUBGOAL_THEN
     `(!a b. dedekind_psi q < b ==> (c:num->num->int) a b = &0) /\
      (!a. c a (dedekind_psi q) = if a = 0 then &1 else &0)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [REPEAT GEN_TAC THEN DISCH_TAC THEN
        GEN_REWRITE_TAC LAND_CONV [sym] THEN ASM_SIMP_TAC[];
        GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [sym] THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC]) THEN
  SUBGOAL_THEN
   `ring_of_int (k:A ring) ((c:num->num->int) q q) = ring_neg k (ring_1 k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`q:num`; `c:num->num->int`; `d:num`; `k:A ring`]
      MODULAR_POLYNOMIAL_DATA_MAP_INT_CAST_EQ_OF_CHAR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`q:num`; `q:num`]) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    SIMP_TAC[ARITH_RULE
     `2 <= q ==> ~(q = q + 1) /\ ~(q = 0) /\ ~(q = 1)`] THEN
    DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC(DEPTH_CONV INT_RED_CONV) THEN
    REWRITE_TAC[RING_OF_INT_NEG; RING_OF_INT_OF_NUM; RING_OF_NUM_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `dedekind_psi q = q + 1` SUBST_ALL_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_PSI_PRIME]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN
   `!a b. q + 1 < a \/ q + 1 < b ==> (c:num->num->int) a b = &0`
  ASSUME_TAC THENL [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum FNQ (0..d)
     (\a. ring_mul FNQ
           (ring_sum FNQ (0..d)
             (\b. ring_mul FNQ (ring_of_int FNQ ((c:num->num->int) a b))
                              (ring_pow FNQ (modular_jbar (k0:B ring) hq) b)))
           (ring_pow FNQ (modular_jnbar k0 hq q) a)) = ring_0 FNQ`
  ASSUME_TAC THENL
   [EXPAND_TAC "FNQ" THEN MATCH_MP_TAC X0NQ_ZPOLY2_SUM THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `q:num`] X0NQ_JQ_FACTS) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[CONJUNCT1 th; CONJUNCT1(CONJUNCT2 th)]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t0:B. t0 IN v /\
           ring_add k0 t0 (ring_of_int k0 ((c:num->num->int) q q)) IN m
           ==> (red:B->A) t0 = ring_1 k`
  (LABEL_TAC "RH") THENL
   [X_GEN_TAC `t0:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(v:B->bool) subring_of k0` ASSUME_TAC THENL
     [UNDISCH_TAC `valuation_subring (k0:B ring) v` THEN
      SIMP_TAC[valuation_subring];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`]
      RING_HOMOMORPHISM_ON_SUBRING_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(red:B->A) (ring_of_int k0 ((c:num->num->int) q q)) =
      ring_neg k (ring_1 k)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `(c:num->num->int) q q` o
        MATCH_MP RING_HOMOMORPHISM_RING_OF_INT o check
         (fun th -> free_in `red:B->A` (concl th))) THEN
      ASM_REWRITE_TAC[RING_OF_INT_SUBRING_GENERATED];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `k0:B ring`; `hq:real->B`; `q:num`; `v:B->bool`;
      `m:B->bool`; `red:B->A`;
      `ring_add k0 t0 (ring_of_int k0 ((c:num->num->int) q q)):B`]
     X0NQ_RED_ZERO_ON_MAXIMAL_IDEAL) THEN
    ASM_SIMP_TAC[IN_SUBRING_INT] THEN
    DISCH_TAC THEN MATCH_MP_TAC lemU THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `FNQ:(((1->num)->B)#((1->num)->B)->bool)ring`;
    `laurent_const (k0:B ring)`; `v:B->bool`; `m:B->bool`;
    `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `c:num->num->int`; `d:num`; `q:num`;
    `modular_jbar (k0:B ring) hq`; `modular_jnbar (k0:B ring) hq q`]
   CURVE_PLACE_ZPOLY2_POLE_SIDES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MATCH_MP_TAC MONO_OR THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t0:B` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "RH" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

the_interface := mg_x0model_cuspsides_saved_interface;;
type_invention_error := mg_x0model_cuspsides_saved_tie;;
