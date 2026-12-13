(* ========================================================================= *)
(* Expansions of functions on a residue disc at one, two and three points.   *)
(*                                                                           *)
(* The setting: a field extension h: k -> l, a valuation subring v of k, a   *)
(* regular prolongation (w,r) of v to l with residue field fb (the constant  *)
(* regular_prolongation of FLT/curveprolong.ml) and a residue disc d         *)
(* with coordinate z (the constant residue_disc of FLT/                      *)
(* curveresiduedisc.ml): the places P of d are rational, and P |-> z(P) maps *)
(* d one to one onto the maximal ideal of v. A function f of w is regular on *)
(* d when it lies in every place of d; its values f(P) = curve_eval P f then *)
(* lie in v.                                                                 *)
(*                                                                           *)
(* Main results, for f regular on d:                                         *)
(* - the divided difference (f - f(Q)) / (z - z(Q)) at a place Q of d is     *)
(*   again regular on d (RESIDUE_DISC_DIVDIFF_REGULAR), f(P) = f(Q) + (z(P)  *)
(*   - z(Q)) * its value at P (RESIDUE_DISC_DIVDIFF_EVAL), and this value is *)
(*   symmetric in P and Q (RESIDUE_DISC_DIVDIFF_SYM);                        *)
(* - there is one power series over v in one variable that expands the       *)
(*   values f(P) in z(P) (RESIDUE_DISC_EXPANSION_ONE), one in two variables  *)
(*   that expands the values at P of the divided difference at Q in (z(Q),   *)
(*   z(P)) (RESIDUE_DISC_EXPANSION_TWO), and one in three variables for the  *)
(*   second divided difference (RESIDUE_DISC_EXPANSION_THREE); also where    *)
(*   the places coincide. "Expands" is the predicate powser_expansion of     *)
(*   FLT/mg_powser_expansion.ml: the value minus the part of degree at       *)
(*   most e of the series lies in the (e+1)-th power of the ideal generated  *)
(*   by the entries of the tuple.                                            *)
(*                                                                           *)
(* How the proofs go. With P0 the place of d where z vanishes, put fs 0 = f  *)
(* and let fs (n+1) be the divided difference of fs n at P0, c n = (fs n)    *)
(* (P0): then fs n = h (c n) + z * fs (n+1), a Taylor step                   *)
(* (RESIDUE_DISC_TAYLOR_SEQUENCE). Two identities in l                       *)
(* (RESIDUE_DISC_DIVDIFF_SHIFT, _LINEAR) give, for the values E n = (fs n)   *)
(* (P), G n = (divided difference of fs n at Q)(P) and the values H n of the *)
(* second divided differences (RESIDUE_DISC_EVAL_STEP1, _STEP2, _STEP3):     *)
(*     E n = c n + z(P) * E (n+1),      G n = E (n+1) + z(Q) * G (n+1),      *)
(*     H n = G' (n+1) + z(Q) * H (n+1)  (G' the values G at Q', P).          *)
(* A recursion x n = y n + t * x (n+1) in which the y n have expansions q n  *)
(* and t is the entry i of the tuple makes x n expand as the series p n with *)
(* p n = q n + X_i * p (n+1) (POWSER_EXPANSION_VAR_RECURSION; such series    *)
(* exist: POWSER_VAR_RECURSION_EXISTS). So no closed form of the series is   *)
(* needed (it is the sum of c n times the complete symmetric polynomials of  *)
(* degree n, n - 1, n - 2 in one, two, three variables).                     *)
(*                                                                           *)
(* The first section is general (rings, power series, places).               *)
(* A relative of the second section at one place is FLT/curvetaylor.ml       *)
(* (Taylor remainders at a rational place).                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 25 of the 27 theorems of this file are kept.  *)

let mg_disc_expansion_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/curveresiduedisc.ml";;
type_invention_error := false;;
needs "FLT/mg_powser_expansion.ml";;

let mg_disc_expansion_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Truncation of the product of a power series by a variable.                *)
(* ------------------------------------------------------------------------- *)

let POWSER_TRUNC_VAR_MUL = prove
 (`!(r:A ring) (i:V) p d.
        ring_powerseries r p
        ==> powser_trunc r (SUC d) (poly_mul r (poly_var r i) p) =
            poly_mul r (poly_var r i) (powser_trunc r d p) /\
            powser_trunc r 0 (poly_mul r (poly_var r i) p) = poly_0 r`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!m:V->num.
        monomial_divides (monomial_var i) m
        ==> (monomial (:V) (monomial_div m (monomial_var i))
             ==> monomial_deg m =
                 SUC(monomial_deg (monomial_div m (monomial_var i)))) /\
            (~monomial (:V) (monomial_div m (monomial_var i))
             ==> (p:(V->num)->A) (monomial_div m (monomial_var i)) =
                 ring_0 r)`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:V->num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [DISCH_TAC THEN
      FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
       [SYM(MATCH_MP MONOMIAL_DIV_LMUL th)]) THEN
      ASM_SIMP_TAC[MONOMIAL_DEG_MUL; MONOMIAL_VAR; IN_UNIV;
                   MONOMIAL_DEG_VAR] THEN
      ARITH_TAC;
      REWRITE_TAC[MONOMIAL] THEN
      ASM_SMT_TAC[ring_powerseries; INFINITE]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[POWSER_VAR_MUL; SVC_TRUNC_POWERSERIES] THEN
  REWRITE_TAC[powser_trunc; FUN_EQ_THM; POLY_0] THEN
  CONJ_TAC THEN X_GEN_TAC `m:V->num` THEN
  ASM_CASES_TAC `monomial_divides (monomial_var (i:V)) m` THEN
  ASM_REWRITE_TAC[COND_ID] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:V->num`) THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `monomial (:V) (monomial_div m (monomial_var (i:V)))` THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[LE_SUC; COND_ID] THEN REWRITE_TAC[LE; NOT_SUC]);;

(* A monomial whose quotient by a variable of s is a monomial in s.          *)
let MONOMIAL_OF_DIV_VAR = prove
 (`!(s:V->bool) i m.
        i IN s /\ monomial s (monomial_div m (monomial_var i))
        ==> monomial s m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[monomial] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `monomial_vars (m:V->num) SUBSET
    i INSERT monomial_vars (monomial_div m (monomial_var i))`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_INSERT; monomial_vars; IN_ELIM_THM;
                monomial_div; monomial_var] THEN
    X_GEN_TAC `j:V` THEN ASM_CASES_TAC `j:V = i` THEN
    ASM_REWRITE_TAC[SUB_0];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `(i:V) INSERT monomial_vars (monomial_div m (monomial_var i))` THEN
    ASM_REWRITE_TAC[FINITE_INSERT];
    ASM SET_TAC[]]);;

(* The truncations of a power series in finitely many variables are          *)
(* polynomials in these variables.                                           *)
let POWSER_TRUNC_POLYNOMIAL = prove
 (`!(r:A ring) (s:V->bool) d p.
        FINITE s /\ p IN ring_carrier(powser_ring r s)
        ==> ring_powerseries r p /\
            ring_polynomial r (powser_trunc r d p) /\
            poly_vars r (powser_trunc r d p) SUBSET s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `d:num`; `p:(V->num)->A`; `s:V->bool`]
    POWSER_TRUNC_IN_CARRIER) THEN
  ASM_REWRITE_TAC[IN_POLY_RING_CARRIER] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  UNDISCH_TAC `(p:(V->num)->A) IN ring_carrier(powser_ring r s)` THEN
  SIMP_TAC[POWSER_RING; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* For power series q n in the variables s and a variable i of s there are   *)
(* power series p n with p n = q n + X_i * p (n+1): the sums of the X_i^j *  *)
(* q (n+j). The coefficient of p n at the monomial m is found by recursion   *)
(* on the exponent of i in m.                                                *)
(* ------------------------------------------------------------------------- *)

let POWSER_VAR_RECURSION_EXISTS = prove
 (`!(r:A ring) (s:V->bool) i (q:num->(V->num)->A).
        i IN s /\ (!n. q n IN ring_carrier(powser_ring r s))
        ==> ?p. (!n. p n IN ring_carrier(powser_ring r s)) /\
                (!n. p n = poly_add r (q n)
                             (poly_mul r (poly_var r i) (p (SUC n))))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM; FORALL_AND_THM] THEN
  STRIP_TAC THEN
  (CHOOSE_THEN STRIP_ASSUME_TAC o
   prove_recursive_functions_exist num_RECURSION)
   `(!n m. af 0 n m = (q:num->(V->num)->A) n m) /\
    (!c n m. af (SUC c) n m =
             ring_add r (q n m)
               (af c (SUC n) (monomial_div m (monomial_var (i:V)))))` THEN
  SUBGOAL_THEN
   `!c n (m:V->num).
        (af:num->num->(V->num)->A) c n m IN ring_carrier r /\
        (~(monomial s m) ==> af c n m = ring_0 r)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `m:V->num`] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_ADD]; DISCH_TAC] THEN
    SUBGOAL_THEN
     `~(monomial s (monomial_div (m:V->num) (monomial_var (i:V))))`
    ASSUME_TAC THENL [ASM_MESON_TAC[MONOMIAL_OF_DIV_VAR]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_ADD_LZERO; RING_0];
    ALL_TAC] THEN
  EXISTS_TAC `\n (m:V->num). (af:num->num->(V->num)->A) (m (i:V)) n m` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN
  SUBGOAL_THEN
   `ring_powerseries r
     (\m:V->num. (af:num->num->(V->num)->A) (m (i:V)) (SUC n) m)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_powerseries; INFINITE] THEN CONJ_TAC THEN
    X_GEN_TAC `m:V->num` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(monomial s (m:V->num))`
     (fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_REWRITE_TAC[monomial];
    ALL_TAC] THEN
  ASM_SIMP_TAC[POWSER_VAR_MUL] THEN
  REWRITE_TAC[poly_add; FUN_EQ_THM; MONOMIAL_DIVIDES_VAR] THEN
  X_GEN_TAC `m:V->num` THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_TAC `c:num`)
   (SPEC `(m:V->num) i` num_CASES)
  THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[ARITH_RULE `~(1 <= 0)`; RING_ADD_RZERO];
    SUBGOAL_THEN `monomial_div (m:V->num) (monomial_var i) i = c`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[monomial_div; monomial_var; SUC_SUB1]; ALL_TAC] THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 <= SUC c`]]);;

(* ------------------------------------------------------------------------- *)
(* The recursion at one tuple x. If p n = q n + X_i *                        *)
(* p (n+1) as power series, a n = b n + x i * a (n+1) in the ring, and b n   *)
(* is congruent to the truncations of q n at x, then a n is congruent to the *)
(* truncations of p n at x (modulo the powers of the ideal generated by the  *)
(* entries of x).                                                            *)
(* ------------------------------------------------------------------------- *)

let POWSER_VAR_RECURSION_POINT = prove
 (`!(r:A ring) (s:V->bool) i (x:V->A) (p:num->(V->num)->A) q a b.
        FINITE s /\ i IN s /\
        (!j. j IN s ==> x j IN ring_carrier r) /\
        (!n. p n IN ring_carrier(powser_ring r s)) /\
        (!n. q n IN ring_carrier(powser_ring r s)) /\
        (!n. a n IN ring_carrier r) /\
        (!n. b n IN ring_carrier r) /\
        (!n d. ring_sub r (b n)
                 (poly_evaluate r (powser_trunc r d (q n)) x) IN
               ideal_pow r (ideal_generated r (IMAGE x s)) (SUC d)) /\
        (!n. p n = poly_add r (q n)
                     (poly_mul r (poly_var r i) (p (SUC n)))) /\
        (!n. a n = ring_add r (b n) (ring_mul r (x i) (a (SUC n))))
        ==> !d n. ring_sub r (a n)
                    (poly_evaluate r (powser_trunc r d (p n)) x) IN
                  ideal_pow r (ideal_generated r (IMAGE x s)) (SUC d)`,
  let alg0 = RING_RULE
   `!r (a:A) b t c u1.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        t IN ring_carrier r /\ c IN ring_carrier r /\
        u1 IN ring_carrier r /\
        a = ring_add r b (ring_mul r t c)
        ==> ring_sub r a u1 =
            ring_add r (ring_sub r b u1) (ring_mul r t c)`
  and alg1 = RING_RULE
   `!r (a:A) b t c u1 u2.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        t IN ring_carrier r /\ c IN ring_carrier r /\
        u1 IN ring_carrier r /\ u2 IN ring_carrier r /\
        a = ring_add r b (ring_mul r t c)
        ==> ring_sub r a (ring_add r u1 (ring_mul r t u2)) =
            ring_add r (ring_sub r b u1)
                       (ring_mul r t (ring_sub r c u2))` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))))))
  THEN
  ABBREV_TAC `jd = ideal_generated r (IMAGE (x:V->A) s)` THEN
  SUBGOAL_THEN `ring_ideal r (jd:A->bool) /\ (x:V->A) i IN jd`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "jd" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!n. ring_powerseries r ((p:num->(V->num)->A) n)) /\
    (!n d. ring_polynomial r (powser_trunc r d ((p:num->(V->num)->A) n))) /\
    (!n d. poly_vars r (powser_trunc r d ((p:num->(V->num)->A) n))
           SUBSET s) /\
    (!n d. ring_polynomial r (powser_trunc r d ((q:num->(V->num)->A) n)))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(GEN `n:num` (GEN `d:num` (ISPECL
     [`r:A ring`; `s:V->bool`; `d:num`; `(p:num->(V->num)->A) n`]
     POWSER_TRUNC_POLYNOMIAL))) THEN
    MP_TAC(GEN `n:num` (GEN `d:num` (ISPECL
     [`r:A ring`; `s:V->bool`; `d:num`; `(q:num->(V->num)->A) n`]
     POWSER_TRUNC_POLYNOMIAL))) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let recth = CONJUNCT1 th and arecth = CONJUNCT2 th in
    SUBGOAL_THEN
     `(!n. poly_evaluate r (powser_trunc r 0 ((p:num->(V->num)->A) n))
                         (x:V->A) =
           poly_evaluate r (powser_trunc r 0 ((q:num->(V->num)->A) n)) x) /\
      (!n d. poly_evaluate r (powser_trunc r (SUC d) (p n)) x =
             ring_add r (poly_evaluate r (powser_trunc r (SUC d) (q n)) x)
                        (ring_mul r (x i)
                           (poly_evaluate r
                              (powser_trunc r d (p (SUC n))) x)))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN REPEAT GEN_TAC THEN
      GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV o RAND_CONV)
       [recth] THEN
      REWRITE_TAC[POWSER_TRUNC_ADD] THEN
      ASM_SIMP_TAC[POWSER_TRUNC_VAR_MUL; POLY_EVALUATE_ADD;
                   RING_POLYNOMIAL_0; RING_POLYNOMIAL_MUL;
                   RING_POLYNOMIAL_VAR; POLY_EVALUATE_0; RING_ADD_RZERO;
                   POLY_EVALUATE] THEN
      AP_TERM_TAC THEN
      TRANS_TAC EQ_TRANS
       `ring_mul r (poly_evaluate r (poly_var r (i:V)) (x:V->A))
                   (poly_evaluate r
                     (powser_trunc r d ((p:num->(V->num)->A) (SUC n))) x)`
      THEN CONJ_TAC THENL
       [MATCH_MP_TAC POLY_EVALUATE_MUL THEN
        ASM_REWRITE_TAC[RING_POLYNOMIAL_VAR; IN_UNION; POLY_VARS_VAR] THEN
        X_GEN_TAC `j:V` THEN COND_CASES_TAC THEN
        REWRITE_TAC[NOT_IN_EMPTY; IN_SING] THEN STRIP_TAC THEN
        ASM_SMT_TAC[SUBSET];
        ASM_SIMP_TAC[POLY_EVALUATE_VAR]];
      ALL_TAC] THEN
    INDUCT_TAC THEN X_GEN_TAC `n:num` THEN ASM_REWRITE_TAC[] THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `(a:num->A) n`; `(b:num->A) n`; `(x:V->A) i`;
        `(a:num->A) (SUC n)`;
        `poly_evaluate r (powser_trunc r 0 ((q:num->(V->num)->A) n))
                       (x:V->A)`] alg0) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[POLY_EVALUATE] THEN MATCH_ACCEPT_TAC arecth;
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
      ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
      REWRITE_TAC[ideal_pow] THEN MATCH_MP_TAC RING_MUL_IN_IDEAL_PROD THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL
       [`r:A ring`; `(a:num->A) n`; `(b:num->A) n`; `(x:V->A) i`;
        `(a:num->A) (SUC n)`;
        `poly_evaluate r (powser_trunc r (SUC d) ((q:num->(V->num)->A) n))
                       (x:V->A)`;
        `poly_evaluate r (powser_trunc r d ((p:num->(V->num)->A) (SUC n)))
                       (x:V->A)`] alg1) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[POLY_EVALUATE] THEN MATCH_ACCEPT_TAC arecth;
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
      ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
      GEN_REWRITE_TAC RAND_CONV [ideal_pow] THEN
      MATCH_MP_TAC RING_MUL_IN_IDEAL_PROD THEN
      ASM_SIMP_TAC[RING_SUB; POLY_EVALUATE]]));;

(* ------------------------------------------------------------------------- *)
(* The recursion lemma for expansions. If the functions                      *)
(* yf n have the expansions q n on u, the series p n satisfy p n = q n +     *)
(* X_i * p (n+1), and xf n x = yf n x + x i * xf (n+1) x on u, then xf n has *)
(* the expansion p n on u.                                                   *)
(* ------------------------------------------------------------------------- *)

let POWSER_EXPANSION_VAR_RECURSION = prove
 (`!(r:A ring) (s:V->bool) i u (xf:num->(V->A)->A) yf p q.
        i IN s /\
        (!n. p n IN ring_carrier(powser_ring r s)) /\
        (!n. powser_expansion r s u (yf n) (q n)) /\
        (!n x. x IN u ==> xf n x IN ring_carrier r) /\
        (!n. p n = poly_add r (q n)
                     (poly_mul r (poly_var r i) (p (SUC n)))) /\
        (!n x. x IN u
               ==> xf n x = ring_add r (yf n x)
                              (ring_mul r (x i) (xf (SUC n) x)))
        ==> !n. powser_expansion r s u (xf n) (p n)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[powser_expansion; GSYM ADD1; FORALL_AND_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (fun th ->
      let recth = CONJUNCT1 th and xrth = CONJUNCT2 th in
      ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`n:num`; `x:V->A`; `d:num`] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`r:A ring`; `s:V->bool`; `i:V`; `x:V->A`;
        `p:num->(V->num)->A`; `q:num->(V->num)->A`;
        `\n:num. (xf:num->(V->A)->A) n x`;
        `\n:num. (yf:num->(V->A)->A) n x`]
       POWSER_VAR_RECURSION_POINT) THEN
      REWRITE_TAC[] THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN
        CONJ_TAC THENL
         [ACCEPT_TAC recth;
          GEN_TAC THEN MATCH_MP_TAC xrth THEN ASM_REWRITE_TAC[]];
        DISCH_THEN(fun th2 -> REWRITE_TAC[th2])]))))));;

(* The same at one tuple x, with a sequence a n in the place of the          *)
(* functions, and with the series p n supplied: they depend on r, s, i and   *)
(* the q n only.                                                             *)
let POWSER_EXPANSION_VAR_RECURSION_POINT = prove
 (`!(r:A ring) (s:V->bool) i (q:num->(V->num)->A).
        i IN s /\ (!n. q n IN ring_carrier(powser_ring r s))
        ==> ?p. (!n. p n IN ring_carrier(powser_ring r s)) /\
                !(x:V->A) a b.
                    (!n. powser_expansion r s {x} (\y. b n) (q n)) /\
                    (!n. a n IN ring_carrier r) /\
                    (!n. a n = ring_add r (b n)
                                 (ring_mul r (x i) (a (SUC n))))
                    ==> !n. powser_expansion r s {x} (\y. a n) (p n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `i:V`; `q:num->(V->num)->A`]
    POWSER_VAR_RECURSION_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `p:num->(V->num)->A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun recth ->
    ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (fun arecth ->
        MP_TAC(ISPECL
         [`r:A ring`; `s:V->bool`; `i:V`; `{x:V->A}`;
          `\(n:num) (y:V->A). (a:num->A) n`;
          `\(n:num) (y:V->A). (b:num->A) n`;
          `p:num->(V->num)->A`; `q:num->(V->num)->A`]
         POWSER_EXPANSION_VAR_RECURSION) THEN
        REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL [ACCEPT_TAC recth; ACCEPT_TAC arecth]))))));;

(* The first level: a n = c n + x i * a (n+1) with constants c n: the series *)
(* p n is the sum of the c (n+j) * X_i^j.                                    *)
let POWSER_EXPANSION_VAR_RECURSION_CONST = prove
 (`!(r:A ring) (s:V->bool) i (c:num->A).
        FINITE s /\ i IN s /\ (!n. c n IN ring_carrier r)
        ==> ?p. (!n. p n IN ring_carrier(powser_ring r s)) /\
                !(x:V->A) a.
                    (!j. j IN s ==> x j IN ring_carrier r) /\
                    (!n. a n IN ring_carrier r) /\
                    (!n. a n = ring_add r (c n)
                                 (ring_mul r (x i) (a (SUC n))))
                    ==> !n. powser_expansion r s {x} (\y. a n) (p n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:V->bool`; `i:V`;
    `\n:num. poly_const r ((c:num->A) n):(V->num)->A`]
   POWSER_EXPANSION_VAR_RECURSION_POINT) THEN
  ASM_REWRITE_TAC[POWSER_CONST] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `p:num->(V->num)->A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`x:V->A`; `a:num->A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (fun arecth ->
      FIRST_X_ASSUM(MP_TAC o SPECL [`x:V->A`; `a:num->A`; `c:num->A`]) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ALL_TAC; ACCEPT_TAC arecth] THEN
      X_GEN_TAC `n:num` THEN MATCH_MP_TAC POWSER_EXPANSION_CONST THEN
      ASM_SIMP_TAC[IN_SING]))));;

(* ------------------------------------------------------------------------- *)
(* The towers at one, two and three variables: sequences ea, eb, ec with     *)
(*     ea n = c n + t2 * ea (n+1),      eb n = ea (n+1) + t1 * eb (n+1),     *)
(*     ec n = eb (n+1) + t0 * ec (n+1)                                       *)
(* have first terms that expand in the last one, two or three of t0, t1, t2  *)
(* by ONE series each, which depends on the constants c n only.              *)
(* ------------------------------------------------------------------------- *)

let POWSER_EXPANSION_TOWER_1 = prove
 (`!(r:A ring) (c:num->A).
        (!n. c n IN ring_carrier r)
        ==> ?ps. ps IN ring_carrier(powser_ring r {0}) /\
                 !t ea.
                    t IN ring_carrier r /\
                    (!n. ea n IN ring_carrier r) /\
                    (!n. ea n = ring_add r (c n)
                                  (ring_mul r t (ea (SUC n))))
                    ==> powser_expansion r {0} {(\i:num. t)}
                                         (\y. ea 0) ps`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `{0}`; `0`; `c:num->A`]
    POWSER_EXPANSION_VAR_RECURSION_CONST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[FINITE_SING; IN_SING]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num->(num->num)->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lv"))) THEN
  EXISTS_TAC `(p:num->(num->num)->A) 0` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`t:A`; `ea:num->A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (fun rath ->
      REMOVE_THEN "lv" (MP_TAC o SPECL [`\i:num. (t:A)`; `ea:num->A`]) THEN
      ASM_REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2] THEN
      ANTS_TAC THENL
       [ACCEPT_TAC rath; DISCH_THEN(fun th -> REWRITE_TAC[th])]))));;

let POWSER_EXPANSION_TOWER_2 = prove
 (`!(r:A ring) (c:num->A).
        (!n. c n IN ring_carrier r)
        ==> ?ps. ps IN ring_carrier(powser_ring r {0,1}) /\
                 !t0 t1 ea eb.
                    t0 IN ring_carrier r /\ t1 IN ring_carrier r /\
                    (!n. ea n IN ring_carrier r) /\
                    (!n. eb n IN ring_carrier r) /\
                    (!n. ea n = ring_add r (c n)
                                  (ring_mul r t1 (ea (SUC n)))) /\
                    (!n. eb n = ring_add r (ea (SUC n))
                                  (ring_mul r t0 (eb (SUC n))))
                    ==> powser_expansion r {0,1}
                          {(\i:num. if i = 0 then t0 else t1)}
                          (\y. eb 0) ps`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `{0,1}`; `1`; `c:num->A`]
    POWSER_EXPANSION_VAR_RECURSION_CONST) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p1:num->(num->num)->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lv1"))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `{0,1}`; `0`; `\n:num. (p1:num->(num->num)->A) (SUC n)`]
   POWSER_EXPANSION_VAR_RECURSION_POINT) THEN
  ASM_REWRITE_TAC[IN_INSERT] THEN
  DISCH_THEN(X_CHOOSE_THEN `p2:num->(num->num)->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lv2"))) THEN
  EXISTS_TAC `(p2:num->(num->num)->A) 0` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`t0:A`; `t1:A`; `ea:num->A`; `eb:num->A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (fun th ->
      let rath = CONJUNCT1 th and rbth = CONJUNCT2 th in
      ABBREV_TAC `x = \i:num. if i = 0 then (t0:A) else t1` THEN
      SUBGOAL_THEN `(x:num->A) 0 = t0 /\ x 1 = t1` STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "x" THEN REWRITE_TAC[ARITH_EQ]; ALL_TAC] THEN
      REMOVE_THEN "lv1" (MP_TAC o SPECL [`x:num->A`; `ea:num->A`]) THEN
      ASM_REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
      ANTS_TAC THENL [ACCEPT_TAC rath; DISCH_TAC] THEN
      REMOVE_THEN "lv2" (MP_TAC o SPECL
       [`x:num->A`; `eb:num->A`; `\n:num. (ea:num->A) (SUC n)`]) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL
       [ACCEPT_TAC rbth; DISCH_THEN(fun th2 -> REWRITE_TAC[th2])]))))));;

let POWSER_EXPANSION_TOWER_3 = prove
 (`!(r:A ring) (c:num->A).
        (!n. c n IN ring_carrier r)
        ==> ?ps. ps IN ring_carrier(powser_ring r {0,1,2}) /\
                 !t0 t1 t2 ea eb ec.
                    t0 IN ring_carrier r /\ t1 IN ring_carrier r /\
                    t2 IN ring_carrier r /\
                    (!n. ea n IN ring_carrier r) /\
                    (!n. eb n IN ring_carrier r) /\
                    (!n. ec n IN ring_carrier r) /\
                    (!n. ea n = ring_add r (c n)
                                  (ring_mul r t2 (ea (SUC n)))) /\
                    (!n. eb n = ring_add r (ea (SUC n))
                                  (ring_mul r t1 (eb (SUC n)))) /\
                    (!n. ec n = ring_add r (eb (SUC n))
                                  (ring_mul r t0 (ec (SUC n))))
                    ==> powser_expansion r {0,1,2}
                          {(\i:num. if i = 0 then t0
                                    else if i = 1 then t1 else t2)}
                          (\y. ec 0) ps`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `{0,1,2}`; `2`; `c:num->A`]
    POWSER_EXPANSION_VAR_RECURSION_CONST) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p1:num->(num->num)->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lv1"))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `{0,1,2}`; `1`; `\n:num. (p1:num->(num->num)->A) (SUC n)`]
   POWSER_EXPANSION_VAR_RECURSION_POINT) THEN
  ASM_REWRITE_TAC[IN_INSERT] THEN
  DISCH_THEN(X_CHOOSE_THEN `p2:num->(num->num)->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lv2"))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `{0,1,2}`; `0`; `\n:num. (p2:num->(num->num)->A) (SUC n)`]
   POWSER_EXPANSION_VAR_RECURSION_POINT) THEN
  ASM_REWRITE_TAC[IN_INSERT] THEN
  DISCH_THEN(X_CHOOSE_THEN `p3:num->(num->num)->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lv3"))) THEN
  EXISTS_TAC `(p3:num->(num->num)->A) 0` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC
   [`t0:A`; `t1:A`; `t2:A`; `ea:num->A`; `eb:num->A`; `ec:num->A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (fun th ->
      let rath = CONJUNCT1 th
      and rbth = CONJUNCT1(CONJUNCT2 th)
      and rcth = CONJUNCT2(CONJUNCT2 th) in
      ABBREV_TAC
       `x = \i:num. if i = 0 then (t0:A) else if i = 1 then t1 else t2` THEN
      SUBGOAL_THEN `(x:num->A) 0 = t0 /\ x 1 = t1 /\ x 2 = t2`
      STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "x" THEN REWRITE_TAC[ARITH_EQ]; ALL_TAC] THEN
      REMOVE_THEN "lv1" (MP_TAC o SPECL [`x:num->A`; `ea:num->A`]) THEN
      ASM_REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
      ANTS_TAC THENL [ACCEPT_TAC rath; DISCH_TAC] THEN
      REMOVE_THEN "lv2" (MP_TAC o SPECL
       [`x:num->A`; `eb:num->A`; `\n:num. (ea:num->A) (SUC n)`]) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL [ACCEPT_TAC rbth; DISCH_TAC] THEN
      REMOVE_THEN "lv3" (MP_TAC o SPECL
       [`x:num->A`; `ec:num->A`; `\n:num. (eb:num->A) (SUC n)`]) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL
       [ACCEPT_TAC rcth;
        DISCH_THEN(fun th2 -> REWRITE_TAC[th2])]))))))));;

(* ------------------------------------------------------------------------- *)
(* The value of x + y * y' at a rational place.                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_EVAL_ADD_MUL = prove
 (`!k l (h:A->B) P x y y'.
        field_extension (k,l) h /\ curve_place (k,l) h P /\
        curve_place_degree (k,l) h P = 1 /\ x IN P /\ y IN P /\ y' IN P
        ==> curve_eval (k,l) h P (ring_add l x (ring_mul l y y')) =
            ring_add k (curve_eval (k,l) h P x)
                       (ring_mul k (curve_eval (k,l) h P y)
                                   (curve_eval (k,l) h P y'))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  ASM_SIMP_TAC[CURVE_EVAL_ADD; CURVE_EVAL_MUL; IN_SUBRING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Residue discs: the setting unpacked. The places of the disc are rational  *)
(* places that contain the constants; regular functions have values in v;    *)
(* the coordinate separates the places of the disc and vanishes at one of    *)
(* them; z - h(z(Q)) is a unit of w of order 1 at Q.                         *)
(* ------------------------------------------------------------------------- *)

let RESIDUE_DISC_FACTS = prove
 (`!k l (h:A->B) v (fb:C ring) s w r q d z.
        field_extension (k,l) h /\ valuation_subring k v /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        residue_disc (k,l) h v (fb,s) (w,r) q d z
        ==> field k /\ field l /\ ring_homomorphism (k,l) h /\
            v subring_of k /\ w subring_of l /\ z IN w /\
            (!x. x IN w ==> x IN ring_carrier l) /\
            (!c. c IN v ==> c IN ring_carrier k /\ h c IN w) /\
            (!P. P IN d
                 ==> curve_place (k,l) h P /\
                     curve_place_degree (k,l) h P = 1 /\
                     P subring_of l /\
                     (!c. c IN ring_carrier k ==> h c IN P) /\
                     z IN P /\ curve_eval (k,l) h P z IN v) /\
            (!P f. P IN d /\ f IN w /\ (!P'. P' IN d ==> f IN P')
                   ==> curve_eval (k,l) h P f IN v) /\
            (!P Q. P IN d /\ Q IN d /\ ~(P = Q)
                   ==> ~(curve_eval (k,l) h P z =
                         curve_eval (k,l) h Q z)) /\
            (?P0. P0 IN d /\ curve_eval (k,l) h P0 z = ring_0 k) /\
            (!Q. Q IN d
                 ==> ring_sub l z (h (curve_eval (k,l) h Q z)) IN w /\
                     ~(ring_sub l z (h (curve_eval (k,l) h Q z)) =
                       ring_0 l) /\
                     ring_inv l (ring_sub l z (h (curve_eval (k,l) h Q z)))
                     IN w /\
                     curve_ord l Q
                       (ring_sub l z (h (curve_eval (k,l) h Q z))) = &1)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[residue_disc; residue_disc_coord; residue_disc_pointwise] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 (LABEL_TAC "c1") (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "c3")
         (CONJUNCTS_THEN2 (LABEL_TAC "c4") (K ALL_TAC))))))
     (CONJUNCTS_THEN2 (LABEL_TAC "pw") (K ALL_TAC)))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [regular_prolongation]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "hw")
   (CONJUNCTS_THEN2 (LABEL_TAC "rhom") (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "r0") (K ALL_TAC)))))) THEN
  SUBGOAL_THEN `(v:A->bool) subring_of k /\ (w:B->bool) subring_of l`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `valuation_subring k (v:A->bool)`;
      UNDISCH_TAC `valuation_subring l (w:B->bool)`] THEN
    SIMP_TAC[valuation_subring];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN w ==> x IN ring_carrier l` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `w:B->bool`] SUBRING_OF_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c:A. c IN v ==> c IN ring_carrier k /\ (h:A->B) c IN w`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] SUBRING_OF_IMP_SUBSET) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN d
        ==> curve_place (k,l) (h:A->B) P /\
            curve_place_degree (k,l) h P = 1 /\ P subring_of l /\
            (!c. c IN ring_carrier k ==> h c IN P) /\ z IN P /\
            curve_eval (k,l) h P z IN v`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "c1" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(P:B->bool) IN d`))) THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[th] THEN
      MP_TAC(MATCH_MP CURVE_PLACE_IMP (CONJUNCT1 th))) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P f. P IN d /\ f IN w /\ (!P'. P' IN d ==> f IN P')
          ==> curve_eval (k,l) (h:A->B) P f IN v`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `curve_place_degree (k,l) (h:A->B) P = 1` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "pw" (fun th -> MP_TAC(SPEC `f:B` (MATCH_MP th
     (CONJ (ASSUME `(P:B->bool) IN d`)
           (ASSUME `curve_place_degree (k,l) (h:A->B) P = 1`))))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P Q. P IN d /\ Q IN d /\ ~(P = Q)
          ==> ~(curve_eval (k,l) (h:A->B) P z = curve_eval (k,l) h Q z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "c3" (MP_TAC o SPEC `curve_eval (k,l) (h:A->B) Q z`) THEN
    ANTS_TAC THENL
     [USE_THEN "c1" (MP_TAC o SPEC `Q:B->bool`) THEN ASM_SIMP_TAC[];
      REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
      DISCH_THEN(MP_TAC o SPECL [`P:B->bool`; `Q:B->bool`] o CONJUNCT2) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `?P0. P0 IN d /\ curve_eval (k,l) (h:A->B) P0 z = ring_0 k`
  ASSUME_TAC THENL
   [USE_THEN "c3" (MP_TAC o SPEC `ring_0 k:A`) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[IN_SUBRING_0];
      REWRITE_TAC[EXISTS_UNIQUE_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
  USE_THEN "c1" (fun th ->
    MP_TAC(MATCH_MP th (ASSUME `(Q:B->bool) IN d`))) THEN
  USE_THEN "c4" (fun th ->
    MP_TAC(MATCH_MP th (ASSUME `(Q:B->bool) IN d`))) THEN
  ABBREV_TAC `c = curve_eval (k,l) (h:A->B) Q z` THEN DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "cm"))))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k /\ (h:A->B) c IN w`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(r:B->C) ((h:A->B) c) = ring_0 fb` ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN REMOVE_THEN "cm" DISJ_CASES_TAC THENL
     [DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[];
      DISJ2_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        FIELD_HOMOMORPHISM_INV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `c:A`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[RING_INV]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((r:B->C) z = ring_0 fb)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `curve_ord fb q ((r:B->C) z) = &1` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0; INT_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub l z ((h:A->B) c) IN w` ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_SUB]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "r0" (MP_TAC o SPEC `ring_sub l z ((h:A->B) c)`) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `~p ==> (p <=> a \/ ~b) ==> ~a /\ b`) THEN
  MP_TAC(ISPECL [`subring_generated l (w:B->bool)`; `fb:C ring`; `r:B->C`]
    RING_HOMOMORPHISM_SUB) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               RING_SUB_SUBRING_GENERATED] THEN
  DISCH_THEN(MP_TAC o SPECL [`z:B`; `(h:A->B) c`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(r:B->C) z IN ring_carrier fb` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subring_generated l (w:B->bool)`; `fb:C ring`; `r:B->C`; `z:B`]
     RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ASM_SIMP_TAC[RING_SUB_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The divided difference (f - f(Q)) / (z - z(Q)) of a function f regular on *)
(* the disc, at a place Q of the disc, is regular on the disc: it lies in w  *)
(* and in every place P of the disc (at P = Q the numerator vanishes and the *)
(* denominator has order 1; at the other places the denominator is a unit),  *)
(* so its values lie in v.                                                   *)
(* ------------------------------------------------------------------------- *)

let RESIDUE_DISC_DIVDIFF_REGULAR = prove
 (`!k l (h:A->B) v (fb:C ring) s w r q d z f Q.
        field_extension (k,l) h /\ valuation_subring k v /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        residue_disc (k,l) h v (fb,s) (w,r) q d z /\
        f IN w /\ (!P. P IN d ==> f IN P) /\ Q IN d
        ==> ring_div l (ring_sub l f (h (curve_eval (k,l) h Q f)))
                       (ring_sub l z (h (curve_eval (k,l) h Q z))) IN w /\
            (!P. P IN d
                 ==> ring_div l (ring_sub l f (h (curve_eval (k,l) h Q f)))
                                (ring_sub l z (h (curve_eval (k,l) h Q z)))
                     IN P) /\
            (!P. P IN d
                 ==> curve_eval (k,l) h P
                      (ring_div l (ring_sub l f (h (curve_eval (k,l) h Q f)))
                              (ring_sub l z (h (curve_eval (k,l) h Q z))))
                     IN v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `q:C->bool`; `d:(B->bool)->bool`; `z:B`]
   RESIDUE_DISC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(p /\ q) /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    STRIP_TAC THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `curve_place (k,l) (h:A->B) Q /\ curve_place_degree (k,l) h Q = 1 /\
    f IN Q /\ curve_eval (k,l) h Q z IN v /\ curve_eval (k,l) h Q f IN v`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l z ((h:A->B) (curve_eval (k,l) h Q z)) IN w /\
    ~(ring_sub l z (h (curve_eval (k,l) h Q z)) = ring_0 l) /\
    ring_inv l (ring_sub l z (h (curve_eval (k,l) h Q z))) IN w /\
    curve_ord l Q (ring_sub l z (h (curve_eval (k,l) h Q z))) = &1`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `a = curve_eval (k,l) (h:A->B) Q f` THEN
  ABBREV_TAC `c = curve_eval (k,l) (h:A->B) Q z` THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\ (h:A->B) a IN w /\
    (c:A) IN ring_carrier k /\ (h:A->B) c IN w`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub l f ((h:A->B) a) IN w` ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_SUB]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ring_div] THEN ASM_SIMP_TAC[IN_SUBRING_MUL]; ALL_TAC] THEN
  X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `curve_place (k,l) (h:A->B) P /\ curve_place_degree (k,l) h P = 1 /\
    P subring_of l /\ f IN P /\ z IN P /\ (h:A->B) a IN P /\ h c IN P`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l f ((h:A->B) a) IN P /\ ring_sub l z (h c) IN P`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_SUB]; ALL_TAC] THEN
  ASM_CASES_TAC `ring_sub l f ((h:A->B) a) = ring_0 l` THENL
   [ASM_SIMP_TAC[ring_div; RING_MUL_LZERO; IN_SUBRING_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~(f = (h:A->B) a) /\ ~(z = (h:A->B) c)` STRIP_ASSUME_TAC
  THENL
   [CONJ_TAC THEN DISCH_TAC THENL
     [UNDISCH_TAC `~(ring_sub l f ((h:A->B) a) = ring_0 l)`;
      UNDISCH_TAC `~(ring_sub l z ((h:A->B) c) = ring_0 l)`] THEN
    ASM_SIMP_TAC[RING_SUB_REFL];
    ALL_TAC] THEN
  MATCH_MP_TAC CURVE_PLACE_MEM_OF_ORD_NONNEG THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
  ASM_SIMP_TAC[RING_DIV] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
    `ring_sub l f ((h:A->B) a)`; `ring_sub l z ((h:A->B) c)`]
   CURVE_ORD_DIV) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
    `ring_sub l f ((h:A->B) a)`] CURVE_PLACE_ORD_NONNEG) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
    `ring_sub l z ((h:A->B) c)`] CURVE_PLACE_ORD_NONNEG) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `P:B->bool = Q` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`; `f:B`; `a:A`]
     CURVE_EVAL_EQ_CONST) THEN
    ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
    SUBGOAL_THEN `~(curve_eval (k,l) (h:A->B) P z = c)` ASSUME_TAC THENL
     [EXPAND_TAC "c" THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `z:B`; `c:A`]
     CURVE_EVAL_EQ_CONST) THEN
    ASM_SIMP_TAC[] THEN INT_ARITH_TAC]);;

(* The second divided difference, at places Q and then Q' of the disc.       *)
let RESIDUE_DISC_DIVDIFF_REGULAR2 = prove
 (`!k l (h:A->B) v (fb:C ring) s w r q d z f Q Q'.
        field_extension (k,l) h /\ valuation_subring k v /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        residue_disc (k,l) h v (fb,s) (w,r) q d z /\
        f IN w /\ (!P. P IN d ==> f IN P) /\ Q IN d /\ Q' IN d
        ==> !P. P IN d
                ==> ring_div l
                     (ring_sub l
                       (ring_div l
                         (ring_sub l f (h (curve_eval (k,l) h Q f)))
                         (ring_sub l z (h (curve_eval (k,l) h Q z))))
                       (h (curve_eval (k,l) h Q'
                            (ring_div l
                              (ring_sub l f (h (curve_eval (k,l) h Q f)))
                              (ring_sub l z
                                (h (curve_eval (k,l) h Q z)))))))
                     (ring_sub l z (h (curve_eval (k,l) h Q' z))) IN P /\
                    curve_eval (k,l) h P
                     (ring_div l
                       (ring_sub l
                         (ring_div l
                           (ring_sub l f (h (curve_eval (k,l) h Q f)))
                           (ring_sub l z (h (curve_eval (k,l) h Q z))))
                         (h (curve_eval (k,l) h Q'
                              (ring_div l
                                (ring_sub l f (h (curve_eval (k,l) h Q f)))
                                (ring_sub l z
                                  (h (curve_eval (k,l) h Q z)))))))
                       (ring_sub l z (h (curve_eval (k,l) h Q' z)))) IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `q:C->bool`; `d:(B->bool)->bool`; `z:B`;
    `f:B`; `Q:B->bool`] RESIDUE_DISC_DIVDIFF_REGULAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `q:C->bool`; `d:(B->bool)->bool`; `z:B`;
    `ring_div l (ring_sub l f ((h:A->B) (curve_eval (k,l) h Q f)))
                (ring_sub l z (h (curve_eval (k,l) h Q z)))`;
    `Q':B->bool`] RESIDUE_DISC_DIVDIFF_REGULAR) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* The place of the disc where the coordinate vanishes.                      *)
let RESIDUE_DISC_COORD_ZERO = prove
 (`!k l (h:A->B) v (fb:C ring) s w r q d z.
        field_extension (k,l) h /\ valuation_subring k v /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        residue_disc (k,l) h v (fb,s) (w,r) q d z
        ==> ?P0. P0 IN d /\
                 ring_sub l z (h (curve_eval (k,l) h P0 z)) = z /\
                 ~(z = ring_0 l)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RESIDUE_DISC_FACTS) THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let homth = el 2 ths and zw = el 5 ths and wc = el 6 ths
    and p0th = el 11 ths and unth = el 12 ths in
    X_CHOOSE_THEN `P0:B->bool` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
      p0th THEN
    EXISTS_TAC `P0:B->bool` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `P0:B->bool` unth) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 homth] THEN
    SIMP_TAC[RING_SUB_RZERO; MATCH_MP wc zw]));;

(* ------------------------------------------------------------------------- *)
(* Two identities in l. For f = h a + z * f1 (a Taylor step) the divided     *)
(* difference of f at Q is f1 + h(z(Q)) * (the divided difference of f1 at   *)
(* Q); and the divided difference at Q is additive and commutes with the     *)
(* multiplication by constants.                                              *)
(* ------------------------------------------------------------------------- *)

let RESIDUE_DISC_DIVDIFF_SHIFT = prove
 (`!k l (h:A->B) v (fb:C ring) s w r q d z f f1 a Q.
        field_extension (k,l) h /\ valuation_subring k v /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        residue_disc (k,l) h v (fb,s) (w,r) q d z /\
        f1 IN w /\ (!P. P IN d ==> f1 IN P) /\ a IN v /\
        f = ring_add l (h a) (ring_mul l z f1) /\ Q IN d
        ==> ring_div l (ring_sub l f (h (curve_eval (k,l) h Q f)))
                       (ring_sub l z (h (curve_eval (k,l) h Q z))) =
            ring_add l f1
             (ring_mul l (h (curve_eval (k,l) h Q z))
               (ring_div l (ring_sub l f1 (h (curve_eval (k,l) h Q f1)))
                           (ring_sub l z (h (curve_eval (k,l) h Q z)))))`,
  let fld = prove
   (`!f (x1:A) x2 x3 x4 x5.
        field f /\ x1 IN ring_carrier f /\ x2 IN ring_carrier f /\
        x3 IN ring_carrier f /\ x4 IN ring_carrier f /\
        x5 IN ring_carrier f /\ ~(ring_sub f x2 x4 = ring_0 f)
        ==> ring_div f
             (ring_sub f (ring_add f x1 (ring_mul f x2 x3))
                         (ring_add f x1 (ring_mul f x4 x5)))
             (ring_sub f x2 x4) =
            ring_add f x3
             (ring_mul f x4 (ring_div f (ring_sub f x3 x5)
                                        (ring_sub f x2 x4)))`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `q:C->bool`; `d:(B->bool)->bool`; `z:B`]
   RESIDUE_DISC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_place (k,l) (h:A->B) Q /\ curve_place_degree (k,l) h Q = 1 /\
    z IN Q /\ f1 IN Q /\ (h:A->B) a IN Q /\ a IN ring_carrier k /\
    curve_eval (k,l) h Q z IN v /\ curve_eval (k,l) h Q f1 IN v /\
    ~(ring_sub l z (h (curve_eval (k,l) h Q z)) = ring_0 l)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) (curve_eval (k,l) h Q (ring_add l (h a) (ring_mul l z f1))) =
    ring_add l (h a)
      (ring_mul l (h (curve_eval (k,l) h Q z))
                  (h (curve_eval (k,l) h Q f1)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[CURVE_EVAL_ADD_MUL; CURVE_EVAL_CONST] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                   MATCH_MP RING_HOMOMORPHISM_MUL th;
                   RING_MUL; CURVE_EVAL_IN_CARRIER]);
    ALL_TAC] THEN
  MATCH_MP_TAC fld THEN ASM_SIMP_TAC[]);;

let RESIDUE_DISC_DIVDIFF_LINEAR = prove
 (`!k l (h:A->B) v (fb:C ring) s w r q d z f1 f2 c Q.
        field_extension (k,l) h /\ valuation_subring k v /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        residue_disc (k,l) h v (fb,s) (w,r) q d z /\
        f1 IN w /\ (!P. P IN d ==> f1 IN P) /\
        f2 IN w /\ (!P. P IN d ==> f2 IN P) /\ c IN v /\ Q IN d
        ==> ring_div l
              (ring_sub l (ring_add l f1 (ring_mul l (h c) f2))
                 (h (curve_eval (k,l) h Q
                      (ring_add l f1 (ring_mul l (h c) f2)))))
              (ring_sub l z (h (curve_eval (k,l) h Q z))) =
            ring_add l
             (ring_div l (ring_sub l f1 (h (curve_eval (k,l) h Q f1)))
                         (ring_sub l z (h (curve_eval (k,l) h Q z))))
             (ring_mul l (h c)
               (ring_div l (ring_sub l f2 (h (curve_eval (k,l) h Q f2)))
                           (ring_sub l z (h (curve_eval (k,l) h Q z)))))`,
  let lin = RING_RULE
   `!r (x1:A) x2 x3 x4 x5 x6.
        ring_mul r (ring_sub r (ring_add r x1 (ring_mul r x3 x2))
                               (ring_add r x4 (ring_mul r x3 x5))) x6 =
        ring_add r (ring_mul r (ring_sub r x1 x4) x6)
                   (ring_mul r x3 (ring_mul r (ring_sub r x2 x5) x6))` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `q:C->bool`; `d:(B->bool)->bool`; `z:B`]
   RESIDUE_DISC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_place (k,l) (h:A->B) Q /\ curve_place_degree (k,l) h Q = 1 /\
    f1 IN Q /\ f2 IN Q /\ (h:A->B) c IN Q /\ c IN ring_carrier k /\
    curve_eval (k,l) h Q f1 IN v /\ curve_eval (k,l) h Q f2 IN v /\
    ring_inv l (ring_sub l z (h (curve_eval (k,l) h Q z))) IN w`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) (curve_eval (k,l) h Q (ring_add l f1 (ring_mul l (h c) f2))) =
    ring_add l (h (curve_eval (k,l) h Q f1))
      (ring_mul l (h c) (h (curve_eval (k,l) h Q f2)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[CURVE_EVAL_ADD_MUL; CURVE_EVAL_CONST] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                   MATCH_MP RING_HOMOMORPHISM_MUL th;
                   RING_MUL; CURVE_EVAL_IN_CARRIER]);
    ALL_TAC] THEN
  REWRITE_TAC[ring_div] THEN MATCH_MP_TAC lin THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Taylor steps of a regular function: fs 0 = f and fs n = h (c n) +     *)
(* z * fs (n+1) with fs n regular on the disc and c n in v (c n is the value *)
(* of fs n at the place P0 where z vanishes, fs (n+1) the divided difference *)
(* of fs n at P0).                                                           *)
(* ------------------------------------------------------------------------- *)

let RESIDUE_DISC_TAYLOR_SEQUENCE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r q d z f.
        field_extension (k,l) h /\ valuation_subring k v /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        residue_disc (k,l) h v (fb,s) (w,r) q d z /\
        f IN w /\ (!P. P IN d ==> f IN P)
        ==> ?fs c. fs 0 = f /\
                   (!n. fs n IN w /\ (!P. P IN d ==> fs n IN P)) /\
                   (!n. c n IN v) /\
                   (!n. ring_add l (h (c n)) (ring_mul l z (fs (SUC n))) =
                        fs n)`,
  let fld = prove
   (`!f (x1:A) x2 y.
        field f /\ x1 IN ring_carrier f /\ x2 IN ring_carrier f /\
        y IN ring_carrier f /\ ~(x2 = ring_0 f)
        ==> ring_add f x1
              (ring_mul f x2 (ring_div f (ring_sub f y x1) x2)) = y`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `q:C->bool`; `d:(B->bool)->bool`; `z:B`]
   RESIDUE_DISC_COORD_ZERO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P0:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `q:C->bool`; `d:(B->bool)->bool`; `z:B`]
   RESIDUE_DISC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (CHOOSE_THEN STRIP_ASSUME_TAC o
   prove_recursive_functions_exist num_RECURSION)
   `fs 0 = (f:B) /\
    (!n. fs (SUC n) =
         ring_div l
          (ring_sub l (fs n) ((h:A->B) (curve_eval (k,l) h P0 (fs n))))
          (ring_sub l z (h (curve_eval (k,l) h P0 z))))` THEN
  SUBGOAL_THEN `!n. (fs:num->B) n IN w /\ (!P. P IN d ==> fs n IN P)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w:B->bool`; `r:B->C`; `q:C->bool`;
        `d:(B->bool)->bool`; `z:B`; `(fs:num->B) n`; `P0:B->bool`]
       RESIDUE_DISC_DIVDIFF_REGULAR) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `fs:num->B` THEN
  EXISTS_TAC `\n:num. curve_eval (k,l) (h:A->B) P0 (fs n)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!n. curve_eval (k,l) (h:A->B) P0 ((fs:num->B) n) IN v`
  ASSUME_TAC THENL
   [GEN_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
  MATCH_MP_TAC fld THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The values at a place P of the disc, for a Taylor step f = h a + z * f1:  *)
(* of f; of its divided difference at Q; of its second divided difference at *)
(* Q and then Q'.                                                            *)
(* ------------------------------------------------------------------------- *)

let RESIDUE_DISC_EVAL_STEP1 = prove
 (`!k l (h:A->B) v (fb:C ring) s w r q d z f f1 a P.
        field_extension (k,l) h /\ valuation_subring k v /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        residue_disc (k,l) h v (fb,s) (w,r) q d z /\
        f1 IN w /\ (!P. P IN d ==> f1 IN P) /\ a IN v /\
        f = ring_add l (h a) (ring_mul l z f1) /\ P IN d
        ==> curve_eval (k,l) h P f =
            ring_add k a (ring_mul k (curve_eval (k,l) h P z)
                                     (curve_eval (k,l) h P f1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `q:C->bool`; `d:(B->bool)->bool`; `z:B`]
   RESIDUE_DISC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_place (k,l) (h:A->B) P /\ curve_place_degree (k,l) h P = 1 /\
    z IN P /\ f1 IN P /\ (h:A->B) a IN P /\ a IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[CURVE_EVAL_ADD_MUL; CURVE_EVAL_CONST]);;

let RESIDUE_DISC_EVAL_STEP2 = prove
 (`!k l (h:A->B) v (fb:C ring) s w r q d z f f1 a Q P.
        field_extension (k,l) h /\ valuation_subring k v /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        residue_disc (k,l) h v (fb,s) (w,r) q d z /\
        f1 IN w /\ (!P. P IN d ==> f1 IN P) /\ a IN v /\
        f = ring_add l (h a) (ring_mul l z f1) /\ Q IN d /\ P IN d
        ==> curve_eval (k,l) h P
             (ring_div l (ring_sub l f (h (curve_eval (k,l) h Q f)))
                         (ring_sub l z (h (curve_eval (k,l) h Q z)))) =
            ring_add k (curve_eval (k,l) h P f1)
             (ring_mul k (curve_eval (k,l) h Q z)
               (curve_eval (k,l) h P
                 (ring_div l (ring_sub l f1 (h (curve_eval (k,l) h Q f1)))
                             (ring_sub l z (h (curve_eval (k,l) h Q z))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `q:C->bool`; `d:(B->bool)->bool`; `z:B`;
    `f:B`; `f1:B`; `a:A`; `Q:B->bool`] RESIDUE_DISC_DIVDIFF_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `q:C->bool`; `d:(B->bool)->bool`; `z:B`]
   RESIDUE_DISC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `q:C->bool`; `d:(B->bool)->bool`; `z:B`;
    `f1:B`; `Q:B->bool`] RESIDUE_DISC_DIVDIFF_REGULAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `P:B->bool` o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `curve_place (k,l) (h:A->B) P /\ curve_place_degree (k,l) h P = 1 /\
    f1 IN P /\ (h:A->B) (curve_eval (k,l) h Q z) IN P`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[CURVE_EVAL_ADD_MUL; CURVE_EVAL_CONST;
               CURVE_EVAL_IN_CARRIER]);;

let RESIDUE_DISC_EVAL_STEP3 = prove
 (`!k l (h:A->B) v (fb:C ring) s w r q d z f f1 a Q Q' P.
        field_extension (k,l) h /\ valuation_subring k v /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        residue_disc (k,l) h v (fb,s) (w,r) q d z /\
        f1 IN w /\ (!P. P IN d ==> f1 IN P) /\ a IN v /\
        f = ring_add l (h a) (ring_mul l z f1) /\
        Q IN d /\ Q' IN d /\ P IN d
        ==> curve_eval (k,l) h P
             (ring_div l
               (ring_sub l
                 (ring_div l (ring_sub l f (h (curve_eval (k,l) h Q f)))
                             (ring_sub l z (h (curve_eval (k,l) h Q z))))
                 (h (curve_eval (k,l) h Q'
                      (ring_div l
                        (ring_sub l f (h (curve_eval (k,l) h Q f)))
                        (ring_sub l z (h (curve_eval (k,l) h Q z)))))))
               (ring_sub l z (h (curve_eval (k,l) h Q' z)))) =
            ring_add k
             (curve_eval (k,l) h P
               (ring_div l (ring_sub l f1 (h (curve_eval (k,l) h Q' f1)))
                           (ring_sub l z (h (curve_eval (k,l) h Q' z)))))
             (ring_mul k (curve_eval (k,l) h Q z)
               (curve_eval (k,l) h P
                 (ring_div l
                   (ring_sub l
                     (ring_div l
                       (ring_sub l f1 (h (curve_eval (k,l) h Q f1)))
                       (ring_sub l z (h (curve_eval (k,l) h Q z))))
                     (h (curve_eval (k,l) h Q'
                          (ring_div l
                            (ring_sub l f1 (h (curve_eval (k,l) h Q f1)))
                            (ring_sub l z (h (curve_eval (k,l) h Q z)))))))
                   (ring_sub l z (h (curve_eval (k,l) h Q' z))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `q:C->bool`; `d:(B->bool)->bool`; `z:B`;
    `f:B`; `f1:B`; `a:A`; `Q:B->bool`] RESIDUE_DISC_DIVDIFF_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `q:C->bool`; `d:(B->bool)->bool`; `z:B`]
   RESIDUE_DISC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_place (k,l) (h:A->B) P /\ curve_place_degree (k,l) h P = 1 /\
    curve_eval (k,l) h Q z IN v /\
    (h:A->B) (curve_eval (k,l) h Q z) IN P`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `q:C->bool`; `d:(B->bool)->bool`; `z:B`;
    `f1:B`; `Q:B->bool`] RESIDUE_DISC_DIVDIFF_REGULAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `q:C->bool`; `d:(B->bool)->bool`; `z:B`;
    `f1:B`;
    `ring_div l (ring_sub l f1 ((h:A->B) (curve_eval (k,l) h Q f1)))
                (ring_sub l z (h (curve_eval (k,l) h Q z)))`;
    `curve_eval (k,l) (h:A->B) Q z`; `Q':B->bool`]
   RESIDUE_DISC_DIVDIFF_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `q:C->bool`; `d:(B->bool)->bool`; `z:B`;
    `f1:B`; `Q':B->bool`] RESIDUE_DISC_DIVDIFF_REGULAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `P:B->bool` o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `q:C->bool`; `d:(B->bool)->bool`; `z:B`;
    `f1:B`; `Q:B->bool`; `Q':B->bool`] RESIDUE_DISC_DIVDIFF_REGULAR2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `P:B->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[CURVE_EVAL_ADD_MUL; CURVE_EVAL_CONST;
               CURVE_EVAL_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The expansions on a residue disc. At one point: the values of f on d have *)
(* an expansion in the coordinate.                                           *)
(* ------------------------------------------------------------------------- *)

let RESIDUE_DISC_EXPANSION_ONE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r q d z f.
     field_extension (k,l) h /\ valuation_subring k v /\
     regular_prolongation (k,l) h v (fb,s) (w,r) /\
     residue_disc (k,l) h v (fb,s) (w,r) q d z /\
     f IN w /\ (!P. P IN d ==> f IN P)
     ==> ?ps. ps IN ring_carrier(powser_ring (subring_generated k v) {0}) /\
              !P. P IN d
                  ==> powser_expansion (subring_generated k v) {0}
                       {(\i:num. curve_eval (k,l) h P z)}
                       (\t. curve_eval (k,l) h P f)
                       ps`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `q:C->bool`; `d:(B->bool)->bool`; `z:B`; `f:B`]
   RESIDUE_DISC_TAYLOR_SEQUENCE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `fs:num->B` (X_CHOOSE_THEN `c:num->A`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `q:C->bool`; `d:(B->bool)->bool`; `z:B`]
   RESIDUE_DISC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_carrier (subring_generated k (v:A->bool)) = v`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `c:num->A`]
    POWSER_EXPANSION_TOWER_1) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `ps:(num->num)->A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tw")) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
  USE_THEN "tw" (MP_TAC o SPECL
   [`curve_eval (k,l) (h:A->B) P z`;
    `\n:num. curve_eval (k,l) (h:A->B) P (fs n)`]) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      X_GEN_TAC `n:num` THEN ASM_SIMP_TAC[];
      X_GEN_TAC `n:num` THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w:B->bool`; `r:B->C`; `q:C->bool`;
        `d:(B->bool)->bool`; `z:B`; `(fs:num->B) n`;
        `(fs:num->B) (SUC n)`; `(c:num->A) n`; `P:B->bool`]
       RESIDUE_DISC_EVAL_STEP1) THEN
      ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[]]);;

(* At two points: the divided difference at Q is regular on d, and its       *)
(* values at P have an expansion in (z(Q), z(P)), also where P = Q.          *)

let RESIDUE_DISC_EXPANSION_TWO = prove
 (`!k l (h:A->B) v (fb:C ring) s w r q d z f.
     field_extension (k,l) h /\ valuation_subring k v /\
     regular_prolongation (k,l) h v (fb,s) (w,r) /\
     residue_disc (k,l) h v (fb,s) (w,r) q d z /\
     f IN w /\ (!P. P IN d ==> f IN P)
     ==> (!Q. Q IN d
              ==> ring_div l
                   (ring_sub l f (h (curve_eval (k,l) h Q f)))
                   (ring_sub l z (h (curve_eval (k,l) h Q z))) IN w /\
                  !P. P IN d
                      ==> ring_div l
                           (ring_sub l f (h (curve_eval (k,l) h Q f)))
                           (ring_sub l z (h (curve_eval (k,l) h Q z)))
                          IN P) /\
         ?ps. ps IN
              ring_carrier(powser_ring (subring_generated k v) {0,1}) /\
              !Q P. Q IN d /\ P IN d
                    ==> powser_expansion (subring_generated k v) {0,1}
                         {(\i:num. if i = 0 then curve_eval (k,l) h Q z
                                   else curve_eval (k,l) h P z)}
                         (\t. curve_eval (k,l) h P
                               (ring_div l
                                 (ring_sub l f (h (curve_eval (k,l) h Q f)))
                                 (ring_sub l z
                                   (h (curve_eval (k,l) h Q z)))))
                         ps`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w:B->bool`; `r:B->C`; `q:C->bool`; `d:(B->bool)->bool`; `z:B`;
      `f:B`; `Q:B->bool`] RESIDUE_DISC_DIVDIFF_REGULAR) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `q:C->bool`; `d:(B->bool)->bool`; `z:B`; `f:B`]
   RESIDUE_DISC_TAYLOR_SEQUENCE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `fs:num->B` (X_CHOOSE_THEN `c:num->A`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `q:C->bool`; `d:(B->bool)->bool`; `z:B`]
   RESIDUE_DISC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_carrier (subring_generated k (v:A->bool)) = v`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `c:num->A`]
    POWSER_EXPANSION_TOWER_2) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `ps:(num->num)->A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tw")) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`Q:B->bool`; `P:B->bool`] THEN STRIP_TAC THEN
  USE_THEN "tw" (MP_TAC o SPECL
   [`curve_eval (k,l) (h:A->B) Q z`; `curve_eval (k,l) (h:A->B) P z`;
    `\n:num. curve_eval (k,l) (h:A->B) P (fs n)`;
    `\n:num. curve_eval (k,l) (h:A->B) P
       (ring_div l (ring_sub l (fs n) (h (curve_eval (k,l) h Q (fs n))))
                   (ring_sub l z (h (curve_eval (k,l) h Q z))))`]) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      ASM_SIMP_TAC[];
      X_GEN_TAC `n:num` THEN ASM_SIMP_TAC[];
      X_GEN_TAC `n:num` THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w:B->bool`; `r:B->C`; `q:C->bool`;
        `d:(B->bool)->bool`; `z:B`; `(fs:num->B) n`; `Q:B->bool`]
       RESIDUE_DISC_DIVDIFF_REGULAR) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `n:num` THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w:B->bool`; `r:B->C`; `q:C->bool`;
        `d:(B->bool)->bool`; `z:B`; `(fs:num->B) n`;
        `(fs:num->B) (SUC n)`; `(c:num->A) n`; `P:B->bool`]
       RESIDUE_DISC_EVAL_STEP1) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `n:num` THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w:B->bool`; `r:B->C`; `q:C->bool`;
        `d:(B->bool)->bool`; `z:B`; `(fs:num->B) n`;
        `(fs:num->B) (SUC n)`; `(c:num->A) n`; `Q:B->bool`; `P:B->bool`]
       RESIDUE_DISC_EVAL_STEP2) THEN
      ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[]]);;

(* At three points: the values at P of the second divided difference at Q    *)
(* and then Q' have an expansion in (z(Q), z(Q'), z(P)), also where places   *)
(* coincide.                                                                 *)

let RESIDUE_DISC_EXPANSION_THREE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r q d z f.
     field_extension (k,l) h /\ valuation_subring k v /\
     regular_prolongation (k,l) h v (fb,s) (w,r) /\
     residue_disc (k,l) h v (fb,s) (w,r) q d z /\
     f IN w /\ (!P. P IN d ==> f IN P)
     ==> ?ps. ps IN
              ring_carrier(powser_ring (subring_generated k v) {0,1,2}) /\
              !Q Q' P.
                 Q IN d /\ Q' IN d /\ P IN d
                 ==> powser_expansion (subring_generated k v) {0,1,2}
                      {(\i:num. if i = 0 then curve_eval (k,l) h Q z
                                else if i = 1 then curve_eval (k,l) h Q' z
                                else curve_eval (k,l) h P z)}
                      (\t. curve_eval (k,l) h P
                            (ring_div l
                              (ring_sub l
                                (ring_div l
                                  (ring_sub l f
                                    (h (curve_eval (k,l) h Q f)))
                                  (ring_sub l z
                                    (h (curve_eval (k,l) h Q z))))
                                (h (curve_eval (k,l) h Q'
                                     (ring_div l
                                       (ring_sub l f
                                         (h (curve_eval (k,l) h Q f)))
                                       (ring_sub l z
                                         (h (curve_eval (k,l) h Q z)))))))
                              (ring_sub l z
                                (h (curve_eval (k,l) h Q' z)))))
                      ps`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `q:C->bool`; `d:(B->bool)->bool`; `z:B`; `f:B`]
   RESIDUE_DISC_TAYLOR_SEQUENCE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `fs:num->B` (X_CHOOSE_THEN `c:num->A`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `q:C->bool`; `d:(B->bool)->bool`; `z:B`]
   RESIDUE_DISC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_carrier (subring_generated k (v:A->bool)) = v`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `c:num->A`]
    POWSER_EXPANSION_TOWER_3) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `ps:(num->num)->A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tw")) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`Q:B->bool`; `Q':B->bool`; `P:B->bool`] THEN
  STRIP_TAC THEN
  USE_THEN "tw" (MP_TAC o SPECL
   [`curve_eval (k,l) (h:A->B) Q z`; `curve_eval (k,l) (h:A->B) Q' z`;
    `curve_eval (k,l) (h:A->B) P z`;
    `\n:num. curve_eval (k,l) (h:A->B) P (fs n)`;
    `\n:num. curve_eval (k,l) (h:A->B) P
       (ring_div l (ring_sub l (fs n) (h (curve_eval (k,l) h Q' (fs n))))
                   (ring_sub l z (h (curve_eval (k,l) h Q' z))))`;
    `\n:num. curve_eval (k,l) (h:A->B) P
       (ring_div l
         (ring_sub l
           (ring_div l (ring_sub l (fs n) (h (curve_eval (k,l) h Q (fs n))))
                       (ring_sub l z (h (curve_eval (k,l) h Q z))))
           (h (curve_eval (k,l) h Q'
                (ring_div l
                  (ring_sub l (fs n) (h (curve_eval (k,l) h Q (fs n))))
                  (ring_sub l z (h (curve_eval (k,l) h Q z)))))))
         (ring_sub l z (h (curve_eval (k,l) h Q' z))))`]) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[];
      X_GEN_TAC `n:num` THEN ASM_SIMP_TAC[];
      X_GEN_TAC `n:num` THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w:B->bool`; `r:B->C`; `q:C->bool`;
        `d:(B->bool)->bool`; `z:B`; `(fs:num->B) n`; `Q':B->bool`]
       RESIDUE_DISC_DIVDIFF_REGULAR) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `n:num` THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w:B->bool`; `r:B->C`; `q:C->bool`;
        `d:(B->bool)->bool`; `z:B`; `(fs:num->B) n`; `Q:B->bool`;
        `Q':B->bool`] RESIDUE_DISC_DIVDIFF_REGULAR2) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `n:num` THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w:B->bool`; `r:B->C`; `q:C->bool`;
        `d:(B->bool)->bool`; `z:B`; `(fs:num->B) n`;
        `(fs:num->B) (SUC n)`; `(c:num->A) n`; `P:B->bool`]
       RESIDUE_DISC_EVAL_STEP1) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `n:num` THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w:B->bool`; `r:B->C`; `q:C->bool`;
        `d:(B->bool)->bool`; `z:B`; `(fs:num->B) n`;
        `(fs:num->B) (SUC n)`; `(c:num->A) n`; `Q':B->bool`; `P:B->bool`]
       RESIDUE_DISC_EVAL_STEP2) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `n:num` THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w:B->bool`; `r:B->C`; `q:C->bool`;
        `d:(B->bool)->bool`; `z:B`; `(fs:num->B) n`;
        `(fs:num->B) (SUC n)`; `(c:num->A) n`; `Q:B->bool`; `Q':B->bool`;
        `P:B->bool`] RESIDUE_DISC_EVAL_STEP3) THEN
      ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[]]);;

the_interface := mg_disc_expansion_saved_interface;;
type_invention_error := mg_disc_expansion_saved_tie;;
