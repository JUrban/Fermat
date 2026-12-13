(* ========================================================================= *)
(* Formal groups of elliptic curves and the elliptic logarithm.              *)
(*                                                                           *)
(* For y^2 = x^3 + a x^2 + b x + c, in the coordinates t = x/y and s = 1/y   *)
(* the curve is s = t^3 + a t^2 s + b t s^2 + c s^3 (ec_tsform). Over any    *)
(* ring, with the power series operations powser_compose, powser_trunc,      *)
(* powser_pderiv and powser_zero_var:                                        *)
(* - the series w(t) solving s = f(t,s) (ec_wser);                           *)
(* - the formal group law F(T,S) (ec_fgl), from the chord through            *)
(*   (T, w(T)) and (S, w(S));                                                *)
(* - the invariant differential omega = 1/(1 - a t^2 - 2b t w - 3c w^2)      *)
(*   (ec_fdiff) and the formal logarithm l, its integral (ec_flog).          *)
(* In characteristic 0, l(F(T,S)) = l(T) + l(S) (EC_FLOG_FGL), by Abel's     *)
(* argument for the three points where a line meets the cubic; no            *)
(* associativity of F is needed.                                             *)
(*                                                                           *)
(* At a prime P of a number field, with a, b, c P-integral and points in     *)
(* the filtration E_mu:                                                      *)
(* - t(Q1 + Q2) == F^(N)(t1,t2) mod P^((N+1) mu) (EC_TCOORD_ADD_APPROX);     *)
(* - for residue characteristic p > K the truncated logarithm l_K is         *)
(*   additive mod P^((K+1) mu) (EC_FLOG_ADD, EC_FLOG_ZPOW);                  *)
(* - v(t(nP)) - v(t(n'P)) = v_p(n) - v_p(n') at unramified P                 *)
(*   (EC_TCOORD_INDEX_VALUATION), and l_K(t(nP)) / l_K(t(n'P)) == n/n'       *)
(*   mod P^K (EC_FLOG_RATIO);                                                *)
(* - paired local tests for two curves at one prime, built from the orders   *)
(*   of the reduced curves (EC_FORMAL_LOCAL_TESTS).                          *)
(* The last three are Proposition 2.2 and Corollary 6.2 of the OpenAI        *)
(* preprint "Hilbert's tenth problem over the rational numbers" (2026),      *)
(* for general curves and primes.                                            *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/nfreduce.ml";;
needs "Algebra/powseries.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_formalgroup_iface = !the_interface;;
let ellport_formalgroup_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The formal group in (t,s) coordinates.                                    *)
(* ------------------------------------------------------------------------- *)

(* The power series operations powser_trunc, powser_compose, powser_pderiv   *)
(* and powser_zero_var, with the general lemmas on them, are in              *)
(* Algebra/powseries.ml; this file loads it.                                 *)

(* The right side t^3 + a t^2 s + b t s^2 + c s^3 of the curve equation in *)
(* (t,s) coordinates, in any ring.                                          *)

let ec_tsform = new_definition
 `ec_tsform (R:B ring) (a:B) b c t s =
        ring_add R (ring_pow R t 3)
         (ring_add R (ring_mul R a (ring_mul R (ring_pow R t 2) s))
           (ring_add R (ring_mul R b (ring_mul R t (ring_pow R s 2)))
                       (ring_mul R c (ring_pow R s 3))))`;;

(* The power series w(t) with w = t^3 + a t^2 w + b t w^2 + c w^3, as the   *)
(* limit of the iteration w_0 = 0, w_(n+1) = f(t, w_n): the coefficient of  *)
(* t^j is already stable in w_j.                                            *)

let ec_wser_iter = define
 `(ec_wser_iter (k:A ring) a b c 0 = poly_0 k) /\
  (ec_wser_iter k a b c (SUC n) =
     ec_tsform (powser_ring k (:1)) (poly_const k a) (poly_const k b)
               (poly_const k c) (poly_var k one) (ec_wser_iter k a b c n))`;;

let ec_wser = new_definition
 `ec_wser (k:A ring) a b c = \m:1->num. ec_wser_iter k a b c (m one) m`;;

(* The formal group law F(T,S) in the variables T = 0 and S = 1: the chord *)
(* s = l t + n through (T, w(T)) and (S, w(S)), with slope                  *)
(* l = sum w_(i+j+1) T^i S^j = (w(T) - w(S)) / (T - S), meets the curve in  *)
(* a third point z3 with T + S + z3 = -B / A, and F = -z3.                 *)

let ec_fgl_slope = new_definition
 `ec_fgl_slope (k:A ring) a b c =
        \m:num->num. if monomial_vars m SUBSET {0,1}
                     then coeff (m 0 + m 1 + 1) (ec_wser k a b c)
                     else ring_0 k`;;

let ec_fgl_icept = new_definition
 `ec_fgl_icept (k:A ring) a b c =
        ring_sub (powser_ring k (:num))
         (powser_compose k (ec_wser k a b c) (poly_var k 0))
         (ring_mul (powser_ring k (:num)) (ec_fgl_slope k a b c)
                   (poly_var k 0))`;;

let ec_fgl_lead = new_definition
 `ec_fgl_lead (k:A ring) a b c =
        ring_add (powser_ring k (:num)) (ring_1 (powser_ring k (:num)))
         (ring_add (powser_ring k (:num))
           (ring_mul (powser_ring k (:num)) (poly_const k a)
                     (ec_fgl_slope k a b c))
           (ring_add (powser_ring k (:num))
             (ring_mul (powser_ring k (:num)) (poly_const k b)
                       (ring_pow (powser_ring k (:num))
                                 (ec_fgl_slope k a b c) 2))
             (ring_mul (powser_ring k (:num)) (poly_const k c)
                       (ring_pow (powser_ring k (:num))
                                 (ec_fgl_slope k a b c) 3))))`;;

let ec_fgl_next = new_definition
 `ec_fgl_next (k:A ring) a b c =
        ring_mul (powser_ring k (:num)) (ec_fgl_icept k a b c)
         (ring_add (powser_ring k (:num)) (poly_const k a)
           (ring_add (powser_ring k (:num))
             (ring_mul (powser_ring k (:num))
                       (poly_const k (ring_mul k (ring_of_num k 2) b))
                       (ec_fgl_slope k a b c))
             (ring_mul (powser_ring k (:num))
                       (poly_const k (ring_mul k (ring_of_num k 3) c))
                       (ring_pow (powser_ring k (:num))
                                 (ec_fgl_slope k a b c) 2))))`;;

let ec_fgl = new_definition
 `ec_fgl (k:A ring) a b c =
        ring_add (powser_ring k (:num))
         (ring_add (powser_ring k (:num)) (poly_var k 0) (poly_var k 1))
         (ring_div (powser_ring k (:num)) (ec_fgl_next k a b c)
                   (ec_fgl_lead k a b c))`;;

(* The normalized invariant differential 1 / (1 - a t^2 - 2 b t w - 3 c w^2) *)
(* (that is, -dx / 2y in the parameter t) and the formal logarithm, its      *)
(* integral with zero constant term.                                         *)

let ec_fdiff = new_definition
 `ec_fdiff (k:A ring) a b c =
        ring_inv (powser_ring k (:1))
         (ring_sub (powser_ring k (:1)) (ring_1 (powser_ring k (:1)))
           (ring_add (powser_ring k (:1))
             (ring_mul (powser_ring k (:1)) (poly_const k a)
                       (ring_pow (powser_ring k (:1)) (poly_var k one) 2))
             (ring_add (powser_ring k (:1))
               (ring_mul (powser_ring k (:1))
                         (poly_const k (ring_mul k (ring_of_num k 2) b))
                         (ring_mul (powser_ring k (:1)) (poly_var k one)
                                   (ec_wser k a b c)))
               (ring_mul (powser_ring k (:1))
                         (poly_const k (ring_mul k (ring_of_num k 3) c))
                         (ring_pow (powser_ring k (:1))
                                   (ec_wser k a b c) 2)))))`;;

let ec_flog = new_definition
 `ec_flog (k:A ring) a b c =
        \m:1->num. if m one = 0 then ring_0 k
                   else ring_div k (coeff (m one - 1) (ec_fdiff k a b c))
                                   (ring_of_num k (m one))`;;

(* Evaluations of the truncations at elements of k: w^(N)(t), F^(N)(t1,t2) *)
(* and the truncated logarithm l_K(t).                                       *)

let ec_wser_eval = new_definition
 `ec_wser_eval (k:A ring) a b c N t =
        poly_evaluate k (powser_trunc k N (ec_wser k a b c)) (\i:1. t)`;;

let ec_fgl_eval = new_definition
 `ec_fgl_eval (k:A ring) a b c N t1 t2 =
        poly_evaluate k (powser_trunc k N (ec_fgl k a b c))
                      (\i:num. if i = 0 then t1 else t2)`;;

let ec_flog_eval = new_definition
 `ec_flog_eval (k:A ring) a b c K t =
        poly_evaluate k (powser_trunc k K (ec_flog k a b c)) (\i:1. t)`;;

(* ------------------------------------------------------------------------- *)
(* The series w(t).                                                          *)
(* ------------------------------------------------------------------------- *)

let SVW_TSFORM_IN_CARRIER = prove
 (`!(R:B ring) a b c t s.
        a IN ring_carrier R /\ b IN ring_carrier R /\ c IN ring_carrier R /\
        t IN ring_carrier R /\ s IN ring_carrier R
        ==> ec_tsform R a b c t s IN ring_carrier R`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_tsform] THEN RING_CARRIER_TAC);;

let SVW_TSFORM_SUB = prove
 (`!(R:B ring) a b c t p q.
        a IN ring_carrier R /\ b IN ring_carrier R /\ c IN ring_carrier R /\
        t IN ring_carrier R /\ p IN ring_carrier R /\ q IN ring_carrier R
        ==> ring_sub R (ec_tsform R a b c t p) (ec_tsform R a b c t q) =
            ring_mul R (ring_sub R p q)
             (ring_add R (ring_mul R a (ring_pow R t 2))
               (ring_add R (ring_mul R b (ring_mul R t (ring_add R p q)))
                 (ring_mul R c
                   (ring_add R (ring_pow R p 2)
                     (ring_add R (ring_mul R p q) (ring_pow R q 2))))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_tsform] THEN RING_TAC);;

let SVW_TSFORM_0 = prove
 (`!(R:B ring) a b c t.
        a IN ring_carrier R /\ b IN ring_carrier R /\ c IN ring_carrier R /\
        t IN ring_carrier R
        ==> ec_tsform R a b c t (ring_0 R) = ring_pow R t 3`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_tsform] THEN RING_TAC);;

let SVW_TSFORM_TMUL = prove
 (`!(R:B ring) a b c t q.
        a IN ring_carrier R /\ b IN ring_carrier R /\ c IN ring_carrier R /\
        t IN ring_carrier R /\ q IN ring_carrier R
        ==> ec_tsform R a b c t (ring_mul R t q) =
            ring_mul R t
             (ring_mul R (ring_pow R t 2)
               (ring_add R (ring_1 R)
                 (ring_add R (ring_mul R a q)
                   (ring_add R (ring_mul R b (ring_pow R q 2))
                               (ring_mul R c (ring_pow R q 3))))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_tsform] THEN RING_TAC);;

let SVW_TSFORM_HOM = prove
 (`!(R:B ring) (R':C ring) h a b c t s.
        ring_homomorphism(R,R') h /\
        a IN ring_carrier R /\ b IN ring_carrier R /\ c IN ring_carrier R /\
        t IN ring_carrier R /\ s IN ring_carrier R
        ==> h(ec_tsform R a b c t s) =
            ec_tsform R' (h a) (h b) (h c) (h t) (h s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_tsform] THEN
  FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []));;

let SVW_TSFORM_SUBRING = prove
 (`!(R:B ring) S a b c t s.
        S subring_of R /\ a IN S /\ b IN S /\ c IN S /\ t IN S /\ s IN S
        ==> ec_tsform R a b c t s IN S`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_tsform] THEN
  REPEAT(FIRST [CONJ_TAC; FIRST_ASSUM ACCEPT_TAC;
                MATCH_MP_TAC IN_SUBRING_ADD; MATCH_MP_TAC IN_SUBRING_MUL;
                MATCH_MP_TAC IN_SUBRING_POW]));;

let SVW_TSFORM_DIFF = prove
 (`!(k:A ring) (s:V->bool) a b c t p q.
        a IN ring_carrier(powser_ring k s) /\
        b IN ring_carrier(powser_ring k s) /\
        c IN ring_carrier(powser_ring k s) /\
        t IN ring_carrier(powser_ring k s) /\
        p IN ring_carrier(powser_ring k s) /\
        q IN ring_carrier(powser_ring k s) /\
        t monomial_1 = ring_0 k /\ p monomial_1 = ring_0 k /\
        q monomial_1 = ring_0 k
        ==> ?e. e IN ring_carrier(powser_ring k s) /\
                e monomial_1 = ring_0 k /\
                ring_sub (powser_ring k s)
                 (ec_tsform (powser_ring k s) a b c t p)
                 (ec_tsform (powser_ring k s) a b c t q) =
                ring_mul (powser_ring k s) (ring_sub (powser_ring k s) p q) e`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SVW_TSFORM_SUB] THEN
  EXISTS_TAC
   `ring_add (powser_ring k s)
     (ring_mul (powser_ring k s) a (ring_pow (powser_ring k s) t 2))
     (ring_add (powser_ring k s)
       (ring_mul (powser_ring k s) b
         (ring_mul (powser_ring k s) t (ring_add (powser_ring k s) p q)))
       (ring_mul (powser_ring k s) c
         (ring_add (powser_ring k s) (ring_pow (powser_ring k s) p 2)
           (ring_add (powser_ring k s) (ring_mul (powser_ring k s) p q)
             (ring_pow (powser_ring (k:A ring) (s:V->bool)) q 2)))))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!x:(V->num)->A. x IN ring_carrier(powser_ring k s)
                  ==> x monomial_1 IN ring_carrier k` ASSUME_TAC THENL
   [MESON_TAC[POWSER_MONOMIAL_IN_CARRIER]; ALL_TAC] THEN
  W(fun (asl,w) ->
    let th = RING_HOMOMORPHISM_IMAGE_RULE
      (ISPECL [`k:A ring`; `s:V->bool`] SVW_CONST_HOM) (rator(lhand w)) in
    MP_TAC(BETA_RULE(itlist DISCH (hyp th) th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_POW_ZERO; ARITH_EQ; RING_MUL_LZERO; RING_MUL_RZERO;
               RING_ADD_LZERO; RING_ADD_RZERO; RING_0; RING_MUL; RING_ADD;
               RING_POW]);;

let SVW_TSFORM_CONST = prove
 (`!(k:A ring) (s:V->bool) a b c t p.
        a IN ring_carrier(powser_ring k s) /\
        b IN ring_carrier(powser_ring k s) /\
        c IN ring_carrier(powser_ring k s) /\
        t IN ring_carrier(powser_ring k s) /\
        p IN ring_carrier(powser_ring k s) /\
        t monomial_1 = ring_0 k /\ p monomial_1 = ring_0 k
        ==> ec_tsform (powser_ring k s) a b c t p monomial_1 = ring_0 k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`powser_ring (k:A ring) (s:V->bool)`; `k:A ring`;
    `\p:(V->num)->A. p monomial_1`; `a:(V->num)->A`; `b:(V->num)->A`;
    `c:(V->num)->A`; `t:(V->num)->A`; `p:(V->num)->A`] SVW_TSFORM_HOM)) THEN
  ASM_REWRITE_TAC[SVW_CONST_HOM] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `!x:(V->num)->A. x IN ring_carrier(powser_ring k s)
                  ==> x monomial_1 IN ring_carrier k` ASSUME_TAC THENL
   [MESON_TAC[POWSER_MONOMIAL_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[SVW_TSFORM_0; RING_0; RING_POW_ZERO; ARITH_EQ]);;

let SVW_ITER_IN_CARRIER = prove
 (`!(k:A ring) a b c n.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> ec_wser_iter k a b c n IN ring_carrier(powser_ring k (:1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN
  REWRITE_TAC[ec_wser_iter] THENL
   [REWRITE_TAC[POWSER_RING; IN_ELIM_THM; RING_POWERSERIES_0; SUBSET_UNIV];
    MATCH_MP_TAC SVW_TSFORM_IN_CARRIER THEN
    ASM_REWRITE_TAC[POWSER_CONST; POWSER_VAR_UNIV]]);;

let SVW_ITER_0 = prove
 (`!(k:A ring) a b c n.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> coeff 0 (ec_wser_iter k a b c n) = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ec_wser_iter; COEFF_POLY_0] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[COEFF_0]) THEN
  REWRITE_TAC[COEFF_0] THEN MATCH_MP_TAC SVW_TSFORM_CONST THEN
  ASM_SIMP_TAC[POWSER_CONST; POWSER_VAR_UNIV; POLY_VAR_MONOMIAL_1;
               SVW_ITER_IN_CARRIER]);;

let SVW_ITER_1 = prove
 (`!(k:A ring) a b c.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> ec_wser_iter k a b c 1 =
            ring_pow (powser_ring k (:1)) (poly_var k one) 3`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[num_CONV `1`; ec_wser_iter] THEN
  MP_TAC(ISPECL [`k:A ring`; `(:1)`] (CONJUNCT1(CONJUNCT2 POWSER_RING))) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC SVW_TSFORM_0 THEN
  ASM_REWRITE_TAC[POWSER_CONST; POWSER_VAR_UNIV]);;

let SVW_COEFF_T3 = prove
 (`!(k:A ring) i.
        coeff i (ring_pow (powser_ring k (:1)) (poly_var k one) 3) =
        if i = 3 then ring_1 k else ring_0 k`,
  REWRITE_TAC[POWSER_RING_CLAUSES; COEFF_POLY_VARPOW]);;

let SVW_TSFORM_AGREE = prove
 (`!(k:A ring) a b c (p:(1->num)->A) q n.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        p IN ring_carrier(powser_ring k (:1)) /\
        q IN ring_carrier(powser_ring k (:1)) /\
        coeff 0 p = ring_0 k /\ coeff 0 q = ring_0 k /\
        (!i. i < n ==> coeff i p = coeff i q)
        ==> !i. i < n + 1
                ==> coeff i (ec_tsform (powser_ring k (:1)) (poly_const k a)
                              (poly_const k b) (poly_const k c)
                              (poly_var k one) p) =
                    coeff i (ec_tsform (powser_ring k (:1)) (poly_const k a)
                              (poly_const k b) (poly_const k c)
                              (poly_var k one) q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `(:1)`; `poly_const k a:(1->num)->A`;
                 `poly_const k b:(1->num)->A`; `poly_const k c:(1->num)->A`;
                 `poly_var k one:(1->num)->A`; `p:(1->num)->A`;
                 `q:(1->num)->A`] SVW_TSFORM_DIFF) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[COEFF_0]) THEN
  ASM_REWRITE_TAC[POWSER_CONST; POWSER_VAR_UNIV; POLY_VAR_MONOMIAL_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:(1->num)->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `ring_sub (powser_ring k (:1)) p (q:(1->num)->A)`;
                 `e:(1->num)->A`; `n:num`; `1`] SVW_COEFF_MUL_ORDER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; ARITH_RULE `i < 1 <=> i = 0`] THEN
    REWRITE_TAC[POWSER_RING_CLAUSES; COEFF_POLY_SUB; COEFF_0] THEN
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUB_REFL THEN
    ASM_SIMP_TAC[SVW_COEFF_IN_CARRIER];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `i:num` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
  REWRITE_TAC[POWSER_RING_CLAUSES; COEFF_POLY_SUB] THEN
  MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
  MATCH_MP_TAC RING_SUB_EQ_0 THEN CONJ_TAC THEN
  MATCH_MP_TAC SVW_COEFF_IN_CARRIER THEN
  MATCH_MP_TAC SVW_TSFORM_IN_CARRIER THEN
  ASM_REWRITE_TAC[POWSER_CONST; POWSER_VAR_UNIV]);;

let SVW_ITER_DIFF = prove
 (`!(k:A ring) a b c n i.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        i < n + 3
        ==> coeff i (ec_wser_iter k a b c (SUC n)) =
            coeff i (ec_wser_iter k a b c n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN UNDISCH_TAC `i < n + 3` THEN
  SPEC_TAC(`i:num`,`i:num`) THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[GSYM(num_CONV `1`); SVW_ITER_1; SVW_COEFF_T3] THEN
    REWRITE_TAC[ec_wser_iter; COEFF_POLY_0] THEN ARITH_TAC;
    ONCE_REWRITE_TAC[CONJUNCT2 ec_wser_iter] THEN
    REWRITE_TAC[ARITH_RULE `SUC n + 3 = (n + 3) + 1`] THEN
    MATCH_MP_TAC SVW_TSFORM_AGREE THEN
    ASM_SIMP_TAC[SVW_ITER_IN_CARRIER; SVW_ITER_0]]);;

let SVW_ITER_STABLE = prove
 (`!(k:A ring) a b c m n i.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        n <= m /\ i < n + 3
        ==> coeff i (ec_wser_iter k a b c m) =
            coeff i (ec_wser_iter k a b c n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LE_EXISTS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN SPEC_TAC(`d:num`,`d:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ADD_CLAUSES] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC SVW_ITER_DIFF THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let SVW_WSER_COEFF = prove
 (`!(k:A ring) a b c i.
        coeff i (ec_wser k a b c) = coeff i (ec_wser_iter k a b c i)`,
  REWRITE_TAC[ec_wser; COEFF]);;

let SVW_WSER_AGREE = prove
 (`!(k:A ring) a b c n i.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        i < n + 3
        ==> coeff i (ec_wser k a b c) = coeff i (ec_wser_iter k a b c n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SVW_WSER_COEFF] THEN
  DISJ_CASES_TAC(ARITH_RULE `i <= n \/ n <= i:num`) THENL
   [CONV_TAC SYM_CONV; ALL_TAC] THEN
  MATCH_MP_TAC SVW_ITER_STABLE THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let EC_WSER_IN_CARRIER = prove
 (`!(k:A ring) a b c.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> ec_wser k a b c IN ring_carrier(powser_ring k (:1))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SVW_POWSER1_CARRIER; SVW_WSER_COEFF] THEN
  X_GEN_TAC `i:num` THEN MATCH_MP_TAC SVW_COEFF_IN_CARRIER THEN
  ASM_SIMP_TAC[SVW_ITER_IN_CARRIER]);;

let EC_WSER_LOW = prove
 (`!(k:A ring) a b c.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> coeff 0 (ec_wser k a b c) = ring_0 k /\
            coeff 1 (ec_wser k a b c) = ring_0 k /\
            coeff 2 (ec_wser k a b c) = ring_0 k /\
            coeff 3 (ec_wser k a b c) = ring_1 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i < 1 + 3 ==> coeff i (ec_wser k a b c) =
                      if i = 3 then ring_1 k else ring_0 (k:A ring)`
   (fun th -> SIMP_TAC[th; ARITH]) THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `1`; `i:num`]
    SVW_WSER_AGREE) THEN
  ASM_SIMP_TAC[SVW_ITER_1; SVW_COEFF_T3]);;

let EC_WSER_EQ = prove
 (`!(k:A ring) a b c.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> ec_wser k a b c =
            ec_tsform (powser_ring k (:1)) (poly_const k a) (poly_const k b)
                      (poly_const k c) (poly_var k one) (ec_wser k a b c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM FUN_EQ_COEFF] THEN
  X_GEN_TAC `d:num` THEN
  MP_TAC(SPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `ec_wser (k:A ring) a b c`;
                `ec_wser_iter (k:A ring) a b c d`; `d + 3`]
         SVW_TSFORM_AGREE) THEN
  ASM_SIMP_TAC[EC_WSER_IN_CARRIER; SVW_ITER_IN_CARRIER; SVW_ITER_0;
               EC_WSER_LOW] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SVW_WSER_AGREE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `d:num`) THEN
  REWRITE_TAC[ARITH_RULE `d < (d + 3) + 1`] THEN
  REWRITE_TAC[GSYM(CONJUNCT2 ec_wser_iter)] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[SVW_ITER_DIFF; ARITH_RULE `d < d + 3`] THEN
  MATCH_MP_TAC SVW_WSER_AGREE THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let SVW_ITER_ODD = prove
 (`!(k:A ring) a b c n.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> ?q. q IN {p | p IN ring_carrier(powser_ring k (:1)) /\
                          !i. ODD i ==> coeff i p = ring_0 k} /\
                ec_wser_iter k a b c n =
                ring_mul (powser_ring k (:1)) (poly_var k one) q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(SPECL [`k:A ring`; t] SVW_EVEN_BASIC))
    [`a:A`; `b:A`; `c:A`] THEN
  MP_TAC(ISPEC `k:A ring` SVW_EVEN_SUBRING) THEN
  ABBREV_TAC `E = {p | p IN ring_carrier(powser_ring k (:1)) /\
                       !i. ODD i ==> coeff i p = ring_0 (k:A ring)}` THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ec_wser_iter] THENL
   [EXISTS_TAC `ring_0 (powser_ring (k:A ring) (:1))` THEN
    ASM_SIMP_TAC[IN_SUBRING_0; RING_MUL_RZERO; POWSER_VAR_UNIV] THEN
    REWRITE_TAC[POWSER_RING];
    FIRST_X_ASSUM(X_CHOOSE_THEN `q:(1->num)->A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `(q:(1->num)->A) IN ring_carrier(powser_ring k (:1))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[SVW_TSFORM_TMUL; POWSER_CONST; POWSER_VAR_UNIV] THEN
  W(fun (asl,w) -> EXISTS_TAC(rand(lhand(rand(snd(dest_exists w)))))) THEN
  REWRITE_TAC[] THEN
  REPEAT(FIRST [CONJ_TAC; FIRST_ASSUM ACCEPT_TAC;
                MATCH_MP_TAC IN_SUBRING_ADD; MATCH_MP_TAC IN_SUBRING_MUL;
                MATCH_MP_TAC IN_SUBRING_POW; MATCH_MP_TAC IN_SUBRING_1]));;

let EC_WSER_ODD = prove
 (`!(k:A ring) a b c j.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        EVEN j
        ==> coeff j (ec_wser k a b c) = ring_0 k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SVW_WSER_COEFF] THEN
  MP_TAC(SPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `j:num`] SVW_ITER_ODD) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(1->num)->A`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)) THEN
  UNDISCH_TAC `(q:(1->num)->A) IN ring_carrier(powser_ring k (:1))` THEN
  REWRITE_TAC[POWSER_RING; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[COEFF_POLY_VAR_MUL] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC `EVEN j` THEN UNDISCH_TAC `~(j = 0)` THEN
  SPEC_TAC(`j:num`,`j:num`) THEN INDUCT_TAC THEN
  REWRITE_TAC[EVEN; NOT_SUC; SUC_SUB1; NOT_EVEN]);;

let EC_WSER_INTEGRAL = prove
 (`!(k:A ring) a b c S m.
        S subring_of k /\ a IN S /\ b IN S /\ c IN S
        ==> ec_wser k a b c m IN S`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. ec_wser_iter (k:A ring) a b c n IN {p | !i. coeff i p IN S}`
  MP_TAC THENL
   [MATCH_MP_TAC num_INDUCTION THEN REWRITE_TAC[ec_wser_iter] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM; COEFF_POLY_0] THEN
      ASM_SIMP_TAC[IN_SUBRING_0];
      GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SVW_TSFORM_SUBRING THEN
      ASM_SIMP_TAC[SVW_INTEGRAL_SUBRING] THEN
      REWRITE_TAC[IN_ELIM_THM; COEFF_POLY_CONST; COEFF_POLY_VAR] THEN
      REPEAT CONJ_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1]];
    DISCH_THEN(MP_TAC o SPEC `(m:1->num) one`) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `(m:1->num) one`) THEN
    REWRITE_TAC[GSYM SVW_WSER_COEFF] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[COEFF] THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; FORALL_ONE_THM]]);;

let SVW_TSFORM_UNIQUE = prove
 (`!(k:A ring) (s:V->bool) a b c t p q.
        a IN ring_carrier(powser_ring k s) /\
        b IN ring_carrier(powser_ring k s) /\
        c IN ring_carrier(powser_ring k s) /\
        t IN ring_carrier(powser_ring k s) /\
        p IN ring_carrier(powser_ring k s) /\
        q IN ring_carrier(powser_ring k s) /\
        t monomial_1 = ring_0 k /\ p monomial_1 = ring_0 k /\
        q monomial_1 = ring_0 k /\
        ec_tsform (powser_ring k s) a b c t p = p /\
        ec_tsform (powser_ring k s) a b c t q = q
        ==> p = q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `s:V->bool`; `a:(V->num)->A`; `b:(V->num)->A`;
                `c:(V->num)->A`; `t:(V->num)->A`; `p:(V->num)->A`;
                `q:(V->num)->A`] SVW_TSFORM_DIFF) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:(V->num)->A` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)))) THEN
  MP_TAC(ISPECL [`powser_ring (k:A ring) (s:V->bool)`;
                 `ring_sub (powser_ring k s) p (q:(V->num)->A)`;
                 `e:(V->num)->A`] SVW_UNIT_CANCEL) THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[RING_UNIT_POWSER_RING] THEN
  ASM_SIMP_TAC[RING_SUB; RING_1; SVW_MONOMIAL_1_CLAUSES] THEN
  ASM_SIMP_TAC[RING_SUB_RZERO; RING_1; RING_UNIT_1]);;

let SVW_WSER_COMPOSE_EQ = prove
 (`!(k:A ring) a b c (Z:(V->num)->A).
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        Z IN ring_carrier(powser_ring k (:V)) /\ Z monomial_1 = ring_0 k
        ==> ec_tsform (powser_ring k (:V)) (poly_const k a) (poly_const k b)
             (poly_const k c) Z (powser_compose k (ec_wser k a b c) Z) =
            powser_compose k (ec_wser k a b c) Z`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `powser_compose k
     (ec_tsform (powser_ring k (:1)) (poly_const k a) (poly_const k b)
                (poly_const k c) (poly_var k one) (ec_wser k a b c))
     (Z:(V->num)->A)` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`powser_ring (k:A ring) (:1)`;
                   `powser_ring (k:A ring) (:V)`;
                   `\f:(1->num)->A. powser_compose k f (Z:(V->num)->A)`;
                   `poly_const k a:(1->num)->A`; `poly_const k b:(1->num)->A`;
                   `poly_const k c:(1->num)->A`; `poly_var k one:(1->num)->A`;
                   `ec_wser (k:A ring) a b c`] SVW_TSFORM_HOM) THEN
    ASM_SIMP_TAC[POWSER_COMPOSE_HOMOMORPHISM; POWSER_CONST; POWSER_VAR_UNIV;
                 EC_WSER_IN_CARRIER; POWSER_COMPOSE_CONST;
                 POWSER_COMPOSE_VAR];
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC EC_WSER_EQ THEN ASM_REWRITE_TAC[]]);;

let EC_WSER_UNIQUE = prove
 (`!(k:A ring) a b c (Z:(V->num)->A) W.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        Z IN ring_carrier(powser_ring k (:V)) /\ Z monomial_1 = ring_0 k /\
        W IN ring_carrier(powser_ring k (:V)) /\ W monomial_1 = ring_0 k /\
        W = ec_tsform (powser_ring k (:V)) (poly_const k a) (poly_const k b)
                      (poly_const k c) Z W
        ==> W = powser_compose k (ec_wser k a b c) Z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o
    check (fun th -> is_eq(concl th) && is_var(lhs(concl th)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `ec_wser (k:A ring) a b c`; `Z:(V->num)->A`;
                 `(:V)`] POWSER_COMPOSE_IN_CARRIER) THEN
  ASM_SIMP_TAC[EC_WSER_IN_CARRIER; EC_WSER_LOW] THEN STRIP_TAC THEN
  MATCH_MP_TAC SVW_TSFORM_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `(:V)`; `poly_const k a:(V->num)->A`;
    `poly_const k b:(V->num)->A`; `poly_const k c:(V->num)->A`;
    `Z:(V->num)->A`] THEN
  ASM_SIMP_TAC[POWSER_CONST; SVW_WSER_COMPOSE_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The formal group law F(T,S).                                              *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Composition with a variable, and the slope series.                        *)
(* ------------------------------------------------------------------------- *)

let SVF_VARS01 = prove
 (`!m:num->num. monomial_vars m SUBSET {0,1} <=>
                !i. ~(i = 0) /\ ~(i = 1) ==> m i = 0`,
  REWRITE_TAC[monomial_vars; SUBSET; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
  MESON_TAC[]);;

let SVF_SINGLE01 = prove
 (`!m:num->num.
        ((!i. ~(i = 0) ==> m i = 0) <=>
         (!i. ~(i = 0) /\ ~(i = 1) ==> m i = 0) /\ m 1 = 0) /\
        ((!i. ~(i = 1) ==> m i = 0) <=>
         (!i. ~(i = 0) /\ ~(i = 1) ==> m i = 0) /\ m 0 = 0)`,
  SMT_TAC[ARITH_RULE `~(1 = 0) /\ ~(0 = 1)`]);;

let SVF_WSER_POWERSERIES = prove
 (`!(k:A ring) a b c.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> ring_powerseries k (ec_wser k a b c)`,
  SIMP_TAC[RING_POWERSERIES; EC_WSER_IN_CARRIER]);;

let SVF_SLOPE_CARRIER = prove
 (`!(k:A ring) a b c.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> ec_fgl_slope k a b c IN ring_carrier(powser_ring k {0,1})`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM; ec_fgl_slope] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0] THEN
    MATCH_MP_TAC COEFF_IN_CARRIER THEN ASM_SIMP_TAC[SVF_WSER_POWERSERIES];
    REWRITE_TAC[monomial] THEN X_GEN_TAC `m:num->num` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{0,1}` THEN
    ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY]]);;

let EC_FGL_SLOPE_DIFF = prove
 (`!(k:A ring) a b c.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> poly_mul k (ec_fgl_slope k a b c)
                       (poly_sub k (poly_var k 0) (poly_var k 1)) =
            poly_sub k (powser_compose k (ec_wser k a b c) (poly_var k 0))
                       (powser_compose k (ec_wser k a b c) (poly_var k 1))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] SVF_SLOPE_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_powerseries k (ec_fgl_slope k a b c:(num->num)->A)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_POWERSERIES] THEN MATCH_MP_TAC POWSER_RING_MONO THEN
    EXISTS_TAC `{0,1}` THEN ASM_REWRITE_TAC[SUBSET_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_mul k (ec_fgl_slope k a b c)
             (poly_sub k (poly_var k 0) (poly_var k 1)) =
    poly_sub k (poly_mul k (ec_fgl_slope k a b c) (poly_var k 0))
               (poly_mul k (ec_fgl_slope k a b c) (poly_var (k:A ring) 1))`
  SUBST1_TAC THENL
   [REWRITE_TAC[POWSER_CLAUSES] THEN MATCH_MP_TAC RING_SUB_LDISTRIB THEN
    ASM_REWRITE_TAC[GSYM RING_POWERSERIES; POWSER_VAR_UNIV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[POWSER_MUL_VAR; SVF_COMPOSE_VAR; SVF_WSER_POWERSERIES] THEN
  REWRITE_TAC[FUN_EQ_THM; poly_sub] THEN X_GEN_TAC `m:num->num` THEN
  REWRITE_TAC[ec_fgl_slope; MONOMIAL_VAR_DIVIDES; SVF_VARS01;
              SVF_SINGLE01] THEN
  REWRITE_TAC[monomial_div; monomial_var; monomial_vars; IN_ELIM_THM] THEN
  SIMP_TAC[SUB_0; ARITH_EQ] THEN
  ASM_CASES_TAC `!i. ~(i = 0) /\ ~(i = 1) ==> (m:num->num) i = 0` THEN
  ASM_REWRITE_TAC[COND_ID] THEN
  ASM_CASES_TAC `(m:num->num) 0 = 0` THEN
  ASM_CASES_TAC `(m:num->num) 1 = 0` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ADD_CLAUSES; ARITH_RULE `~(x = 0) ==> x - 1 + y + 1 = x + y`;
               ARITH_RULE `~(y = 0) ==> x + y - 1 + 1 = x + y`;
               ARITH_RULE `~(y = 0) ==> y - 1 + 1 = y`] THEN
  ASM_SIMP_TAC[RING_SUB_REFL; COEFF_IN_CARRIER; SVF_WSER_POWERSERIES;
               RING_0]);;

(* ------------------------------------------------------------------------- *)
(* The chord algebra in an abstract ring: a cubic in z whose two leading     *)
(* coefficients are known and which vanishes at two points x1, x2 with       *)
(* x1 - x2 cancellable factors as u (z - x1) (z - x2) (z + f3).              *)
(* ------------------------------------------------------------------------- *)

let SVF_CUBIC_LIN = prove
 (`!(R:B ring) a b c l n x1 x2 f3 u v.
     a IN ring_carrier R /\ b IN ring_carrier R /\ c IN ring_carrier R /\
     l IN ring_carrier R /\ n IN ring_carrier R /\ x1 IN ring_carrier R /\
     x2 IN ring_carrier R /\ f3 IN ring_carrier R /\
     u = ring_add R (ring_1 R)
          (ring_add R (ring_mul R a l)
            (ring_add R (ring_mul R b (ring_pow R l 2))
                        (ring_mul R c (ring_pow R l 3)))) /\
     v = ring_mul R n
          (ring_add R a
            (ring_add R (ring_mul R (ring_mul R (ring_of_num R 2) b) l)
                        (ring_mul R (ring_mul R (ring_of_num R 3) c)
                                    (ring_pow R l 2)))) /\
     ring_mul R u (ring_sub R f3 (ring_add R x1 x2)) = v
     ==> ?d e. d IN ring_carrier R /\ e IN ring_carrier R /\
               !z. z IN ring_carrier R
                   ==> ring_sub R
                        (ring_sub R
                          (ec_tsform R a b c z (ring_add R (ring_mul R l z) n))
                          (ring_add R (ring_mul R l z) n))
                        (ring_mul R u
                          (ring_mul R (ring_sub R z x1)
                            (ring_mul R (ring_sub R z x2)
                                        (ring_add R z f3)))) =
                       ring_add R (ring_mul R d z) e`,
  REWRITE_TAC[ec_tsform] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  EXISTS_TAC
   `ring_sub R
     (ring_sub R
       (ring_add R (ring_mul R b (ring_pow R n 2))
         (ring_mul R (ring_mul R (ring_of_num R 3) c)
                     (ring_mul R l (ring_pow R n 2))))
       l)
     (ring_mul R
       (ring_add R (ring_1 R)
          (ring_add R (ring_mul R a l)
            (ring_add R (ring_mul R b (ring_pow R l 2))
                        (ring_mul R c (ring_pow R l 3)))))
       (ring_sub R (ring_mul R x1 x2)
                   (ring_mul R f3 (ring_add R x1 x2)))):B` THEN
  EXISTS_TAC
   `ring_sub R (ring_sub R (ring_mul R c (ring_pow R n 3)) n)
     (ring_mul R
       (ring_add R (ring_1 R)
          (ring_add R (ring_mul R a l)
            (ring_add R (ring_mul R b (ring_pow R l 2))
                        (ring_mul R c (ring_pow R l 3)))))
       (ring_mul R x1 (ring_mul R x2 f3))):B` THEN
  REPEAT CONJ_TAC THENL
   [RING_CARRIER_TAC; RING_CARRIER_TAC; REPEAT STRIP_TAC THEN RING_TAC]);;

let SVF_LIN_ZERO = prove
 (`!(R:B ring) d e x1 x2 z.
     d IN ring_carrier R /\ e IN ring_carrier R /\ x1 IN ring_carrier R /\
     x2 IN ring_carrier R /\ z IN ring_carrier R /\
     ring_add R (ring_mul R d x1) e = ring_0 R /\
     ring_add R (ring_mul R d x2) e = ring_0 R /\
     (!y. y IN ring_carrier R /\ ring_mul R y (ring_sub R x1 x2) = ring_0 R
          ==> y = ring_0 R)
     ==> ring_add R (ring_mul R d z) e = ring_0 R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `d = ring_0 (R:B ring)` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN RING_TAC;
    FIRST_X_ASSUM(K ALL_TAC o check (is_forall o concl)) THEN RING_TAC]);;

let SVF_ROOT_ZERO1 = prove
 (`!(R:B ring) p q u y w.
     p IN ring_carrier R /\ q IN ring_carrier R /\ u IN ring_carrier R /\
     y IN ring_carrier R /\ w IN ring_carrier R /\ p = q
     ==> ring_sub R (ring_sub R p q)
                    (ring_mul R u (ring_mul R (ring_sub R y y) w)) =
         ring_0 R`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SVF_ROOT_ZERO2 = prove
 (`!(R:B ring) p q u y w w'.
     p IN ring_carrier R /\ q IN ring_carrier R /\ u IN ring_carrier R /\
     y IN ring_carrier R /\ w IN ring_carrier R /\ w' IN ring_carrier R /\
     p = q
     ==> ring_sub R (ring_sub R p q)
                    (ring_mul R u (ring_mul R w'
                                  (ring_mul R (ring_sub R y y) w))) =
         ring_0 R`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SVF_CUBIC_ALG = prove
 (`!(R:B ring) a b c l n x1 x2 f3 u v z.
     a IN ring_carrier R /\ b IN ring_carrier R /\ c IN ring_carrier R /\
     l IN ring_carrier R /\ n IN ring_carrier R /\ x1 IN ring_carrier R /\
     x2 IN ring_carrier R /\ f3 IN ring_carrier R /\ z IN ring_carrier R /\
     u = ring_add R (ring_1 R)
          (ring_add R (ring_mul R a l)
            (ring_add R (ring_mul R b (ring_pow R l 2))
                        (ring_mul R c (ring_pow R l 3)))) /\
     v = ring_mul R n
          (ring_add R a
            (ring_add R (ring_mul R (ring_mul R (ring_of_num R 2) b) l)
                        (ring_mul R (ring_mul R (ring_of_num R 3) c)
                                    (ring_pow R l 2)))) /\
     ring_mul R u (ring_sub R f3 (ring_add R x1 x2)) = v /\
     ec_tsform R a b c x1 (ring_add R (ring_mul R l x1) n) =
     ring_add R (ring_mul R l x1) n /\
     ec_tsform R a b c x2 (ring_add R (ring_mul R l x2) n) =
     ring_add R (ring_mul R l x2) n /\
     (!y. y IN ring_carrier R /\ ring_mul R y (ring_sub R x1 x2) = ring_0 R
          ==> y = ring_0 R)
     ==> ring_sub R (ec_tsform R a b c z (ring_add R (ring_mul R l z) n))
                    (ring_add R (ring_mul R l z) n) =
         ring_mul R u (ring_mul R (ring_sub R z x1)
                        (ring_mul R (ring_sub R z x2) (ring_add R z f3)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(u:B) IN ring_carrier R` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `a:B`; `b:B`; `c:B`; `l:B`; `n:B`; `x1:B`;
                 `x2:B`; `f3:B`; `u:B`; `v:B`] SVF_CUBIC_LIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:B` (X_CHOOSE_THEN `e:B`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "lin"))))) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th))))) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && rand(concl th) = `v:B`)) THEN
  MATCH_MP_TAC(MESON[RING_SUB_EQ_0]
   `!x y. x IN ring_carrier (R:B ring) /\ y IN ring_carrier R /\
          ring_sub R x y = ring_0 R ==> x = y`) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ec_tsform] THEN RING_CARRIER_TAC;
    RING_CARRIER_TAC;
    ALL_TAC] THEN
  USE_THEN "lin" (fun th -> ASM_SIMP_TAC[th]) THEN
  MATCH_MP_TAC(ISPECL [`R:B ring`; `d:B`; `e:B`; `x1:B`; `x2:B`; `z:B`]
    SVF_LIN_ZERO) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "lin" (MP_TAC o SPEC `x1:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC SVF_ROOT_ZERO1;
    USE_THEN "lin" (MP_TAC o SPEC `x2:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC SVF_ROOT_ZERO2] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC);;

(* ------------------------------------------------------------------------- *)
(* Ring homomorphisms applied to the chord expressions (abstract rings).     *)
(* ------------------------------------------------------------------------- *)

let SVF_HOM_FGL = prove
 (`!R1 R2 (h:B->C) t s w0 l x ai.
        ring_homomorphism(R1,R2) h /\
        t IN ring_carrier R1 /\ s IN ring_carrier R1 /\
        w0 IN ring_carrier R1 /\ l IN ring_carrier R1 /\
        x IN ring_carrier R1 /\ ai IN ring_carrier R1 /\
        h w0 = ring_mul R2 (h l) (h t)
        ==> h(ring_add R1 (ring_add R1 t s)
               (ring_mul R1 (ring_mul R1 (ring_sub R1 w0 (ring_mul R1 l t)) x)
                            ai)) =
            ring_add R2 (h t) (h s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(h:B->C) t IN ring_carrier R2 /\ h s IN ring_carrier R2 /\
    h w0 IN ring_carrier R2 /\ h l IN ring_carrier R2 /\
    h x IN ring_carrier R2 /\ h ai IN ring_carrier R2`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `R1:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []));;

let SVF_HOM_ICEPT = prove
 (`!R1 R2 (h:B->C) t w0 l.
        ring_homomorphism(R1,R2) h /\
        t IN ring_carrier R1 /\ w0 IN ring_carrier R1 /\
        l IN ring_carrier R1 /\
        h w0 = ring_mul R2 (h l) (h t)
        ==> h(ring_sub R1 w0 (ring_mul R1 l t)) = ring_0 R2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(h:B->C) t IN ring_carrier R2 /\ h w0 IN ring_carrier R2 /\
    h l IN ring_carrier R2`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `R1:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []));;

let SVF_HOM_LEAD = prove
 (`!R1 R2 (h:B->C) a b c l.
        ring_homomorphism(R1,R2) h /\
        a IN ring_carrier R1 /\ b IN ring_carrier R1 /\ c IN ring_carrier R1 /\
        l IN ring_carrier R1 /\ h l = ring_0 R2
        ==> h(ring_add R1 (ring_1 R1)
               (ring_add R1 (ring_mul R1 a l)
                 (ring_add R1 (ring_mul R1 b (ring_pow R1 l 2))
                              (ring_mul R1 c (ring_pow R1 l 3))))) =
            ring_1 R2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(h:B->C) a IN ring_carrier R2 /\ h b IN ring_carrier R2 /\
    h c IN ring_carrier R2 /\ h l IN ring_carrier R2`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `R1:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []));;

(* ------------------------------------------------------------------------- *)
(* The building blocks of F lie in k[[T,S]], with their constant terms.      *)
(* ------------------------------------------------------------------------- *)

let SVF_R01_R = prove
 (`!(k:A ring) p.
        p IN ring_carrier(powser_ring k {0,1})
        ==> p IN ring_carrier(powser_ring k (:num))`,
  MESON_TAC[POWSER_RING_MONO; SUBSET_UNIV]);;

let SVF_W0 = prove
 (`!(k:A ring) a b c v.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        v IN {0,1}
        ==> powser_compose k (ec_wser k a b c) (poly_var k v) IN
            ring_carrier(powser_ring k {0,1}) /\
            powser_compose k (ec_wser k a b c) (poly_var k v) monomial_1 =
            ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ec_wser (k:A ring) a b c`;
                 `poly_var (k:A ring) v:(num->num)->A`; `{0,1}`]
    POWSER_COMPOSE_IN_CARRIER) THEN
  ASM_SIMP_TAC[EC_WSER_IN_CARRIER; EC_WSER_LOW; POWSER_VAR;
               POLY_VAR_MONOMIAL_1]);;

let SVF_SLOPE_1 = prove
 (`!(k:A ring) a b c.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> ec_fgl_slope k a b c monomial_1 = ring_0 k`,
  SIMP_TAC[ec_fgl_slope; MONOMIAL_VARS_1; EMPTY_SUBSET] THEN
  REWRITE_TAC[monomial_1; ADD_CLAUSES] THEN SIMP_TAC[EC_WSER_LOW]);;

let SVF_ATOMS = prove
 (`!(k:A ring) a b c.
     a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
     ==> ring_carrier(powser_ring k {0,1}) subring_of powser_ring k (:num) /\
         poly_var k 0 IN ring_carrier(powser_ring k {0,1}) /\
         poly_var k 1 IN ring_carrier(powser_ring k {0,1}) /\
         poly_const k a IN ring_carrier(powser_ring k {0,1}) /\
         poly_const k b IN ring_carrier(powser_ring k {0,1}) /\
         poly_const k c IN ring_carrier(powser_ring k {0,1}) /\
         poly_const k (ring_mul k (ring_of_num k 2) b) IN
         ring_carrier(powser_ring k {0,1}) /\
         poly_const k (ring_mul k (ring_of_num k 3) c) IN
         ring_carrier(powser_ring k {0,1}) /\
         ec_fgl_slope k a b c IN ring_carrier(powser_ring k {0,1}) /\
         powser_compose k (ec_wser k a b c) (poly_var k 0) IN
         ring_carrier(powser_ring k {0,1}) /\
         powser_compose k (ec_wser k a b c) (poly_var k 1) IN
         ring_carrier(powser_ring k {0,1})`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SVF_POWSER_SUBRING; SUBSET_UNIV; POWSER_VAR; POWSER_CONST;
               IN_INSERT; RING_MUL; RING_OF_NUM; SVF_SLOPE_CARRIER] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `0`] SVF_W0) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `1`] SVF_W0) THEN
  ASM_SIMP_TAC[IN_INSERT]);;

let SVF_ICEPT = prove
 (`!(k:A ring) a b c.
     a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
     ==> ec_fgl_icept k a b c IN ring_carrier(powser_ring k {0,1}) /\
         ec_fgl_icept k a b c monomial_1 = ring_0 k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SVF_ATOMS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SVF_SLOPE_1) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `0`] SVF_W0) THEN
  ASM_REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THEN
  REWRITE_TAC[ec_fgl_icept] THEN CONJ_TAC THENL
   [SVF_SUBRING_TAC; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    (BETA_RULE(ISPECL [`powser_ring (k:A ring) (:num)`; `k:A ring`;
                       `\p:(num->num)->A. p monomial_1`] SVF_HOM_ICEPT)) o
    lhand o snd) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[SVW_CONST_HOM; SVF_R01_R; POLY_VAR_MONOMIAL_1;
               RING_MUL_LZERO; RING_0]);;

let SVF_LEAD = prove
 (`!(k:A ring) a b c.
     a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
     ==> ec_fgl_lead k a b c IN ring_carrier(powser_ring k {0,1}) /\
         ec_fgl_lead k a b c monomial_1 = ring_1 k /\
         ring_unit (powser_ring k (:num)) (ec_fgl_lead k a b c) /\
         ring_inv (powser_ring k (:num)) (ec_fgl_lead k a b c) IN
         ring_carrier(powser_ring k {0,1})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SVF_ATOMS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SVF_SLOPE_1) THEN
  SUBGOAL_THEN
   `ec_fgl_lead k a b c IN ring_carrier(powser_ring k {0,1}) /\
    ec_fgl_lead (k:A ring) a b c monomial_1 = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_fgl_lead] THEN CONJ_TAC THENL
     [SVF_SUBRING_TAC; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand)
      (BETA_RULE(ISPECL [`powser_ring (k:A ring) (:num)`; `k:A ring`;
                         `\p:(num->num)->A. p monomial_1`] SVF_HOM_LEAD)) o
      lhand o snd) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[SVW_CONST_HOM; SVF_R01_R];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `{0,1}`; `(:num)`; `ec_fgl_lead (k:A ring) a b c`]
    SVF_INV_CARRIER) THEN
  ASM_REWRITE_TAC[SUBSET_UNIV; RING_UNIT_1]);;

let SVF_NEXT = prove
 (`!(k:A ring) a b c.
     a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
     ==> ec_fgl_next k a b c IN ring_carrier(powser_ring k {0,1})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SVF_ATOMS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SVF_ICEPT) THEN
  REWRITE_TAC[ec_fgl_next] THEN SVF_SUBRING_TAC);;

let SVF_FGL = prove
 (`!(k:A ring) a b c.
     a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
     ==> ec_fgl k a b c IN ring_carrier(powser_ring k {0,1}) /\
         ec_fgl k a b c monomial_1 = ring_0 k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SVF_ATOMS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SVF_SLOPE_1) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SVF_LEAD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SVF_NEXT) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `0`] SVF_W0) THEN
  ASM_REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[ec_fgl; ring_div] THEN SVF_SUBRING_TAC; ALL_TAC] THEN
  REWRITE_TAC[ec_fgl; ec_fgl_next; ec_fgl_icept; ring_div] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    (BETA_RULE(ISPECL [`powser_ring (k:A ring) (:num)`; `k:A ring`;
                       `\p:(num->num)->A. p monomial_1`] SVF_HOM_FGL)) o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SVW_CONST_HOM; SVF_R01_R; POLY_VAR_MONOMIAL_1;
                 RING_MUL_LZERO; RING_0] THEN
    MATCH_MP_TAC SVF_R01_R THEN SVF_SUBRING_TAC;
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[POLY_VAR_MONOMIAL_1] THEN SIMP_TAC[RING_ADD_LZERO; RING_0]]);;

let EC_FGL_IN_CARRIER = prove
 (`!(k:A ring) a b c.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> ec_fgl_slope k a b c IN ring_carrier(powser_ring k {0,1}) /\
            ec_fgl_icept k a b c IN ring_carrier(powser_ring k {0,1}) /\
            ec_fgl_lead k a b c IN ring_carrier(powser_ring k {0,1}) /\
            ec_fgl_next k a b c IN ring_carrier(powser_ring k {0,1}) /\
            ec_fgl k a b c IN ring_carrier(powser_ring k {0,1}) /\
            ring_unit (powser_ring k (:num)) (ec_fgl_lead k a b c)`,
  SIMP_TAC[SVF_SLOPE_CARRIER; SVF_ICEPT; SVF_LEAD; SVF_NEXT; SVF_FGL]);;

(* ------------------------------------------------------------------------- *)
(* The cubic through the chord.                                              *)
(* ------------------------------------------------------------------------- *)

let SVF_SLOPE_T = prove
 (`!(R:B ring) l x1 w0.
        l IN ring_carrier R /\ x1 IN ring_carrier R /\ w0 IN ring_carrier R
        ==> ring_add R (ring_mul R l x1) (ring_sub R w0 (ring_mul R l x1)) =
            w0`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SVF_SLOPE_S = prove
 (`!(R:B ring) l x1 x2 w0 w1.
        l IN ring_carrier R /\ x1 IN ring_carrier R /\ x2 IN ring_carrier R /\
        w0 IN ring_carrier R /\ w1 IN ring_carrier R /\
        ring_mul R l (ring_sub R x1 x2) = ring_sub R w0 w1
        ==> ring_add R (ring_mul R l x2) (ring_sub R w0 (ring_mul R l x1)) =
            w1`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SVF_DIV_CANCEL = prove
 (`!(R:B ring) u x y.
        ring_unit R u /\ x IN ring_carrier R /\ y IN ring_carrier R
        ==> ring_mul R u (ring_sub R (ring_add R x (ring_div R y u)) x) = y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_MUL_RINV) THEN
  MP_TAC(ISPECL [`R:B ring`; `u:B`] RING_INV) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_inv R (u:B)`,`v:B`) THEN REPEAT STRIP_TAC THEN
  RING_TAC);;

let SVF_TS_CANCEL = prove
 (`!(k:A ring).
        integral_domain k
        ==> !y. y IN ring_carrier(powser_ring k (:num)) /\
                ring_mul (powser_ring k (:num)) y
                 (ring_sub (powser_ring k (:num)) (poly_var k 0)
                           (poly_var k 1)) =
                ring_0 (powser_ring k (:num))
                ==> y = ring_0 (powser_ring k (:num))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`powser_ring (k:A ring) (:num)`; `y:(num->num)->A`;
     `ring_sub (powser_ring (k:A ring) (:num)) (poly_var k 0) (poly_var k 1)`]
     INTEGRAL_DOMAIN_MUL_EQ_0) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_POWSER_RING; RING_SUB; POWSER_VAR_UNIV] THEN
  MATCH_MP_TAC(TAUT `~q ==> p \/ q ==> p`) THEN
  SIMP_TAC[RING_SUB_EQ_0; POWSER_VAR_UNIV] THEN
  DISCH_THEN(MP_TAC o C AP_THM `monomial_var 0:num->num`) THEN
  REWRITE_TAC[poly_var; MONOMIAL_VAR_EQ; ARITH_EQ] THEN
  ASM_MESON_TAC[integral_domain]);;

let EC_FGL_CUBIC = prove
 (`!(k:A ring) a b c Z.
        integral_domain k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        Z IN ring_carrier(powser_ring k (:num))
        ==> poly_sub k
             (ec_tsform (powser_ring k (:num)) (poly_const k a)
                (poly_const k b) (poly_const k c) Z
                (poly_add k (poly_mul k (ec_fgl_slope k a b c) Z)
                            (ec_fgl_icept k a b c)))
             (poly_add k (poly_mul k (ec_fgl_slope k a b c) Z)
                         (ec_fgl_icept k a b c)) =
            poly_mul k (ec_fgl_lead k a b c)
             (poly_mul k (poly_sub k Z (poly_var k 0))
               (poly_mul k (poly_sub k Z (poly_var k 1))
                           (poly_add k Z (ec_fgl k a b c))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k`
  MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC(MATCH_MP SVF_ATOMS th) THEN
    STRIP_ASSUME_TAC(MATCH_MP SVF_ICEPT th) THEN
    STRIP_ASSUME_TAC(MATCH_MP SVF_LEAD th) THEN
    STRIP_ASSUME_TAC(MATCH_MP SVF_NEXT th) THEN
    STRIP_ASSUME_TAC(MATCH_MP SVF_FGL th) THEN
    ASSUME_TAC(REWRITE_RULE[POWSER_CLAUSES]
                (MATCH_MP EC_FGL_SLOPE_DIFF th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `0`] SVF_W0) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `1`] SVF_W0) THEN
  ASM_REWRITE_TAC[IN_INSERT] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[POWSER_CLAUSES] THEN
  MATCH_MP_TAC SVF_CUBIC_ALG THEN
  EXISTS_TAC `ec_fgl_next (k:A ring) a b c` THEN
  ASM_SIMP_TAC[SVF_R01_R] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ec_fgl_lead];
    REWRITE_TAC[ec_fgl_next; RING_OF_NUM_POWSER_RING; POWSER_RING_CLAUSES] THEN
    ASM_SIMP_TAC[POLY_CONST_MUL; RING_OF_NUM];
    REWRITE_TAC[ec_fgl] THEN MATCH_MP_TAC SVF_DIV_CANCEL THEN
    ASM_SIMP_TAC[SVF_R01_R; RING_ADD];
    REWRITE_TAC[ec_fgl_icept] THEN
    ASM_SIMP_TAC[SVF_SLOPE_T; SVF_R01_R; POWSER_VAR_UNIV] THEN
    MATCH_MP_TAC SVW_WSER_COMPOSE_EQ THEN
    ASM_REWRITE_TAC[POWSER_VAR_UNIV; POLY_VAR_MONOMIAL_1];
    REWRITE_TAC[ec_fgl_icept] THEN
    MP_TAC(ISPECL
     [`powser_ring (k:A ring) (:num)`; `ec_fgl_slope (k:A ring) a b c`;
      `poly_var (k:A ring) 0:(num->num)->A`;
      `poly_var (k:A ring) 1:(num->num)->A`;
      `powser_compose k (ec_wser (k:A ring) a b c) (poly_var k 0)`;
      `powser_compose k (ec_wser (k:A ring) a b c) (poly_var k 1)`]
     SVF_SLOPE_S) THEN
    ASM_SIMP_TAC[SVF_R01_R; POWSER_VAR_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC SVW_WSER_COMPOSE_EQ THEN
    ASM_REWRITE_TAC[POWSER_VAR_UNIV; POLY_VAR_MONOMIAL_1];
    MATCH_MP_TAC SVF_TS_CANCEL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Setting one variable to zero.                                             *)
(* ------------------------------------------------------------------------- *)

let SVF_ZV_W = prove
 (`!(k:A ring) a b c (u:V) v.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> powser_zero_var k v
             (powser_compose k (ec_wser k a b c) (poly_var k u)) =
            if u = v then poly_0 k
            else powser_compose k (ec_wser k a b c) (poly_var k u)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SVF_COMPOSE_VAR; SVF_WSER_POWERSERIES] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[powser_zero_var; FUN_EQ_THM; POLY_0] THEN
  X_GEN_TAC `m:V->num` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [COND_CASES_TAC THEN ASM_SIMP_TAC[EC_WSER_LOW];
    SUBGOAL_THEN `~(!i. ~(i = u) ==> (m:V->num) i = 0)`
     (fun th -> REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[]]);;

let SVF_HOM_SLOPE = prove
 (`!R1 R2 (h:B->C) l t s w0 w1.
        ring_homomorphism(R1,R2) h /\
        l IN ring_carrier R1 /\ t IN ring_carrier R1 /\ s IN ring_carrier R1 /\
        w0 IN ring_carrier R1 /\ w1 IN ring_carrier R1 /\
        h s = ring_0 R2 /\ h w1 = ring_0 R2 /\
        ring_mul R1 l (ring_sub R1 t s) = ring_sub R1 w0 w1
        ==> h w0 = ring_mul R2 (h l) (h t)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(h:B->C) l IN ring_carrier R2 /\ h t IN ring_carrier R2 /\
    h w0 IN ring_carrier R2`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `R1:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `h:B->C` o check
   (fun th -> is_eq(concl th) &&
              can (term_match [] `ring_mul R l (ring_sub R t s):B`)
                  (lhs(concl th)))) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[RING_HOMOMORPHISM_IMAGE_RULE th
                 `ring_mul R1 l (ring_sub R1 t s):B`;
                RING_HOMOMORPHISM_IMAGE_RULE th `ring_sub R1 w0 w1:B`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `ring_0 (R2:C ring)`))) THEN
  RING_TAC);;

let EC_FGL_ZERO_VAR = prove
 (`!(k:A ring) a b c.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> powser_zero_var k 0 (ec_fgl k a b c) = poly_var k 1 /\
            powser_zero_var k 1 (ec_fgl k a b c) = poly_var k 0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SVF_ATOMS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SVF_LEAD) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[POWSER_CLAUSES] o
              MATCH_MP EC_FGL_SLOPE_DIFF) THEN
  SUBGOAL_THEN
   `ring_add (powser_ring k (:num)) (poly_const k a)
     (ring_add (powser_ring k (:num))
       (ring_mul (powser_ring k (:num))
         (poly_const k (ring_mul k (ring_of_num k 2) b))
         (ec_fgl_slope k a b c))
       (ring_mul (powser_ring k (:num))
         (poly_const k (ring_mul k (ring_of_num k 3) c))
         (ring_pow (powser_ring k (:num)) (ec_fgl_slope k a b c) 2))) IN
    ring_carrier(powser_ring (k:A ring) (:num))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SVF_R01_R THEN SVF_SUBRING_TAC; ALL_TAC] THEN
  REWRITE_TAC[ec_fgl; ec_fgl_next; ec_fgl_icept; ring_div] THEN
  CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand)
      (ISPECL [`powser_ring (k:A ring) (:num)`;
               `powser_ring (k:A ring) (:num)`;
               `powser_zero_var (k:A ring) 0`] SVF_HOM_FGL) o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SVF_R01_R; POWSER_ZERO_VAR_HOMOMORPHISM; RING_INV] THEN
      ASM_SIMP_TAC[SVF_ZV_W; POWSER_ZERO_VAR_VAR] THEN
      REWRITE_TAC[POWSER_CLAUSES] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_MUL_RZERO THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `powser_ring (k:A ring) (:num)` THEN
      ASM_SIMP_TAC[SVF_R01_R; POWSER_ZERO_VAR_HOMOMORPHISM];
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[POWSER_ZERO_VAR_VAR; ARITH_EQ; POWSER_CLAUSES] THEN
      SIMP_TAC[RING_ADD_LZERO; POWSER_VAR_UNIV]];
    W(MP_TAC o PART_MATCH (lhand o rand)
      (ISPECL [`powser_ring (k:A ring) (:num)`;
               `powser_ring (k:A ring) (:num)`;
               `powser_zero_var (k:A ring) 1`] SVF_HOM_FGL) o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SVF_R01_R; POWSER_ZERO_VAR_HOMOMORPHISM; RING_INV] THEN
      MATCH_MP_TAC(ISPECL
       [`powser_ring (k:A ring) (:num)`; `powser_ring (k:A ring) (:num)`;
        `powser_zero_var (k:A ring) 1`; `ec_fgl_slope (k:A ring) a b c`;
        `poly_var (k:A ring) 0:(num->num)->A`;
        `poly_var (k:A ring) 1:(num->num)->A`;
        `powser_compose k (ec_wser (k:A ring) a b c) (poly_var k 0)`;
        `powser_compose k (ec_wser (k:A ring) a b c) (poly_var k 1)`]
       SVF_HOM_SLOPE) THEN
      ASM_SIMP_TAC[SVF_R01_R; POWSER_ZERO_VAR_HOMOMORPHISM; SVF_ZV_W;
                   POWSER_ZERO_VAR_VAR; POWSER_VAR_UNIV] THEN
      REWRITE_TAC[POWSER_CLAUSES];
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[POWSER_ZERO_VAR_VAR; ARITH_EQ; POWSER_CLAUSES] THEN
      SIMP_TAC[RING_ADD_RZERO; POWSER_VAR_UNIV]]]);;

(* ------------------------------------------------------------------------- *)
(* F = T + S + (terms of degree >= 3).                                       *)
(* ------------------------------------------------------------------------- *)

let SVF_DEG01 = prove
 (`!m:num->num.
        (!i. ~(i = 0) /\ ~(i = 1) ==> m i = 0)
        ==> monomial_deg m = m 0 + m 1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MONOMIAL_DEG] THEN
  SUBGOAL_THEN `nsum (:num) m = nsum {0,1} m` SUBST1_TAC THENL
   [MATCH_MP_TAC NSUM_SUPERSET THEN
    REWRITE_TAC[SUBSET_UNIV; IN_UNIV; IN_INSERT; NOT_IN_EMPTY] THEN
    ASM_MESON_TAC[];
    SIMP_TAC[NSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
             NOT_IN_EMPTY; ARITH_EQ] THEN
    ARITH_TAC]);;

let SVF_WSER_LOW2 = prove
 (`!(k:A ring) a b c j.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        j <= 2
        ==> coeff j (ec_wser k a b c) = ring_0 k`,
  REWRITE_TAC[ARITH_RULE `j <= 2 <=> j = 0 \/ j = 1 \/ j = 2`] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[EC_WSER_LOW]);;

let SVF_ICEPT_LOW = prove
 (`!(k:A ring) a b c m.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        monomial_deg m <= 2
        ==> ec_fgl_icept k a b c m = ring_0 k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_powerseries k (ec_fgl_slope k a b c:(num->num)->A)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_POWERSERIES] THEN MATCH_MP_TAC SVF_R01_R THEN
    ASM_SIMP_TAC[SVF_SLOPE_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[ec_fgl_icept; POWSER_RING_CLAUSES] THEN
  ASM_SIMP_TAC[POWSER_MUL_VAR; SVF_COMPOSE_VAR; SVF_WSER_POWERSERIES] THEN
  REWRITE_TAC[poly_sub; ec_fgl_slope; MONOMIAL_VAR_DIVIDES; SVF_VARS01;
              SVF_SINGLE01] THEN
  REWRITE_TAC[monomial_div; monomial_var; monomial_vars; IN_ELIM_THM] THEN
  SIMP_TAC[SUB_0; ARITH_EQ] THEN
  ASM_CASES_TAC `!i. ~(i = 0) /\ ~(i = 1) ==> (m:num->num) i = 0` THEN
  ASM_REWRITE_TAC[COND_ID] THENL
   [ALL_TAC; SIMP_TAC[RING_SUB_REFL; RING_0]] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SVF_DEG01) THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  SUBGOAL_THEN `(m:num->num) 0 <= 2` ASSUME_TAC THENL
   [UNDISCH_TAC `(m:num->num) 0 + m 1 <= 2` THEN ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `(m:num->num) 0 = 0` THEN
  ASM_CASES_TAC `(m:num->num) 1 = 0` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ADD_CLAUSES; ARITH_RULE `~(x = 0) ==> x - 1 + y + 1 = x + y`;
               ARITH_RULE `~(y = 0) ==> y - 1 + 1 = y`] THEN
  ASM_SIMP_TAC[SVF_WSER_LOW2; ARITH_RULE `0 <= 2`; RING_SUB_REFL; RING_0]);;

let EC_FGL_LOW = prove
 (`!(k:A ring) a b c.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> powser_trunc k 2 (ec_fgl k a b c) =
            poly_add k (poly_var k 0) (poly_var k 1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SVF_ATOMS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SVF_ICEPT) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SVF_LEAD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SVF_NEXT) THEN
  SUBGOAL_THEN
   `!m. monomial_deg m <= 2 ==> ec_fgl_next (k:A ring) a b c m = ring_0 k`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_fgl_next] THEN MATCH_MP_TAC SVF_LOW_MUL THEN
    ASM_SIMP_TAC[SVF_R01_R; SVF_ICEPT_LOW] THEN
    MATCH_MP_TAC SVF_R01_R THEN SVF_SUBRING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `powser_trunc k 2
     (ring_mul (powser_ring k (:num)) (ec_fgl_next k a b c)
       (ring_inv (powser_ring k (:num)) (ec_fgl_lead k a b c))) =
    poly_0 (k:A ring)`
  MP_TAC THENL
   [REWRITE_TAC[powser_trunc; POLY_0; FUN_EQ_THM] THEN
    X_GEN_TAC `m:num->num` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `2`; `ec_fgl_next (k:A ring) a b c`;
                   `ring_inv (powser_ring (k:A ring) (:num))
                             (ec_fgl_lead k a b c)`] SVF_LOW_MUL) THEN
    ASM_SIMP_TAC[SVF_R01_R; RING_INV];
    ALL_TAC] THEN
  REWRITE_TAC[ec_fgl; ring_div; POWSER_RING_CLAUSES] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[POWSER_TRUNC_ADD] THEN
  SIMP_TAC[SVF_TRUNC_VAR; ARITH_RULE `1 <= 2`] THEN
  MATCH_MP_TAC POLY_ADD_RZERO THEN
  SIMP_TAC[RING_POWERSERIES_ADD; RING_POWERSERIES_VAR]);;

(* ------------------------------------------------------------------------- *)
(* The third point of the chord lies on the curve.                           *)
(* ------------------------------------------------------------------------- *)

let SVF_SUB_EQ_0_IMP = prove
 (`!(R:B ring) x y.
        x IN ring_carrier R /\ y IN ring_carrier R /\
        ring_sub R x y = ring_0 R
        ==> x = y`,
  MESON_TAC[RING_SUB_EQ_0]);;

let EC_FGL_THIRD = prove
 (`!(k:A ring) a b c.
        integral_domain k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> poly_add k (poly_mul k (ec_fgl_slope k a b c)
                                   (poly_neg k (ec_fgl k a b c)))
                       (ec_fgl_icept k a b c) =
            powser_compose k (ec_wser k a b c) (poly_neg k (ec_fgl k a b c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k`
  MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC(MATCH_MP SVF_ATOMS th) THEN
    STRIP_ASSUME_TAC(MATCH_MP SVF_ICEPT th) THEN
    STRIP_ASSUME_TAC(MATCH_MP SVF_LEAD th) THEN
    STRIP_ASSUME_TAC(MATCH_MP SVF_FGL th) THEN
    ASSUME_TAC(MATCH_MP SVF_SLOPE_1 th)) THEN
  SUBGOAL_THEN
   `ring_powerseries k (ec_fgl k a b c) /\
    ring_powerseries k (ec_fgl_lead k a b c) /\
    ring_powerseries k (ec_fgl_slope k a b c) /\
    ring_powerseries k (ec_fgl_icept (k:A ring) a b c)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POWERSERIES; SVF_R01_R]; ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_neg k (ec_fgl k a b c) IN ring_carrier(powser_ring (k:A ring) (:num))`
  ASSUME_TAC THENL
   [REWRITE_TAC[POWSER_CLAUSES] THEN MATCH_MP_TAC RING_NEG THEN
    ASM_SIMP_TAC[SVF_R01_R];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_add k (poly_mul k (ec_fgl_slope k a b c)
                           (poly_neg k (ec_fgl k a b c)))
               (ec_fgl_icept k a b c) IN
    ring_carrier(powser_ring (k:A ring) (:num))`
  ASSUME_TAC THENL
   [REWRITE_TAC[POWSER_CLAUSES] THEN
    REPEAT((MATCH_MP_TAC RING_ADD ORELSE MATCH_MP_TAC RING_MUL ORELSE
            MATCH_MP_TAC RING_NEG) THEN TRY CONJ_TAC) THEN
    ASM_SIMP_TAC[SVF_R01_R];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_neg k (ec_fgl k a b c) monomial_1 = ring_0 (k:A ring)`
  ASSUME_TAC THENL
   [REWRITE_TAC[poly_neg] THEN ASM_REWRITE_TAC[RING_NEG_0]; ALL_TAC] THEN
  MATCH_MP_TAC EC_WSER_UNIQUE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[poly_add] THEN
    ASM_SIMP_TAC[POWSER_MUL_MONOMIAL_1; RING_POWERSERIES_NEG] THEN
    SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`;
                 `poly_neg k (ec_fgl (k:A ring) a b c)`] EC_FGL_CUBIC) THEN
  ASM_SIMP_TAC[POLY_ADD_LNEG; POWSER_MUL_0; RING_POWERSERIES_SUB;
               RING_POWERSERIES_VAR; RING_POWERSERIES_NEG;
               RING_POWERSERIES_MUL] THEN
  DISCH_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC SVF_SUB_EQ_0_IMP THEN
  EXISTS_TAC `powser_ring (k:A ring) (:num)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SVW_TSFORM_IN_CARRIER THEN ASM_SIMP_TAC[POWSER_CONST];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[POWSER_RING_CLAUSES]]);;

(* ------------------------------------------------------------------------- *)
(* Integrality: coefficients in any subring containing a, b, c.              *)
(* ------------------------------------------------------------------------- *)

let EC_FGL_INTEGRAL = prove
 (`!(k:A ring) a b c S m.
        S subring_of k /\ a IN S /\ b IN S /\ c IN S
        ==> ec_fgl_slope k a b c m IN S /\ ec_fgl_icept k a b c m IN S /\
            ec_fgl_lead k a b c m IN S /\ ec_fgl_next k a b c m IN S /\
            ring_inv (powser_ring k (:num)) (ec_fgl_lead k a b c) m IN S /\
            ec_fgl k a b c m IN S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k`
  MP_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[subring_of]) THEN
    REWRITE_TAC[SUBSET] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC(MATCH_MP SVF_ATOMS th) THEN
    STRIP_ASSUME_TAC(MATCH_MP SVF_LEAD th) THEN
    STRIP_ASSUME_TAC th) THEN
  ABBREV_TAC
   `H = ring_carrier(powser_ring (k:A ring) (:num)) INTER
        {p:(num->num)->A | !m. p m IN S}` THEN
  SUBGOAL_THEN `H subring_of powser_ring (k:A ring) (:num)` ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN MATCH_MP_TAC SUBRING_POWSER_INTO_SUBRING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p:(num->num)->A.
        p IN H <=> p IN ring_carrier(powser_ring k (:num)) /\ !m. p m IN S`
  (LABEL_TAC "H") THENL
   [EXPAND_TAC "H" THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_var k 0 IN H /\ poly_var k 1 IN H /\
    poly_const k a IN H /\ poly_const k b IN H /\ poly_const k c IN H /\
    poly_const k (ring_mul k (ring_of_num k 2) b) IN H /\
    poly_const k (ring_mul k (ring_of_num k 3) c) IN H /\
    ec_fgl_slope k a b c IN H /\
    powser_compose k (ec_wser k a b c) (poly_var k 0) IN
    (H:((num->num)->A)->bool)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "H" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[SVF_R01_R; POWSER_VAR_UNIV; POWSER_CONST; RING_MUL;
                 RING_OF_NUM] THEN
    ASM_SIMP_TAC[SVF_COMPOSE_VAR; SVF_WSER_POWERSERIES] THEN
    REWRITE_TAC[poly_var; poly_const; ec_fgl_slope; COEFF] THEN
    REPEAT CONJ_TAC THEN GEN_TAC THEN
    REPEAT COND_CASES_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1; IN_SUBRING_MUL; IN_SUBRING_NUM;
                 EC_WSER_INTEGRAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_fgl_icept (k:A ring) a b c IN H` ASSUME_TAC THENL
   [REWRITE_TAC[ec_fgl_icept] THEN SVF_SUBRING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ec_fgl_lead (k:A ring) a b c IN H` ASSUME_TAC THENL
   [REWRITE_TAC[ec_fgl_lead] THEN SVF_SUBRING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ec_fgl_next (k:A ring) a b c IN H` ASSUME_TAC THENL
   [REWRITE_TAC[ec_fgl_next] THEN SVF_SUBRING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv (powser_ring k (:num)) (ec_fgl_lead (k:A ring) a b c) IN H`
  ASSUME_TAC THENL
   [USE_THEN "H" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[RING_INV; SVF_R01_R] THEN
    MATCH_MP_TAC SVF_INV_SUBRING THEN ASM_SIMP_TAC[SVF_R01_R] THEN
    USE_THEN "H" (MP_TAC o SPEC `ec_fgl_lead (k:A ring) a b c`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_fgl (k:A ring) a b c IN H` ASSUME_TAC THENL
   [REWRITE_TAC[ec_fgl; ring_div] THEN SVF_SUBRING_TAC; ALL_TAC] THEN
  REMOVE_THEN "H" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The invariant differential and the formal logarithm.                      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The invariant differential and the logarithm.                            *)
(* ------------------------------------------------------------------------- *)

let SVL_FUN_COEFF = prove
 (`!(p:(1->num)->A) m. p m = coeff (m one) p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[COEFF] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_ONE_THM]);;

let SVL_FDIFF_DENOM = prove
 (`!(k:A ring) a b c w.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        w IN ring_carrier(powser_ring k (:1))
        ==> !d. d = ring_sub (powser_ring k (:1)) (ring_1 (powser_ring k (:1)))
                     (ring_add (powser_ring k (:1))
                       (ring_mul (powser_ring k (:1)) (poly_const k a)
                         (ring_pow (powser_ring k (:1)) (poly_var k one) 2))
                       (ring_add (powser_ring k (:1))
                         (ring_mul (powser_ring k (:1))
                           (poly_const k (ring_mul k (ring_of_num k 2) b))
                           (ring_mul (powser_ring k (:1)) (poly_var k one) w))
                         (ring_mul (powser_ring k (:1))
                           (poly_const k (ring_mul k (ring_of_num k 3) c))
                           (ring_pow (powser_ring k (:1)) w 2))))
                ==> d IN ring_carrier(powser_ring k (:1)) /\
                    !j. coeff j d =
                        ring_sub k (if j = 0 then ring_1 k else ring_0 k)
                         (ring_add k
                           (ring_mul k a
                             (if j = 2 then ring_1 k else ring_0 k))
                           (ring_add k
                             (ring_mul k (ring_mul k (ring_of_num k 2) b)
                               (if j = 0 then ring_0 k
                                else coeff (j - 1) w))
                             (ring_mul k (ring_mul k (ring_of_num k 3) c)
                               (ring_sum k (0..j)
                                 (\i. ring_mul k (coeff i w)
                                                 (coeff (j - i) w))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `d:(1->num)->A` THEN
  DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN `!x:A. x IN ring_carrier k
                  ==> poly_const k x IN ring_carrier(powser_ring k (:1))`
    ASSUME_TAC THENL [SIMP_TAC[POWSER_CONST]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `one`]
      (INST_TYPE [`:1`,`:V`] POWSER_VAR_UNIV)) THEN
    DISCH_TAC THEN
    REPEAT(FIRST [MATCH_MP_TAC RING_SUB; MATCH_MP_TAC RING_ADD;
                  MATCH_MP_TAC RING_MUL; MATCH_MP_TAC RING_POW; CONJ_TAC]) THEN
    TRY(FIRST_ASSUM MATCH_MP_TAC) THEN
    ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; RING_1];
    X_GEN_TAC `j:num` THEN
    SUBGOAL_THEN `ring_pow (powser_ring k (:1)) w 2 =
                  poly_mul k w (w:(1->num)->A)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_POW_2] THEN REWRITE_TAC[POWSER_RING_CLAUSES];
      ALL_TAC] THEN
    REWRITE_TAC[POWSER_RING_CLAUSES] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM RING_POWERSERIES]) THEN
    ASM_SIMP_TAC[COEFF_POLY_SUB; COEFF_POLY_ADD; COEFF_POLY_1;
      COEFF_POLY_LMUL; RING_MUL; RING_OF_NUM; RING_POWERSERIES_POW;
      RING_POWERSERIES_VAR; RING_POWERSERIES_MUL; COEFF_POLY_VARPOW;
      COEFF_POLY_VAR_MUL; COEFF_POLY_MUL]]);;

let SVL_FDIFF_DENOM_PROPS = prove
 (`!(k:A ring) a b c.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> ?d. d = ring_sub (powser_ring k (:1)) (ring_1 (powser_ring k (:1)))
                     (ring_add (powser_ring k (:1))
                       (ring_mul (powser_ring k (:1)) (poly_const k a)
                         (ring_pow (powser_ring k (:1)) (poly_var k one) 2))
                       (ring_add (powser_ring k (:1))
                         (ring_mul (powser_ring k (:1))
                           (poly_const k (ring_mul k (ring_of_num k 2) b))
                           (ring_mul (powser_ring k (:1)) (poly_var k one)
                             (ec_wser k a b c)))
                         (ring_mul (powser_ring k (:1))
                           (poly_const k (ring_mul k (ring_of_num k 3) c))
                           (ring_pow (powser_ring k (:1))
                             (ec_wser k a b c) 2)))) /\
                ec_fdiff k a b c = ring_inv (powser_ring k (:1)) d /\
                d IN ring_carrier(powser_ring k (:1)) /\
                coeff 0 d = ring_1 k /\
                (!j. ODD j ==> coeff j d = ring_0 k) /\
                (!S. S subring_of k /\ a IN S /\ b IN S /\ c IN S
                     ==> !j. coeff j d IN S)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[UNWIND_THM2] THEN
  REWRITE_TAC[ec_fdiff] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `ec_wser (k:A ring) a b c`]
    SVL_FDIFF_DENOM) THEN
  ASM_SIMP_TAC[EC_WSER_IN_CARRIER] THEN
  DISCH_THEN(MP_TAC o SPEC (rand(rhs(concl(SPEC_ALL ec_fdiff))))) THEN
  REWRITE_TAC[] THEN
  SPEC_TAC(rand(rhs(concl(SPEC_ALL ec_fdiff))), `d:(1->num)->A`) THEN
  X_GEN_TAC `d:(1->num)->A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_powerseries k (ec_wser k a b c) /\
    (!j. EVEN j ==> coeff j (ec_wser k a b c) = ring_0 k) /\
    (!S. S subring_of k /\ a IN S /\ b IN S /\ c IN S
         ==> !i. coeff i (ec_wser (k:A ring) a b c) IN S)`
  MP_TAC THENL
   [ASM_SIMP_TAC[EC_WSER_ODD; COEFF; EC_WSER_INTEGRAL; RING_POWERSERIES;
                 EC_WSER_IN_CARRIER];
    ALL_TAC] THEN
  SPEC_TAC(`ec_wser (k:A ring) a b c`, `w:(1->num)->A`) THEN
  X_GEN_TAC `w:(1->num)->A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (LABEL_TAC "ev") (LABEL_TAC "int"))) THEN
  SUBGOAL_THEN `coeff 0 w = ring_0 (k:A ring)` ASSUME_TAC THENL
   [REMOVE_THEN "ev" MATCH_MP_TAC THEN REWRITE_TAC[EVEN]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_CLAUSES_NUMSEG; SUB_0; RING_MUL_LZERO; RING_0;
                 ARITH_EQ; RING_MUL_RZERO; RING_MUL; RING_OF_NUM;
                 RING_ADD_RZERO; COND_ID; RING_SUB_RZERO; RING_1];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(j = 0) /\ ~(j = 2) /\ coeff (j - 1) w = ring_0 k /\
                  ring_sum k (0..j)
                   (\i. ring_mul k (coeff i w) (coeff (j - i) w)) =
                  ring_0 (k:A ring)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `ODD 0` THEN
        REWRITE_TAC[ARITH];
        DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `ODD 2` THEN
        REWRITE_TAC[ARITH];
        USE_THEN "ev" MATCH_MP_TAC THEN REWRITE_TAC[EVEN_SUB] THEN
        UNDISCH_TAC `ODD j` THEN REWRITE_TAC[GSYM NOT_EVEN] THEN
        REWRITE_TAC[ARITH] THEN MESON_TAC[];
        MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `i:num` THEN
        REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
        ASM_CASES_TAC `EVEN i` THEN
        ASM_SIMP_TAC[RING_MUL_LZERO; COEFF_IN_CARRIER] THEN
        SUBGOAL_THEN `coeff (j - i) w = ring_0 (k:A ring)` SUBST1_TAC THENL
         [USE_THEN "ev" MATCH_MP_TAC THEN REWRITE_TAC[EVEN_SUB] THEN
          UNDISCH_TAC `ODD j` THEN ASM_REWRITE_TAC[GSYM NOT_EVEN] THEN
          MESON_TAC[];
          ASM_SIMP_TAC[RING_MUL_RZERO; COEFF_IN_CARRIER]]];
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL; RING_OF_NUM; RING_ADD_RZERO;
                   RING_0; RING_SUB_REFL]];
    X_GEN_TAC `S:A->bool` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN
    REMOVE_THEN "int" (MP_TAC o SPEC `S:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REPEAT(FIRST [MATCH_MP_TAC IN_SUBRING_SUB; MATCH_MP_TAC IN_SUBRING_ADD;
                  MATCH_MP_TAC IN_SUBRING_MUL; MATCH_MP_TAC IN_SUBRING_SUM;
                  CONJ_TAC]) THEN
    ASM_SIMP_TAC[IN_SUBRING_NUM; IN_SUBRING_0; IN_SUBRING_1] THEN
    REPEAT COND_CASES_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1; IN_SUBRING_MUL]]);;

let EC_FDIFF_BASIC = prove
 (`!(k:A ring) a b c.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> ec_fdiff k a b c IN ring_carrier(powser_ring k (:1)) /\
            coeff 0 (ec_fdiff k a b c) = ring_1 k /\
            (!j. ODD j ==> coeff j (ec_fdiff k a b c) = ring_0 k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SVL_FDIFF_DENOM_PROPS) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(1->num)->A`
   (CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `d:(1->num)->A`] SVL_POWSER_INV_COEFF) THEN
  MP_TAC(ISPECL [`k:A ring`; `d:(1->num)->A`] SVL_POWSER_INV_EVEN) THEN
  ASM_SIMP_TAC[]);;

let EC_FDIFF_INTEGRAL = prove
 (`!(k:A ring) a b c S m.
        S subring_of k /\ a IN S /\ b IN S /\ c IN S
        ==> ec_fdiff k a b c m IN S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[SVL_FUN_COEFF] THEN
  SUBGOAL_THEN
   `a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier (k:A ring)`
  MP_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SVL_FDIFF_DENOM_PROPS) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(1->num)->A`
   (CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `d:(1->num)->A`; `S:A->bool`]
    SVL_POWSER_INV_SUBRING) THEN
  ASM_SIMP_TAC[]);;

let SVL_FLOG_COEFF = prove
 (`!(k:A ring) a b c j.
        coeff j (ec_flog k a b c) =
        if j = 0 then ring_0 k
        else ring_div k (coeff (j - 1) (ec_fdiff k a b c)) (ring_of_num k j)`,
  REWRITE_TAC[COEFF; ec_flog]);;

let EC_FLOG_BASIC = prove
 (`!(k:A ring) a b c.
        field k /\ ring_char k = 0 /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> ec_flog k a b c IN ring_carrier(powser_ring k (:1)) /\
            poly_deriv k (ec_flog k a b c) = ec_fdiff k a b c /\
            coeff 0 (ec_flog k a b c) = ring_0 k /\
            coeff 1 (ec_flog k a b c) = ring_1 k /\
            (!j. EVEN j ==> coeff j (ec_flog k a b c) = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_FDIFF_BASIC) THEN
  ASM_REWRITE_TAC[GSYM RING_POWERSERIES] THEN STRIP_TAC THEN
  REWRITE_TAC[RING_POWERSERIES_COEFF; SVL_FLOG_COEFF] THEN
  SUBGOAL_THEN `!n. ~(ring_of_num (k:A ring) (n + 1) = ring_0 k)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_0; RING_DIV; RING_OF_NUM; COEFF_IN_CARRIER];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM FUN_EQ_COEFF; COEFF_POLY_DERIV; SVL_FLOG_COEFF] THEN
    X_GEN_TAC `j:num` THEN REWRITE_TAC[ADD_EQ_0; ARITH_EQ; ADD_SUB] THEN
    MATCH_MP_TAC FIELD_DIV_LMUL THEN
    ASM_SIMP_TAC[RING_OF_NUM; COEFF_IN_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_EQ; SUB_REFL; RING_OF_NUM_1] THEN
  ASM_SIMP_TAC[RING_DIV_1; RING_1] THEN
  INDUCT_TAC THEN REWRITE_TAC[EVEN; NOT_SUC; SUC_SUB1; NOT_EVEN] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[ring_div] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_INV; RING_OF_NUM]);;

let EC_FLOG_INTEGRAL = prove
 (`!(k:A ring) a b c S N j.
        field k /\ ring_char k = 0 /\
        S subring_of k /\ a IN S /\ b IN S /\ c IN S /\
        (!i. 1 <= i /\ i <= N ==> ring_inv k (ring_of_num k i) IN S) /\
        j <= N
        ==> coeff j (ec_flog k a b c) IN S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SVL_FLOG_COEFF] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[IN_SUBRING_0] THEN
  REWRITE_TAC[ring_div] THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[COEFF] THEN MATCH_MP_TAC EC_FDIFF_INTEGRAL THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Abel's argument over a ring R with a derivation D.                       *)
(* ------------------------------------------------------------------------- *)

let SVL_DOMAIN_CANCEL = prove
 (`!(R:B ring) x y.
        integral_domain R /\ x IN ring_carrier R /\ y IN ring_carrier R /\
        ~(x = ring_0 R)
        ==> ring_mul R x y = ring_0 R ==> y = ring_0 R`,
  MESON_TAC[INTEGRAL_DOMAIN_MUL_EQ_0]);;

let SVL_ABEL_ALGEBRA = prove
 (`!(R:B ring) al t1 t2 fg dl dn df o1 o2 o3.
        integral_domain R /\
        al IN ring_carrier R /\ t1 IN ring_carrier R /\
        t2 IN ring_carrier R /\ fg IN ring_carrier R /\
        dl IN ring_carrier R /\ dn IN ring_carrier R /\
        df IN ring_carrier R /\ o1 IN ring_carrier R /\
        o2 IN ring_carrier R /\ o3 IN ring_carrier R /\
        ~(ring_sub R t1 t2 = ring_0 R) /\
        ~(ring_add R fg t2 = ring_0 R) /\
        ~(ring_add R t1 fg = ring_0 R) /\
        ~(al = ring_0 R) /\
        ring_add R (ring_mul R t1 dl) dn =
        ring_mul R o1
         (ring_mul R
           (ring_mul R al
             (ring_add R
               (ring_mul R (ring_sub R t1 t2) (ring_add R t1 fg))
               (ring_add R
                 (ring_mul R (ring_sub R t1 t1) (ring_add R t1 fg))
                 (ring_mul R (ring_sub R t1 t1) (ring_sub R t1 t2)))))
           (ring_1 R)) /\
        ring_add R (ring_mul R t2 dl) dn =
        ring_mul R o2
         (ring_mul R
           (ring_mul R al
             (ring_add R
               (ring_mul R (ring_sub R t2 t2) (ring_add R t2 fg))
               (ring_add R
                 (ring_mul R (ring_sub R t2 t1) (ring_add R t2 fg))
                 (ring_mul R (ring_sub R t2 t1) (ring_sub R t2 t2)))))
           (ring_0 R)) /\
        ring_add R (ring_mul R (ring_neg R fg) dl) dn =
        ring_mul R o3
         (ring_mul R
           (ring_mul R al
             (ring_add R
               (ring_mul R (ring_sub R (ring_neg R fg) t2)
                           (ring_add R (ring_neg R fg) fg))
               (ring_add R
                 (ring_mul R (ring_sub R (ring_neg R fg) t1)
                             (ring_add R (ring_neg R fg) fg))
                 (ring_mul R (ring_sub R (ring_neg R fg) t1)
                             (ring_sub R (ring_neg R fg) t2)))))
           (ring_neg R df))
        ==> ring_mul R o3 df = o1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_sub R dl (ring_mul R o1 (ring_mul R al (ring_add R t1 fg))) =
    ring_0 (R:B ring)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul R (ring_sub R t1 t2)
       (ring_sub R dl (ring_mul R o1 (ring_mul R al (ring_add R t1 fg)))) =
      ring_0 (R:B ring)`
    MP_TAC THENL
     [REPEAT(FIRST_X_ASSUM(MP_TAC o check
        (fun th -> is_eq(concl th) &&
                   (free_in `o1:B` (concl th) ||
                    free_in `o2:B` (concl th))))) THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      RING_TAC;
      MATCH_MP_TAC SVL_DOMAIN_CANCEL THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN RING_CARRIER_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub R dl (ring_mul R o3 (ring_mul R (ring_mul R al
       (ring_add R t1 fg)) df)) =
    ring_0 (R:B ring)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul R (ring_add R fg t2)
       (ring_sub R dl (ring_mul R o3 (ring_mul R (ring_mul R al
          (ring_add R t1 fg)) df))) =
      ring_0 (R:B ring)`
    MP_TAC THENL
     [REPEAT(FIRST_X_ASSUM(MP_TAC o check
        (fun th -> is_eq(concl th) &&
                   (free_in `o3:B` (concl th) ||
                    free_in `o2:B` (concl th))))) THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      RING_TAC;
      MATCH_MP_TAC SVL_DOMAIN_CANCEL THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN RING_CARRIER_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub R o1 (ring_mul R o3 df) = ring_0 (R:B ring)`
  MP_TAC THENL
   [SUBGOAL_THEN `~(ring_mul R al (ring_add R t1 fg) = ring_0 (R:B ring))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_ADD]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul R (ring_mul R al (ring_add R t1 fg))
                 (ring_sub R o1 (ring_mul R o3 df)) = ring_0 (R:B ring)`
    MP_TAC THENL
     [REPEAT(FIRST_X_ASSUM(MP_TAC o check
        (fun th -> is_eq(concl th) && free_in `dl:B` (concl th) &&
                   not(free_in `dn:B` (concl th))))) THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      RING_TAC;
      MATCH_MP_TAC SVL_DOMAIN_CANCEL THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN RING_CARRIER_TAC];
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_MUL] THEN MESON_TAC[]]);;

let SVL_RING_POW_3 = prove
 (`!(R:B ring) x. x IN ring_carrier R
                  ==> ring_pow R x 3 = ring_mul R x (ring_mul R x x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[num_CONV `3`; num_CONV `2`; num_CONV `1`; ring_pow] THEN
  ASM_SIMP_TAC[RING_MUL_RID]);;

let SVL_DERIV_TSFORM = prove
 (`!(R:B ring) D a b c t s.
        (!x y. x IN ring_carrier R /\ y IN ring_carrier R
               ==> D(ring_add R x y) = ring_add R (D x) (D y)) /\
        (!x y. x IN ring_carrier R /\ y IN ring_carrier R
               ==> D(ring_mul R x y) =
                   ring_add R (ring_mul R (D x) y) (ring_mul R x (D y))) /\
        (!x. x IN ring_carrier R ==> D x IN ring_carrier R) /\
        a IN ring_carrier R /\ b IN ring_carrier R /\ c IN ring_carrier R /\
        D a = ring_0 R /\ D b = ring_0 R /\ D c = ring_0 R /\
        t IN ring_carrier R /\ s IN ring_carrier R
        ==> D(ec_tsform R a b c t s) =
            ring_add R
             (ring_mul R
               (ring_add R
                 (ring_mul R (ring_of_num R 3) (ring_pow R t 2))
                 (ring_add R
                   (ring_mul R (ring_mul R (ring_of_num R 2) a)
                     (ring_mul R t s))
                   (ring_mul R b (ring_pow R s 2))))
               (D t))
             (ring_mul R
               (ring_add R (ring_mul R a (ring_pow R t 2))
                 (ring_add R
                   (ring_mul R (ring_mul R (ring_of_num R 2) b)
                     (ring_mul R t s))
                   (ring_mul R (ring_mul R (ring_of_num R 3) c)
                     (ring_pow R s 2))))
               (D s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ec_tsform; SVL_RING_POW_3; RING_POW_2] THEN
  SUBGOAL_THEN
   `ring_mul R t t IN ring_carrier R /\ ring_mul R s s IN ring_carrier R /\
    ring_mul R (ring_mul R t t) s IN ring_carrier R /\
    ring_mul R t (ring_mul R s s) IN ring_carrier R /\
    ring_mul R t (ring_mul R t t) IN ring_carrier R /\
    ring_mul R s (ring_mul R s s) IN ring_carrier R /\
    ring_mul R a (ring_mul R (ring_mul R t t) s) IN ring_carrier R /\
    ring_mul R b (ring_mul R t (ring_mul R s s)) IN ring_carrier R /\
    ring_mul R c (ring_mul R s (ring_mul R s s)) IN ring_carrier (R:B ring)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
  SUBGOAL_THEN `(D:B->B) t IN ring_carrier R /\ D s IN ring_carrier R`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

let SVL_LINE_CUBIC = prove
 (`!(R:B ring) a b c l n z.
        a IN ring_carrier R /\ b IN ring_carrier R /\ c IN ring_carrier R /\
        l IN ring_carrier R /\ n IN ring_carrier R /\ z IN ring_carrier R
        ==> ring_sub R
             (ec_tsform R a b c z (ring_add R (ring_mul R l z) n))
             (ring_add R (ring_mul R l z) n) =
            ring_add R
             (ring_mul R
               (ring_add R (ring_1 R)
                 (ring_add R (ring_mul R a l)
                   (ring_add R (ring_mul R b (ring_pow R l 2))
                     (ring_mul R c (ring_pow R l 3)))))
               (ring_pow R z 3))
             (ring_add R
               (ring_mul R
                 (ring_mul R n
                   (ring_add R a
                     (ring_add R
                       (ring_mul R (ring_mul R (ring_of_num R 2) b) l)
                       (ring_mul R (ring_mul R (ring_of_num R 3) c)
                         (ring_pow R l 2)))))
                 (ring_pow R z 2))
               (ring_add R
                 (ring_mul R
                   (ring_sub R
                     (ring_add R (ring_mul R b (ring_pow R n 2))
                       (ring_mul R (ring_of_num R 3)
                         (ring_mul R c (ring_mul R l (ring_pow R n 2)))))
                     l)
                   z)
                 (ring_sub R (ring_mul R c (ring_pow R n 3)) n)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_tsform] THEN RING_TAC);;

let SVL_LINE_DERIV = prove
 (`!(R:B ring) a b c l n z.
        a IN ring_carrier R /\ b IN ring_carrier R /\ c IN ring_carrier R /\
        l IN ring_carrier R /\ n IN ring_carrier R /\ z IN ring_carrier R
        ==> (ring_add R
              (ring_add R
                (ring_mul R (ring_of_num R 3) (ring_pow R z 2))
                (ring_add R
                  (ring_mul R (ring_mul R (ring_of_num R 2) a)
                    (ring_mul R z (ring_add R (ring_mul R l z) n)))
                  (ring_mul R b
                    (ring_pow R (ring_add R (ring_mul R l z) n) 2))))
              (ring_mul R l
                (ring_sub R
                  (ring_add R (ring_mul R a (ring_pow R z 2))
                    (ring_add R
                      (ring_mul R (ring_mul R (ring_of_num R 2) b)
                        (ring_mul R z (ring_add R (ring_mul R l z) n)))
                      (ring_mul R (ring_mul R (ring_of_num R 3) c)
                        (ring_pow R (ring_add R (ring_mul R l z) n) 2))))
                  (ring_1 R)))) =
            ring_add R
             (ring_mul R (ring_of_num R 3)
               (ring_mul R
                 (ring_add R (ring_1 R)
                   (ring_add R (ring_mul R a l)
                     (ring_add R (ring_mul R b (ring_pow R l 2))
                       (ring_mul R c (ring_pow R l 3)))))
                 (ring_pow R z 2)))
             (ring_add R
               (ring_mul R (ring_of_num R 2)
                 (ring_mul R
                   (ring_mul R n
                     (ring_add R a
                       (ring_add R
                         (ring_mul R (ring_mul R (ring_of_num R 2) b)
                           l)
                         (ring_mul R (ring_mul R (ring_of_num R 3) c)
                           (ring_pow R l 2)))))
                   z))
               (ring_sub R
                 (ring_add R (ring_mul R b (ring_pow R n 2))
                   (ring_mul R (ring_of_num R 3)
                     (ring_mul R c (ring_mul R l (ring_pow R n 2)))))
                 l))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SVL_CUBIC_DERIV = prove
 (`!(R:B ring) a b c l n al t1 t2 fg.
        a IN ring_carrier R /\ b IN ring_carrier R /\ c IN ring_carrier R /\
        l IN ring_carrier R /\ n IN ring_carrier R /\
        al IN ring_carrier R /\ t1 IN ring_carrier R /\
        t2 IN ring_carrier R /\ fg IN ring_carrier R /\
        al = (ring_add R (ring_1 R)
                (ring_add R (ring_mul R a l)
                  (ring_add R (ring_mul R b (ring_pow R l 2))
                    (ring_mul R c (ring_pow R l 3))))) /\
        ring_mul R al fg =
        ring_add R (ring_mul R al (ring_add R t1 t2))
         (ring_mul R n
           (ring_add R a
             (ring_add R
               (ring_mul R (ring_mul R (ring_of_num R 2) b) l)
               (ring_mul R (ring_mul R (ring_of_num R 3) c)
                 (ring_pow R l 2))))) /\
        (!z.
             z IN ring_carrier R
             ==> ring_sub R
                  (ec_tsform R a b c z (ring_add R (ring_mul R l z) n))
                  (ring_add R (ring_mul R l z) n) =
                 ring_mul R al
                  (ring_mul R (ring_sub R z t1)
                    (ring_mul R (ring_sub R z t2) (ring_add R z fg))))
        ==> !z. z IN ring_carrier R
                ==> (ring_add R
                      (ring_add R
                        (ring_mul R (ring_of_num R 3) (ring_pow R z 2))
                        (ring_add R
                          (ring_mul R (ring_mul R (ring_of_num R 2) a)
                            (ring_mul R z
                              (ring_add R (ring_mul R l z) n)))
                          (ring_mul R b
                            (ring_pow R
                              (ring_add R (ring_mul R l z) n)
                              2))))
                      (ring_mul R l
                        (ring_sub R
                          (ring_add R (ring_mul R a (ring_pow R z 2))
                            (ring_add R
                              (ring_mul R
                                (ring_mul R (ring_of_num R 2) b)
                                (ring_mul R z
                                  (ring_add R (ring_mul R l z) n)))
                              (ring_mul R
                                (ring_mul R (ring_of_num R 3) c)
                                (ring_pow R
                                  (ring_add R (ring_mul R l z) n)
                                  2))))
                          (ring_1 R)))) =
                    ring_mul R al
                     (ring_add R
                       (ring_mul R (ring_sub R z t2) (ring_add R z fg))
                       (ring_add R
                         (ring_mul R (ring_sub R z t1)
                           (ring_add R z fg))
                         (ring_mul R (ring_sub R z t1)
                           (ring_sub R z t2))))`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 9 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
    (fun th -> MP_TAC(SPEC `ring_0 (R:B ring)` th) THEN
               MP_TAC(SPEC `ring_1 (R:B ring)` th))) THEN
  ASM_SIMP_TAC[RING_0; RING_1; SVL_LINE_CUBIC] THEN
  REPEAT DISCH_TAC THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SVL_LINE_DERIV] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN
                       (mk_icomb(mk_icomb(`(IN):B->(B->bool)->bool`, t),
                                 `ring_carrier (R:B ring)`))
                       MP_TAC THENL [RING_CARRIER_TAC; ALL_TAC])
   [`(ring_mul R n
       (ring_add R a
         (ring_add R (ring_mul R (ring_mul R (ring_of_num R 2) b) l)
           (ring_mul R (ring_mul R (ring_of_num R 3) c)
             (ring_pow R l 2))))):B`;
    `(ring_sub R
       (ring_add R (ring_mul R b (ring_pow R n 2))
         (ring_mul R (ring_of_num R 3)
           (ring_mul R c (ring_mul R l (ring_pow R n 2)))))
       l):B`;
    `(ring_sub R (ring_mul R c (ring_pow R n 3)) n):B`] THEN
  SPEC_TAC(`(ring_mul R n
                (ring_add R a
                  (ring_add R
                    (ring_mul R (ring_mul R (ring_of_num R 2) b) l)
                    (ring_mul R (ring_mul R (ring_of_num R 3) c)
                      (ring_pow R l 2))))):B`, `bb:B`) THEN
  SPEC_TAC(`(ring_sub R
                (ring_add R (ring_mul R b (ring_pow R n 2))
                  (ring_mul R (ring_of_num R 3)
                    (ring_mul R c (ring_mul R l (ring_pow R n 2)))))
                l):B`, `cc:B`) THEN
  SPEC_TAC(`(ring_sub R (ring_mul R c (ring_pow R n 3)) n):B`, `dd:B`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN RING_TAC);;

let SVL_OMEGA_SOLVE = prove
 (`!(R:B ring) p fs x dz om.
        p IN ring_carrier R /\ fs IN ring_carrier R /\
        x IN ring_carrier R /\ dz IN ring_carrier R /\
        om IN ring_carrier R /\
        ring_add R (ring_mul R p dz)
                   (ring_mul R (ring_sub R fs (ring_1 R)) x) = ring_0 R /\
        ring_mul R om (ring_sub R (ring_1 R) fs) = ring_1 R
        ==> x = ring_mul R om (ring_mul R p dz)`,
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

let SVL_ROOT_OMEGA = prove
 (`!(R:B ring) D a b c l n al t1 t2 fg z om.
        (!x y. x IN ring_carrier R /\ y IN ring_carrier R
               ==> D(ring_add R x y) = ring_add R (D x) (D y)) /\
        (!x y. x IN ring_carrier R /\ y IN ring_carrier R
               ==> D(ring_mul R x y) =
                   ring_add R (ring_mul R (D x) y) (ring_mul R x (D y))) /\
        (!x. x IN ring_carrier R ==> D x IN ring_carrier R) /\
        a IN ring_carrier R /\ b IN ring_carrier R /\ c IN ring_carrier R /\
        D a = ring_0 R /\ D b = ring_0 R /\ D c = ring_0 R /\
        l IN ring_carrier R /\ n IN ring_carrier R /\
        al IN ring_carrier R /\ t1 IN ring_carrier R /\
        t2 IN ring_carrier R /\ fg IN ring_carrier R /\
        z IN ring_carrier R /\ om IN ring_carrier R /\
        al = (ring_add R (ring_1 R)
                (ring_add R (ring_mul R a l)
                  (ring_add R (ring_mul R b (ring_pow R l 2))
                    (ring_mul R c (ring_pow R l 3))))) /\
        ring_mul R al fg =
        ring_add R (ring_mul R al (ring_add R t1 t2))
         (ring_mul R n
           (ring_add R a
             (ring_add R
               (ring_mul R (ring_mul R (ring_of_num R 2) b) l)
               (ring_mul R (ring_mul R (ring_of_num R 3) c)
                 (ring_pow R l 2))))) /\
        (!z.
             z IN ring_carrier R
             ==> ring_sub R
                  (ec_tsform R a b c z (ring_add R (ring_mul R l z) n))
                  (ring_add R (ring_mul R l z) n) =
                 ring_mul R al
                  (ring_mul R (ring_sub R z t1)
                    (ring_mul R (ring_sub R z t2) (ring_add R z fg)))) /\
        ec_tsform R a b c z (ring_add R (ring_mul R l z) n) =
        (ring_add R (ring_mul R l z) n) /\
        ring_mul R om
         (ring_sub R (ring_1 R)
           (ring_add R (ring_mul R a (ring_pow R z 2))
             (ring_add R
               (ring_mul R (ring_mul R (ring_of_num R 2) b)
                 (ring_mul R z (ring_add R (ring_mul R l z) n)))
               (ring_mul R (ring_mul R (ring_of_num R 3) c)
                 (ring_pow R (ring_add R (ring_mul R l z) n) 2))))) =
        ring_1 R
        ==> ring_add R (ring_mul R z (D l)) (D n) =
            ring_mul R om (ring_mul R (ring_mul R al
              (ring_add R
                (ring_mul R (ring_sub R z t2) (ring_add R z fg))
                (ring_add R
                  (ring_mul R (ring_sub R z t1) (ring_add R z fg))
                  (ring_mul R (ring_sub R z t1) (ring_sub R z t2))))) (D z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `a:B`; `b:B`; `c:B`; `l:B`; `n:B`; `al:B`;
                 `t1:B`; `t2:B`; `fg:B`] SVL_CUBIC_DERIV) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `z:B`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check
   (fun th -> let c = concl th in
              is_forall c && free_in `fg:B` c ||
              is_eq c && (lhs c = `al:B` || lhs c = `ring_mul R al (fg:B)`))))
  THEN
  MP_TAC(ISPECL [`R:B ring`; `D:B->B`; `a:B`; `b:B`; `c:B`; `z:B`;
                 `ring_add R (ring_mul R l z) (n:B)`] SVL_DERIV_TSFORM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC
   `ec_tsform (R:B ring) a b c z (ring_add R (ring_mul R l z) n) =
    (ring_add R (ring_mul R l z) n)` THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `D(ring_add R (ring_mul R l z) n) =
    ring_add R (ring_add R (ring_mul R (D l) z) (ring_mul R l (D z)))
               ((D:B->B) n)`
  SUBST1_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(D:B->B) z IN ring_carrier R /\ D l IN ring_carrier R /\
                D n IN ring_carrier R`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SVL_OMEGA_SOLVE THEN
  EXISTS_TAC
   `(ring_add R (ring_mul R a (ring_pow R z 2))
      (ring_add R
        (ring_mul R (ring_mul R (ring_of_num R 2) b)
          (ring_mul R z (ring_add R (ring_mul R l z) n)))
        (ring_mul R (ring_mul R (ring_of_num R 3) c)
          (ring_pow R (ring_add R (ring_mul R l z) n) 2)))):B` THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check
   (fun th -> is_eq(concl th) && is_comb(rhs(concl th)) &&
              fst(strip_comb(rhs(concl th))) = `ring_mul:B ring->B->B->B` &&
              rand(rator(rhs(concl th))) = `al:B`)) THEN
  UNDISCH_TAC
   `ring_add R (ring_add R (ring_mul R (D l) z) (ring_mul R l (D z)))
     ((D:B->B) n) =
    ring_add R
     (ring_mul R
       (ring_add R (ring_mul R (ring_of_num R 3) (ring_pow R z 2))
         (ring_add R
           (ring_mul R (ring_mul R (ring_of_num R 2) a)
             (ring_mul R z (ring_add R (ring_mul R l z) n)))
           (ring_mul R b
             (ring_pow R (ring_add R (ring_mul R l z) n) 2))))
       (D z))
     (ring_mul R
       (ring_add R (ring_mul R a (ring_pow R z 2))
         (ring_add R
           (ring_mul R (ring_mul R (ring_of_num R 2) b)
             (ring_mul R z (ring_add R (ring_mul R l z) n)))
           (ring_mul R (ring_mul R (ring_of_num R 3) c)
             (ring_pow R (ring_add R (ring_mul R l z) n) 2))))
       (ring_add R
         (ring_add R (ring_mul R (D l) z) (ring_mul R l (D z)))
         (D n)))` THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The instance for the formal group law, D = d/dT.                         *)
(* ------------------------------------------------------------------------- *)

let SVL_COMPOSE_FDIFF = prove
 (`!(k:A ring) a b c (Z:(V->num)->A).
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        Z IN ring_carrier(powser_ring k (:V)) /\ Z monomial_1 = ring_0 k
        ==> ring_mul (powser_ring k (:V))
             (powser_compose k (ec_fdiff k a b c) Z)
             (ring_sub (powser_ring k (:V)) (ring_1 (powser_ring k (:V)))
               (ring_add (powser_ring k (:V))
                 (ring_mul (powser_ring k (:V)) (poly_const k a)
                   (ring_pow (powser_ring k (:V)) Z 2))
                 (ring_add (powser_ring k (:V))
                   (ring_mul (powser_ring k (:V))
                     (ring_mul (powser_ring k (:V))
                       (ring_of_num (powser_ring k (:V)) 2) (poly_const k b))
                     (ring_mul (powser_ring k (:V)) Z
                       (powser_compose k (ec_wser k a b c) Z)))
                   (ring_mul (powser_ring k (:V))
                     (ring_mul (powser_ring k (:V))
                       (ring_of_num (powser_ring k (:V)) 3) (poly_const k c))
                     (ring_pow (powser_ring k (:V))
                       (powser_compose k (ec_wser k a b c) Z) 2))))) =
            ring_1 (powser_ring k (:V))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] SVL_FDIFF_DENOM_PROPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(1->num)->A` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `Z:(V->num)->A`; `(:V)`]
    POWSER_COMPOSE_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (powser_ring k (:V)) (ring_1 (powser_ring k (:V)))
      (ring_add (powser_ring k (:V))
        (ring_mul (powser_ring k (:V)) (poly_const k a)
          (ring_pow (powser_ring k (:V)) Z 2))
        (ring_add (powser_ring k (:V))
          (ring_mul (powser_ring k (:V))
            (ring_mul (powser_ring k (:V))
              (ring_of_num (powser_ring k (:V)) 2) (poly_const k b))
            (ring_mul (powser_ring k (:V)) Z
              (powser_compose k (ec_wser k a b c) Z)))
          (ring_mul (powser_ring k (:V))
            (ring_mul (powser_ring k (:V))
              (ring_of_num (powser_ring k (:V)) 3) (poly_const k c))
            (ring_pow (powser_ring k (:V))
              (powser_compose k (ec_wser k a b c) Z) 2)))) =
    powser_compose k (d:(1->num)->A) Z`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check
     (fun th -> is_eq(concl th) && lhs(concl th) = `d:(1->num)->A`)) THEN
    FIRST_ASSUM(fun hth ->
      let th = RING_HOMOMORPHISM_IMAGE_RULE hth
                (rand(rhs(concl(SPEC_ALL ec_fdiff)))) in
      MP_TAC(BETA_RULE(itlist DISCH (hyp th) th))) THEN
    ASM_SIMP_TAC[POWSER_CONST; POWSER_VAR_UNIV; EC_WSER_IN_CARRIER; RING_MUL;
                 RING_OF_NUM] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[POWSER_COMPOSE_CONST; POWSER_COMPOSE_VAR; RING_MUL;
                 RING_OF_NUM;
                 ISPECL [`k:A ring`; `(:V)`] SVL_POLY_CONST_NUM_MUL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check
     (fun th -> is_eq(concl th) && lhs(concl th) = `d:(1->num)->A`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `d:(1->num)->A`] SVL_POWSER_INV_COEFF) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun hth ->
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_1 hth) THEN
    MP_TAC(SPECL [`ring_inv (powser_ring k (:1)) (d:(1->num)->A)`;
                  `d:(1->num)->A`] (MATCH_MP RING_HOMOMORPHISM_MUL hth))) THEN
  ASM_SIMP_TAC[RING_MUL_LINV] THEN MESON_TAC[]);;

let SVL_FGL_FACTS = prove
 (`!(k:A ring) a b c.
        field k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> ec_fgl_slope k a b c IN ring_carrier(powser_ring k (:num)) /\
            ec_fgl_icept k a b c IN ring_carrier(powser_ring k (:num)) /\
            ec_fgl_lead k a b c IN ring_carrier(powser_ring k (:num)) /\
            ec_fgl k a b c IN ring_carrier(powser_ring k (:num)) /\
            ec_fgl k a b c monomial_1 = ring_0 k /\
            ~(ring_sub (powser_ring k (:num)) (poly_var k 0) (poly_var k 1) =
              ring_0 (powser_ring k (:num))) /\
            ~(ring_add (powser_ring k (:num)) (ec_fgl k a b c) (poly_var k 1) =
              ring_0 (powser_ring k (:num))) /\
            ~(ring_add (powser_ring k (:num)) (poly_var k 0) (ec_fgl k a b c) =
              ring_0 (powser_ring k (:num))) /\
            ~(ec_fgl_lead k a b c = ring_0 (powser_ring k (:num)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_FGL_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_FGL_LOW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "low") THEN
  SUBGOAL_THEN
   `!m. monomial_deg (m:num->num) <= 2
        ==> ec_fgl (k:A ring) a b c m =
            ring_add k (poly_var k 0 m) (poly_var k 1 m)`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:num->num` THEN DISCH_TAC THEN
    REMOVE_THEN "low" (MP_TAC o C AP_THM `m:num->num`) THEN
    ASM_REWRITE_TAC[powser_trunc; poly_add];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_fgl k a b c monomial_1 = ring_0 k /\
    ec_fgl k a b c (monomial_var 0) = ring_1 k /\
    ec_fgl k a b c (monomial_var 1) = ring_1 (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MONOMIAL_DEG_1; MONOMIAL_DEG_VAR; ARITH_RULE `0 <= 2`;
                 ARITH_RULE `1 <= 2`] THEN
    REWRITE_TAC[POLY_VAR_MONOMIAL_1; poly_var; MONOMIAL_VAR_EQ; ARITH_EQ] THEN
    SIMP_TAC[RING_ADD_LZERO; RING_ADD_RZERO; RING_0; RING_1];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `{0,1} SUBSET (:num)` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET_UNIV]; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC POWSER_RING_MONO THEN
    EXISTS_TAC `{0,1}` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THENL
   [MATCH_MP_TAC SVL_POWSER_NONZERO THEN
    EXISTS_TAC `monomial_var 0:num->num` THEN
    REWRITE_TAC[POWSER_RING_CLAUSES; poly_sub; poly_var; MONOMIAL_VAR_EQ;
                ARITH_EQ] THEN
    ASM_SIMP_TAC[RING_SUB_RZERO; RING_1];
    MATCH_MP_TAC SVL_POWSER_NONZERO THEN
    EXISTS_TAC `monomial_var 0:num->num` THEN
    ASM_REWRITE_TAC[CONJUNCT2 POWSER_RING; poly_add; poly_var; MONOMIAL_VAR_EQ;
                    ARITH_EQ] THEN
    ASM_SIMP_TAC[RING_ADD_RZERO; RING_1];
    MATCH_MP_TAC SVL_POWSER_NONZERO THEN
    EXISTS_TAC `monomial_var 1:num->num` THEN
    ASM_REWRITE_TAC[CONJUNCT2 POWSER_RING; poly_add; poly_var; MONOMIAL_VAR_EQ;
                    ARITH_EQ] THEN
    ASM_SIMP_TAC[RING_ADD_LZERO; RING_1];
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_unit (powser_ring k (:num))
                  (ring_0 (powser_ring (k:A ring) (:num)))` THEN
    REWRITE_TAC[RING_UNIT_0; TRIVIAL_RING_10; CONJUNCT2 POWSER_RING] THEN
    ASM_REWRITE_TAC[poly_0; poly_1; POLY_CONST_EQ]]);;

let SVL_MUL_DIV_ADD = prove
 (`!(R:B ring) u x y.
        ring_unit R u /\ x IN ring_carrier R /\ y IN ring_carrier R
        ==> ring_mul R u (ring_add R x (ring_div R y u)) =
            ring_add R (ring_mul R u x) y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_MUL_RINV) THEN
  MP_TAC(ISPECL [`R:B ring`; `u:B`] RING_INV) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_inv R (u:B)`, `v:B`) THEN REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

let SVL_FGL_COEF = prove
 (`!(k:A ring) a b c.
        field k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> ring_mul (powser_ring k (:num)) (ec_fgl_lead k a b c)
             (ec_fgl k a b c) =
            ring_add (powser_ring k (:num))
             (ring_mul (powser_ring k (:num)) (ec_fgl_lead k a b c)
               (ring_add (powser_ring k (:num)) (poly_var k 0)
                 (poly_var k 1)))
             (ring_mul (powser_ring k (:num)) (ec_fgl_icept k a b c)
               (ring_add (powser_ring k (:num)) (poly_const k a)
                 (ring_add (powser_ring k (:num))
                   (ring_mul (powser_ring k (:num))
                     (ring_mul (powser_ring k (:num))
                       (ring_of_num (powser_ring k (:num)) 2)
                       (poly_const k b))
                     (ec_fgl_slope k a b c))
                   (ring_mul (powser_ring k (:num))
                     (ring_mul (powser_ring k (:num))
                       (ring_of_num (powser_ring k (:num)) 3)
                       (poly_const k c))
                     (ring_pow (powser_ring k (:num))
                       (ec_fgl_slope k a b c)
                       2)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_FGL_IN_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] SVL_FGL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_fgl_next (k:A ring) a b c IN ring_carrier(powser_ring k (:num))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC POWSER_RING_MONO THEN EXISTS_TAC `{0,1}` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ec_fgl] THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) SVL_MUL_DIV_ADD
                           (lhand w))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_ADD THEN
    REWRITE_TAC[POWSER_VAR_UNIV];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN REWRITE_TAC[ec_fgl_next] THEN
  ASM_SIMP_TAC[ISPECL [`k:A ring`; `(:num)`] SVL_POLY_CONST_NUM_MUL]);;

let SVL_FGL_LINES = prove
 (`!(k:A ring) a b c.
        field k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> (powser_compose k (ec_wser k a b c) (poly_var k 0)) =
            (ring_add (powser_ring k (:num))
              (ring_mul (powser_ring k (:num)) (ec_fgl_slope k a b c)
                (poly_var k 0))
              (ec_fgl_icept k a b c)) /\
            (powser_compose k (ec_wser k a b c) (poly_var k 1)) =
            (ring_add (powser_ring k (:num))
              (ring_mul (powser_ring k (:num)) (ec_fgl_slope k a b c)
                (poly_var k 1))
              (ec_fgl_icept k a b c)) /\
            (powser_compose k (ec_wser k a b c)
              (ring_neg (powser_ring k (:num)) (ec_fgl k a b c))) =
            (ring_add (powser_ring k (:num))
              (ring_mul (powser_ring k (:num)) (ec_fgl_slope k a b c)
                (ring_neg (powser_ring k (:num)) (ec_fgl k a b c)))
              (ec_fgl_icept k a b c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] SVL_FGL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(powser_ring k (:num)) /\ z monomial_1 = ring_0 k
        ==> powser_compose k (ec_wser k a b c) z
              IN ring_carrier(powser_ring (k:A ring) (:num))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SVL_COMPOSE_IN THEN
    ASM_SIMP_TAC[EC_WSER_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `powser_compose k (ec_wser k a b c) (poly_var k 0)
      IN ring_carrier(powser_ring (k:A ring) (:num)) /\
    powser_compose k (ec_wser k a b c) (poly_var k 1)
      IN ring_carrier(powser_ring (k:A ring) (:num))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[POWSER_VAR_UNIV; POLY_VAR_MONOMIAL_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `0`]
    (INST_TYPE [`:num`,`:V`] POWSER_VAR_UNIV)) THEN
  MP_TAC(ISPECL [`k:A ring`; `1`]
    (INST_TYPE [`:num`,`:V`] POWSER_VAR_UNIV)) THEN
  REPEAT DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ec_fgl_icept] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    GEN_RING_TAC;
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_FGL_SLOPE_DIFF) THEN
    ASM_REWRITE_TAC[POWSER_CLAUSES] THEN REWRITE_TAC[ec_fgl_icept] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    GEN_RING_TAC;
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_FGL_THIRD) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; POWSER_CLAUSES] THEN
    DISCH_THEN(ACCEPT_TAC o SYM)]);;

let SVL_FGL_ROOT = prove
 (`!(k:A ring) a b c z.
        field k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        z IN ring_carrier(powser_ring k (:num)) /\ z monomial_1 = ring_0 k /\
        (powser_compose k (ec_wser k a b c) z) =
        (ring_add (powser_ring k (:num))
          (ring_mul (powser_ring k (:num)) (ec_fgl_slope k a b c) z)
          (ec_fgl_icept k a b c))
        ==> ring_add (powser_ring k (:num))
             (ring_mul (powser_ring k (:num)) z
               (powser_pderiv k 0 (ec_fgl_slope k a b c)))
             (powser_pderiv k 0 (ec_fgl_icept k a b c)) =
            ring_mul (powser_ring k (:num))
             (powser_compose k (ec_fdiff k a b c) z)
             (ring_mul (powser_ring k (:num))
               (ring_mul (powser_ring k (:num)) (ec_fgl_lead k a b c)
                 (ring_add (powser_ring k (:num))
                   (ring_mul (powser_ring k (:num))
                     (ring_sub (powser_ring k (:num)) z (poly_var k 1))
                     (ring_add (powser_ring k (:num)) z
                       (ec_fgl k a b c)))
                   (ring_add (powser_ring k (:num))
                     (ring_mul (powser_ring k (:num))
                       (ring_sub (powser_ring k (:num)) z
                         (poly_var k 0))
                       (ring_add (powser_ring k (:num)) z
                         (ec_fgl k a b c)))
                     (ring_mul (powser_ring k (:num))
                       (ring_sub (powser_ring k (:num)) z
                         (poly_var k 0))
                       (ring_sub (powser_ring k (:num)) z
                         (poly_var k 1))))))
               (powser_pderiv k 0 z))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REPLICATE_TAC 5 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] SVL_FGL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_FGL_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] SVL_FGL_COEF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `0`] (INST_TYPE [`:num`,`:V`]
    SVL_PDERIV_DERIVATION)) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y:(num->num)->A.
        y IN ring_carrier (powser_ring k (:num))
        ==> ring_sub (powser_ring k (:num))
             (ec_tsform (powser_ring k (:num)) (poly_const k a)
               (poly_const k b)
               (poly_const k c)
               y
               (ring_add (powser_ring k (:num))
                 (ring_mul (powser_ring k (:num))
                   (ec_fgl_slope k a b c)
                   y)
                 (ec_fgl_icept k a b c)))
             (ring_add (powser_ring k (:num))
               (ring_mul (powser_ring k (:num)) (ec_fgl_slope k a b c)
                 y)
               (ec_fgl_icept k a b c)) =
            ring_mul (powser_ring k (:num)) (ec_fgl_lead k a b c)
             (ring_mul (powser_ring k (:num))
               (ring_sub (powser_ring k (:num)) y (poly_var k 0))
               (ring_mul (powser_ring k (:num))
                 (ring_sub (powser_ring k (:num)) y (poly_var k 1))
                 (ring_add (powser_ring k (:num)) y (ec_fgl k a b c))))`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:(num->num)->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `y:(num->num)->A`]
      EC_FGL_CUBIC) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; POWSER_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (powser_ring (k:A ring) (:num))
     (powser_compose k (ec_fdiff k a b c) z)
     (ring_sub (powser_ring k (:num)) (ring_1 (powser_ring k (:num)))
       (ring_add (powser_ring k (:num))
         (ring_mul (powser_ring k (:num)) (poly_const k a)
           (ring_pow (powser_ring k (:num)) z 2))
         (ring_add (powser_ring k (:num))
           (ring_mul (powser_ring k (:num))
             (ring_mul (powser_ring k (:num))
               (ring_of_num (powser_ring k (:num)) 2)
               (poly_const k b))
             (ring_mul (powser_ring k (:num)) z
               (ring_add (powser_ring k (:num))
                 (ring_mul (powser_ring k (:num))
                   (ec_fgl_slope k a b c)
                   z)
                 (ec_fgl_icept k a b c))))
           (ring_mul (powser_ring k (:num))
             (ring_mul (powser_ring k (:num))
               (ring_of_num (powser_ring k (:num)) 3)
               (poly_const k c))
             (ring_pow (powser_ring k (:num))
               (ring_add (powser_ring k (:num))
                 (ring_mul (powser_ring k (:num))
                   (ec_fgl_slope k a b c)
                   z)
                 (ec_fgl_icept k a b c))
               2))))) =
    ring_1 (powser_ring k (:num))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `z:(num->num)->A`]
      SVL_COMPOSE_FDIFF) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_tsform (powser_ring (k:A ring) (:num)) (poly_const k a)
     (poly_const k b)
     (poly_const k c)
     z
     (ring_add (powser_ring k (:num))
       (ring_mul (powser_ring k (:num)) (ec_fgl_slope k a b c) z)
       (ec_fgl_icept k a b c)) =
    (ring_add (powser_ring k (:num))
      (ring_mul (powser_ring k (:num)) (ec_fgl_slope k a b c) z)
      (ec_fgl_icept k a b c))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `z:(num->num)->A`]
      SVW_WSER_COMPOSE_EQ) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `powser_compose k (ec_fdiff k a b c) z
      IN ring_carrier(powser_ring (k:A ring) (:num))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SVL_COMPOSE_IN THEN ASM_SIMP_TAC[EC_FDIFF_BASIC];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`powser_ring (k:A ring) (:num)`;
                       `powser_pderiv (k:A ring) 0`;
                       `poly_const k a:(num->num)->A`;
                       `poly_const k b:(num->num)->A`;
                       `poly_const k c:(num->num)->A`] SVL_ROOT_OMEGA) THEN
  ASM_REWRITE_TAC[POWSER_CONST; POWSER_VAR_UNIV; POWSER_PDERIV_CONST] THEN
  REWRITE_TAC[POWSER_RING; ec_fgl_lead]);;

let EC_FDIFF_INVARIANT = prove
 (`!(k:A ring) a b c.
        field k /\ ring_char k = 0 /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> poly_mul k
             (powser_compose k (ec_fdiff k a b c) (ec_fgl k a b c))
             (powser_pderiv k 0 (ec_fgl k a b c)) =
            powser_compose k (ec_fdiff k a b c) (poly_var k 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] SVL_FGL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] SVL_FGL_LINES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_FDIFF_BASIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_neg (powser_ring k (:num)) (ec_fgl k a b c)
      IN ring_carrier(powser_ring (k:A ring) (:num)) /\
    ring_neg (powser_ring k (:num)) (ec_fgl k a b c) monomial_1 =
    ring_0 (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_NEG] THEN ASM_REWRITE_TAC[POWSER_RING; poly_neg] THEN
    REWRITE_TAC[RING_NEG_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `powser_compose k (ec_fdiff k a b c) (ec_fgl k a b c) =
    powser_compose k (ec_fdiff k a b c)
      (ring_neg (powser_ring (k:A ring) (:num)) (ec_fgl k a b c))`
  SUBST1_TAC THENL
   [REWRITE_TAC[POWSER_RING] THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`k:A ring`; `ec_fdiff (k:A ring) a b c`;
                   `ec_fgl (k:A ring) a b c`]
      (INST_TYPE [`:num`,`:V`] POWSER_COMPOSE_NEG_ARG)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM(ISPECL [`k:A ring`; `(:num)`]
    (last(CONJUNCTS POWSER_RING)))] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `poly_var k 0:(num->num)->A`]
    SVL_FGL_ROOT) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `poly_var k 1:(num->num)->A`]
    SVL_FGL_ROOT) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`;
                 `ring_neg (powser_ring k (:num)) (ec_fgl (k:A ring) a b c)`]
    SVL_FGL_ROOT) THEN
  ASM_REWRITE_TAC[POWSER_VAR_UNIV; POLY_VAR_MONOMIAL_1; SVL_PDERIV_VARS] THEN
  ASM_SIMP_TAC[SVL_PDERIV_NEG] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`powser_ring (k:A ring) (:num)`; `ec_fgl_lead (k:A ring) a b c`;
    `poly_var k 0:(num->num)->A`; `poly_var k 1:(num->num)->A`;
    `ec_fgl (k:A ring) a b c`;
    `powser_pderiv k 0 (ec_fgl_slope (k:A ring) a b c)`;
    `powser_pderiv k 0 (ec_fgl_icept (k:A ring) a b c)`;
    `powser_pderiv k 0 (ec_fgl (k:A ring) a b c)`;
    `powser_compose k (ec_fdiff k a b c) (poly_var k 0:(num->num)->A)`;
    `powser_compose k (ec_fdiff k a b c) (poly_var k 1:(num->num)->A)`;
    `powser_compose k (ec_fdiff k a b c)
      (ring_neg (powser_ring k (:num)) (ec_fgl (k:A ring) a b c))`]
   SVL_ABEL_ALGEBRA) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_POWSER_RING; FIELD_IMP_INTEGRAL_DOMAIN;
               POWSER_VAR_UNIV; POWSER_PDERIV_IN_CARRIER] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC SVL_COMPOSE_IN THEN
  ASM_REWRITE_TAC[POWSER_VAR_UNIV; POLY_VAR_MONOMIAL_1]);;

(* ------------------------------------------------------------------------- *)
(* The formal logarithm is additive for the formal group law.               *)
(* ------------------------------------------------------------------------- *)

let EC_FLOG_FGL = prove
 (`!(k:A ring) a b c.
        field k /\ ring_char k = 0 /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> powser_compose k (ec_flog k a b c) (ec_fgl k a b c) =
            poly_add k (powser_compose k (ec_flog k a b c) (poly_var k 0))
                       (powser_compose k (ec_flog k a b c) (poly_var k 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] SVL_FGL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_FLOG_BASIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_FDIFF_BASIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_FDIFF_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_FGL_ZERO_VAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `0`]
    (INST_TYPE [`:num`,`:V`] POWSER_VAR_UNIV)) THEN
  MP_TAC(ISPECL [`k:A ring`; `1`]
    (INST_TYPE [`:num`,`:V`] POWSER_VAR_UNIV)) THEN
  REPEAT DISCH_TAC THEN
  ABBREV_TAC `L = ec_flog (k:A ring) a b c` THEN
  ABBREV_TAC `w = ec_fdiff (k:A ring) a b c` THEN
  ABBREV_TAC `F0 = ec_fgl (k:A ring) a b c` THEN
  SUBGOAL_THEN
   `powser_compose k L F0 IN ring_carrier(powser_ring (k:A ring) (:num)) /\
    powser_compose k L (poly_var k 0)
      IN ring_carrier(powser_ring (k:A ring) (:num)) /\
    powser_compose k L (poly_var k 1)
      IN ring_carrier(powser_ring (k:A ring) (:num))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC SVL_COMPOSE_IN THEN
    ASM_REWRITE_TAC[POLY_VAR_MONOMIAL_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (powser_ring k (:num)) (powser_compose k L F0)
     (ring_add (powser_ring k (:num)) (powser_compose k L (poly_var k 0))
                                      (powser_compose k L (poly_var k 1))) =
    ring_0 (powser_ring (k:A ring) (:num))`
  MP_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_ADD] THEN REWRITE_TAC[POWSER_RING]] THEN
  W(fun (asl,w) -> MP_TAC(ISPECL [`k:A ring`; `0`; lhand w]
     (INST_TYPE [`:num`,`:V`] POWSER_PDERIV_EQ_0))) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_SUB; RING_ADD] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SVL_PDERIV_SUB; RING_ADD] THEN
    MP_TAC(ISPECL [`k:A ring`; `0`]
      (INST_TYPE [`:num`,`:V`] SVL_PDERIV_DERIVATION)) THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_SIMP_TAC[POWSER_PDERIV_COMPOSE; POLY_VAR_MONOMIAL_1] THEN
    REWRITE_TAC[SVL_PDERIV_VARS] THEN
    REWRITE_TAC[GSYM(ISPECL [`k:A ring`; `(:num)`]
      (last(CONJUNCTS POWSER_RING)))] THEN
    SUBGOAL_THEN
     `powser_compose k w (poly_var k 0)
        IN ring_carrier(powser_ring (k:A ring) (:num)) /\
      powser_compose k w (poly_var k 1)
        IN ring_carrier(powser_ring (k:A ring) (:num))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC SVL_COMPOSE_IN THEN
      ASM_REWRITE_TAC[POLY_VAR_MONOMIAL_1];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_ADD_RZERO;
                 RING_SUB_REFL] THEN
    REWRITE_TAC[POWSER_RING];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `0`; `(:num)`]
    (INST_TYPE [`:num`,`:V`] POWSER_ZERO_VAR_HOMOMORPHISM)) THEN
  DISCH_THEN(fun hth ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB hth;
                 MATCH_MP RING_HOMOMORPHISM_ADD hth; RING_ADD]) THEN
  ASM_SIMP_TAC[POWSER_ZERO_VAR_COMPOSE; POLY_VAR_MONOMIAL_1;
               POWSER_ZERO_VAR_VAR; ARITH_EQ] THEN
  ASM_SIMP_TAC[SVL_COMPOSE_ZERO] THEN
  REWRITE_TAC[GSYM(ISPECL [`k:A ring`; `(:num)`]
    (CONJUNCT1(CONJUNCT2 POWSER_RING)))] THEN
  ASM_SIMP_TAC[RING_ADD_LZERO; RING_SUB_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Valuations of polynomial values over number fields.                       *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Monomials, finite sums and finite products.                               *)
(* ------------------------------------------------------------------------- *)

let SVV_RING_SUM_PMULT = prove
 (`!k:A ring P n (f:K->A) s.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        (!i. i IN s ==> nf_pmult k P n (f i))
        ==> nf_pmult k P n (ring_sum k s f)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `nf_pmult (k:A ring) P n`]
    RING_SUM_CLOSED) THEN
  ASM_SIMP_TAC[NF_PMULT_ZERO; NF_PMULT_ADD]);;

let SVV_RING_PRODUCT_PMULT = prove
 (`!k:A ring P (n:K->num) (f:K->A) s.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ FINITE s /\
        (!i. i IN s ==> nf_pmult k P (n i) (f i))
        ==> nf_pmult k P (nsum s n) (ring_product k s f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  REPLICATE_TAC 3 DISCH_TAC THEN
  SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[RING_PRODUCT_CLAUSES; NSUM_CLAUSES; FORALL_IN_INSERT] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `1`] NF_PMULT_NUM) THEN
    ASM_REWRITE_TAC[RING_OF_NUM_1];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(f:K->A) x IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[nf_pmult]; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC NF_PMULT_MUL THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Lipschitz property for products and powers of P-integral elements.    *)
(* ------------------------------------------------------------------------- *)

let SVV_MUL_LIPSCHITZ = prove
 (`!k:A ring P e x y x' y'.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P x /\ nf_pint k P y /\ nf_pmult k P e (ring_sub k x y) /\
        nf_pint k P x' /\ nf_pint k P y' /\
        nf_pmult k P e (ring_sub k x' y')
        ==> nf_pint k P (ring_mul k x x') /\ nf_pint k P (ring_mul k y y') /\
            nf_pmult k P e
              (ring_sub k (ring_mul k x x') (ring_mul k y y'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(x:A) IN ring_carrier k /\ (y:A) IN ring_carrier k /\
    (x':A) IN ring_carrier k /\ (y':A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ASM_SIMP_TAC[]] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_mul k x x') (ring_mul k y y'):A =
    ring_add k (ring_mul k x (ring_sub k x' y'))
               (ring_mul k (ring_sub k x y) y')`
  SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NF_PMULT_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `0`; `e:num`; `x:A`;
                   `ring_sub k x' y':A`] NF_PMULT_MUL);
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `e:num`; `0`;
                   `ring_sub k x y:A`; `y':A`] NF_PMULT_MUL)] THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; NF_PMULT_0]);;

let SVV_POW_LIPSCHITZ = prove
 (`!k:A ring P e x y n.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P x /\ nf_pint k P y /\ nf_pmult k P e (ring_sub k x y)
        ==> nf_pint k P (ring_pow k x n) /\ nf_pint k P (ring_pow k y n) /\
            nf_pmult k P e
              (ring_sub k (ring_pow k x n) (ring_pow k y n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  REWRITE_TAC[ring_pow] THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_1; NF_PMULT_ZERO];
    MATCH_MP_TAC SVV_MUL_LIPSCHITZ THEN ASM_REWRITE_TAC[]]);;

let SVV_RING_PRODUCT_LIPSCHITZ = prove
 (`!k:A ring P e (f:K->A) g s.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ FINITE s /\
        (!i. i IN s ==> nf_pint k P (f i) /\ nf_pint k P (g i) /\
                        nf_pmult k P e (ring_sub k (f i) (g i)))
        ==> nf_pint k P (ring_product k s f) /\
            nf_pint k P (ring_product k s g) /\
            nf_pmult k P e
              (ring_sub k (ring_product k s f) (ring_product k s g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\x y:A. nf_pint k P x /\ nf_pint k P y /\
             nf_pmult k P e (ring_sub k x y)`;
    `f:K->A`; `g:K->A`; `s:K->bool`] RING_PRODUCT_RELATED) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_SUB_REFL; RING_1; NF_PMULT_ZERO] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `e:num`; `x:A`; `y:A`;
                 `x':A`; `y':A`] SVV_MUL_LIPSCHITZ) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The targets.                                                              *)
(* ------------------------------------------------------------------------- *)

let NF_POLY_EVALUATE_PMULT = prove
 (`!(k:A ring) P (p:(V->num)->A) s x N mu.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        p IN ring_carrier(poly_ring k s) /\ (!m. nf_pint k P (p m)) /\
        (!m. ~(p m = ring_0 k) ==> N <= monomial_deg m) /\
        (!i. i IN s ==> nf_pmult k P mu (x i))
        ==> nf_pmult k P (N * mu) (poly_evaluate k p x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[poly_evaluate; poly_extend; I_THM] THEN
  MATCH_MP_TAC SVV_RING_SUM_PMULT THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `m:V->num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(V->num)->A`; `s:V->bool`; `m:V->num`]
    SVV_POLY_MONOMIAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `P:A->bool`; `0`; `N * mu:num`; `(p:(V->num)->A) m`;
    `ring_product k (monomial_vars m) (\i. ring_pow k ((x:V->A) i) (m i))`]
   NF_PMULT_MUL) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; NF_PMULT_0] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC NF_PMULT_MONO THEN
  EXISTS_TAC `monomial_deg (m:V->num) * mu` THEN
  ASM_SIMP_TAC[LE_MULT_RCANCEL] THEN
  REWRITE_TAC[monomial_deg; GSYM NSUM_RMUL] THEN
  MATCH_MP_TAC SVV_RING_PRODUCT_PMULT THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:V` THEN DISCH_TAC THEN
  MATCH_MP_TAC NF_PMULT_POW THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[]);;

let NF_POLY_EVALUATE_LIPSCHITZ = prove
 (`!(k:A ring) P (p:(V->num)->A) s x y e.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        p IN ring_carrier(poly_ring k s) /\ (!m. nf_pint k P (p m)) /\
        (!i. i IN s ==> nf_pint k P (x i) /\ nf_pint k P (y i) /\
                        nf_pmult k P e (ring_sub k (x i) (y i)))
        ==> nf_pmult k P e
             (ring_sub k (poly_evaluate k p x) (poly_evaluate k p y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!m. (p:(V->num)->A) m IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[nf_pint]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP POLY_MONOMIALS_FINITE) THEN
  REWRITE_TAC[poly_evaluate; poly_extend; I_THM] THEN
  ASM_SIMP_TAC[GSYM RING_SUM_SUB; RING_MUL; RING_PRODUCT] THEN
  MATCH_MP_TAC SVV_RING_SUM_PMULT THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `m:V->num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(V->num)->A`; `s:V->bool`; `m:V->num`]
    SVV_POLY_MONOMIAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM RING_SUB_LDISTRIB; RING_PRODUCT] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `P:A->bool`; `0`; `e:num`; `(p:(V->num)->A) m`;
    `ring_sub k
      (ring_product k (monomial_vars m) (\i. ring_pow k ((x:V->A) i) (m i)))
      (ring_product k (monomial_vars m) (\i. ring_pow k ((y:V->A) i) (m i)))`]
   NF_PMULT_MUL) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; NF_PMULT_0] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `P:A->bool`; `e:num`;
    `\i. ring_pow k ((x:V->A) i) ((m:V->num) i)`;
    `\i. ring_pow k ((y:V->A) i) ((m:V->num) i)`;
    `monomial_vars(m:V->num)`] SVV_RING_PRODUCT_LIPSCHITZ) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `i:V` THEN DISCH_TAC THEN
    MATCH_MP_TAC SVV_POW_LIPSCHITZ THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* From the formal group law to points: t(Q1 + Q2) and F^(N).                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Basic facts: P-integral elements form a subring; coefficients in a        *)
(* subring are preserved by the polynomial operations, truncation and        *)
(* composition; truncation respects the ring operations (congruences).       *)
(* ------------------------------------------------------------------------- *)

let SVB_PINT_SUBRING = prove
 (`!k:A ring P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> {x | nf_pint k P x} subring_of k`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[subring_of; SUBSET; IN_ELIM_THM; GSYM NF_PMULT_0] THEN
  REPEAT CONJ_TAC THENL
   [MESON_TAC[NFF_PMULT_CARRIER];
    REWRITE_TAC[NF_PMULT_ZERO];
    REWRITE_TAC[GSYM RING_OF_NUM_1] THEN ASM_SIMP_TAC[NF_PMULT_NUM];
    SIMP_TAC[NF_PMULT_NEG];
    ASM_SIMP_TAC[NF_PMULT_ADD];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `0`; `0`; `x:A`; `y:A`]
      NF_PMULT_MUL) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES]]);;

(* A polynomial with P-integral coefficients and no monomials of degree at   *)
(* most N takes values in P^((N + 1) mu) at points in P^mu.                  *)

let SVB_TRUNC_EVAL = prove
 (`!k:A ring P (p:(V->num)->A) s x N mu.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        p IN ring_carrier(poly_ring k s) /\ (!m. nf_pint k P (p m)) /\
        powser_trunc k N p = poly_0 k /\
        (!i. i IN s ==> nf_pmult k P mu (x i))
        ==> nf_pmult k P ((N + 1) * mu) (poly_evaluate k p x)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NF_POLY_EVALUATE_PMULT THEN
  EXISTS_TAC `s:V->bool` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `m:V->num` THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `m:V->num` o
    check (fun th -> is_eq(concl th) &&
                     is_comb(lhs(concl th)))) THEN
  REWRITE_TAC[powser_trunc; poly_0; poly_const; COND_ID] THEN
  COND_CASES_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN ASM_ARITH_TAC);;

(* The same at level 0: P-integral coefficients give P-integral values.      *)

let SVB_EVAL_PINT = prove
 (`!k:A ring P (p:(V->num)->A) s x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        p IN ring_carrier(poly_ring k s) /\ (!m. nf_pint k P (p m)) /\
        (!i. i IN s ==> nf_pint k P (x i))
        ==> nf_pint k P (poly_evaluate k p x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM NF_PMULT_0] THEN
  SUBST1_TAC(ARITH_RULE `0 = 0 * 0`) THEN
  MATCH_MP_TAC NF_POLY_EVALUATE_PMULT THEN
  EXISTS_TAC `s:V->bool` THEN ASM_REWRITE_TAC[LE_0; NF_PMULT_0]);;

(* ------------------------------------------------------------------------- *)
(* The s-coordinate is approximated by w^(N)(t).                             *)
(* ------------------------------------------------------------------------- *)

let SVB_WSER_TRUNC_CARRIER = prove
 (`!(k:A ring) a b c N.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> powser_trunc k N (ec_wser k a b c) IN
            ring_carrier(poly_ring k (:1)) /\
            powser_trunc k N (ec_wser k a b c) IN
            ring_carrier(powser_ring k (:1))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `ec_wser k a b c:(1->num)->A`;
                 `(:1)`] POWSER_TRUNC_IN_CARRIER) THEN
  ASM_SIMP_TAC[EC_WSER_IN_CARRIER; FINITE_1]);;

let SVB_WSER_TRUNC_PINT = prove
 (`!(k:A ring) P a b c N.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c
        ==> !m. nf_pint k P (powser_trunc k N (ec_wser k a b c) m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] SVB_PINT_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!m. ec_wser k a b c m IN {x:A | nf_pint k P x}`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC EC_WSER_INTEGRAL THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `{x:A | nf_pint k P x}`; `N:num`;
                 `ec_wser k a b c:(1->num)->A`] SVB_SUBRING_TRUNC) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_ELIM_THM]);;

let SVB_WSER_EVAL_PINT = prove
 (`!(k:A ring) P a b c N t.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\ nf_pint k P t
        ==> nf_pint k P (ec_wser_eval k a b c N t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_wser_eval] THEN
  MATCH_MP_TAC SVB_EVAL_PINT THEN EXISTS_TAC `(:1)` THEN
  ASM_SIMP_TAC[SVB_WSER_TRUNC_PINT] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `N:num`]
    SVB_WSER_TRUNC_CARRIER) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[NFF_PINT_CARRIER]; SIMP_TAC[]]);;

let SVB_WSER_EVAL_LEVEL = prove
 (`!(k:A ring) P a b c N mu t.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\ nf_pmult k P mu t
        ==> nf_pmult k P (3 * mu) (ec_wser_eval k a b c N t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_wser_eval] THEN
  MATCH_MP_TAC NF_POLY_EVALUATE_PMULT THEN EXISTS_TAC `(:1)` THEN
  ASM_SIMP_TAC[SVB_WSER_TRUNC_PINT] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `N:num`]
      SVB_WSER_TRUNC_CARRIER) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[NFF_PINT_CARRIER]; SIMP_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `m:1->num` THEN
  SUBGOAL_THEN `(m:1->num) = (\v:1. m one)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; FORALL_ONE_THM]; ALL_TAC] THEN
  REWRITE_TAC[MONOMIAL_DEG_UNIVARIATE; powser_trunc] THEN
  REWRITE_TAC[GSYM COEFF] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_WSER_LOW) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[NFF_PINT_CARRIER]; STRIP_TAC] THEN
  SPEC_TAC(`(m:1->num) one`,`j:num`) THEN GEN_TAC THEN
  ASM_CASES_TAC `j = 0` THEN ASM_REWRITE_TAC[COND_ID] THEN
  ASM_CASES_TAC `j = 1` THEN ASM_REWRITE_TAC[COND_ID] THEN
  ASM_CASES_TAC `j = 2` THEN ASM_REWRITE_TAC[COND_ID] THEN
  DISCH_TAC THEN ASM_ARITH_TAC);;

(* SVB_EVAL_TAC hth ths: hth |- ring_homomorphism(poly_ring k s,k)           *)
(* (\p. poly_evaluate k p x); proves poly_evaluate k E x = E' for a ring     *)
(* expression E, pushing the evaluation through E and finishing with         *)
(* ASM_SIMP_TAC ths (for the atoms and their carrier conditions).            *)

let SVB_EVAL_TAC (hth:thm) (ths:thm list) : tactic =
  fun (asl,w as g) ->
    let l,r = dest_eq w in
    let tm = rand(rator l) in
    let th = BETA_RULE(RING_HOMOMORPHISM_IMAGE_RULE hth tm) in
    (TRANS_TAC EQ_TRANS (rand(concl th)) THEN CONJ_TAC THENL
      [MP_TAC(itlist DISCH (hyp th) th) THEN
       REPEAT(ANTS_TAC THENL [ASM_SIMP_TAC ths; ALL_TAC]) THEN
       DISCH_THEN ACCEPT_TAC;
       ASM_SIMP_TAC ths]) g;;

(* u = w^(N)(t) nearly solves u = f(t,u): the polynomial                     *)
(* w^(N)(T) - f(T,w^(N)(T)) has no monomials of degree at most N.            *)

let SVB_WSER_RESIDUAL = prove
 (`!(k:A ring) P a b c N mu t.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\ nf_pmult k P mu t
        ==> nf_pmult k P ((N + 1) * mu)
             (ring_sub k (ec_wser_eval k a b c N t)
                (ec_tsform k a b c t (ec_wser_eval k a b c N t)))`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY (fun v -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = v))) [`a:A`; `b:A`; `c:A`] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PMULT_CARRIER o
    check (fun th -> rand(concl th) = `t:A`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] SVB_PINT_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `N:num`]
    SVB_WSER_TRUNC_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_WSER_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `W = powser_trunc k N (ec_wser k a b c):(1->num)->A` THEN
  ABBREV_TAC
   `E = ring_sub (poly_ring k (:1)) W
         (ec_tsform (poly_ring k (:1)) (poly_const k a) (poly_const k b)
            (poly_const k c) (poly_var k one) (W:(1->num)->A))` THEN
  SUBGOAL_THEN `(E:(1->num)->A) IN ring_carrier(poly_ring k (:1))`
  ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN REWRITE_TAC[ec_tsform] THEN
    MP_TAC(ISPECL [`k:A ring`; `(:1)`; `one`] POLY_VAR) THEN
    REWRITE_TAC[IN_UNIV] THEN DISCH_TAC THEN
    MAP_EVERY (fun v -> MP_TAC(ISPECL [`k:A ring`; `(:1)`; v] POLY_CONST))
     [`a:A`; `b:A`; `c:A`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. nf_pint k P ((E:(1->num)->A) m)` ASSUME_TAC THENL
   [SUBGOAL_THEN `!m. (E:(1->num)->A) m IN {x | nf_pint k P x}` MP_TAC THENL
     [ALL_TAC; REWRITE_TAC[IN_ELIM_THM]] THEN
    EXPAND_TAC "E" THEN EXPAND_TAC "W" THEN
    REWRITE_TAC[ec_tsform; POLY_RING_CLAUSES] THEN
    SUBGOAL_THEN
     `!m. ec_wser k a b c m IN {x:A | nf_pint k P x}` ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC EC_WSER_INTEGRAL THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(a:A) IN {x | nf_pint k P x} /\
                  (b:A) IN {x | nf_pint k P x} /\
                  (c:A) IN {x | nf_pint k P x}` STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    SVB_INT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `powser_trunc k N (E:(1->num)->A) = poly_0 k` ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `powser_trunc k N
       (ring_sub (powser_ring k (:1)) (ec_wser k a b c)
         (ec_tsform (powser_ring k (:1)) (poly_const k a) (poly_const k b)
            (poly_const k c) (poly_var k one) (ec_wser k a b c:(1->num)->A)))`
    THEN CONJ_TAC THENL
     [EXPAND_TAC "E" THEN
      REWRITE_TAC[ec_tsform; POLY_RING_CLAUSES; POWSER_RING_CLAUSES] THEN
      SUBGOAL_THEN
       `powser_trunc k N (W:(1->num)->A) =
        powser_trunc k N (ec_wser k a b c)` ASSUME_TAC THENL
       [EXPAND_TAC "W" THEN REWRITE_TAC[SVC_TRUNC_TRUNC]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_powerseries k (W:(1->num)->A) /\
                    ring_powerseries k (ec_wser k a b c:(1->num)->A)`
      STRIP_ASSUME_TAC THENL
       [ASM_REWRITE_TAC[RING_POWERSERIES]; ALL_TAC] THEN
      SVB_CONG_TAC;
      MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_WSER_EQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[RING_SUB_REFL] THEN
      REWRITE_TAC[POWSER_RING_CLAUSES; SVB_TRUNC_0]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `E:(1->num)->A`; `(:1)`;
                 `\i:1. (t:A)`; `N:num`; `mu:num`] SVB_TRUNC_EVAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[IN_UNIV]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `(:1)`; `\i:1. (t:A)`]
    RING_HOMOMORPHISM_POLY_EVALUATE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV]; DISCH_TAC] THEN
  REWRITE_TAC[ec_wser_eval] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
    rhs(concl th) = `W:(1->num)->A`)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
    rhs(concl th) = `E:(1->num)->A`)) THEN
  REWRITE_TAC[ec_tsform] THEN
  FIRST_ASSUM((fun hth -> SVB_EVAL_TAC hth [POLY_EVALUATE_CONST;
    POLY_EVALUATE_VAR; POLY_CONST; POLY_VAR_UNIV]) o
    check (fun th -> fst(dest_const(fst(strip_comb(concl th)))) =
                     "ring_homomorphism")));;

let SVB_TS_DIFF = prove
 (`!f a b c t s u:A.
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        t IN ring_carrier f /\ s IN ring_carrier f /\ u IN ring_carrier f /\
        s = ring_add f (ring_pow f t 3)
             (ring_add f (ring_mul f a (ring_mul f (ring_pow f t 2) s))
               (ring_add f (ring_mul f b (ring_mul f t (ring_pow f s 2)))
                 (ring_mul f c (ring_pow f s 3))))
        ==> ring_mul f (ring_sub f s u)
             (ring_add f (ring_1 f)
               (ring_neg f
                 (ring_add f (ring_mul f a (ring_pow f t 2))
                   (ring_add f (ring_mul f b (ring_mul f t (ring_add f s u)))
                     (ring_mul f c
                       (ring_add f (ring_pow f s 2)
                         (ring_add f (ring_mul f s u)
                                     (ring_pow f u 2)))))))) =
            ring_neg f (ring_sub f u (ec_tsform f a b c t u))`,
  REWRITE_TAC[ec_tsform] THEN RING_TAC);;

let EC_WSER_APPROX = prove
 (`!(k:A ring) P a b c x y mu N.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\ 1 <= mu /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x,y)) /\
        nf_ec_filt k P mu (SOME(x,y))
        ==> nf_pmult k P ((N + 1) * mu)
             (ring_sub k (ring_inv k y)
                         (ec_wser_eval k a b c N (ring_div k x y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun v -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = v))) [`a:A`; `b:A`; `c:A`] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [NFF_CURVE]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [CONJUNCT2 nf_ec_filt]) THEN
  SUBGOAL_THEN
   `ring_inv k y IN ring_carrier k /\ ring_div k x y IN ring_carrier k /\
    ring_mul k y (ring_inv k y) = ring_1 k /\
    ring_mul k x (ring_inv k y) = ring_div k x (y:A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_DIV; FIELD_MUL_RINV] THEN
    REWRITE_TAC[ring_div];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `x:A`; `y:A`;
    `ring_inv k y:A`; `ring_div k x y:A`] NFF_TS_CURVE) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `N:num`;
    `mu:num`; `ring_div k x y:A`] SVB_WSER_RESIDUAL) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `N:num`;
    `mu:num`; `ring_div k x y:A`] SVB_WSER_EVAL_LEVEL) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  ABBREV_TAC `u = ec_wser_eval k a b c N (ring_div k x y):A` THEN
  ABBREV_TAC `t = ring_div k x y:A` THEN
  ABBREV_TAC `s = ring_inv k y:A` THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[NFF_PMULT_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `t:A`; `s:A`; `u:A`]
    SVB_TS_DIFF) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `nf_pmult k P 1
     (ring_neg k
       (ring_add k (ring_mul k a (ring_pow k t 2))
         (ring_add k (ring_mul k b (ring_mul k t (ring_add k s u)))
           (ring_mul k c
             (ring_add k (ring_pow k s 2)
               (ring_add k (ring_mul k s u) (ring_pow k (u:A) 2)))))))`
  ASSUME_TAC THENL [NFF_PMULT_ASM_TAC `mu:num`; ALL_TAC] THEN
  NFF_UNIT_TAC THEN
  NFF_SOLVE_TAC `ring_sub k s (u:A)` THEN
  MATCH_MP_TAC(REWRITE_RULE[ADD_CLAUSES]
   (ISPECL [`k:A ring`; `P:A->bool`; `0`] NF_PMULT_MUL)) THEN
  ASM_SIMP_TAC[NF_PMULT_0; NF_PMULT_NEG]);;

(* ------------------------------------------------------------------------- *)
(* The formal chord identities in powser_ring k (:num).                      *)
(* ------------------------------------------------------------------------- *)

let SVB_VAR_DISTINCT = prove
 (`!(r:A ring) (u:V) v.
        ~(ring_1 r = ring_0 r) /\ ~(u = v) ==> ~(poly_var r u = poly_var r v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISCH_THEN(MP_TAC o C AP_THM `monomial_var (u:V)`) THEN
  REWRITE_TAC[poly_var] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `u:V`) THEN
  ASM_REWRITE_TAC[monomial_var] THEN ARITH_TAC);;

let SVB_COMPOSE_WSER = prove
 (`!(k:A ring) a b c (g:(V->num)->A).
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        g IN ring_carrier(powser_ring k (:V)) /\ g monomial_1 = ring_0 k
        ==> powser_compose k (ec_wser k a b c) g =
            ec_tsform (powser_ring k (:V)) (poly_const k a) (poly_const k b)
              (poly_const k c) g (powser_compose k (ec_wser k a b c) g)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `g:(V->num)->A`; `(:V)`]
    POWSER_COMPOSE_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_WSER_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_WSER_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV)
    [th]) THEN
  MP_TAC(ISPECL [`powser_ring (k:A ring) (:1)`; `powser_ring (k:A ring) (:V)`;
    `\f:(1->num)->A. powser_compose k f (g:(V->num)->A)`;
    `poly_const (k:A ring) a:(1->num)->A`;
    `poly_const (k:A ring) b:(1->num)->A`;
    `poly_const (k:A ring) c:(1->num)->A`;
    `poly_var (k:A ring) one`; `ec_wser k a b c:(1->num)->A`]
    SVW_TSFORM_HOM) THEN
  ASM_REWRITE_TAC[POWSER_CONST; POWSER_VAR; IN_UNIV] THEN
  DISCH_THEN(SUBST1_TAC o BETA_RULE) THEN
  ASM_SIMP_TAC[POWSER_COMPOSE_CONST; POWSER_COMPOSE_VAR]);;

let SVB_LINE_FIRST = prove
 (`!r l t s:A.
        l IN ring_carrier r /\ t IN ring_carrier r /\ s IN ring_carrier r
        ==> s = ring_add r (ring_mul r l t) (ring_sub r s (ring_mul r l t))`,
  RING_TAC);;

let SVB_LINE_SECOND = prove
 (`!r l t1 t2 s1 s2:A.
        l IN ring_carrier r /\ t1 IN ring_carrier r /\ t2 IN ring_carrier r /\
        s1 IN ring_carrier r /\ s2 IN ring_carrier r /\
        ring_mul r l (ring_sub r t1 t2) = ring_sub r s1 s2
        ==> s2 = ring_add r (ring_mul r l t2)
                            (ring_sub r s1 (ring_mul r l t1))`,
  RING_TAC);;

let SVB_DIV_CANCEL = prove
 (`!r u v w:A.
        u IN ring_carrier r /\ v IN ring_carrier r /\ w IN ring_carrier r /\
        ring_mul r u (ring_inv r u) = ring_1 r
        ==> ring_mul r u
             (ring_sub r (ring_add r w (ring_mul r v (ring_inv r u))) w) = v`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `u:A`] RING_INV) THEN ASM_REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN SPEC_TAC(`ring_inv r u:A`,`z:A`) THEN
  REPEAT STRIP_TAC THEN RING_TAC);;

let SVB_FGL_CARRIERS = prove
 (`!(k:A ring) a b c.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> ec_fgl_slope k a b c IN ring_carrier(powser_ring k (:num)) /\
            ec_fgl_icept k a b c IN ring_carrier(powser_ring k (:num)) /\
            ec_fgl_lead k a b c IN ring_carrier(powser_ring k (:num)) /\
            ec_fgl_next k a b c IN ring_carrier(powser_ring k (:num)) /\
            ec_fgl k a b c IN ring_carrier(powser_ring k (:num)) /\
            powser_compose k (ec_wser k a b c) (poly_var k 0) IN
            ring_carrier(powser_ring k (:num)) /\
            powser_compose k (ec_wser k a b c) (poly_var k 1) IN
            ring_carrier(powser_ring k (:num)) /\
            ring_mul (powser_ring k (:num)) (ec_fgl_lead k a b c)
             (ring_inv (powser_ring k (:num)) (ec_fgl_lead k a b c)) =
            ring_1 (powser_ring k (:num))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_FGL_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MUL_RINV] THEN
  REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC SVB_POWSER_UNIV THEN
    EXISTS_TAC `{0,1}` THEN FIRST_ASSUM ACCEPT_TAC) THEN
  W(fun (_,w) -> MP_TAC(ISPECL [`k:A ring`;
    `ec_wser k a b c:(1->num)->A`; rand(lhand w); `(:num)`]
    POWSER_COMPOSE_IN_CARRIER)) THEN
  ASM_SIMP_TAC[EC_WSER_IN_CARRIER; POWSER_VAR; IN_UNIV;
               POLY_VAR_MONOMIAL_1]);;

let SVB_FORMAL_CHORD = prove
 (`!(k:A ring) a b c.
        integral_domain k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> ring_mul (powser_ring k (:num)) (ec_fgl_slope k a b c)
             (ring_add (powser_ring k (:num)) (ring_1 (powser_ring k (:num)))
               (ring_neg (powser_ring k (:num))
                 (ring_add (powser_ring k (:num))
                   (ring_mul (powser_ring k (:num)) (poly_const k a)
                     (ring_pow (powser_ring k (:num)) (poly_var k 0) 2))
                   (ring_add (powser_ring k (:num))
                     (ring_mul (powser_ring k (:num)) (poly_const k b)
                       (ring_mul (powser_ring k (:num)) (poly_var k 0)
                         (ring_add (powser_ring k (:num))
                           (powser_compose k (ec_wser k a b c) (poly_var k 0))
                           (powser_compose k (ec_wser k a b c)
                                             (poly_var k 1)))))
                     (ring_mul (powser_ring k (:num)) (poly_const k c)
                       (ring_add (powser_ring k (:num))
                         (ring_pow (powser_ring k (:num))
                           (powser_compose k (ec_wser k a b c) (poly_var k 0))
                           2)
                         (ring_add (powser_ring k (:num))
                           (ring_mul (powser_ring k (:num))
                             (powser_compose k (ec_wser k a b c)
                                               (poly_var k 0))
                             (powser_compose k (ec_wser k a b c)
                                               (poly_var k 1)))
                           (ring_pow (powser_ring k (:num))
                             (powser_compose k (ec_wser k a b c)
                                               (poly_var k 1))
                             2)))))))) =
            ring_add (powser_ring k (:num))
             (ring_pow (powser_ring k (:num)) (poly_var k 0) 2)
             (ring_add (powser_ring k (:num))
               (ring_mul (powser_ring k (:num)) (poly_var k 0) (poly_var k 1))
               (ring_add (powser_ring k (:num))
                 (ring_pow (powser_ring k (:num)) (poly_var k 1) 2)
                 (ring_add (powser_ring k (:num))
                   (ring_mul (powser_ring k (:num)) (poly_const k a)
                     (ring_mul (powser_ring k (:num))
                       (ring_add (powser_ring k (:num)) (poly_var k 0)
                                 (poly_var k 1))
                       (powser_compose k (ec_wser k a b c) (poly_var k 1))))
                   (ring_mul (powser_ring k (:num)) (poly_const k b)
                     (ring_pow (powser_ring k (:num))
                       (powser_compose k (ec_wser k a b c) (poly_var k 1))
                       2)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] SVB_FGL_CARRIERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `poly_var k 0 IN ring_carrier(powser_ring (k:A ring) (:num)) /\
    poly_var k 1 IN ring_carrier(powser_ring (k:A ring) (:num)) /\
    poly_const k a IN ring_carrier(powser_ring (k:A ring) (:num)) /\
    poly_const k b IN ring_carrier(powser_ring (k:A ring) (:num)) /\
    poly_const k c IN ring_carrier(powser_ring (k:A ring) (:num))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[POWSER_VAR; POWSER_CONST; IN_UNIV]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`powser_ring (k:A ring) (:num)`;
    `poly_const (k:A ring) a:(num->num)->A`;
    `poly_const (k:A ring) b:(num->num)->A`;
    `poly_const (k:A ring) c:(num->num)->A`;
    `ec_fgl_slope (k:A ring) a b c`; `ec_fgl_icept (k:A ring) a b c`;
    `poly_var (k:A ring) 0`; `poly_var (k:A ring) 1`;
    `powser_compose k (ec_wser k a b c) (poly_var (k:A ring) 0)`;
    `powser_compose k (ec_wser k a b c) (poly_var (k:A ring) 1)`]
   NFF_TS_CHORD_ALPHA) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[INTEGRAL_DOMAIN_POWSER_RING] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `poly_var (k:A ring) 0`]
      SVB_COMPOSE_WSER) THEN
    ASM_REWRITE_TAC[POLY_VAR_MONOMIAL_1; ec_tsform] THEN
    DISCH_THEN ACCEPT_TAC;
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `poly_var (k:A ring) 1`]
      SVB_COMPOSE_WSER) THEN
    ASM_REWRITE_TAC[POLY_VAR_MONOMIAL_1; ec_tsform] THEN
    DISCH_THEN ACCEPT_TAC;
    REWRITE_TAC[ec_fgl_icept] THEN MATCH_MP_TAC SVB_LINE_FIRST THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[ec_fgl_icept] THEN MATCH_MP_TAC SVB_LINE_SECOND THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_FGL_SLOPE_DIFF) THEN
    ASM_REWRITE_TAC[POWSER_CLAUSES];
    MATCH_MP_TAC SVB_VAR_DISTINCT THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_NONTRIVIAL; ARITH_EQ]]);;

let SVB_FORMAL_THIRD = prove
 (`!(k:A ring) a b c.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> ring_mul (powser_ring k (:num)) (ec_fgl_lead k a b c)
             (ring_sub (powser_ring k (:num)) (ec_fgl k a b c)
               (ring_add (powser_ring k (:num)) (poly_var k 0)
                                                (poly_var k 1))) =
            ec_fgl_next k a b c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] SVB_FGL_CARRIERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ec_fgl; ring_div] THEN MATCH_MP_TAC SVB_DIV_CANCEL THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_ADD THEN
  REWRITE_TAC[POWSER_VAR; IN_UNIV]);;

(* ------------------------------------------------------------------------- *)
(* The truncated chord identities, evaluated at (t1,t2) in P^mu.             *)
(* ------------------------------------------------------------------------- *)

let SVB_SUB_EQ_0 = prove
 (`!r x y:A. x = y ==> y IN ring_carrier r ==> ring_sub r x y = ring_0 r`,
  SIMP_TAC[RING_SUB_REFL]);;

let SVB_TRUNC_POLY01 = prove
 (`!(r:A ring) n p.
        p IN ring_carrier(powser_ring r {0,1})
        ==> powser_trunc r n p IN ring_carrier(poly_ring r (:num))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SVB_POLY_UNIV THEN
  EXISTS_TAC `{0,1}` THEN
  MP_TAC(ISPECL [`r:A ring`; `n:num`; `p:(num->num)->A`; `{0,1}`]
    POWSER_TRUNC_IN_CARRIER) THEN
  ASM_SIMP_TAC[FINITE_INSERT; FINITE_EMPTY]);;

(* SVB_LIFT r' amap tm: the ring expression tm rebuilt in the ring r', with  *)
(* the subterms listed in amap replaced by their images (looked up first).   *)

let SVB_LIFT =
  let ops = ["ring_add"; "ring_sub"; "ring_mul"] in
  fun r' amap ->
    let rec lift tm =
      try assoc tm amap with Failure _ ->
      match tm with
        Comb(Comb(Comb(Const(op,_),_),x),y) when mem op ops ->
          list_mk_icomb op [r'; lift x; lift y]
      | Comb(Comb(Const("ring_neg",_),_),x) ->
          list_mk_icomb "ring_neg" [r'; lift x]
      | Comb(Comb(Comb(Const("ring_pow",_),_),x),n) ->
          list_mk_icomb "ring_pow" [r'; lift x; n]
      | Comb(Const("ring_1",_),_) -> list_mk_icomb "ring_1" [r']
      | Comb(Const("ring_0",_),_) -> list_mk_icomb "ring_0" [r']
      | _ -> failwith ("SVB_LIFT: "^string_of_term tm) in
    lift;;

let SVB_TRUNC_FACTS = prove
 (`!(k:A ring) P a b c N mu t1 t2 lam u1 u2 ph.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        nf_pmult k P mu t1 /\ nf_pmult k P mu t2 /\
        poly_evaluate k (powser_trunc k N (ec_fgl_slope k a b c))
                        (\i. if i = 0 then t1 else t2) = lam /\
        ec_wser_eval k a b c N t1 = u1 /\ ec_wser_eval k a b c N t2 = u2 /\
        ec_fgl_eval k a b c N t1 t2 = ph
        ==> nf_pint k P lam /\ nf_pint k P ph /\
            nf_pmult k P ((N + 1) * mu)
             (ring_sub k
               (ring_mul k lam
                 (ring_add k (ring_1 k)
                   (ring_neg k
                     (ring_add k (ring_mul k a (ring_pow k t1 2))
                       (ring_add k
                         (ring_mul k b (ring_mul k t1 (ring_add k u1 u2)))
                         (ring_mul k c
                           (ring_add k (ring_pow k u1 2)
                             (ring_add k (ring_mul k u1 u2)
                                         (ring_pow k u2 2)))))))))
               (ring_add k (ring_pow k t1 2)
                 (ring_add k (ring_mul k t1 t2)
                   (ring_add k (ring_pow k t2 2)
                     (ring_add k
                       (ring_mul k a (ring_mul k (ring_add k t1 t2) u2))
                       (ring_mul k b (ring_pow k u2 2))))))) /\
            nf_pmult k P ((N + 1) * mu)
             (ring_sub k
               (ring_mul k
                 (ring_add k (ring_1 k)
                   (ring_add k (ring_mul k a lam)
                     (ring_add k (ring_mul k b (ring_pow k lam 2))
                                 (ring_mul k c (ring_pow k lam 3)))))
                 (ring_sub k ph (ring_add k t1 t2)))
               (ring_mul k (ring_sub k u1 (ring_mul k lam t1))
                 (ring_add k a
                   (ring_add k
                     (ring_mul k (ring_mul k (ring_of_num k 2) b) lam)
                     (ring_mul k (ring_mul k (ring_of_num k 3) c)
                                 (ring_pow k lam 2))))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_fgl_eval; ec_wser_eval] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MAP_EVERY (fun v -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = v))) [`a:A`; `b:A`; `c:A`] THEN
  MAP_EVERY (fun v -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PMULT_CARRIER o
    check (fun th -> rand(concl th) = v))) [`t1:A`; `t2:A`] THEN
  ABBREV_TAC `x = \i:num. if i = 0 then t1 else (t2:A)` THEN
  SUBGOAL_THEN
   `(x:num->A) 0 = t1 /\ x 1 = t2 /\ (!i. x i IN ring_carrier k) /\
    (!i. nf_pmult k P mu (x i))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN REWRITE_TAC[ARITH_EQ] THEN
    CONJ_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. nf_pint k P ((x:num->A) i)` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM NF_PMULT_0] THEN
    MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `mu:num` THEN
    ASM_REWRITE_TAC[LE_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `(:num)`; `x:num->A`]
    RING_HOMOMORPHISM_POLY_EVALUATE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] SVB_PINT_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `S = {z:A | nf_pint k P z}` THEN
  SUBGOAL_THEN `(a:A) IN S /\ b IN S /\ c IN S` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k (ring_of_num k 2) b IN S /\
                ring_mul k (ring_of_num k 3) (c:A) IN S`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_NUM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `S:A->bool`]
    EC_FGL_INTEGRAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `S:A->bool`]
    EC_WSER_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[FORALL_AND_THM]) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] SVB_FGL_CARRIERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `powser_trunc k N (ec_fgl_slope k a b c) IN
    ring_carrier(poly_ring (k:A ring) (:num)) /\
    powser_trunc k N (ec_fgl k a b c) IN
    ring_carrier(poly_ring (k:A ring) (:num))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_FGL_IN_CARRIER) THEN
    ASM_SIMP_TAC[SVB_TRUNC_POLY01];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `N:num`]
    SVB_WSER_TRUNC_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY (fun v ->
    MP_TAC(ISPECL [`k:A ring`;
      `powser_trunc k N (ec_wser k a b c):(1->num)->A`;
      v; `(:num)`; `x:num->A`] POWSER_COMPOSE_POLY_EVALUATE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[POLY_VAR_UNIV; POLY_VAR_MONOMIAL_1; IN_UNIV]; ALL_TAC] THEN
    ASM_SIMP_TAC[POLY_EVALUATE_VAR] THEN STRIP_TAC)
   [`poly_var (k:A ring) 0`; `poly_var (k:A ring) 1`] THEN
  MAP_EVERY (fun v ->
    ASSUME_TAC(SYM(ISPECL [`k:A ring`; `N:num`;
      `ec_wser k a b c:(1->num)->A`; v] SVC_COMPOSE_TRUNC_F)))
   [`poly_var (k:A ring) 0`; `poly_var (k:A ring) 1`] THEN
  MAP_EVERY (fun p -> ASSUME_TAC(ISPECL [`k:A ring`; `N:num`; p]
    SVC_TRUNC_TRUNC))
   [`ec_fgl_slope (k:A ring) a b c`; `ec_fgl (k:A ring) a b c`] THEN
  SUBGOAL_THEN
   `ring_powerseries k (ec_fgl_slope (k:A ring) a b c) /\
    ring_powerseries k (ec_fgl (k:A ring) a b c) /\
    ring_powerseries k
      (powser_compose k (ec_wser k a b c) (poly_var (k:A ring) 0)) /\
    ring_powerseries k
      (powser_compose k (ec_wser k a b c) (poly_var (k:A ring) 1)) /\
    ring_powerseries k (powser_trunc k N (ec_fgl_slope (k:A ring) a b c)) /\
    ring_powerseries k (powser_trunc k N (ec_fgl (k:A ring) a b c)) /\
    ring_powerseries k
      (powser_compose k (powser_trunc k N (ec_wser k a b c))
                        (poly_var (k:A ring) 0)) /\
    ring_powerseries k
      (powser_compose k (powser_trunc k N (ec_wser k a b c))
                        (poly_var (k:A ring) 1))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_POWERSERIES] THEN REPEAT CONJ_TAC THEN
    TRY(FIRST_ASSUM ACCEPT_TAC) THEN MATCH_MP_TAC POLY_IN_POWSER_RING THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_var k 0 IN ring_carrier(powser_ring (k:A ring) (:num)) /\
    poly_var k 1 IN ring_carrier(powser_ring (k:A ring) (:num)) /\
    poly_const k a IN ring_carrier(powser_ring (k:A ring) (:num)) /\
    poly_const k b IN ring_carrier(powser_ring (k:A ring) (:num)) /\
    poly_const k c IN ring_carrier(powser_ring (k:A ring) (:num)) /\
    poly_const k (ring_mul k (ring_of_num k 2) b) IN
    ring_carrier(powser_ring (k:A ring) (:num)) /\
    poly_const k (ring_mul k (ring_of_num k 3) c) IN
    ring_carrier(powser_ring (k:A ring) (:num))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[POWSER_VAR; POWSER_CONST; IN_UNIV; RING_MUL; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_var k 0 IN ring_carrier(poly_ring (k:A ring) (:num)) /\
    poly_var k 1 IN ring_carrier(poly_ring (k:A ring) (:num)) /\
    poly_const k a IN ring_carrier(poly_ring (k:A ring) (:num)) /\
    poly_const k b IN ring_carrier(poly_ring (k:A ring) (:num)) /\
    poly_const k c IN ring_carrier(poly_ring (k:A ring) (:num)) /\
    poly_const k (ring_mul k (ring_of_num k 2) b) IN
    ring_carrier(poly_ring (k:A ring) (:num)) /\
    poly_const k (ring_mul k (ring_of_num k 3) c) IN
    ring_carrier(poly_ring (k:A ring) (:num))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_VAR_UNIV; POLY_CONST; RING_MUL; RING_OF_NUM];
    ALL_TAC] THEN
  let pr = `poly_ring (k:A ring) (:num)`
  and xx = `x:num->A` and kk = `k:A ring` in
  let amap =
   [`lam:A`, `powser_trunc k N (ec_fgl_slope (k:A ring) a b c)`;
    `ph:A`, `powser_trunc k N (ec_fgl (k:A ring) a b c)`;
    `u1:A`, `powser_compose k (powser_trunc k N (ec_wser k a b c))
                              (poly_var (k:A ring) 0)`;
    `u2:A`, `powser_compose k (powser_trunc k N (ec_wser k a b c))
                              (poly_var (k:A ring) 1)`;
    `t1:A`, `poly_var (k:A ring) 0`; `t2:A`, `poly_var (k:A ring) 1`;
    `a:A`, `poly_const (k:A ring) a:(num->num)->A`;
    `b:A`, `poly_const (k:A ring) b:(num->num)->A`;
    `c:A`, `poly_const (k:A ring) c:(num->num)->A`;
    `ring_mul k (ring_of_num k 2) (b:A)`,
    `poly_const (k:A ring) (ring_mul k (ring_of_num k 2) b):(num->num)->A`;
    `ring_mul k (ring_of_num k 3) (c:A)`,
    `poly_const (k:A ring) (ring_mul k (ring_of_num k 3) c):(num->num)->A`]
  in
  let EVAL_STEP_TAC : tactic =
    W(fun (_,w) ->
      let ek = rand w in
      let ep = SVB_LIFT pr amap ek in
      SUBGOAL_THEN (mk_eq(list_mk_icomb "poly_evaluate" [kk; ep; xx], ek))
        (SUBST1_TAC o SYM) THENL
       [FIRST_ASSUM((fun hth -> SVB_EVAL_TAC hth
          [POLY_EVALUATE_CONST; POLY_EVALUATE_VAR; POLY_CONST;
           POLY_VAR_UNIV; RING_MUL; RING_OF_NUM]) o
          check (fun th -> fst(dest_const(fst(strip_comb(concl th)))) =
                           "ring_homomorphism"));
        ALL_TAC]) in
  let TOS_TAC : tactic =
    SUBGOAL_THEN `!z:A. nf_pint k P z <=> z IN S`
      (fun th -> REWRITE_TAC[th]) THENL
     [EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] in
  let INT_STEP_TAC : tactic =
    TOS_TAC THEN REWRITE_TAC[POLY_RING_CLAUSES] THEN SVB_INT_TAC in
  let TRUNC_STEP_TAC (lem:thm) (ths:thm list) : tactic =
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] lem) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC ths] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
      (ISPEC `powser_ring (k:A ring) (:num)` SVB_SUB_EQ_0)) THEN
    ANTS_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    REWRITE_TAC[POWSER_RING_CLAUSES] THEN DISCH_TAC THEN
    GEN_REWRITE_TAC RAND_CONV
     [GSYM(ISPECL [`k:A ring`; `N:num`] SVB_TRUNC_0)] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
     [GSYM th]) THEN
    REWRITE_TAC[POLY_RING_CLAUSES] THEN SVB_CONG_TAC in
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `lam:A`)) THEN
    MATCH_MP_TAC SVB_EVAL_PINT THEN EXISTS_TAC `(:num)` THEN
    ASM_REWRITE_TAC[IN_UNIV] THEN TOS_TAC THEN SVB_INT_TAC;
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `ph:A`)) THEN
    MATCH_MP_TAC SVB_EVAL_PINT THEN EXISTS_TAC `(:num)` THEN
    ASM_REWRITE_TAC[IN_UNIV] THEN TOS_TAC THEN SVB_INT_TAC;
    EVAL_STEP_TAC THEN MATCH_MP_TAC SVB_TRUNC_EVAL THEN
    EXISTS_TAC `(:num)` THEN ASM_REWRITE_TAC[IN_UNIV] THEN
    REPEAT CONJ_TAC THENL
     [RING_CARRIER_TAC;
      INT_STEP_TAC;
      TRUNC_STEP_TAC SVB_FORMAL_CHORD []];
    EVAL_STEP_TAC THEN MATCH_MP_TAC SVB_TRUNC_EVAL THEN
    EXISTS_TAC `(:num)` THEN ASM_REWRITE_TAC[IN_UNIV] THEN
    REPEAT CONJ_TAC THENL
     [RING_CARRIER_TAC;
      INT_STEP_TAC;
      TRUNC_STEP_TAC SVB_FORMAL_THIRD
        [ec_fgl_lead; ec_fgl_next; ec_fgl_icept]]]);;

(* ------------------------------------------------------------------------- *)
(* The valuation argument: the actual slope al and the truncated formal one  *)
(* agree mod P^((N + 1) mu), and then so do t(Q1 + Q2) and F^(N)(t1,t2).     *)
(* ------------------------------------------------------------------------- *)

let SVB_DL_STEP = prove
 (`!r a b c al lam t1 t2 s1 s2 u1 u2:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
        al IN ring_carrier r /\ lam IN ring_carrier r /\
        t1 IN ring_carrier r /\ t2 IN ring_carrier r /\ s1 IN ring_carrier r /\
        s2 IN ring_carrier r /\ u1 IN ring_carrier r /\ u2 IN ring_carrier r /\
        ring_mul r al
          (ring_add r (ring_1 r)
            (ring_neg r
              (ring_add r (ring_mul r a (ring_pow r t1 2))
                (ring_add r (ring_mul r b (ring_mul r t1 (ring_add r s1 s2)))
                  (ring_mul r c
                    (ring_add r (ring_pow r s1 2)
                      (ring_add r (ring_mul r s1 s2) (ring_pow r s2 2)))))))) =
        ring_add r (ring_pow r t1 2)
          (ring_add r (ring_mul r t1 t2)
            (ring_add r (ring_pow r t2 2)
              (ring_add r (ring_mul r a (ring_mul r (ring_add r t1 t2) s2))
                (ring_mul r b (ring_pow r s2 2)))))
        ==> ring_mul r (ring_sub r al lam)
              (ring_add r (ring_1 r)
                (ring_neg r
                  (ring_add r (ring_mul r a (ring_pow r t1 2))
                    (ring_add r
                      (ring_mul r b (ring_mul r t1 (ring_add r s1 s2)))
                      (ring_mul r c
                        (ring_add r (ring_pow r s1 2)
                          (ring_add r (ring_mul r s1 s2)
                            (ring_pow r s2 2)))))))) =
            ring_add r
              (ring_mul r (ring_sub r s2 u2)
                (ring_add r (ring_mul r a (ring_add r t1 t2))
                  (ring_mul r b (ring_add r s2 u2))))
              (ring_add r
                (ring_neg r
                  (ring_sub r
                    (ring_mul r lam
                      (ring_add r (ring_1 r)
                        (ring_neg r
                          (ring_add r (ring_mul r a (ring_pow r t1 2))
                            (ring_add r
                              (ring_mul r b (ring_mul r t1 (ring_add r u1 u2)))
                              (ring_mul r c
                                (ring_add r (ring_pow r u1 2)
                                  (ring_add r (ring_mul r u1 u2)
                                    (ring_pow r u2 2)))))))))
                    (ring_add r (ring_pow r t1 2)
                      (ring_add r (ring_mul r t1 t2)
                        (ring_add r (ring_pow r t2 2)
                          (ring_add r
                            (ring_mul r a (ring_mul r (ring_add r t1 t2) u2))
                            (ring_mul r b (ring_pow r u2 2))))))))
                (ring_mul r lam
                  (ring_add r
                    (ring_mul r b
                      (ring_mul r t1
                        (ring_add r (ring_sub r s1 u1) (ring_sub r s2 u2))))
                    (ring_mul r c
                      (ring_add r
                        (ring_mul r (ring_sub r s1 u1) (ring_add r s1 u1))
                        (ring_add r (ring_mul r (ring_sub r s1 u1) s2)
                          (ring_add r (ring_mul r u1 (ring_sub r s2 u2))
                            (ring_mul r (ring_sub r s2 u2)
                              (ring_add r s2 u2)))))))))`,
  RING_TAC);;

let SVB_T3_STEP = prove
 (`!r a b c al lam t1 t2 t3 s1 u1 ph:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
        al IN ring_carrier r /\ lam IN ring_carrier r /\
        t1 IN ring_carrier r /\ t2 IN ring_carrier r /\ t3 IN ring_carrier r /\
        s1 IN ring_carrier r /\ u1 IN ring_carrier r /\ ph IN ring_carrier r /\
        ring_mul r
          (ring_add r (ring_1 r)
            (ring_add r (ring_mul r a al)
              (ring_add r (ring_mul r b (ring_pow r al 2))
                (ring_mul r c (ring_pow r al 3)))))
          (ring_sub r (ring_sub r t3 t1) t2) =
        ring_mul r (ring_sub r s1 (ring_mul r al t1))
          (ring_add r a
            (ring_add r (ring_mul r (ring_of_num r 2) (ring_mul r b al))
              (ring_mul r (ring_of_num r 3) (ring_mul r c (ring_pow r al 2)))))
        ==> ring_mul r
              (ring_add r (ring_1 r)
                (ring_add r (ring_mul r a al)
                  (ring_add r (ring_mul r b (ring_pow r al 2))
                    (ring_mul r c (ring_pow r al 3)))))
              (ring_sub r t3 ph) =
            ring_add r
              (ring_add r
                (ring_mul r
                  (ring_sub r (ring_sub r s1 u1)
                    (ring_mul r (ring_sub r al lam) t1))
                  (ring_add r a
                    (ring_add r
                      (ring_mul r (ring_of_num r 2) (ring_mul r b al))
                      (ring_mul r (ring_of_num r 3)
                        (ring_mul r c (ring_pow r al 2))))))
                (ring_mul r (ring_sub r u1 (ring_mul r lam t1))
                  (ring_mul r (ring_sub r al lam)
                    (ring_add r (ring_mul r (ring_of_num r 2) b)
                      (ring_mul r (ring_of_num r 3)
                        (ring_mul r c (ring_add r al lam)))))))
              (ring_add r
                (ring_neg r
                  (ring_sub r
                    (ring_mul r
                      (ring_add r (ring_1 r)
                        (ring_add r (ring_mul r a lam)
                          (ring_add r (ring_mul r b (ring_pow r lam 2))
                            (ring_mul r c (ring_pow r lam 3)))))
                      (ring_sub r ph (ring_add r t1 t2)))
                    (ring_mul r (ring_sub r u1 (ring_mul r lam t1))
                      (ring_add r a
                        (ring_add r
                          (ring_mul r (ring_mul r (ring_of_num r 2) b) lam)
                          (ring_mul r (ring_mul r (ring_of_num r 3) c)
                            (ring_pow r lam 2)))))))
                (ring_neg r
                  (ring_mul r
                    (ring_mul r (ring_sub r al lam)
                      (ring_add r a
                        (ring_add r (ring_mul r b (ring_add r al lam))
                          (ring_mul r c
                            (ring_add r (ring_pow r al 2)
                              (ring_add r (ring_mul r al lam)
                                (ring_pow r lam 2)))))))
                    (ring_sub r ph (ring_add r t1 t2)))))`,
  RING_TAC);;

let SVB_PMULT_PINT = prove
 (`!k:A ring P n x. nf_pmult k P n x ==> nf_pint k P x`,
  REWRITE_TAC[GSYM NF_PMULT_0] THEN MESON_TAC[NF_PMULT_MONO; LE_0]);;

(* After NFF_SOLVE_TAC: a goal nf_pmult k P M (ring_mul k (ring_inv k d) r)  *)
(* with nf_pint k P (ring_inv k d) among the assumptions; the level of r is  *)
(* found by NFF_PMULT_ASM_TAC `M:num`.                                       *)

let SVB_SOLVED_LEVEL_TAC : tactic =
  MATCH_MP_TAC(REWRITE_RULE[ADD_CLAUSES]
   (ISPECL [`k:A ring`; `P:A->bool`; `0`] NF_PMULT_MUL)) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [REWRITE_TAC[NF_PMULT_0] THEN FIRST_ASSUM ACCEPT_TAC;
    NFF_PMULT_ASM_TAC `M:num`];;

let SVB_CORE = prove
 (`!(k:A ring) P a b c N mu t1 t2 s1 s2 al t3.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ 1 <= mu /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        nf_pmult k P mu t1 /\ nf_pmult k P mu t2 /\
        nf_pmult k P (3 * mu) s1 /\ nf_pmult k P (3 * mu) s2 /\
        nf_pmult k P ((N + 1) * mu)
         (ring_sub k s1 (ec_wser_eval k a b c N t1)) /\
        nf_pmult k P ((N + 1) * mu)
         (ring_sub k s2 (ec_wser_eval k a b c N t2)) /\
        al IN ring_carrier k /\ t3 IN ring_carrier k /\
        ring_mul k al
          (ring_add k (ring_1 k)
            (ring_neg k
              (ring_add k (ring_mul k a (ring_pow k t1 2))
                (ring_add k (ring_mul k b (ring_mul k t1 (ring_add k s1 s2)))
                  (ring_mul k c
                    (ring_add k (ring_pow k s1 2)
                      (ring_add k (ring_mul k s1 s2) (ring_pow k s2 2)))))))) =
        ring_add k (ring_pow k t1 2)
          (ring_add k (ring_mul k t1 t2)
            (ring_add k (ring_pow k t2 2)
              (ring_add k (ring_mul k a (ring_mul k (ring_add k t1 t2) s2))
                (ring_mul k b (ring_pow k s2 2))))) /\
        ring_mul k
          (ring_add k (ring_1 k)
            (ring_add k (ring_mul k a al)
              (ring_add k (ring_mul k b (ring_pow k al 2))
                (ring_mul k c (ring_pow k al 3)))))
          (ring_sub k (ring_sub k t3 t1) t2) =
        ring_mul k (ring_sub k s1 (ring_mul k al t1))
          (ring_add k a
            (ring_add k (ring_mul k (ring_of_num k 2) (ring_mul k b al))
              (ring_mul k (ring_of_num k 3) (ring_mul k c (ring_pow k al 2)))))
        ==> nf_pmult k P ((N + 1) * mu)
             (ring_sub k t3 (ec_fgl_eval k a b c N t1 t2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun v -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = v))) [`a:A`; `b:A`; `c:A`] THEN
  MAP_EVERY (fun v -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP SVB_PMULT_PINT o
    check (fun th -> rand(concl th) = v)))
   [`t1:A`; `t2:A`; `s1:A`; `s2:A`] THEN
  MAP_EVERY (fun v -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = v)))
   [`t1:A`; `t2:A`; `s1:A`; `s2:A`] THEN
  MAP_EVERY (fun v -> MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`;
     `c:A`; `N:num`; v] SVB_WSER_EVAL_PINT) THEN
    ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC]) [`t1:A`; `t2:A`] THEN
  ABBREV_TAC `u1 = ec_wser_eval k a b c N (t1:A)` THEN
  ABBREV_TAC `u2 = ec_wser_eval k a b c N (t2:A)` THEN
  ABBREV_TAC
   `lam = poly_evaluate k (powser_trunc k N (ec_fgl_slope k a b c))
                          (\i. if i = 0 then t1 else (t2:A))` THEN
  ABBREV_TAC `ph = ec_fgl_eval k a b c N (t1:A) t2` THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `N:num`;
    `mu:num`; `t1:A`; `t2:A`; `lam:A`; `u1:A`; `u2:A`; `ph:A`]
    SVB_TRUNC_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MAP_EVERY (fun v -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = v)))
   [`u1:A`; `u2:A`; `lam:A`; `ph:A`] THEN
  ABBREV_TAC `M = (N + 1) * mu` THEN
  SUBGOAL_THEN
   `nf_pmult (k:A ring) P 1
      (ring_neg k
        (ring_add k (ring_mul k a (ring_pow k t1 2))
          (ring_add k (ring_mul k b (ring_mul k t1 (ring_add k s1 s2)))
            (ring_mul k c
              (ring_add k (ring_pow k s1 2)
                (ring_add k (ring_mul k s1 s2) (ring_pow k s2 2)))))))`
  ASSUME_TAC THENL [NFF_PMULT_ASM_TAC `mu:num`; ALL_TAC] THEN
  NFF_UNIT_TAC THEN
  SUBGOAL_THEN `nf_pmult k P (2 * mu) (al:A)` ASSUME_TAC THENL
   [NFF_SOLVE_TAC `al:A` THEN NFF_PMULT_ASM_TAC `mu:num`; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SVB_PMULT_PINT o
    check (fun th -> rand(concl th) = `al:A`)) THEN
  SUBGOAL_THEN
   `nf_pmult (k:A ring) P 1
      (ring_add k (ring_mul k a al)
        (ring_add k (ring_mul k b (ring_pow k al 2))
          (ring_mul k c (ring_pow k al 3))))`
  ASSUME_TAC THENL [NFF_PMULT_ASM_TAC `mu:num`; ALL_TAC] THEN
  NFF_UNIT_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `al:A`; `lam:A`; `t1:A`;
    `t2:A`; `s1:A`; `s2:A`; `u1:A`; `u2:A`] SVB_DL_STEP) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `nf_pmult k P M (ring_sub k al (lam:A))` ASSUME_TAC THENL
   [NFF_SOLVE_TAC `ring_sub k al (lam:A)` THEN SVB_SOLVED_LEVEL_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `al:A`; `lam:A`; `t1:A`;
    `t2:A`; `t3:A`; `s1:A`; `u1:A`; `ph:A`] SVB_T3_STEP) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  NFF_SOLVE_TAC `ring_sub k t3 (ph:A)` THEN SVB_SOLVED_LEVEL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The (t,s)-chord identities for two points of E_mu: the slope al of the    *)
(* line s = al t + be through (t1,s1) and (t2,s2) satisfies                  *)
(* al (1 - D_s) = D_t, and the t-coordinate t3 of the sum satisfies          *)
(* A (t3 - t1 - t2) = (s1 - al t1) K, as in NFF_TS_CHORD_ALPHA and           *)
(* NFF_TS_THIRD. Opposite points use the line through the origin.            *)
(* ------------------------------------------------------------------------- *)

let SVB_CH_OPP_IDENT = prove
 (`!f a b c t s v t2 s2:A.
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        t IN ring_carrier f /\ s IN ring_carrier f /\ v IN ring_carrier f /\
        ring_mul f t v = ring_1 f /\
        s = ring_add f (ring_pow f t 3)
             (ring_add f (ring_mul f a (ring_mul f (ring_pow f t 2) s))
               (ring_add f (ring_mul f b (ring_mul f t (ring_pow f s 2)))
                 (ring_mul f c (ring_pow f s 3)))) /\
        t2 = ring_neg f t /\ s2 = ring_neg f s
        ==> ring_mul f s v IN ring_carrier f /\
            (ring_mul f (ring_mul f s v)
             (ring_add f (ring_1 f)
               (ring_neg f
                 (ring_add f (ring_mul f a (ring_pow f t 2))
                   (ring_add f
                     (ring_mul f b (ring_mul f t (ring_add f s s2)))
                     (ring_mul f c
                       (ring_add f (ring_pow f s 2)
                         (ring_add f (ring_mul f s s2)
                                     (ring_pow f s2 2)))))))) =
            ring_add f (ring_pow f t 2)
             (ring_add f (ring_mul f t t2)
               (ring_add f (ring_pow f t2 2)
                 (ring_add f
                   (ring_mul f a (ring_mul f (ring_add f t t2) s2))
                   (ring_mul f b (ring_pow f s2 2)))))) /\
            (ring_mul f
             (ring_add f (ring_1 f)
               (ring_add f (ring_mul f a (ring_mul f s v))
                 (ring_add f (ring_mul f b (ring_pow f (ring_mul f s v) 2))
                             (ring_mul f c (ring_pow f (ring_mul f s v) 3)))))
             (ring_sub f (ring_sub f (ring_0 f) t) t2) =
            ring_mul f (ring_sub f s (ring_mul f (ring_mul f s v) t))
             (ring_add f a
               (ring_add f
                 (ring_mul f (ring_of_num f 2) (ring_mul f b (ring_mul f s v)))
                 (ring_mul f (ring_of_num f 3)
                   (ring_mul f c (ring_pow f (ring_mul f s v) 2))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun v -> FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = v))) [`t2:A`; `s2:A`] THEN
  REPEAT CONJ_TAC THENL [RING_CARRIER_TAC; RING_TAC; RING_TAC]);;

let SVB_CH_TAN_FORM = prove
 (`!f a b c al t s:A.
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        al IN ring_carrier f /\ t IN ring_carrier f /\ s IN ring_carrier f /\
        ring_mul f al
         (ring_add f (ring_1 f)
           (ring_neg f
             (ring_add f (ring_mul f a (ring_pow f t 2))
               (ring_add f
                 (ring_mul f (ring_of_num f 2)
                             (ring_mul f b (ring_mul f t s)))
                 (ring_mul f (ring_of_num f 3)
                             (ring_mul f c (ring_pow f s 2))))))) =
        ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f t 2))
         (ring_add f
           (ring_mul f (ring_of_num f 2) (ring_mul f a (ring_mul f t s)))
           (ring_mul f b (ring_pow f s 2)))
        ==> ring_mul f al
             (ring_add f (ring_1 f)
               (ring_neg f
                 (ring_add f (ring_mul f a (ring_pow f t 2))
                   (ring_add f
                     (ring_mul f b (ring_mul f t (ring_add f s s)))
                     (ring_mul f c
                       (ring_add f (ring_pow f s 2)
                         (ring_add f (ring_mul f s s)
                                     (ring_pow f s 2)))))))) =
            ring_add f (ring_pow f t 2)
             (ring_add f (ring_mul f t t)
               (ring_add f (ring_pow f t 2)
                 (ring_add f
                   (ring_mul f a (ring_mul f (ring_add f t t) s))
                   (ring_mul f b (ring_pow f s 2)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN RING_TAC);;

let SVB_CH_FILT_1 = prove
 (`!(k:A ring) P mu Q.
        1 <= mu /\ nf_ec_filt k P mu Q ==> nf_ec_filt k P 1 Q`,
  REPEAT GEN_TAC THEN SPEC_TAC(`Q:(A#A)option`,`Q:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; nf_ec_filt] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC NF_PMULT_MONO THENL
   [EXISTS_TAC `mu:num`; EXISTS_TAC `3 * mu`] THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let SVB_CH_NEG_Y = prove
 (`!f x y1 y2:A.
        x IN ring_carrier f /\ y1 IN ring_carrier f /\ y2 IN ring_carrier f /\
        ring_add f y1 (ring_add f y2 (ring_add f (ring_mul f (ring_0 f) x)
                                                (ring_0 f))) = ring_0 f
        ==> y2 = ring_neg f y1`,
  RING_TAC);;

let SVB_CH_OPP = prove
 (`!(k:A ring) P mu a b c x1 y1 t1 t2 s1 s2.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ 1 <= mu /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x1,y1)) /\
        nf_ec_filt k P mu (SOME(x1,y1)) /\
        ring_div k x1 y1 = t1 /\ ring_inv k y1 = s1 /\
        t2 = ring_neg k t1 /\ s2 = ring_neg k s1
        ==> ?al. al IN ring_carrier k /\
                 (ring_mul k al
                  (ring_add k (ring_1 k)
                    (ring_neg k
                      (ring_add k (ring_mul k a (ring_pow k t1 2))
                        (ring_add k
                          (ring_mul k b (ring_mul k t1 (ring_add k s1 s2)))
                          (ring_mul k c
                            (ring_add k (ring_pow k s1 2)
                              (ring_add k (ring_mul k s1 s2)
                                          (ring_pow k s2 2)))))))) =
                 ring_add k (ring_pow k t1 2)
                  (ring_add k (ring_mul k t1 t2)
                    (ring_add k (ring_pow k t2 2)
                      (ring_add k
                        (ring_mul k a (ring_mul k (ring_add k t1 t2) s2))
                        (ring_mul k b (ring_pow k s2 2)))))) /\
                 (ring_mul k
                  (ring_add k (ring_1 k)
                    (ring_add k (ring_mul k a al)
                      (ring_add k (ring_mul k b (ring_pow k al 2))
                                  (ring_mul k c (ring_pow k al 3)))))
                  (ring_sub k (ring_sub k (ring_0 k) t1) t2) =
                 ring_mul k (ring_sub k s1 (ring_mul k al t1))
                  (ring_add k a
                    (ring_add k
                      (ring_mul k (ring_of_num k 2) (ring_mul k b al))
                      (ring_mul k (ring_of_num k 3)
                                  (ring_mul k c (ring_pow k al 2))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> lhs(concl th) = `s2:A`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> lhs(concl th) = `t2:A`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (fun th -> rhs(concl th) = `s1:A`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (fun th -> rhs(concl th) = `t1:A`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `x1:A`;
                 `y1:A`] NF_EC_FILT_MAXLEVEL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC SVB_CH_FILT_1 THEN EXISTS_TAC `mu:num` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  NFF_POINT_SETUP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [CONJUNCT2 nf_ec_filt]) THEN
  SUBGOAL_THEN
   `ring_inv k y1 IN ring_carrier k /\ ring_div k x1 y1 IN ring_carrier k /\
    ring_mul k y1 (ring_inv k y1) = ring_1 k /\
    ring_mul k x1 (ring_inv k y1) = ring_div k x1 (y1:A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_DIV; FIELD_MUL_RINV] THEN
    REWRITE_TAC[ring_div];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `x1:A`; `y1:A`;
    `ring_inv k y1:A`; `ring_div k x1 y1:A`] NFF_TS_CURVE) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  EXISTS_TAC `ring_mul k (ring_inv k y1) (ring_inv k (ring_div k x1 y1)):A`
  THEN MATCH_MP_TAC SVB_CH_OPP_IDENT THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; REFL_TAC;
         MATCH_MP_TAC RING_INV THEN FIRST_ASSUM ACCEPT_TAC;
         MATCH_MP_TAC FIELD_MUL_RINV THEN NFF_ACC_TAC]);;

let SVB_CH_TANGENT = prove
 (`!k:A ring P nu a b c x1 y1 t1 s1 l n be al x3 y3.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        1 <= nu /\ nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x1,y1)) /\
        ~(y1 = ring_0 k) /\ ring_div k x1 y1 = t1 /\ ring_inv k y1 = s1 /\
        nf_pmult k P nu t1 /\ nf_pmult k P (3 * nu) s1 /\
        l IN ring_carrier k /\
        ring_mul k l
         (ring_add k (ring_mul k (ring_of_num k 2) y1)
                     (ring_add k (ring_mul k (ring_0 k) x1) (ring_0 k))) =
        ring_sub k
         (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x1 2))
           (ring_add k (ring_mul k (ring_of_num k 2) (ring_mul k a x1)) b))
         (ring_mul k (ring_0 k) y1) /\
        ring_sub k y1 (ring_mul k l x1) = n /\ ring_inv k n = be /\
        ring_neg k (ring_mul k l be) = al /\
        x3 = ring_sub k (ring_add k (ring_pow k l 2) (ring_mul k (ring_0 k) l))
                        (ring_add k a (ring_add k x1 x1)) /\
        y3 = ring_sub k
              (ring_neg k (ring_add k (ring_mul k (ring_add k l (ring_0 k)) x3)
                                      n))
              (ring_0 k) /\
        ~(y3 = ring_0 k)
        ==> al IN ring_carrier k /\
            (ring_mul k al
             (ring_add k (ring_1 k)
               (ring_neg k
                 (ring_add k (ring_mul k a (ring_pow k t1 2))
                   (ring_add k
                     (ring_mul k b (ring_mul k t1 (ring_add k s1 s1)))
                     (ring_mul k c
                       (ring_add k (ring_pow k s1 2)
                         (ring_add k (ring_mul k s1 s1)
                                     (ring_pow k s1 2)))))))) =
            ring_add k (ring_pow k t1 2)
             (ring_add k (ring_mul k t1 t1)
               (ring_add k (ring_pow k t1 2)
                 (ring_add k
                   (ring_mul k a (ring_mul k (ring_add k t1 t1) s1))
                   (ring_mul k b (ring_pow k s1 2)))))) /\
            (ring_mul k
             (ring_add k (ring_1 k)
               (ring_add k (ring_mul k a al)
                 (ring_add k (ring_mul k b (ring_pow k al 2))
                             (ring_mul k c (ring_pow k al 3)))))
             (ring_sub k (ring_sub k (ring_div k x3 y3) t1) t1) =
            ring_mul k (ring_sub k s1 (ring_mul k al t1))
             (ring_add k a
               (ring_add k
                 (ring_mul k (ring_of_num k 2) (ring_mul k b al))
                 (ring_mul k (ring_of_num k 3)
                             (ring_mul k c (ring_pow k al 2))))))`,
  let tacA = MATCH_MP_TAC NFF_TS_SOLVED_A THEN NFF_ACC_TAC
  and tacB = MATCH_MP_TAC NFF_TS_SOLVED_B_TANGENT THEN
             MAP_EVERY EXISTS_TAC [`a:A`; `y1:A`] THEN NFF_ACC_TAC in
  let tacC = MATCH_MP_TAC NFF_TS_SOLVED_C THEN
             MAP_EVERY EXISTS_TAC [`a:A`; `b:A`; `l:A`; `y1:A`] THEN
             REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; tacA; tacB]
  and tacY = MATCH_MP_TAC NFF_Y3_EQ THEN NFF_ACC_TAC in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`a:A`; `b:A`; `c:A`] THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PMULT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`t1:A`; `s1:A`] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [NFF_CURVE]) THEN
  SUBGOAL_THEN `(n:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(be:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "be" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(al:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "al" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(x3:A) IN ring_carrier k` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `x3:A`)) THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(y3:A) IN ring_carrier k` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `y3:A`)) THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k y1 s1 = ring_1 (k:A ring)` ASSUME_TAC THENL
   [EXPAND_TAC "s1" THEN MATCH_MP_TAC FIELD_MUL_RINV THEN NFF_ACC_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k x1 s1 = (t1:A)` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["t1"; "s1"] THEN REWRITE_TAC[ring_div];
    ALL_TAC] THEN
  SUBGOAL_THEN `nf_pmult k P 1 (t1:A) /\ nf_pmult k P 3 (s1:A)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NF_PMULT_MONO THENL
     [EXISTS_TAC `nu:num`; EXISTS_TAC `3 * nu`] THEN
    CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    UNDISCH_TAC `1 <= nu` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nf_pmult k P 1
     (ring_neg k
       (ring_add k (ring_mul k a (ring_pow k t1 2))
         (ring_add k
           (ring_mul k (ring_of_num k 2) (ring_mul k b (ring_mul k t1 s1)))
           (ring_mul k (ring_of_num k 3)
                       (ring_mul k c (ring_pow k (s1:A) 2))))))`
  ASSUME_TAC THENL [NFF_PMULT_ASM_TAC `1`; ALL_TAC] THEN
  NFF_UNIT_TAC THEN
  SUBGOAL_THEN `y1 = ring_add k (ring_mul k l x1) (n:A)` ASSUME_TAC THENL
   [MATCH_MP_TAC NFF_LINE_EQ THEN NFF_ACC_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `n:A = ring_0 k` THENL
   [MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `l:A`; `n:A`; `x1:A`;
                   `y1:A`; `s1:A`; `t1:A`] NFF_TS_TANGENT_ZERO) THEN
    ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k n be = ring_1 (k:A ring)` ASSUME_TAC THENL
   [EXPAND_TAC "be" THEN MATCH_MP_TAC FIELD_MUL_RINV THEN NFF_ACC_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A`; `n:A`; `x1:A`; `y1:A`; `s1:A`; `t1:A`;
                 `be:A`; `al:A`] NFF_TS_LINE) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `l:A`; `n:A`; `x1:A`;
                 `y1:A`; `s1:A`; `t1:A`; `be:A`; `al:A`]
    NFF_TS_TANGENT_ALPHA) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `l:A`; `n:A`; `x1:A`;
                 `y1:A`; `x1:A`; `y1:A`; `x3:A`; `y3:A`; `s1:A`; `t1:A`;
                 `s1:A`; `t1:A`; `al:A`; `be:A`] NFF_TS_THIRD) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; tacA; tacB; tacC; tacY];
    STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`ring_inv k y3:A`; `ring_div k x3 y3:A`] o
    check (is_forall o concl)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_INV THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC FIELD_MUL_RINV THEN NFF_ACC_TAC;
      REWRITE_TAC[ring_div]];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`k:A ring`; `s1:A`; `al:A`; `t1:A`; `be:A`] NFF_BE_EQ) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC SVB_CH_TAN_FORM THEN NFF_ACC_TAC;
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `be:A`)) THEN
    FIRST_ASSUM ACCEPT_TAC]);;

let SVB_CH_CHORD = prove
 (`!k:A ring P nu a b c x1 y1 t1 s1 x2 y2 t2 s2 l n be al x3 y3.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        1 <= nu /\ nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x1,y1)) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x2,y2)) /\
        ~(y1 = ring_0 k) /\ ring_div k x1 y1 = t1 /\ ring_inv k y1 = s1 /\
        nf_pmult k P nu t1 /\ nf_pmult k P (3 * nu) s1 /\
        ~(y2 = ring_0 k) /\ ring_div k x2 y2 = t2 /\ ring_inv k y2 = s2 /\
        nf_pmult k P nu t2 /\ nf_pmult k P (3 * nu) s2 /\
        ~(x1 = x2) /\ l IN ring_carrier k /\
        ring_mul k l (ring_sub k x2 x1) = ring_sub k y2 y1 /\
        ring_sub k y1 (ring_mul k l x1) = n /\ ring_inv k n = be /\
        ring_neg k (ring_mul k l be) = al /\
        x3 = ring_sub k (ring_add k (ring_pow k l 2) (ring_mul k (ring_0 k) l))
                        (ring_add k a (ring_add k x1 x2)) /\
        y3 = ring_sub k
              (ring_neg k (ring_add k (ring_mul k (ring_add k l (ring_0 k)) x3)
                                      n))
              (ring_0 k) /\
        ~(y3 = ring_0 k)
        ==> al IN ring_carrier k /\
            (ring_mul k al
             (ring_add k (ring_1 k)
               (ring_neg k
                 (ring_add k (ring_mul k a (ring_pow k t1 2))
                   (ring_add k
                     (ring_mul k b (ring_mul k t1 (ring_add k s1 s2)))
                     (ring_mul k c
                       (ring_add k (ring_pow k s1 2)
                         (ring_add k (ring_mul k s1 s2)
                                     (ring_pow k s2 2)))))))) =
            ring_add k (ring_pow k t1 2)
             (ring_add k (ring_mul k t1 t2)
               (ring_add k (ring_pow k t2 2)
                 (ring_add k
                   (ring_mul k a (ring_mul k (ring_add k t1 t2) s2))
                   (ring_mul k b (ring_pow k s2 2)))))) /\
            (ring_mul k
             (ring_add k (ring_1 k)
               (ring_add k (ring_mul k a al)
                 (ring_add k (ring_mul k b (ring_pow k al 2))
                             (ring_mul k c (ring_pow k al 3)))))
             (ring_sub k (ring_sub k (ring_div k x3 y3) t1) t2) =
            ring_mul k (ring_sub k s1 (ring_mul k al t1))
             (ring_add k a
               (ring_add k
                 (ring_mul k (ring_of_num k 2) (ring_mul k b al))
                 (ring_mul k (ring_of_num k 3)
                             (ring_mul k c (ring_pow k al 2))))))`,
  let tacL1 = MATCH_MP_TAC NFF_LINE_EQ THEN NFF_ACC_TAC
  and tacL2 = MATCH_MP_TAC NFF_LINE_EQ2 THEN
              MAP_EVERY EXISTS_TAC [`x1:A`; `y1:A`] THEN NFF_ACC_TAC in
  let tacA = MATCH_MP_TAC NFF_TS_SOLVED_A THEN NFF_ACC_TAC
  and tacB = MATCH_MP_TAC NFF_TS_CHORD_SOLVED_B THEN
             MAP_EVERY EXISTS_TAC [`a:A`; `c:A`; `y1:A`; `y2:A`] THEN
             REPEAT CONJ_TAC THEN
             FIRST [FIRST_ASSUM ACCEPT_TAC; tacL1; tacL2] in
  let tacC = MATCH_MP_TAC NFF_TS_SOLVED_C THEN
             MAP_EVERY EXISTS_TAC [`a:A`; `b:A`; `l:A`; `y1:A`] THEN
             REPEAT CONJ_TAC THEN
             FIRST [FIRST_ASSUM ACCEPT_TAC; tacA; tacB; tacL1]
  and tacY = MATCH_MP_TAC NFF_Y3_EQ THEN NFF_ACC_TAC in
  let tacS = REPEAT CONJ_TAC THEN
             FIRST [FIRST_ASSUM ACCEPT_TAC; tacL1; tacL2] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`a:A`; `b:A`; `c:A`] THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PMULT_CARRIER o
    check (fun th -> rand(concl th) = t)))
   [`t1:A`; `s1:A`; `t2:A`; `s2:A`] THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [NFF_CURVE])) THEN
  SUBGOAL_THEN `(n:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(be:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "be" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(al:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "al" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(x3:A) IN ring_carrier k` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `x3:A`)) THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(y3:A) IN ring_carrier k` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `y3:A`)) THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k y1 s1 = ring_1 (k:A ring) /\
                ring_mul k y2 s2 = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s1"; "s2"] THEN
    CONJ_TAC THEN MATCH_MP_TAC FIELD_MUL_RINV THEN NFF_ACC_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k x1 s1 = (t1:A) /\ ring_mul k x2 s2 = (t2:A)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["t1"; "s1"; "t2"; "s2"] THEN REWRITE_TAC[ring_div];
    ALL_TAC] THEN
  SUBGOAL_THEN `nf_pmult k P 1 (t1:A) /\ nf_pmult k P 3 (s1:A) /\
                nf_pmult k P 1 (t2:A) /\ nf_pmult k P 3 (s2:A)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NF_PMULT_MONO THENL
     [EXISTS_TAC `nu:num`; EXISTS_TAC `3 * nu`;
      EXISTS_TAC `nu:num`; EXISTS_TAC `3 * nu`] THEN
    CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    UNDISCH_TAC `1 <= nu` THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `n:A = ring_0 k` THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:A`; `n:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`;
                   `s1:A`; `t1:A`; `s2:A`; `t2:A`] NFF_TS_LINE0) THEN
    ANTS_TAC THENL [tacS; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `x1:A`;
                   `y1:A`; `x2:A`; `y2:A`] NFF_UNIQUE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [REWRITE_TAC[NFF_CURVE] THEN NFF_ACC_TAC;
        REWRITE_TAC[NFF_CURVE] THEN NFF_ACC_TAC;
        REWRITE_TAC[nf_ec_filt] THEN CONV_TAC NUM_REDUCE_CONV THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[nf_ec_filt] THEN CONV_TAC NUM_REDUCE_CONV THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k n be = ring_1 (k:A ring)` ASSUME_TAC THENL
   [EXPAND_TAC "be" THEN MATCH_MP_TAC FIELD_MUL_RINV THEN NFF_ACC_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A`; `n:A`; `x1:A`; `y1:A`; `s1:A`; `t1:A`;
                 `be:A`; `al:A`] NFF_TS_LINE) THEN
  ANTS_TAC THENL [tacS; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A`; `n:A`; `x2:A`; `y2:A`; `s2:A`; `t2:A`;
                 `be:A`; `al:A`] NFF_TS_LINE) THEN
  ANTS_TAC THENL [tacS; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A`; `n:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`;
                 `s1:A`; `t1:A`; `s2:A`; `t2:A`] NFF_TS_T_NE) THEN
  ANTS_TAC THENL [tacS; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `x1:A`; `y1:A`;
                 `s1:A`; `t1:A`] NFF_TS_CURVE) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `x2:A`; `y2:A`;
                 `s2:A`; `t2:A`] NFF_TS_CURVE) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `al:A`; `be:A`;
                 `t1:A`; `t2:A`; `s1:A`; `s2:A`] NFF_TS_CHORD_ALPHA) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `l:A`; `n:A`; `x1:A`;
                 `y1:A`; `x2:A`; `y2:A`; `x3:A`; `y3:A`; `s1:A`; `t1:A`;
                 `s2:A`; `t2:A`; `al:A`; `be:A`] NFF_TS_THIRD) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; tacA; tacB; tacC; tacY; tacL1; tacL2];
    STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`ring_inv k y3:A`; `ring_div k x3 y3:A`] o
    check (is_forall o concl)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_INV THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC FIELD_MUL_RINV THEN NFF_ACC_TAC;
      REWRITE_TAC[ring_div]];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`k:A ring`; `s1:A`; `al:A`; `t1:A`; `be:A`] NFF_BE_EQ) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `be:A`)) THEN
    FIRST_ASSUM ACCEPT_TAC]);;

let SVB_CHORD_SOME = prove
 (`!(k:A ring) P mu a b c x1 y1 x2 y2 t1 t2 s1 s2 t3.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ 1 <= mu /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x1,y1)) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x2,y2)) /\
        nf_ec_filt k P mu (SOME(x1,y1)) /\ nf_ec_filt k P mu (SOME(x2,y2)) /\
        ring_div k x1 y1 = t1 /\ ring_div k x2 y2 = t2 /\
        ring_inv k y1 = s1 /\ ring_inv k y2 = s2 /\
        nf_ec_tcoord k
          (ec_add(k,ring_0 k,a,ring_0 k,b,c) (SOME(x1,y1)) (SOME(x2,y2))) = t3
        ==> ?al. al IN ring_carrier k /\
                 (ring_mul k al
                  (ring_add k (ring_1 k)
                    (ring_neg k
                      (ring_add k (ring_mul k a (ring_pow k t1 2))
                        (ring_add k
                          (ring_mul k b (ring_mul k t1 (ring_add k s1 s2)))
                          (ring_mul k c
                            (ring_add k (ring_pow k s1 2)
                              (ring_add k (ring_mul k s1 s2)
                                          (ring_pow k s2 2)))))))) =
                 ring_add k (ring_pow k t1 2)
                  (ring_add k (ring_mul k t1 t2)
                    (ring_add k (ring_pow k t2 2)
                      (ring_add k
                        (ring_mul k a (ring_mul k (ring_add k t1 t2) s2))
                        (ring_mul k b (ring_pow k s2 2)))))) /\
                 (ring_mul k
                  (ring_add k (ring_1 k)
                    (ring_add k (ring_mul k a al)
                      (ring_add k (ring_mul k b (ring_pow k al 2))
                                  (ring_mul k c (ring_pow k al 3)))))
                  (ring_sub k (ring_sub k t3 t1) t2) =
                 ring_mul k (ring_sub k s1 (ring_mul k al t1))
                  (ring_add k a
                    (ring_add k
                      (ring_mul k (ring_of_num k 2) (ring_mul k b al))
                      (ring_mul k (ring_of_num k 3)
                                  (ring_mul k c (ring_pow k al 2))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(rhs(concl th))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`a:A`; `b:A`; `c:A`] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `mu:num`; `a:A`; `b:A`; `c:A`;
                 `SOME(x1:A,y1:A)`; `SOME(x2:A,y2:A)`] NF_EC_FILT_ADD) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  SUBGOAL_THEN `(x1:A) IN ring_carrier k /\ y1 IN ring_carrier k /\
                (x2:A) IN ring_carrier k /\ y2 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[NFF_CURVE]; ALL_TAC] THEN
  ASM_CASES_TAC
   `x1 = x2 /\
    ring_add k y1 (ring_add k y2 (ring_add k (ring_mul k (ring_0 k) x2)
                                             (ring_0 k))) = ring_0 (k:A ring)`
  THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
      check (fun th -> concl th = `x1:A = x2`)) THEN
    SUBGOAL_THEN `ec_add(k:A ring,ring_0 k,a,ring_0 k,b,c)
                   (SOME(x1:A,y1)) (SOME(x1,y2)) = NONE` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[EC_ADD_EQ_NONE]; REWRITE_TAC[nf_ec_tcoord]] THEN
    SUBGOAL_THEN `y2 = ring_neg k (y1:A)` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC SVB_CH_NEG_Y THEN EXISTS_TAC `x1:A` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `x1:A`; `y1:A`] NFF_NEG_LEMMA) THEN
    ANTS_TAC THENL [NFF_ACC_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SVB_CH_OPP THEN
    MAP_EVERY EXISTS_TAC [`P:A->bool`; `mu:num`; `x1:A`; `y1:A`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`; `c:A`;
                 `x1:A`; `y1:A`; `x2:A`; `y2:A`] EC_ADD_EXPLICIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 MP_TAC
      (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th])))) THEN
  REWRITE_TAC[nf_ec_tcoord] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT2 nf_ec_filt]) THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
    EXISTS_TAC `ring_neg k (ring_mul k l
      (ring_inv k (ring_sub k y1 (ring_mul k l x1)))):A` THEN
    MATCH_MP_TAC SVB_CH_TANGENT THEN
    MAP_EVERY EXISTS_TAC
     [`P:A->bool`; `mu:num`; `x1:A`; `y1:A`; `l:A`;
      `ring_sub k y1 (ring_mul k l x1):A`;
      `ring_inv k (ring_sub k y1 (ring_mul k l x1)):A`] THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    EXISTS_TAC `ring_neg k (ring_mul k l
      (ring_inv k (ring_sub k y1 (ring_mul k l x1)))):A` THEN
    MATCH_MP_TAC SVB_CH_CHORD THEN
    MAP_EVERY EXISTS_TAC
     [`P:A->bool`; `mu:num`; `x1:A`; `y1:A`; `x2:A`; `y2:A`; `l:A`;
      `ring_sub k y1 (ring_mul k l x1):A`;
      `ring_inv k (ring_sub k y1 (ring_mul k l x1)):A`] THEN
    ASM_REWRITE_TAC[]]);;

let SVB_CHORD_ORIGIN = prove
 (`!f a b c t s v:A.
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        t IN ring_carrier f /\ s IN ring_carrier f /\ v IN ring_carrier f /\
        ring_mul f t v = ring_1 f /\
        s = ring_add f (ring_pow f t 3)
             (ring_add f (ring_mul f a (ring_mul f (ring_pow f t 2) s))
               (ring_add f (ring_mul f b (ring_mul f t (ring_pow f s 2)))
                 (ring_mul f c (ring_pow f s 3))))
        ==> (ring_mul f (ring_mul f s v)
              (ring_add f (ring_1 f)
                (ring_neg f
                  (ring_add f (ring_mul f a (ring_pow f (ring_0 f) 2))
                    (ring_add f
                      (ring_mul f b
                        (ring_mul f (ring_0 f) (ring_add f (ring_0 f) s)))
                      (ring_mul f c
                        (ring_add f (ring_pow f (ring_0 f) 2)
                          (ring_add f (ring_mul f (ring_0 f) s)
                            (ring_pow f s 2)))))))) =
            ring_add f (ring_pow f (ring_0 f) 2)
              (ring_add f (ring_mul f (ring_0 f) t)
                (ring_add f (ring_pow f t 2)
                  (ring_add f
                    (ring_mul f a (ring_mul f (ring_add f (ring_0 f) t) s))
                    (ring_mul f b (ring_pow f s 2)))))) /\
            (ring_mul f
              (ring_add f (ring_1 f)
                (ring_add f (ring_mul f a (ring_mul f s v))
                  (ring_add f (ring_mul f b (ring_pow f (ring_mul f s v) 2))
                    (ring_mul f c (ring_pow f (ring_mul f s v) 3)))))
              (ring_sub f (ring_sub f t (ring_0 f)) t) =
            ring_mul f
              (ring_sub f (ring_0 f) (ring_mul f (ring_mul f s v) (ring_0 f)))
              (ring_add f a
                (ring_add f
                  (ring_mul f (ring_of_num f 2)
                    (ring_mul f b (ring_mul f s v)))
                  (ring_mul f (ring_of_num f 3)
                    (ring_mul f c (ring_pow f (ring_mul f s v) 2)))))) /\
            (ring_mul f (ring_mul f s v)
              (ring_add f (ring_1 f)
                (ring_neg f
                  (ring_add f (ring_mul f a (ring_pow f t 2))
                    (ring_add f
                      (ring_mul f b (ring_mul f t (ring_add f s (ring_0 f))))
                      (ring_mul f c
                        (ring_add f (ring_pow f s 2)
                          (ring_add f (ring_mul f s (ring_0 f))
                            (ring_pow f (ring_0 f) 2)))))))) =
            ring_add f (ring_pow f t 2)
              (ring_add f (ring_mul f t (ring_0 f))
                (ring_add f (ring_pow f (ring_0 f) 2)
                  (ring_add f
                    (ring_mul f a
                      (ring_mul f (ring_add f t (ring_0 f)) (ring_0 f)))
                    (ring_mul f b (ring_pow f (ring_0 f) 2)))))) /\
            (ring_mul f
              (ring_add f (ring_1 f)
                (ring_add f (ring_mul f a (ring_mul f s v))
                  (ring_add f (ring_mul f b (ring_pow f (ring_mul f s v) 2))
                    (ring_mul f c (ring_pow f (ring_mul f s v) 3)))))
              (ring_sub f (ring_sub f t t) (ring_0 f)) =
            ring_mul f (ring_sub f s (ring_mul f (ring_mul f s v) t))
              (ring_add f a
                (ring_add f
                  (ring_mul f (ring_of_num f 2)
                    (ring_mul f b (ring_mul f s v)))
                  (ring_mul f (ring_of_num f 3)
                    (ring_mul f c (ring_pow f (ring_mul f s v) 2))))))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SVB_WSER_EVAL_0 = prove
 (`!(k:A ring) a b c N.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> ec_wser_eval k a b c N (ring_0 k) = ring_0 k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_wser_eval] THEN
  MP_TAC(ISPECL [`k:A ring`; `(:1)`;
    `powser_trunc k N (ec_wser k a b c):(1->num)->A`]
    POLY_EVALUATE_AT_0) THEN
  ASM_SIMP_TAC[SVB_WSER_TRUNC_CARRIER] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[powser_trunc; MONOMIAL_DEG_1; LE_0] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_WSER_LOW) THEN
  ASM_REWRITE_TAC[COEFF; monomial_1] THEN SIMP_TAC[]);;

let SVB_ZERO_FACTS = prove
 (`!(k:A ring) P a b c N mu.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> ring_0 k IN ring_carrier k /\
            nf_pmult k P mu (ring_0 k) /\ nf_pmult k P (3 * mu) (ring_0 k) /\
            nf_pmult k P ((N + 1) * mu)
             (ring_sub k (ring_0 k) (ec_wser_eval k a b c N (ring_0 k))) /\
            (ring_mul k (ring_0 k)
              (ring_add k (ring_1 k)
                (ring_neg k
                  (ring_add k (ring_mul k a (ring_pow k (ring_0 k) 2))
                    (ring_add k
                      (ring_mul k b
                        (ring_mul k (ring_0 k)
                          (ring_add k (ring_0 k) (ring_0 k))))
                      (ring_mul k c
                        (ring_add k (ring_pow k (ring_0 k) 2)
                          (ring_add k (ring_mul k (ring_0 k) (ring_0 k))
                            (ring_pow k (ring_0 k) 2)))))))) =
            ring_add k (ring_pow k (ring_0 k) 2)
              (ring_add k (ring_mul k (ring_0 k) (ring_0 k))
                (ring_add k (ring_pow k (ring_0 k) 2)
                  (ring_add k
                    (ring_mul k a
                      (ring_mul k (ring_add k (ring_0 k) (ring_0 k))
                        (ring_0 k)))
                    (ring_mul k b (ring_pow k (ring_0 k) 2)))))) /\
            (ring_mul k
              (ring_add k (ring_1 k)
                (ring_add k (ring_mul k a (ring_0 k))
                  (ring_add k (ring_mul k b (ring_pow k (ring_0 k) 2))
                    (ring_mul k c (ring_pow k (ring_0 k) 3)))))
              (ring_sub k (ring_sub k (ring_0 k) (ring_0 k)) (ring_0 k)) =
            ring_mul k
              (ring_sub k (ring_0 k) (ring_mul k (ring_0 k) (ring_0 k)))
              (ring_add k a
                (ring_add k
                  (ring_mul k (ring_of_num k 2) (ring_mul k b (ring_0 k)))
                  (ring_mul k (ring_of_num k 3)
                    (ring_mul k c (ring_pow k (ring_0 k) 2))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SVB_WSER_EVAL_0; RING_SUB_REFL; RING_0; NF_PMULT_ZERO] THEN
  CONJ_TAC THEN RING_TAC);;

let SVB_POINT_FACTS = prove
 (`!(k:A ring) P a b c mu N x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\ 1 <= mu /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x,y)) /\
        nf_ec_filt k P mu (SOME(x,y))
        ==> nf_pmult k P mu (ring_div k x y) /\
            nf_pmult k P (3 * mu) (ring_inv k y) /\
            nf_pmult k P ((N + 1) * mu)
             (ring_sub k (ring_inv k y)
                         (ec_wser_eval k a b c N (ring_div k x y))) /\
            ring_div k x y IN ring_carrier k /\
            ring_inv k y IN ring_carrier k /\
            ring_inv k (ring_div k x y) IN ring_carrier k /\
            ring_mul k (ring_div k x y) (ring_inv k (ring_div k x y)) =
            ring_1 k /\
            ring_mul k (ring_inv k y) (ring_inv k (ring_div k x y)) IN
            ring_carrier k /\
            ring_inv k y =
            ring_add k (ring_pow k (ring_div k x y) 3)
             (ring_add k
               (ring_mul k a (ring_mul k (ring_pow k (ring_div k x y) 2)
                                         (ring_inv k y)))
               (ring_add k
                 (ring_mul k b (ring_mul k (ring_div k x y)
                                           (ring_pow k (ring_inv k y) 2)))
                 (ring_mul k c (ring_pow k (ring_inv k y) 3))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `x:A`; `y:A`;
    `mu:num`; `N:num`] EC_WSER_APPROX) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `x:A`; `y:A`]
    NF_EC_FILT_MAXLEVEL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC SVB_CH_FILT_1 THEN EXISTS_TAC `mu:num` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  NFF_POINT_SETUP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [CONJUNCT2 nf_ec_filt]) THEN
  REPEAT CONJ_TAC THEN
  TRY(ASM_SIMP_TAC[RING_INV; RING_DIV; FIELD_MUL_RINV; RING_MUL] THEN
      NO_TAC) THEN
  MATCH_MP_TAC NFF_TS_CURVE THEN MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN
  ASM_SIMP_TAC[RING_INV; RING_DIV; FIELD_MUL_RINV] THEN
  REWRITE_TAC[ring_div]);;

let SVB_ADD_SETUP_TAC : tactic =
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun v -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = v))) [`a:A`; `b:A`; `c:A`] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `N:num`;
                 `mu:num`] SVB_ZERO_FACTS) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; STRIP_TAC];;

let EC_TCOORD_ADD_APPROX = prove
 (`!(k:A ring) P a b c Q1 Q2 mu N.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\ 1 <= mu /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q1 /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q2 /\
        nf_ec_filt k P mu Q1 /\ nf_ec_filt k P mu Q2
        ==> nf_pmult k P ((N + 1) * mu)
             (ring_sub k
               (nf_ec_tcoord k (ec_add(k,ring_0 k,a,ring_0 k,b,c) Q1 Q2))
               (ec_fgl_eval k a b c N (nf_ec_tcoord k Q1)
                                      (nf_ec_tcoord k Q2)))`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun v -> SPEC_TAC(v,v)) [`Q2:(A#A)option`; `Q1:(A#A)option`] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; FORALL_AND_THM] THEN
  REWRITE_TAC[CONJUNCT1 ec_add; CONJUNCT1(CONJUNCT2 ec_add);
              nf_ec_tcoord] THEN
  REPEAT CONJ_TAC THENL
   [STRIP_TAC THEN SVB_ADD_SETUP_TAC THEN
    MATCH_MP_TAC SVB_CORE THEN
    MAP_EVERY EXISTS_TAC [`ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    SVB_ADD_SETUP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `mu:num`;
      `N:num`; `x:A`; `y:A`] SVB_POINT_FACTS) THEN
    ANTS_TAC THENL [NFF_ACC_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `ring_div k x y:A`;
      `ring_inv k y:A`; `ring_inv k (ring_div k x y):A`]
      SVB_CHORD_ORIGIN) THEN
    ANTS_TAC THENL [NFF_ACC_TAC; STRIP_TAC] THEN
    MATCH_MP_TAC SVB_CORE THEN
    MAP_EVERY EXISTS_TAC
     [`ring_0 k:A`; `ring_inv k y:A`;
      `ring_mul k (ring_inv k y) (ring_inv k (ring_div k x y)):A`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    SVB_ADD_SETUP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `mu:num`;
      `N:num`; `x:A`; `y:A`] SVB_POINT_FACTS) THEN
    ANTS_TAC THENL [NFF_ACC_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `ring_div k x y:A`;
      `ring_inv k y:A`; `ring_inv k (ring_div k x y):A`]
      SVB_CHORD_ORIGIN) THEN
    ANTS_TAC THENL [NFF_ACC_TAC; STRIP_TAC] THEN
    MATCH_MP_TAC SVB_CORE THEN
    MAP_EVERY EXISTS_TAC
     [`ring_inv k y:A`; `ring_0 k:A`;
      `ring_mul k (ring_inv k y) (ring_inv k (ring_div k x y)):A`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`x1:A`; `y1:A`; `x2:A`; `y2:A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `mu:num`; `a:A`; `b:A`; `c:A`;
      `x1:A`; `y1:A`; `x2:A`; `y2:A`; `ring_div k x1 y1:A`;
      `ring_div k x2 y2:A`; `ring_inv k y1:A`; `ring_inv k y2:A`;
      `nf_ec_tcoord k (ec_add(k,ring_0 k,a,ring_0 k,b,c)
                         (SOME(x1,y1)) (SOME(x2:A,y2)))`]
      SVB_CHORD_SOME) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN REFL_TAC;
      DISCH_THEN(X_CHOOSE_THEN `al:A` STRIP_ASSUME_TAC)] THEN
    SVB_ADD_SETUP_TAC THEN
    SUBGOAL_THEN
     `nf_ec_tcoord k (ec_add(k,ring_0 k,a,ring_0 k,b,c)
                       (SOME(x1,y1)) (SOME(x2:A,y2))) IN ring_carrier k`
    ASSUME_TAC THENL
     [MATCH_MP_TAC NFF_TCOORD_CARRIER THEN
      MAP_EVERY EXISTS_TAC [`a:A`; `b:A`; `c:A`] THEN
      MATCH_MP_TAC EC_CURVE_ADD THEN ASM_REWRITE_TAC[RING_0];
      ALL_TAC] THEN
    MAP_EVERY (fun (x,y) ->
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `mu:num`;
        `N:num`; x; y] SVB_POINT_FACTS) THEN
      ANTS_TAC THENL [NFF_ACC_TAC; STRIP_TAC])
     [`x1:A`,`y1:A`; `x2:A`,`y2:A`] THEN
    MATCH_MP_TAC SVB_CORE THEN
    MAP_EVERY EXISTS_TAC [`ring_inv k y1:A`; `ring_inv k y2:A`; `al:A`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The truncated logarithm on E_mu.                                          *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* P-integral elements and integrality of power series operations.           *)
(* ------------------------------------------------------------------------- *)

let SVA_PINT_INV_NUM = prove
 (`!k:A ring P i.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ 1 <= i /\ i < ring_char(nf_residue_field k P)
        ==> nf_pint k P (ring_inv k (ring_of_num k i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_CHAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_num k i:A`]
    NF_PINT_UNIT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[GSYM NF_PMULT_0; NF_PMULT_NUM] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;
    SIMP_TAC[]]);;

let SVA_NUMBER_FIELD_CHAR = prove
 (`!k:A ring. number_field k ==> field k /\ ring_char k = 0`,
  SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN SIMP_TAC[number_field]);;

let SVA_POLY_VAR_PINT = prove
 (`!k:A ring P (v:V) m.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> nf_pint k P (poly_var k v m)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NFV_PINT_CLOSED) THEN
  REWRITE_TAC[poly_var] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let SVA_FILT_TCOORD = prove
 (`!k:A ring P mu Q.
        nf_ec_filt k P mu Q ==> nf_pmult k P mu (nf_ec_tcoord k Q)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; nf_ec_filt;
              nf_ec_tcoord; NF_PMULT_ZERO] THEN
  SIMP_TAC[]);;

let SVA_FLOG_EVAL_CARRIER = prove
 (`!(k:A ring) a b c K t. ec_flog_eval k a b c K t IN ring_carrier k`,
  REWRITE_TAC[ec_flog_eval; POLY_EVALUATE]);;

let SVA_PMULT_TRANS = prove
 (`!k:A ring P n x y z.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        x IN ring_carrier k /\ y IN ring_carrier k /\ z IN ring_carrier k /\
        nf_pmult k P n (ring_sub k x y) /\ nf_pmult k P n (ring_sub k y z)
        ==> nf_pmult k P n (ring_sub k x z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`; `y:A`; `z:A`] RING_SUB_TELESCOPE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC NF_PMULT_ADD THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The truncated formal identity l(F) = l(T) + l(S).                         *)
(* ------------------------------------------------------------------------- *)

let SVA_FLOG_TRUNC_PINT = prove
 (`!k:A ring P a b c K m.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ K < ring_char(nf_residue_field k P) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c
        ==> nf_pint k P (powser_trunc k K (ec_flog k a b c) m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[powser_trunc] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ec_flog (k:A ring) a b c (m:1->num) = coeff (m one) (ec_flog k a b c)`
  SUBST1_TAC THENL
   [REWRITE_TAC[COEFF] THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; FORALL_ONE_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SVA_NUMBER_FIELD_CHAR) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `{x:A | nf_pint k P x}`;
                 `K:num`; `(m:1->num) one`] EC_FLOG_INTEGRAL) THEN
  ASM_SIMP_TAC[SVB_PINT_SUBRING; IN_ELIM_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SVA_PINT_INV_NUM THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ASM_MESON_TAC[MONOMIAL_DEG_ONE]]);;

let SVA_FGL_TRUNC_PINT = prove
 (`!k:A ring P a b c K m.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c
        ==> nf_pint k P (powser_trunc k K (ec_fgl k a b c) m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[powser_trunc] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `{x:A | nf_pint k P x}`;
                 `m:num->num`] EC_FGL_INTEGRAL) THEN
  ASM_SIMP_TAC[SVB_PINT_SUBRING; IN_ELIM_THM]);;

let SVA_FGL_CONST = prove
 (`!(k:A ring) a b c.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> ec_fgl k a b c monomial_1 = ring_0 k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_FGL_LOW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o C AP_THM `monomial_1:num->num`) THEN
  SIMP_TAC[SVA_TRUNC_APPLY; MONOMIAL_DEG_1; LE_0] THEN
  REWRITE_TAC[poly_add; POLY_VAR_MONOMIAL_1] THEN
  SIMP_TAC[RING_ADD_LZERO; RING_0]);;

let SVA_FLOG_FGL_TRUNC = prove
 (`!(k:A ring) a b c K m.
        field k /\ ring_char k = 0 /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        monomial_deg m <= K
        ==> powser_compose k (powser_trunc k K (ec_flog k a b c))
                             (powser_trunc k K (ec_fgl k a b c)) m =
            ring_add k
             (powser_compose k (powser_trunc k K (ec_flog k a b c))
                               (poly_var k 0) m)
             (powser_compose k (powser_trunc k K (ec_flog k a b c))
                               (poly_var k 1) m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_FLOG_BASIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_FGL_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ec_fgl k a b c IN ring_carrier(powser_ring k (:num)) /\
                ec_fgl k a b c monomial_1 = ring_0 (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SVA_FGL_CONST] THEN
    UNDISCH_TAC
     `ec_fgl k a b c IN ring_carrier(powser_ring (k:A ring) {0,1})` THEN
    SIMP_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `powser_trunc k K
     (powser_compose k (powser_trunc k K (ec_flog k a b c))
                       (powser_trunc k K (ec_fgl k a b c))) =
    poly_add k
     (powser_trunc k K
       (powser_compose k (powser_trunc k K (ec_flog (k:A ring) a b c))
                         (poly_var k 0)))
     (powser_trunc k K
       (powser_compose k (powser_trunc k K (ec_flog k a b c))
                         (poly_var k 1)))`
  MP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `K:num`; `ec_flog k a b c:(1->num)->A`;
                   `ec_fgl k a b c:(num->num)->A`] POWSER_COMPOSE_TRUNC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_FLOG_FGL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[POWSER_TRUNC_ADD] THEN BINOP_TAC THEN
    MATCH_ACCEPT_TAC SVC_COMPOSE_TRUNC_F;
    DISCH_THEN(MP_TAC o C AP_THM `m:num->num`) THEN
    ASM_SIMP_TAC[SVA_TRUNC_APPLY; poly_add]]);;

let SVA_COMPOSE_ORDER = prove
 (`!(k:A ring) P (L:(1->num)->A) (G:(num->num)->A) K mu t1 t2.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        L IN ring_carrier(poly_ring k (:1)) /\ (!m. nf_pint k P (L m)) /\
        G IN ring_carrier(poly_ring k {0,1}) /\ (!m. nf_pint k P (G m)) /\
        G monomial_1 = ring_0 k /\
        (!m. monomial_deg m <= K
             ==> powser_compose k L G m =
                 ring_add k (powser_compose k L (poly_var k 0) m)
                            (powser_compose k L (poly_var k 1) m)) /\
        nf_pmult k P mu t1 /\ nf_pmult k P mu t2
        ==> nf_pmult k P ((K + 1) * mu)
             (ring_sub k
               (poly_evaluate k L
                 (\i. poly_evaluate k G (\i. if i = 0 then t1 else t2)))
               (ring_add k (poly_evaluate k L (\i. t1))
                           (poly_evaluate k L (\i. t2))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(t1:A) IN ring_carrier k /\ (t2:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[nf_pmult]; ALL_TAC] THEN
  ABBREV_TAC `x = \i:num. if i = 0 then t1 else (t2:A)` THEN
  SUBGOAL_THEN `(x:num->A) 0 = t1 /\ (x:num->A) 1 = t2` STRIP_ASSUME_TAC
  THENL [EXPAND_TAC "x" THEN REWRITE_TAC[ARITH_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. i IN {0,1} ==> (x:num->A) i IN ring_carrier k`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_var k 0 IN ring_carrier(poly_ring k {0,1}) /\
    poly_var k 1 IN ring_carrier(poly_ring (k:A ring) {0,1})`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[POLY_VAR; IN_INSERT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `L:(1->num)->A`; `G:(num->num)->A`; `{0,1}`;
                 `x:num->A`] POWSER_COMPOSE_POLY_EVALUATE) THEN
  MP_TAC(ISPECL [`k:A ring`; `L:(1->num)->A`;
                 `poly_var k 0:(num->num)->A`; `{0,1}`;
                 `x:num->A`] POWSER_COMPOSE_POLY_EVALUATE) THEN
  MP_TAC(ISPECL [`k:A ring`; `L:(1->num)->A`;
                 `poly_var k 1:(num->num)->A`; `{0,1}`;
                 `x:num->A`] POWSER_COMPOSE_POLY_EVALUATE) THEN
  ASM_REWRITE_TAC[POLY_VAR_MONOMIAL_1] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)) THEN
  ABBREV_TAC `C = powser_compose k (L:(1->num)->A) (G:(num->num)->A)` THEN
  ABBREV_TAC
   `C0 = powser_compose k (L:(1->num)->A) (poly_var k 0:(num->num)->A)` THEN
  ABBREV_TAC
   `C1 = powser_compose k (L:(1->num)->A) (poly_var k 1:(num->num)->A)` THEN
  SUBGOAL_THEN
   `(!m. nf_pint k P ((C:(num->num)->A) m)) /\
    (!m. nf_pint k P ((C0:(num->num)->A) m)) /\
    (!m. nf_pint k P ((C1:(num->num)->A) m))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] SVB_PINT_SUBRING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["C"; "C0"; "C1"] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[IN_ELIM_THM] (ISPECL
     [`k:A ring`; `{x:A | nf_pint k P x}`] SVB_SUBRING_COMPOSE)) THEN
    ASM_SIMP_TAC[SVA_POLY_VAR_PINT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
     `poly_sub k C (poly_add k C0 C1):(num->num)->A`;
     `{0,1}`; `x:num->A`; `K + 1`; `mu:num`] NF_POLY_EVALUATE_PMULT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SVA_POLY_RING_ADD_SUB] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      REWRITE_TAC[poly_sub; poly_add] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `m:num->num` THEN REWRITE_TAC[poly_sub; poly_add] THEN
      ASM_CASES_TAC `monomial_deg(m:num->num) <= K` THENL
       [ALL_TAC; ASM_ARITH_TAC] THEN
      FIRST_X_ASSUM(fun th -> REWRITE_TAC[MATCH_MP th
       (ASSUME `monomial_deg(m:num->num) <= K`)]) THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      MATCH_MP_TAC RING_SUB_REFL THEN MATCH_MP_TAC RING_ADD THEN
      ASM_SMT_TAC[nf_pint];
      REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP SVA_POLY_RING_POLYNOMIAL o check (fun th -> concl th = t)))
   [`(C:(num->num)->A) IN ring_carrier(poly_ring k {0,1})`;
    `(C0:(num->num)->A) IN ring_carrier(poly_ring k {0,1})`;
    `(C1:(num->num)->A) IN ring_carrier(poly_ring k {0,1})`] THEN
  ASM_SIMP_TAC[POLY_EVALUATE_SUB; POLY_EVALUATE_ADD; RING_POLYNOMIAL_ADD;
               POLY_EVALUATE_VAR]);;

let SVA_FLOG_FGL_EVAL = prove
 (`!k:A ring P a b c K mu t1 t2.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ K < ring_char(nf_residue_field k P) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        nf_pmult k P mu t1 /\ nf_pmult k P mu t2
        ==> nf_pmult k P ((K + 1) * mu)
             (ring_sub k
               (ec_flog_eval k a b c K (ec_fgl_eval k a b c K t1 t2))
               (ring_add k (ec_flog_eval k a b c K t1)
                           (ec_flog_eval k a b c K t2)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SVA_NUMBER_FIELD_CHAR) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`a:A`; `b:A`; `c:A`] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_FLOG_BASIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_FGL_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ec_flog_eval; ec_fgl_eval] THEN
  MATCH_MP_TAC SVA_COMPOSE_ORDER THEN
  ASM_SIMP_TAC[SVA_FLOG_TRUNC_PINT; SVA_FGL_TRUNC_PINT; SVA_FLOG_FGL_TRUNC;
               SVA_TRUNC_APPLY; MONOMIAL_DEG_1; LE_0; SVA_FGL_CONST] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `K:num`; `ec_flog k a b c:(1->num)->A`;
                   `(:1)`] POWSER_TRUNC_IN_CARRIER);
    MP_TAC(ISPECL [`k:A ring`; `K:num`; `ec_fgl k a b c:(num->num)->A`;
                   `{0,1}`] POWSER_TRUNC_IN_CARRIER)] THEN
  ASM_SIMP_TAC[FINITE_1; FINITE_INSERT; FINITE_EMPTY]);;

(* ------------------------------------------------------------------------- *)
(* Additivity of the truncated logarithm on E_mu.                            *)
(* ------------------------------------------------------------------------- *)

let EC_FLOG_ADD = prove
 (`!(k:A ring) P a b c Q1 Q2 mu K.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ K < ring_char(nf_residue_field k P) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\ 1 <= mu /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q1 /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q2 /\
        nf_ec_filt k P mu Q1 /\ nf_ec_filt k P mu Q2
        ==> nf_pmult k P ((K + 1) * mu)
             (ring_sub k
               (ec_flog_eval k a b c K
                 (nf_ec_tcoord k (ec_add(k,ring_0 k,a,ring_0 k,b,c) Q1 Q2)))
               (ring_add k (ec_flog_eval k a b c K (nf_ec_tcoord k Q1))
                           (ec_flog_eval k a b c K (nf_ec_tcoord k Q2))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SVA_NUMBER_FIELD_CHAR) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`a:A`; `b:A`; `c:A`] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_FLOG_BASIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_FGL_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `nf_pmult k P mu (nf_ec_tcoord k (Q1:(A#A)option)) /\
    nf_pmult k P mu (nf_ec_tcoord k (Q2:(A#A)option)) /\
    nf_pmult k P mu
     (nf_ec_tcoord k (ec_add(k,ring_0 k,a,ring_0 k,b,c) Q1 Q2))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC SVA_FILT_TCOORD THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `mu:num`; `a:A`; `b:A`; `c:A`;
                   `Q1:(A#A)option`; `Q2:(A#A)option`] NF_EC_FILT_ADD) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`;
                 `Q1:(A#A)option`; `Q2:(A#A)option`; `mu:num`; `K:num`]
    EC_TCOORD_ADD_APPROX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `K:num`;
                 `mu:num`; `nf_ec_tcoord k (Q1:(A#A)option)`;
                 `nf_ec_tcoord k (Q2:(A#A)option)`] SVA_FLOG_FGL_EVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `t1 = nf_ec_tcoord k (Q1:(A#A)option)` THEN
  ABBREV_TAC `t2 = nf_ec_tcoord k (Q2:(A#A)option)` THEN
  ABBREV_TAC
   `t3 = nf_ec_tcoord (k:A ring)
           (ec_add(k,ring_0 k,a,ring_0 k,b,c) (Q1:(A#A)option) Q2)` THEN
  ABBREV_TAC `fe = ec_fgl_eval k a b c K t1 (t2:A)` THEN
  SUBGOAL_THEN `nf_pint k P (fe:A)` ASSUME_TAC THENL
   [EXPAND_TAC "fe" THEN REWRITE_TAC[ec_fgl_eval; GSYM NF_PMULT_0] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
      `powser_trunc k K (ec_fgl k a b c):(num->num)->A`; `{0,1}`;
      `\i:num. if i = 0 then t1 else (t2:A)`; `0`; `mu:num`]
      NF_POLY_EVALUATE_PMULT) THEN
    REWRITE_TAC[MULT_CLAUSES; LE_0] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[SVA_FGL_TRUNC_PINT] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `K:num`; `ec_fgl k a b c:(num->num)->A`;
                     `{0,1}`] POWSER_TRUNC_IN_CARRIER) THEN
      ASM_SIMP_TAC[FINITE_INSERT; FINITE_EMPTY];
      REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[ARITH_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN `nf_pint k P (t3:A)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NF_PMULT_0] THEN MATCH_MP_TAC NF_PMULT_MONO THEN
    EXISTS_TAC `mu:num` THEN ASM_REWRITE_TAC[LE_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
    `powser_trunc k K (ec_flog k a b c):(1->num)->A`; `(:1)`;
    `\i:1. (t3:A)`; `\i:1. (fe:A)`; `(K + 1) * mu`]
    NF_POLY_EVALUATE_LIPSCHITZ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SVA_FLOG_TRUNC_PINT; IN_UNIV] THEN
    MP_TAC(ISPECL [`k:A ring`; `K:num`; `ec_flog k a b c:(1->num)->A`;
                   `(:1)`] POWSER_TRUNC_IN_CARRIER) THEN
    ASM_SIMP_TAC[FINITE_1];
    REWRITE_TAC[GSYM ec_flog_eval] THEN DISCH_TAC] THEN
  MATCH_MP_TAC SVA_PMULT_TRANS THEN
  EXISTS_TAC `ec_flog_eval k a b c K (fe:A)` THEN
  ASM_SIMP_TAC[SVA_FLOG_EVAL_CARRIER; RING_ADD]);;

(* ------------------------------------------------------------------------- *)
(* The valuation of l_K(t): l_K(t) = t + (terms of order >= 2).              *)
(* ------------------------------------------------------------------------- *)

let EC_FLOG_EVAL_VALUATION = prove
 (`!(k:A ring) P a b c K t.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ 1 <= K /\ K < ring_char(nf_residue_field k P) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        nf_pmult k P 1 t /\ ~(t = ring_0 k)
        ==> ~(ec_flog_eval k a b c K t = ring_0 k) /\
            dedekind_valuation (ring_of_integers k,k) I P
              (ec_flog_eval k a b c K t) =
            dedekind_valuation (ring_of_integers k,k) I P t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SVA_NUMBER_FIELD_CHAR) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`a:A`; `b:A`; `c:A`] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_FLOG_BASIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier k /\
                &1 <= dedekind_valuation (ring_of_integers k,k) I P (t:A)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[nf_pmult]; ALL_TAC] THEN
  SUBGOAL_THEN `?n. dedekind_valuation (ring_of_integers k,k) I P (t:A) = &n`
    CHOOSE_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_EXISTS] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= (n:num)` ASSUME_TAC THENL
   [UNDISCH_TAC
    `&1 <= dedekind_valuation (ring_of_integers k,k) I P (t:A)` THEN
    ASM_REWRITE_TAC[INT_OF_NUM_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `nf_pmult k P n (t:A)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[nf_pmult; INT_LE_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `powser_trunc k K (ec_flog k a b c) IN ring_carrier(poly_ring k (:1)) /\
    poly_var k one IN ring_carrier(poly_ring (k:A ring) (:1))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[POLY_VAR_UNIV] THEN
    MP_TAC(ISPECL [`k:A ring`; `K:num`; `ec_flog k a b c:(1->num)->A`;
                   `(:1)`] POWSER_TRUNC_IN_CARRIER) THEN
    ASM_SIMP_TAC[FINITE_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
    `poly_sub k (powser_trunc k K (ec_flog k a b c)) (poly_var k one):
     (1->num)->A`; `(:1)`; `\i:1. (t:A)`; `2`; `n:num`]
    NF_POLY_EVALUATE_PMULT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SVA_POLY_RING_ADD_SUB; IN_UNIV] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      REWRITE_TAC[poly_sub] THEN
      ASM_SIMP_TAC[SVA_FLOG_TRUNC_PINT; SVA_POLY_VAR_PINT];
      ALL_TAC] THEN
    X_GEN_TAC `m:1->num` THEN
    REWRITE_TAC[poly_sub; poly_var; powser_trunc; MONOMIAL_DEG_ONE;
                SVA_MONOMIAL_VAR_ONE] THEN
    SUBST1_TAC(ISPECL [`ec_flog k a b c:(1->num)->A`; `m:1->num`]
      SVL_FUN_COEFF) THEN
    MATCH_MP_TAC(TAUT `(~q ==> p) ==> ~p ==> q`) THEN
    REWRITE_TAC[NOT_LE; ARITH_RULE `!d:num. d < 2 <=> d = 0 \/ d = 1`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[LE_0; ARITH_EQ] THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_0; RING_1];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SVA_POLY_RING_POLYNOMIAL o check
   (fun th -> concl th =
     `powser_trunc k K (ec_flog k a b c) IN
      ring_carrier(poly_ring (k:A ring) (:1))`)) THEN
  ASM_SIMP_TAC[POLY_EVALUATE_SUB; RING_POLYNOMIAL_VAR; POLY_EVALUATE_VAR] THEN
  REWRITE_TAC[GSYM ec_flog_eval] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `K:num`; `t:A`]
    SVA_FLOG_EVAL_CARRIER) THEN
  SPEC_TAC(`ec_flog_eval k a b c K (t:A)`,`lt:A`) THEN
  GEN_TAC THEN REPEAT DISCH_TAC THEN
  ABBREV_TAC `d = ring_sub k lt (t:A)` THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier k /\ lt = ring_add k t d`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUB];
      UNDISCH_TAC `(lt:A) IN ring_carrier k` THEN
      UNDISCH_TAC `(t:A) IN ring_carrier k` THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT DISCH_TAC THEN RING_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> concl th =
    `lt = ring_add k t (d:A)`)) THEN
  ASM_CASES_TAC `d:A = ring_0 k` THENL
   [ASM_SIMP_TAC[RING_ADD_RZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `&(2 * n) <=
                dedekind_valuation (ring_of_integers k,k) I P (d:A)`
  ASSUME_TAC THENL [ASM_SMT_TAC[nf_pmult]; ALL_TAC] THEN
  SUBGOAL_THEN `&n:int < &(2 * n)` ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_LT] THEN UNDISCH_TAC `1 <= (n:num)` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `t:A`; `d:A`]
    NUMBER_FIELD_VALUATION_ADD_STRICT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&(2 * n) <= dedekind_valuation (ring_of_integers k,k) I P
                 (d:A)` THEN
    UNDISCH_TAC `&n:int < &(2 * n)` THEN INT_ARITH_TAC;
    DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `d:A = ring_neg k t` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_add k t d = ring_0 (k:A ring)` THEN
    UNDISCH_TAC `(d:A) IN ring_carrier k` THEN
    UNDISCH_TAC `(t:A) IN ring_carrier k` THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT DISCH_TAC THEN RING_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `&(2 * n) <= dedekind_valuation (ring_of_integers k,k) I P
               (d:A)` THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_NEG; INT_OF_NUM_LE] THEN
  UNDISCH_TAC `1 <= (n:num)` THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Integer multiples.                                                        *)
(* ------------------------------------------------------------------------- *)

let SVA_FLOG_EVAL_0 = prove
 (`!(k:A ring) a b c K.
        field k /\ ring_char k = 0 /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> ec_flog_eval k a b c K (ring_0 k) = ring_0 k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_FLOG_BASIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `K:num`; `ec_flog k a b c:(1->num)->A`;
                 `(:1)`] POWSER_TRUNC_IN_CARRIER) THEN
  ASM_REWRITE_TAC[FINITE_1] THEN STRIP_TAC THEN
  REWRITE_TAC[ec_flog_eval] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP POLY_EVALUATE_AT_0) THEN
  SIMP_TAC[SVA_TRUNC_APPLY; MONOMIAL_DEG_1; LE_0] THEN
  REWRITE_TAC[ec_flog; monomial_1]);;

let SVA_RING_STEP = prove
 (`!(r:A ring) x u y m.
        x IN ring_carrier r /\ u IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_sub r x (ring_mul r (ring_of_num r (SUC m)) u) =
            ring_add r (ring_sub r x (ring_add r u y))
                       (ring_sub r y (ring_mul r (ring_of_num r m) u))`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[ring_of_num] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:num`] RING_OF_NUM) THEN
  SPEC_TAC(`ring_of_num r m:A`,`c:A`) THEN REPEAT STRIP_TAC THEN RING_TAC);;

let SVA_RING_NEG_STEP = prove
 (`!(r:A ring) a b u c.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        u IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_sub r b (ring_mul r (ring_neg r c) u) =
            ring_sub r (ring_add r a b) (ring_sub r a (ring_mul r c u))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SVA_FLOG_POW = prove
 (`!(k:A ring) P a b c Q mu K m.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ K < ring_char(nf_residue_field k P) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\ 1 <= mu /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\ nf_ec_filt k P mu Q
        ==> nf_pmult k P ((K + 1) * mu)
             (ring_sub k
               (ec_flog_eval k a b c K
                 (nf_ec_tcoord k
                   (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q m)))
               (ring_mul k (ring_of_num k m)
                           (ec_flog_eval k a b c K (nf_ec_tcoord k Q))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SVA_NUMBER_FIELD_CHAR) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`a:A`; `b:A`; `c:A`] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                 `c:A`] EC_GROUP) THEN
  ASM_REWRITE_TAC[RING_0] THEN STRIP_TAC THEN
  SPEC_TAC(`m:num`,`m:num`) THEN INDUCT_TAC THENL
   [ASM_REWRITE_TAC[group_pow; nf_ec_tcoord; RING_OF_NUM_0] THEN
    ASM_SIMP_TAC[SVA_FLOG_EVAL_0; RING_MUL_LZERO; SVA_FLOG_EVAL_CARRIER;
                 RING_SUB_REFL; RING_0; NF_PMULT_ZERO];
    ALL_TAC] THEN
  REWRITE_TAC[group_pow] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `mu:num`; `a:A`; `b:A`; `c:A`;
                 `Q:(A#A)option`; `m:num`] NFF_MUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`;
    `Q:(A#A)option`;
    `group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) (Q:(A#A)option) m`;
    `mu:num`; `K:num`] EC_FLOG_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
    `ec_flog_eval k a b c K
      (nf_ec_tcoord k (ec_add(k,ring_0 k,a,ring_0 k,b,c) Q
        (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c))
                   (Q:(A#A)option) m)))`;
    `ec_flog_eval k a b c K (nf_ec_tcoord k (Q:(A#A)option))`;
    `ec_flog_eval k a b c K
      (nf_ec_tcoord k (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c))
                                 (Q:(A#A)option) m))`;
    `m:num`] SVA_RING_STEP) THEN
  REWRITE_TAC[SVA_FLOG_EVAL_CARRIER] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC NF_PMULT_ADD THEN ASM_REWRITE_TAC[]);;

let SVA_FLOG_NEG = prove
 (`!(k:A ring) P a b c K mu R.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ K < ring_char(nf_residue_field k P) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\ 1 <= mu /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) R /\ nf_ec_filt k P mu R
        ==> nf_pmult k P ((K + 1) * mu)
             (ring_add k (ec_flog_eval k a b c K (nf_ec_tcoord k R))
                (ec_flog_eval k a b c K
                  (nf_ec_tcoord k (ec_neg(k,ring_0 k,a,ring_0 k,b,c) R))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SVA_NUMBER_FIELD_CHAR) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`a:A`; `b:A`; `c:A`] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `mu:num`; `a:A`; `b:A`; `c:A`;
                 `R:(A#A)option`] NF_EC_FILT_NEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                 `c:A`; `R:(A#A)option`] EC_CURVE_NEG) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                 `c:A`; `R:(A#A)option`] EC_ADD_NEG) THEN
  ASM_REWRITE_TAC[RING_0] THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`;
    `R:(A#A)option`; `ec_neg(k,ring_0 k,a,ring_0 k,b,c) (R:(A#A)option)`;
    `mu:num`; `K:num`] EC_FLOG_ADD) THEN
  ASM_SIMP_TAC[nf_ec_tcoord; SVA_FLOG_EVAL_0] THEN
  DISCH_THEN(MP_TAC o MATCH_MP NF_PMULT_NEG) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[RING_SUB_LZERO; RING_NEG_NEG; RING_ADD;
               SVA_FLOG_EVAL_CARRIER]);;

let EC_FLOG_ZPOW = prove
 (`!(k:A ring) P a b c Q mu K n.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ K < ring_char(nf_residue_field k P) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\ 1 <= mu /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\ nf_ec_filt k P mu Q
        ==> nf_ec_filt k P mu
             (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q n) /\
            nf_pmult k P ((K + 1) * mu)
             (ring_sub k
               (ec_flog_eval k a b c K
                 (nf_ec_tcoord k
                   (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q n)))
               (ring_mul k (ring_of_int k n)
                           (ec_flog_eval k a b c K (nf_ec_tcoord k Q))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SVA_NUMBER_FIELD_CHAR) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`a:A`; `b:A`; `c:A`] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                 `c:A`] EC_GROUP) THEN
  ASM_REWRITE_TAC[RING_0] THEN STRIP_TAC THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC) (SPEC `n:int` INT_IMAGE)
  THEN ASM_REWRITE_TAC[GROUP_ZPOW_POW; RING_OF_INT_OF_NUM; RING_OF_INT_NEG]
  THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `mu:num`; `a:A`; `b:A`; `c:A`;
                 `Q:(A#A)option`; `m:num`] NFF_MUL) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`;
                 `Q:(A#A)option`; `mu:num`; `K:num`; `m:num`]
    SVA_FLOG_POW) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `R = group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) (Q:(A#A)option) m` THEN
  DISCH_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `mu:num`; `a:A`; `b:A`; `c:A`;
                 `R:(A#A)option`] NF_EC_FILT_NEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `K:num`;
                 `mu:num`; `R:(A#A)option`] SVA_FLOG_NEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
    `ec_flog_eval k a b c K (nf_ec_tcoord k (R:(A#A)option))`;
    `ec_flog_eval k a b c K
      (nf_ec_tcoord k (ec_neg(k,ring_0 k,a,ring_0 k,b,c) (R:(A#A)option)))`;
    `ec_flog_eval k a b c K (nf_ec_tcoord k (Q:(A#A)option))`;
    `ring_of_num k m:A`] SVA_RING_NEG_STEP) THEN
  REWRITE_TAC[SVA_FLOG_EVAL_CARRIER; RING_OF_NUM] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC NF_PMULT_SUB THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Index valuations and logarithm ratios (Proposition 2.2 of the             *)
(* H10(Q) preprint).                                                         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Valuations: approximations, exact levels, units.                          *)
(* ------------------------------------------------------------------------- *)

let SVI_VAL_APPROX = prove
 (`!k:A ring P N x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        x IN ring_carrier k /\ y IN ring_carrier k /\ ~(y = ring_0 k) /\
        dedekind_valuation (ring_of_integers k,k) I P y < &N /\
        nf_pmult k P N (ring_sub k x y)
        ==> ~(x = ring_0 k) /\
            dedekind_valuation (ring_of_integers k,k) I P x =
            dedekind_valuation (ring_of_integers k,k) I P y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(x:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `nf_pmult k P N (ring_sub k (ring_0 k) (y:A))` THEN
    ASM_SIMP_TAC[nf_pmult; RING_SUB_LZERO; RING_NEG_EQ_0; RING_NEG;
                 NUMBER_FIELD_VALUATION_NEG] THEN
    ASM_INT_ARITH_TAC;
    ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `ring_sub k x y = ring_0 (k:A ring)` THENL
   [ASM_MESON_TAC[RING_SUB_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `y:A`; `ring_sub k x y:A`]
    NUMBER_FIELD_VALUATION_ADD_STRICT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_SUB] THEN
    UNDISCH_TAC `nf_pmult k P N (ring_sub k x (y:A))` THEN
    ASM_REWRITE_TAC[nf_pmult] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_RULE
   `!r x y:A. x IN ring_carrier r /\ y IN ring_carrier r
              ==> ring_add r y (ring_sub r x y) = x`]);;

let SVI_EXACT_LEVEL = prove
 (`!k:A ring P a b c Q.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\ nf_ec_filt k P 1 Q /\
        ~(Q = NONE)
        ==> ?mu. 1 <= mu /\ nf_ec_filt k P mu Q /\
                 ~(nf_ec_tcoord k Q = ring_0 k) /\
                 dedekind_valuation (ring_of_integers k,k) I P
                   (nf_ec_tcoord k Q) = &mu`,
  REPEAT GEN_TAC THEN SPEC_TAC(`Q:(A#A)option`,`Q:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `x:A`; `y:A`]
    NF_EC_FILT_MAXLEVEL) THEN
  ASM_REWRITE_TAC[nf_ec_tcoord] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `nu:num` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `nu:num` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_div k x y IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[nf_pmult; nf_ec_filt]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&nu <= dedekind_valuation (ring_of_integers k,k) I P
    (ring_div k x (y:A)) /\
    ~(&(nu + 1) <= dedekind_valuation (ring_of_integers k,k) I P
      (ring_div k x (y:A)))`
  MP_TAC THENL
   [ASM_SMT_TAC[nf_pmult; nf_ec_filt];
    REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC]);;

let SVI_RING_OF_INT_UNIT = prove
 (`!k:A ring P s.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        ~(&(ring_char(nf_residue_field k P)) divides s)
        ==> nf_pint k P (ring_of_int k s) /\
            ~nf_pmult k P 1 (ring_of_int k s) /\
            ~(ring_of_int k s = ring_0 k) /\
            dedekind_valuation (ring_of_integers k,k) I P
              (ring_of_int k s) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `nf_pint k P (ring_of_int k s:A) /\ ~nf_pmult k P 1 (ring_of_int k s)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NF_PINT_INTEGER THEN
      ASM_REWRITE_TAC[RING_OF_INT_IN_RING_OF_INTEGERS];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_CHAR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC
     `~(&(ring_char(nf_residue_field (k:A ring) P)) divides (s:int))` THEN
    SPEC_TAC(`s:int`,`s:int`) THEN
    REWRITE_TAC[FORALL_INT_CASES; RING_OF_INT_CASES; INT_DIVIDES_RNEG;
                GSYM num_divides] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP NF_PMULT_NEG) THEN
    ASM_SIMP_TAC[RING_NEG_NEG; RING_OF_NUM];
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_int k s:A`]
      NF_PINT_UNIT) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Integer multiples in E_nu, and the t-coordinate of multiples in E_1.      *)
(* ------------------------------------------------------------------------- *)

let SVI_FILT_ZPOW = prove
 (`!k:A ring P nu a b c Q n.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        1 <= nu /\ nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\ nf_ec_filt k P nu Q
        ==> ec_curve(k,ring_0 k,a,ring_0 k,b,c)
             (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q n) /\
            nf_ec_filt k P nu
             (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q n) /\
            nf_pmult k P (3 * nu)
             (ring_sub k
               (nf_ec_tcoord k
                 (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q n))
               (ring_mul k (ring_of_int k n) (nf_ec_tcoord k Q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`a:A`; `b:A`; `c:A`] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                 `c:A`] EC_GROUP) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  SPEC_TAC(`n:int`,`n:int`) THEN
  REWRITE_TAC[FORALL_INT_CASES; GROUP_ZPOW_POW; RING_OF_INT_CASES] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `m:num` THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `nu:num`; `a:A`; `b:A`; `c:A`;
                 `Q:(A#A)option`; `m:num`] NFF_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c))
              (Q:(A#A)option) m`,`R:(A#A)option`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `nu:num`; `a:A`; `b:A`; `c:A`;
                 `R:(A#A)option`] NF_EC_FILT_NEG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EC_CURVE_NEG THEN ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NF_PMULT_NEG) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `R:(A#A)option`]
    NFF_TCOORD_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `Q:(A#A)option`]
    NFF_TCOORD_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`] RING_OF_NUM) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`nf_ec_tcoord k (R:(A#A)option)`,`t:A`) THEN
  SPEC_TAC(`nf_ec_tcoord k (Q:(A#A)option)`,`s:A`) THEN
  SPEC_TAC(`ring_of_num k m:A`,`u:A`) THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC);;

let SVI_TCOORD_MUL_STEP = prove
 (`!k:A ring P a b c Q s.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\ nf_ec_filt k P 1 Q /\
        ~(Q = NONE) /\ ~(s = 0) /\
        dedekind_valuation (ring_of_integers k,k) I P (ring_of_num k s) <= &1
        ==> ec_curve(k,ring_0 k,a,ring_0 k,b,c)
             (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q s) /\
            nf_ec_filt k P 1
             (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q s) /\
            ~(group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q s = NONE) /\
            dedekind_valuation (ring_of_integers k,k) I P
             (nf_ec_tcoord k
               (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q s)) =
            dedekind_valuation (ring_of_integers k,k) I P (ring_of_num k s) +
            dedekind_valuation (ring_of_integers k,k) I P (nf_ec_tcoord k Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`;
                 `Q:(A#A)option`] SVI_EXACT_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `mu:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `1`; `a:A`; `b:A`; `c:A`;
                 `Q:(A#A)option`; `s:num`] NFF_MUL) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `mu:num`; `a:A`; `b:A`; `c:A`;
                 `Q:(A#A)option`; `s:num`] NFF_MUL) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN
  SPEC_TAC(`group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c))
              (Q:(A#A)option) s`,`R:(A#A)option`) THEN
  GEN_TAC THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_of_num k s IN ring_carrier k /\
    ~(ring_of_num k s = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM; RING_OF_NUM_EQ_0] THEN
    FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [number_field]) THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nf_ec_tcoord k Q IN ring_carrier (k:A ring) /\
    nf_ec_tcoord k R IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NFF_TCOORD_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`a:A`; `b:A`; `c:A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `3 * mu`;
    `nf_ec_tcoord k (R:(A#A)option)`;
    `ring_mul k (ring_of_num k s) (nf_ec_tcoord k (Q:(A#A)option))`]
    SVI_VAL_APPROX) THEN
  ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               NUMBER_FIELD_VALUATION_MUL] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `1 <= mu` THEN
    UNDISCH_TAC
     `dedekind_valuation (ring_of_integers k,k) I P (ring_of_num k s:A)
      <= &1` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_MUL] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `~(nf_ec_tcoord k (NONE:(A#A)option) = ring_0 k)` THEN
  REWRITE_TAC[nf_ec_tcoord]);;

let SVI_TCOORD_PPOW = prove
 (`!k:A ring P a b c j Q.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        ramification_index (integer_ring,ring_of_integers k)
          (ring_of_int k) P = 1 /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\ nf_ec_filt k P 1 Q /\
        ~(Q = NONE)
        ==> ec_curve(k,ring_0 k,a,ring_0 k,b,c)
             (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q
                        (ring_char(nf_residue_field k P) EXP j)) /\
            nf_ec_filt k P 1
             (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q
                        (ring_char(nf_residue_field k P) EXP j)) /\
            ~(group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q
                        (ring_char(nf_residue_field k P) EXP j) = NONE) /\
            dedekind_valuation (ring_of_integers k,k) I P
             (nf_ec_tcoord k
               (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q
                          (ring_char(nf_residue_field k P) EXP j))) =
            &j + dedekind_valuation (ring_of_integers k,k) I P
              (nf_ec_tcoord k Q)`,
  let tac =
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
      check (fun th -> rand(concl th) = t))) [`a:A`; `b:A`; `c:A`] THEN
    SUBGOAL_THEN
     `(Q:(A#A)option) IN group_carrier(ec_group(k,ring_0 k,a,ring_0 k,b,c))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                     `c:A`] EC_GROUP_NONSINGULAR) THEN
      ASM_REWRITE_TAC[RING_0; ec_nonsingular] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[IN];
      ALL_TAC] in
  REPLICATE_TAC 5 GEN_TAC THEN INDUCT_TAC THEN GEN_TAC THEN STRIP_TAC THENL
   [tac THEN ASM_SIMP_TAC[EXP; GROUP_POW_1; INT_ADD_LID]; ALL_TAC] THEN
  tac THEN REWRITE_TAC[EXP] THEN ASM_SIMP_TAC[GROUP_POW_MUL] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_CHAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`;
    `Q:(A#A)option`; `ring_char(nf_residue_field k (P:A->bool))`]
    SVI_TCOORD_MUL_STEP) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ; INT_LE_REFL] THEN
  SPEC_TAC(`group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) (Q:(A#A)option)
              (ring_char(nf_residue_field k P))`,`R:(A#A)option`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `R:(A#A)option`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC);;

let SVI_TCOORD_POW_VALUATION = prove
 (`!k:A ring P a b c Q n.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        ramification_index (integer_ring,ring_of_integers k)
          (ring_of_int k) P = 1 /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\ nf_ec_filt k P 1 Q /\
        ~(Q = NONE) /\ ~(n = 0)
        ==> ~(group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q n = NONE) /\
            dedekind_valuation (ring_of_integers k,k) I P
             (nf_ec_tcoord k
               (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q n)) =
            &(index (ring_char(nf_residue_field k P)) n) +
            dedekind_valuation (ring_of_integers k,k) I P (nf_ec_tcoord k Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`a:A`; `b:A`; `c:A`] THEN
  SUBGOAL_THEN
   `(Q:(A#A)option) IN group_carrier(ec_group(k,ring_0 k,a,ring_0 k,b,c))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                   `c:A`] EC_GROUP_NONSINGULAR) THEN
    ASM_REWRITE_TAC[RING_0; ec_nonsingular] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_CHAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`n:num`; `ring_char(nf_residue_field k (P:A->bool))`]
    INDEX_DECOMPOSITION) THEN
  SUBGOAL_THEN `~(ring_char(nf_residue_field k (P:A->bool)) = 1)`
   (fun th -> ASM_REWRITE_TAC[th]) THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) (Q:(A#A)option) n =
    group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c))
     (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q
       (ring_char(nf_residue_field k P) EXP
        index (ring_char(nf_residue_field k P)) n)) s`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM GROUP_POW_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`;
    `index (ring_char(nf_residue_field k (P:A->bool))) n`; `Q:(A#A)option`]
    SVI_TCOORD_PPOW) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) (Q:(A#A)option)
       (ring_char(nf_residue_field k P) EXP
        index (ring_char(nf_residue_field k P)) n)`,`R:(A#A)option`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `&s:int`] SVI_RING_OF_INT_UNIT) THEN
  ASM_REWRITE_TAC[RING_OF_INT_OF_NUM; GSYM num_divides] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`;
    `R:(A#A)option`; `s:num`] SVI_TCOORD_MUL_STEP) THEN
  ASM_REWRITE_TAC[INT_POS] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[DIVIDES_0]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[INT_ADD_LID]);;

let SVI_TCOORD_ZPOW_VALUATION = prove
 (`!k:A ring P a b c Q n.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        ramification_index (integer_ring,ring_of_integers k)
          (ring_of_int k) P = 1 /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\ nf_ec_filt k P 1 Q /\
        ~(Q = NONE) /\
        ~(group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q n = NONE)
        ==> ~(n = &0) /\
            dedekind_valuation (ring_of_integers k,k) I P
             (nf_ec_tcoord k
               (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q n)) =
            &(index (ring_char(nf_residue_field k P)) (num_of_int(abs n))) +
            dedekind_valuation (ring_of_integers k,k) I P (nf_ec_tcoord k Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`a:A`; `b:A`; `c:A`] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                 `c:A`] EC_GROUP) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `~(n:int = &0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c))
                   (Q:(A#A)option) (&0) = NONE)` THEN
    ASM_REWRITE_TAC[GROUP_ZPOW_0];
    ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `~(group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c))
                   (Q:(A#A)option) n = NONE)`)) THEN
  UNDISCH_TAC `~(n:int = &0)` THEN SPEC_TAC(`n:int`,`n:int`) THEN
  REWRITE_TAC[FORALL_INT_CASES; GROUP_ZPOW_POW; INT_ABS_NEG; INT_ABS_NUM;
              NUM_OF_INT_OF_NUM; INT_NEG_EQ_0; INT_OF_NUM_EQ] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`;
    `Q:(A#A)option`; `m:num`] SVI_TCOORD_POW_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `1`; `a:A`; `b:A`; `c:A`;
                 `Q:(A#A)option`; `m:num`] NFF_MUL) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN
  SPEC_TAC(`group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c))
              (Q:(A#A)option) m`,`R:(A#A)option`) THEN
  GEN_TAC THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `1`; `a:A`; `b:A`; `c:A`;
                 `R:(A#A)option`] NF_EC_FILT_NEG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `nf_ec_tcoord k (R:(A#A)option) IN ring_carrier k`
   (fun th -> ASM_SIMP_TAC[th; NUMBER_FIELD_VALUATION_NEG]) THEN
  MATCH_MP_TAC NFF_TCOORD_CARRIER THEN
  MAP_EVERY EXISTS_TAC [`a:A`; `b:A`; `c:A`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Reduction to the multiple gcd(n,n') P0, which lies in E_1 by Bezout.      *)
(* ------------------------------------------------------------------------- *)

let SVI_GCD_POINT = prove
 (`!k:A ring P a b c P0 n n'.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) P0 /\
        ~(group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) P0 n' = NONE) /\
        nf_ec_filt k P 1
         (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) P0 n) /\
        nf_ec_filt k P 1
         (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) P0 n')
        ==> ?Q d u u'.
              ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\ nf_ec_filt k P 1 Q /\
              ~(Q = NONE) /\ ~(d = &0) /\ ~(u' = &0) /\
              n = u * d /\ n' = u' * d /\
              coprime(u,u') /\
              group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) P0 n =
              group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q u /\
              group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) P0 n' =
              group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q u'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`a:A`; `b:A`; `c:A`] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                 `c:A`] EC_GROUP) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                 `c:A`] EC_GROUP_NONSINGULAR) THEN
  ASM_REWRITE_TAC[RING_0; ec_nonsingular] THEN
  DISCH_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `(P0:(A#A)option) IN group_carrier(ec_group(k,ring_0 k,a,ring_0 k,b,c))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  SUBGOAL_THEN `~(n':int = &0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c))
                   (P0:(A#A)option) (&0) = NONE)` THEN
    ASM_REWRITE_TAC[GROUP_ZPOW_0];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:int`; `n':int`] INT_GCD_COPRIME_EXISTS) THEN
  MP_TAC(SPECL [`n:int`; `n':int`] INT_GCD_BEZOUT) THEN
  MP_TAC(SPECL [`n:int`; `n':int`] INT_GCD_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`gcd(n:int,n')`,`d:int`) THEN GEN_TAC THEN DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int` (X_CHOOSE_TAC `y:int`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:int` (X_CHOOSE_THEN `u':int`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `nf_ec_filt k P 1
     (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) (P0:(A#A)option) d) /\
    ec_curve(k,ring_0 k,a,ring_0 k,b,c)
     (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) (P0:(A#A)option) d)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `d:int = n * x + n' * y` THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_var o lhs o concl))) THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GROUP_ZPOW_ADD; GROUP_ZPOW_MUL] THEN
    SUBGOAL_THEN
     `!m. ec_curve(k,ring_0 k,a,ring_0 k,b,c)
           (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c))
             (P0:(A#A)option) m)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      SUBGOAL_THEN
       `group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) (P0:(A#A)option) m
        IN group_carrier(ec_group(k,ring_0 k,a,ring_0 k,b,c))`
      MP_TAC THENL [ASM_SIMP_TAC[GROUP_ZPOW]; ASM_REWRITE_TAC[IN]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `1`; `a:A`; `b:A`; `c:A`;
      `group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) (P0:(A#A)option) n`;
      `x:int`] SVI_FILT_ZPOW) THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `1`; `a:A`; `b:A`; `c:A`;
      `group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) (P0:(A#A)option) n'`;
      `y:int`] SVI_FILT_ZPOW) THEN
    ASM_REWRITE_TAC[LE_REFL] THEN REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `1`; `a:A`; `b:A`; `c:A`;
        `group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c))
          (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c))
            (P0:(A#A)option) n) x`;
        `group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c))
          (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c))
            (P0:(A#A)option) n') y`] NF_EC_FILT_ADD) THEN
      ASM_SIMP_TAC[LE_REFL];
      MATCH_MP_TAC EC_CURVE_ADD THEN ASM_REWRITE_TAC[RING_0]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> lhs(concl th) = `d:int`)) THEN
  SUBGOAL_THEN `~(u':int = &0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~(n':int = &0)` THEN
    ASM_REWRITE_TAC[INT_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) (P0:(A#A)option)
          (m * d) =
        group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c))
          (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) P0 d) m`
  ASSUME_TAC THENL
   [GEN_TAC THEN ONCE_REWRITE_TAC[INT_MUL_SYM] THEN
    ASM_SIMP_TAC[GROUP_ZPOW_MUL];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) (P0:(A#A)option) d`;
    `d:int`; `u:int`; `u':int`] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC
   `~(group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) (P0:(A#A)option) n' =
      NONE)` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o
    check (fun th -> rhs(concl th) = `NONE:(A#A)option` &&
                     is_const(rator(lhs(concl th))))) THEN
  REWRITE_TAC[GROUP_ZPOW_ID]);;

(* ------------------------------------------------------------------------- *)
(* Indices of integers.                                                      *)
(* ------------------------------------------------------------------------- *)

let SVI_INDEX_MUL = prove
 (`!p u d. prime p /\ ~(u = &0) /\ ~(d = &0)
           ==> index p (num_of_int(abs(u * d))) =
               index p (num_of_int(abs u)) + index p (num_of_int(abs d))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `num_of_int(abs(u * d)) = num_of_int(abs u) * num_of_int(abs d)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_MUL] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS; INT_ABS_MUL];
    MATCH_MP_TAC(GEN_ALL INDEX_MUL) THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS; INT_ABS_ZERO]]);;

let SVI_DIVIDES_NUM_OF_INT = prove
 (`!p u. p divides num_of_int(abs u) <=> &p divides u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[num_divides] THEN
  SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS; INT_DIVIDES_RABS]);;

let SVI_INDEX_COPRIME = prove
 (`!p u u' d.
        prime p /\ coprime(u,u') /\ ~(u' = &0) /\ ~(d = &0) /\
        (u * d = &0 \/
         index p (num_of_int(abs(u' * d))) <=
         index p (num_of_int(abs(u * d))))
        ==> ~(&p divides u')`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(&p divides (u:int))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `&p divides (&1:int)` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`coprime(u:int,u')`; `&p divides (u:int)`; `&p divides (u':int)`] THEN
      CONV_TAC INTEGER_RULE;
      REWRITE_TAC[GSYM num_divides; DIVIDES_ONE] THEN
      ASM_MESON_TAC[PRIME_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(u:int = &0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[INT_DIVIDES_0]; ALL_TAC] THEN
  UNDISCH_TAC
   `u * d = &0 \/
    index p (num_of_int(abs(u' * d))) <= index p (num_of_int(abs(u * d)))` THEN
  ASM_SIMP_TAC[INT_ENTIRE; SVI_INDEX_MUL] THEN
  SUBGOAL_THEN `index p (num_of_int(abs u)) = 0 /\
                ~(index p (num_of_int(abs u')) = 0)`
   (fun th -> MP_TAC th THEN ARITH_TAC) THEN
  ASM_REWRITE_TAC[INDEX_EQ_0; SVI_DIVIDES_NUM_OF_INT; DE_MORGAN_THM] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[PRIME_1]] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_EQ; INT_OF_NUM_OF_INT; INT_ABS_POS;
               INT_ABS_ZERO]);;

(* ------------------------------------------------------------------------- *)
(* The ratio estimate: A == U L, B == U' L mod P^((K+1) mu) with v(L) = mu   *)
(* and U' a P-unit give A / B == U / U' mod P^K.                             *)
(* ------------------------------------------------------------------------- *)

let SVI_DIV_SUB_DIV = prove
 (`!f:A ring A B U U' L.
        field f /\ A IN ring_carrier f /\ B IN ring_carrier f /\
        U IN ring_carrier f /\ U' IN ring_carrier f /\ L IN ring_carrier f /\
        ~(B = ring_0 f) /\ ~(U' = ring_0 f)
        ==> ring_sub f (ring_div f A B) (ring_div f U U') =
            ring_div f
             (ring_sub f (ring_mul f U' (ring_sub f A (ring_mul f U L)))
                         (ring_mul f U (ring_sub f B (ring_mul f U' L))))
             (ring_mul f B U')`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let SVI_DIV_CANCEL = prove
 (`!f:A ring x y z.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        z IN ring_carrier f /\ ~(y = ring_0 f) /\ ~(z = ring_0 f)
        ==> ring_div f (ring_mul f x z) (ring_mul f y z) = ring_div f x y`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let SVI_PMULT_DIV = prove
 (`!k:A ring P m n x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pmult k P (m + n) x /\ y IN ring_carrier k /\ ~(y = ring_0 k) /\
        dedekind_valuation (ring_of_integers k,k) I P y <= &m
        ==> nf_pmult k P n (ring_div k x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[nf_pmult]; ALL_TAC] THEN
  ASM_CASES_TAC `x:A = ring_0 k` THENL
   [ASM_SIMP_TAC[ring_div; RING_MUL_LZERO; RING_INV; NF_PMULT_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `&(m + n) <=
                dedekind_valuation (ring_of_integers k,k) I P (x:A)`
                MP_TAC THENL
   [ASM_MESON_TAC[nf_pmult]; ALL_TAC] THEN
  ASM_SIMP_TAC[nf_pmult; RING_DIV; NUMBER_FIELD_VALUATION_DIV] THEN
  DISCH_TAC THEN DISJ2_TAC THEN
  UNDISCH_TAC `&(m + n) <= dedekind_valuation (ring_of_integers k,k) I P
               (x:A)` THEN
  UNDISCH_TAC `dedekind_valuation (ring_of_integers k,k) I P (y:A) <= &m` THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC);;

let SVI_RATIO_LEMMA = prove
 (`!k:A ring P K mu L A B U U'.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ 1 <= K /\ 1 <= mu /\
        L IN ring_carrier k /\ ~(L = ring_0 k) /\
        dedekind_valuation (ring_of_integers k,k) I P L = &mu /\
        A IN ring_carrier k /\ B IN ring_carrier k /\
        nf_pint k P U /\ nf_pint k P U' /\ ~nf_pmult k P 1 U' /\
        nf_pmult k P ((K + 1) * mu) (ring_sub k A (ring_mul k U L)) /\
        nf_pmult k P ((K + 1) * mu) (ring_sub k B (ring_mul k U' L))
        ==> ~(B = ring_0 k) /\
            nf_pmult k P K (ring_sub k (ring_div k A B) (ring_div k U U'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `U':A`] NF_PINT_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(U:A) IN ring_carrier k /\ (U':A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[NFF_PINT_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `K * 1 <= K * mu` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LE_MULT_LCANCEL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `(K + 1) * mu`; `B:A`;
                 `ring_mul k U' L:A`] SVI_VAL_APPROX) THEN
  ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               NUMBER_FIELD_VALUATION_MUL; INT_ADD_LID] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_LT] THEN
    UNDISCH_TAC `K * 1 <= K * mu` THEN UNDISCH_TAC `1 <= K` THEN
    ARITH_TAC;
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `A:A`; `B:A`; `U:A`; `U':A`; `L:A`]
    SVI_DIV_SUB_DIV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC SVI_PMULT_DIV THEN EXISTS_TAC `mu:num` THEN
  ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               NUMBER_FIELD_VALUATION_MUL; INT_ADD_RID; INT_LE_REFL] THEN
  MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `(K + 1) * mu` THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `K * 1 <= K * mu` THEN ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NF_PMULT_SUB THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [ARITH_RULE `n = 0 + n`] THEN
  MATCH_MP_TAC NF_PMULT_MUL THEN ASM_REWRITE_TAC[NF_PMULT_0]);;

(* ------------------------------------------------------------------------- *)
(* Proposition 2.2.                                                          *)
(* ------------------------------------------------------------------------- *)

let EC_TCOORD_INDEX_VALUATION = prove
 (`!(k:A ring) P a b c P0 n n'.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        ramification_index (integer_ring,ring_of_integers k)
          (ring_of_int k) P = 1 /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) P0 /\
        ~(group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) P0 n = NONE) /\
        ~(group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) P0 n' = NONE) /\
        nf_ec_filt k P 1
         (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) P0 n) /\
        nf_ec_filt k P 1
         (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) P0 n')
        ==> dedekind_valuation (ring_of_integers k,k) I P
             (nf_ec_tcoord k
               (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) P0 n)) -
            dedekind_valuation (ring_of_integers k,k) I P
             (nf_ec_tcoord k
               (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) P0 n')) =
            &(index (ring_char(nf_residue_field k P)) (num_of_int(abs n))) -
            &(index (ring_char(nf_residue_field k P)) (num_of_int(abs n')))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`;
                 `P0:(A#A)option`; `n:int`; `n':int`] SVI_GCD_POINT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:(A#A)option` (X_CHOOSE_THEN `d:int`
   (X_CHOOSE_THEN `u:int` (X_CHOOSE_THEN `u':int` STRIP_ASSUME_TAC)))) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o
    check (fun th -> lhs(concl th) = `n:int`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o
    check (fun th -> lhs(concl th) = `n':int`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> rhs(concl th) =
   `group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) (Q:(A#A)option) u`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> rhs(concl th) =
   `group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) (Q:(A#A)option) u'`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`;
                 `Q:(A#A)option`; `u:int`] SVI_TCOORD_ZPOW_VALUATION) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`;
                 `Q:(A#A)option`; `u':int`] SVI_TCOORD_ZPOW_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_CHAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SVI_INDEX_MUL; GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC);;

let EC_FLOG_RATIO = prove
 (`!(k:A ring) P a b c P0 n n' K.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ 1 <= K /\ K < ring_char(nf_residue_field k P) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) P0 /\
        ~(group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) P0 n' = NONE) /\
        nf_ec_filt k P 1
         (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) P0 n) /\
        nf_ec_filt k P 1
         (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) P0 n') /\
        (n = &0 \/
         index (ring_char(nf_residue_field k P)) (num_of_int(abs n')) <=
         index (ring_char(nf_residue_field k P)) (num_of_int(abs n)))
        ==> ~(ec_flog_eval k a b c K
               (nf_ec_tcoord k
                 (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) P0 n')) =
              ring_0 k) /\
            nf_pmult k P K
             (ring_sub k
               (ring_div k
                 (ec_flog_eval k a b c K
                   (nf_ec_tcoord k
                     (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) P0 n)))
                 (ec_flog_eval k a b c K
                   (nf_ec_tcoord k
                     (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) P0
                                 n'))))
               (ring_div k (ring_of_int k n) (ring_of_int k n')))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`;
                 `P0:(A#A)option`; `n:int`; `n':int`] SVI_GCD_POINT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:(A#A)option` (X_CHOOSE_THEN `d:int`
   (X_CHOOSE_THEN `u:int` (X_CHOOSE_THEN `u':int` STRIP_ASSUME_TAC)))) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o
    check (fun th -> lhs(concl th) = `n:int`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o
    check (fun th -> lhs(concl th) = `n':int`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> rhs(concl th) =
   `group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) (Q:(A#A)option) u`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> rhs(concl th) =
   `group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) (Q:(A#A)option) u'`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_CHAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_char(nf_residue_field k (P:A->bool))`; `u:int`;
                 `u':int`; `d:int`] SVI_INDEX_COPRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`;
                 `Q:(A#A)option`] SVI_EXACT_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `mu:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `K:num`;
                 `nf_ec_tcoord k (Q:(A#A)option)`] EC_FLOG_EVAL_VALUATION) THEN
  ASM_SIMP_TAC[SVA_FILT_TCOORD] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`;
                 `Q:(A#A)option`; `mu:num`; `K:num`; `u:int`]
    EC_FLOG_ZPOW) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`;
                 `Q:(A#A)option`; `mu:num`; `K:num`; `u':int`]
    EC_FLOG_ZPOW) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u':int`] SVI_RING_OF_INT_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `nf_pint k P (ring_of_int k u:A)` ASSUME_TAC THENL
   [MATCH_MP_TAC NF_PINT_INTEGER THEN
    ASM_REWRITE_TAC[RING_OF_INT_IN_RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t. ec_flog_eval k a b c K t IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL [REWRITE_TAC[ec_flog_eval; POLY_EVALUATE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `K:num`; `mu:num`;
    `ec_flog_eval k a b c K (nf_ec_tcoord k (Q:(A#A)option))`;
    `ec_flog_eval k a b c K (nf_ec_tcoord k
       (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) (Q:(A#A)option) u))`;
    `ec_flog_eval k a b c K (nf_ec_tcoord k
       (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) (Q:(A#A)option) u'))`;
    `ring_of_int k u:A`; `ring_of_int k u':A`] SVI_RATIO_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(ring_of_int k d = ring_0 (k:A ring))` ASSUME_TAC THENL
   [REWRITE_TAC[RING_OF_INT_EQ_0] THEN
    FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [number_field]) THEN
    ASM_REWRITE_TAC[INT_DIVIDES_ZERO];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_OF_INT_MUL; SVI_DIV_CANCEL; RING_OF_INT]);;

(* ------------------------------------------------------------------------- *)
(* Paired local tests at one prime (Corollary 6.2 of the H10(Q)              *)
(* preprint).                                                                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Arithmetic: the CRT step and p-indices of multiples.                      *)
(* ------------------------------------------------------------------------- *)

let SVT_CRT = prove
 (`!a b q:int.
        ~(a = &0) /\ ~(b = &0) /\ ~(q = &0) /\
        coprime(a,q) /\ gcd(a,b) divides &4
        ==> ?h. ~(h = &0) /\ a divides h /\ (b * q) divides (h - &4)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(INTEGER_RULE
   `!a b q:int. coprime(a,q) /\ gcd(a,b) divides &4
                ==> ?h. a divides h /\ (b * q) divides (h - &4)`) THEN
  DISCH_THEN(MP_TAC o SPECL [`a:int`; `b:int`; `q:int`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:int` STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `h:int = &0` THENL
   [EXISTS_TAC `a * b * q:int` THEN ASM_REWRITE_TAC[INT_ENTIRE] THEN
    UNDISCH_TAC `(b * q:int) divides (h - &4)` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC INTEGER_RULE;
    EXISTS_TAC `h:int` THEN ASM_REWRITE_TAC[]]);;

let SVT_INDEX_DIVIDES = prove
 (`!p K (d:int) (n:int).
        ~(p = 1) /\ ~(n = &0) /\ (d * &p pow K) divides n
        ==> index p (num_of_int(abs d)) + K <= index p (num_of_int(abs n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`num_of_int(abs n)`; `p:num`;
                `index p (num_of_int(abs d)) + K`] PRIMEPOW_DIVIDES_INDEX) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(num_of_int(abs n) = 0)` (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
    ASM_REWRITE_TAC[INT_ABS_ZERO];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[EXP_ADD] THEN
  TRANS_TAC DIVIDES_TRANS `num_of_int(abs d) * p EXP K` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC DIVIDES_MUL2 THEN
    REWRITE_TAC[EXP_INDEX_DIVIDES; DIVIDES_REFL];
    REWRITE_TAC[num_divides; GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
    SUBGOAL_THEN `abs d * &p pow K = abs(d * &p pow K):int` SUBST1_TAC THENL
     [REWRITE_TAC[INT_ABS_MUL; INT_ABS_POW; INT_ABS_NUM];
      ASM_REWRITE_TAC[INT_DIVIDES_ABS]]]);;

(* ------------------------------------------------------------------------- *)
(* The reduced group is finite and nontrivial, and multiples of its order    *)
(* send any point of E(k) into E_1 (the kernel of reduction).                *)
(* ------------------------------------------------------------------------- *)

let SVT_RESIDUE_GROUP = prove
 (`!k:A ring P a b c.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c
        ==> FINITE(group_carrier
                    (ec_group(nf_residue_field k P,
                              ring_0(nf_residue_field k P),nf_residue k P a,
                              ring_0(nf_residue_field k P),nf_residue k P b,
                              nf_residue k P c))) /\
            ~(CARD(group_carrier
                    (ec_group(nf_residue_field k P,
                              ring_0(nf_residue_field k P),nf_residue k P a,
                              ring_0(nf_residue_field k P),nf_residue k P b,
                              nf_residue k P c))) = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE(group_carrier
            (ec_group(nf_residue_field k P,
                      ring_0(nf_residue_field k P),nf_residue k P a,
                      ring_0(nf_residue_field k P),nf_residue k P b,
                      nf_residue k (P:A->bool) c)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `ec_curve(nf_residue_field k P,
                         ring_0(nf_residue_field k P),nf_residue k P a,
                         ring_0(nf_residue_field k P),nf_residue k P b,
                         nf_residue k (P:A->bool) c)` THEN
    ASM_SIMP_TAC[EC_CARD_FIBRES; EC_GROUP; RING_0; NF_RESIDUE] THEN
    REWRITE_TAC[SUBSET; IN; EC_POINTS_IMP_CURVE];
    ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN
    MESON_TAC[GROUP_ID]]);;

let SVT_FILT_MULTIPLE = prove
 (`!k:A ring P a b c Q n.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ~nf_pmult k P 1 (ec_disc(k,ring_0 k,a,ring_0 k,b,c)) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\
        &(CARD(group_carrier
                (ec_group(nf_residue_field k P,
                          ring_0(nf_residue_field k P),nf_residue k P a,
                          ring_0(nf_residue_field k P),nf_residue k P b,
                          nf_residue k P c)))) divides n
        ==> nf_ec_filt k P 1
             (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`]
    SVT_RESIDUE_GROUP) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`]
    NF_EC_REDUCE_GROUP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`]
    NF_EC_REDUCE_KERNEL) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`]
    NFR_EC_REDUCE_GROUPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  ABBREV_TAC `G = ec_group(k:A ring,ring_0 k,a,ring_0 k,b,c)` THEN
  ABBREV_TAC `H = ec_group(nf_residue_field (k:A ring) P,
                           ring_0(nf_residue_field k P),nf_residue k P a,
                           ring_0(nf_residue_field k P),nf_residue k P b,
                           nf_residue k P c)` THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(Q:(A#A)option) IN group_carrier G` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  SUBGOAL_THEN `nf_ec_reduce (k:A ring) P Q IN group_carrier H`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> is_comb(concl th) &&
                       fst(dest_const(fst(strip_comb(concl th)))) =
                       "group_homomorphism")) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_zpow G (Q:(A#A)option) n IN
    group_kernel (G,H) (nf_ec_reduce (k:A ring) P)`
  MP_TAC THENL
   [REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_ZPOW] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_ZPOW th]) THEN
    ASM_SIMP_TAC[GROUP_ZPOW_EQ_ID] THEN
    TRANS_TAC INT_DIVIDES_TRANS
     `&(CARD(group_carrier(H:(((A->bool)#(A->bool))option)group))):int` THEN
    ASM_REWRITE_TAC[GSYM num_divides] THEN
    MATCH_MP_TAC GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Multiples stay on the curve, and points of E_1 other than O have nonzero  *)
(* t-coordinate.                                                             *)
(* ------------------------------------------------------------------------- *)

let SVT_ZPOW_CURVE = prove
 (`!k:A ring P a b c Q.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ~nf_pmult k P 1 (ec_disc(k,ring_0 k,a,ring_0 k,b,c)) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q
        ==> !n. ec_curve(k,ring_0 k,a,ring_0 k,b,c)
                 (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `n:int` THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`]
    NFR_EC_REDUCE_GROUPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o el 3 o CONJUNCTS) THEN
  SUBGOAL_THEN
   `group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q n IN
    group_carrier (ec_group(k,ring_0 k,a,ring_0 k,b,(c:A)))`
  MP_TAC THENL
   [MATCH_MP_TAC GROUP_ZPOW THEN ASM_REWRITE_TAC[IN];
    ASM_REWRITE_TAC[IN]]);;

let SVT_TCOORD_NZ = prove
 (`!k:A ring P a b c Q.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\ nf_ec_filt k P 1 Q /\
        ~(Q = NONE)
        ==> nf_ec_tcoord k Q IN ring_carrier k /\
            ~(nf_ec_tcoord k Q = ring_0 k)`,
  REPEAT GEN_TAC THEN SPEC_TAC(`Q:(A#A)option`,`Q:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT;
              nf_ec_tcoord] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `x:A`; `y:A`]
    NF_EC_FILT_MAXLEVEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `nf_ec_filt k P 1 (SOME(x:A,y))` THEN
  SIMP_TAC[nf_ec_filt; nf_pmult]);;

(* ------------------------------------------------------------------------- *)
(* Corollary 6.2.                                                            *)
(* ------------------------------------------------------------------------- *)

let EC_FORMAL_LOCAL_TESTS = prove
 (`!(k:A ring) P a b c a' b' c' P1 P2 K d1 d2.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        ramification_index (integer_ring,ring_of_integers k)
          (ring_of_int k) P = 1 /\
        1 <= K /\ K < ring_char(nf_residue_field k P) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        nf_pint k P a' /\ nf_pint k P b' /\ nf_pint k P c' /\
        ~nf_pmult k P 1 (ec_disc(k,ring_0 k,a,ring_0 k,b,c)) /\
        ~nf_pmult k P 1 (ec_disc(k,ring_0 k,a',ring_0 k,b',c')) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) P1 /\
        ec_curve(k,ring_0 k,a',ring_0 k,b',c') P2 /\
        (!n. ~(n = &0)
             ==> ~(group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) P1 n =
                   NONE)) /\
        (!n. ~(n = &0)
             ==> ~(group_zpow (ec_group(k,ring_0 k,a',ring_0 k,b',c')) P2 n =
                   NONE)) /\
        d1 = CARD(group_carrier
                   (ec_group(nf_residue_field k P,
                             ring_0(nf_residue_field k P),nf_residue k P a,
                             ring_0(nf_residue_field k P),nf_residue k P b,
                             nf_residue k P c))) /\
        d2 = CARD(group_carrier
                   (ec_group(nf_residue_field k P,
                             ring_0(nf_residue_field k P),nf_residue k P a',
                             ring_0(nf_residue_field k P),nf_residue k P b',
                             nf_residue k P c'))) /\
        gcd(d1,d2) divides 4 /\ ~(ring_char(nf_residue_field k P) divides d1)
        ==> ?h j0.
              ~(h = &0) /\ ~(j0 = &0) /\
              !e. nf_ec_filt k P 1
                   (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) P1 h) /\
                  nf_ec_filt k P 1
                   (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) P1
                               (h * e)) /\
                  ~(ec_flog_eval k a b c K
                     (nf_ec_tcoord k
                       (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) P1
                                   h)) =
                    ring_0 k) /\
                  nf_pmult k P K
                   (ring_sub k
                     (ring_div k
                       (ec_flog_eval k a b c K
                         (nf_ec_tcoord k
                           (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c))
                                       P1 (h * e))))
                       (ec_flog_eval k a b c K
                         (nf_ec_tcoord k
                           (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c))
                                       P1 h))))
                     (ring_of_int k e)) /\
                  nf_ec_filt k P 1
                   (group_zpow (ec_group(k,ring_0 k,a',ring_0 k,b',c')) P2
                               j0) /\
                  nf_ec_filt k P 1
                   (group_zpow (ec_group(k,ring_0 k,a',ring_0 k,b',c')) P2
                               ((h - &4) * e)) /\
                  nf_pmult k P K
                   (ring_div k
                     (nf_ec_tcoord k
                       (group_zpow (ec_group(k,ring_0 k,a',ring_0 k,b',c')) P2
                                   ((h - &4) * e)))
                     (nf_ec_tcoord k
                       (group_zpow (ec_group(k,ring_0 k,a',ring_0 k,b',c')) P2
                                   j0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(fun th -> if is_eq(concl th) && is_var(lhs(concl th))
                           then SYM th else th) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_char(k:A ring) = 0` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_CHAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  ABBREV_TAC `p = ring_char(nf_residue_field (k:A ring) P)` THEN
  SUBGOAL_THEN `~(p:num = 1) /\ ~(p:num = 0)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_1; PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`]
    SVT_RESIDUE_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a':A`; `b':A`; `c':A`]
    SVT_RESIDUE_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`]
    NFR_EC_REDUCE_GROUPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 1 l; el 4 l]) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a':A`; `b':A`; `c':A`]
    NFR_EC_REDUCE_GROUPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 1 l; el 4 l]) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a':A`; `b':A`; `c':A`;
                 `P2:(A#A)option`] SVT_ZPOW_CURVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `coprime(d1,p EXP K)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[COPRIME_SYM] THEN
    ASM_SIMP_TAC[COPRIME_LEXP; PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&d1:int`; `&d2:int`; `(&p:int) pow K`] SVT_CRT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_POW_EQ_0; INT_OF_NUM_POW; EXP_EQ_0;
                    GSYM num_coprime; GSYM NUM_GCD; GSYM num_divides];
    DISCH_THEN(X_CHOOSE_THEN `h:int` STRIP_ASSUME_TAC)] THEN
  MAP_EVERY EXISTS_TAC [`h:int`; `&d2:int`] THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN X_GEN_TAC `e:int` THEN
  SUBGOAL_THEN
   `(&d1:int) divides h /\ (&d1:int) divides h * e /\
    (&d2:int) divides &d2 /\ (&d2:int) divides (h - &4) * e /\
    (&d2 * (&p:int) pow K) divides (h - &4) * e`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(INTEGER_RULE
     `!d1 d2 q h e:int.
        d1 divides h /\ (d2 * q) divides (h - &4)
        ==> d1 divides h /\ d1 divides h * e /\ d2 divides d2 /\
            d2 divides (h - &4) * e /\ (d2 * q) divides (h - &4) * e`) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nf_ec_filt (k:A ring) P 1
     (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) P1 h) /\
    nf_ec_filt k P 1
     (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) P1 (h * e)) /\
    nf_ec_filt k P 1
     (group_zpow (ec_group(k,ring_0 k,a',ring_0 k,b',c')) P2 (&d2)) /\
    nf_ec_filt k P 1
     (group_zpow (ec_group(k,ring_0 k,a',ring_0 k,b',c')) P2
                 ((h - &4) * e))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC SVT_FILT_MULTIPLE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(group_zpow (ec_group(k:A ring,ring_0 k,a,ring_0 k,b,c)) P1 h = NONE) /\
    ~(group_zpow (ec_group(k,ring_0 k,a',ring_0 k,b',c')) P2 (&d2) =
      NONE)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN ASM_SIMP_TAC[INT_OF_NUM_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div k (ring_of_int k (h * e)) (ring_of_int k h) =
    ring_of_int (k:A ring) e`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_OF_INT_MUL] THEN MATCH_MP_TAC PFORM_FIELD_MUL_DIV THEN
    ASM_REWRITE_TAC[RING_OF_INT; RING_OF_INT_EQ_0; INT_DIVIDES_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`;
                 `P1:(A#A)option`; `h * e:int`; `h:int`; `K:num`]
    EC_FLOG_RATIO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `h * e:int = &0` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`p:num`; `0`; `h:int`; `h * e:int`] SVT_INDEX_DIVIDES) THEN
    REWRITE_TAC[INT_POW; INT_MUL_RID; ADD_CLAUSES] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INT_DIVIDES_RMUL THEN REWRITE_TAC[INT_DIVIDES_REFL];
    ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a':A`; `b':A`; `c':A`;
     `group_zpow (ec_group(k:A ring,ring_0 k,a',ring_0 k,b',c')) P2 (&d2)`]
    SVT_TCOORD_NZ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(h - &4) * e:int = &0` THENL
   [ASM_REWRITE_TAC[GROUP_ZPOW_0; nf_ec_tcoord; ring_div] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_INV; NF_PMULT_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a':A`; `b':A`; `c':A`;
     `group_zpow (ec_group(k:A ring,ring_0 k,a',ring_0 k,b',c')) P2
                 ((h - &4) * e)`]
    SVT_TCOORD_NZ) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a':A`; `b':A`; `c':A`;
                 `P2:(A#A)option`; `(h - &4) * e:int`; `&d2:int`]
    EC_TCOORD_INDEX_VALUATION) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[INT_ABS_NUM; NUM_OF_INT_OF_NUM] THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `K:num`; `&d2:int`; `(h - &4) * e:int`]
    SVT_INDEX_DIVIDES) THEN
  ASM_REWRITE_TAC[INT_ABS_NUM; NUM_OF_INT_OF_NUM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[nf_pmult; RING_DIV; NUMBER_FIELD_VALUATION_DIV] THEN
  DISJ2_TAC THEN
  UNDISCH_TAC
   `index p d2 + K <= index p (num_of_int(abs((h - &4) * e:int)))` THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_formalgroup_iface;;
type_invention_error := ellport_formalgroup_tie;;
