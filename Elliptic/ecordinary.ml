(* ========================================================================= *)
(* Height one at good ordinary primes, and supersingular primes excluded by  *)
(* a Galois-stable line.                                                     *)
(*                                                                           *)
(*   the truncated multiplication polynomials P_n = [n](T) of the formal     *)
(*   group (ec_fmul_poly) approximate t([n]R) (EC_FMUL_POLY_APPROX) and      *)
(*   satisfy l(P_n) == n l (EC_FMUL_POLY_FLOG); for a prime p, c_1 = p,      *)
(*   p | c_j for 2 <= j < 2p with p !| j, and c_p == w_(p-1) mod p           *)
(*   (EC_FMUL_POLY_PRIME_COEFFS)                                             *)
(*   w_(n-1) is the coefficient of x^(n-1) in f(x)^((n-1)/2)                 *)
(*   (EC_FDIFF_HASSE), hence a_p mod p (EC_HASSE_TRACE_CONG)                 *)
(*   at a prime over p: if w_(p-1) is a unit, nonzero p-torsion of E_1 has   *)
(*   level e/(p - 1) and E_1[p] has at most p points; if not, e > (p - 1) mu *)
(*   (EC_FILT_GOOD_TORSION_LEVEL, EC_FILT_GOOD_TORSION_CARD)                 *)
(*   over Q-bar: EC_ORDINARY_KERNEL_CARD, EC_TORSION_INTEGRAL_ORDINARY, and  *)
(*   EC_STABLE_LINE_ORDINARY (a Galois-stable line forces p !| a_p)          *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/echeightone.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecordinary_iface = !the_interface;;
let ellport_ecordinary_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The truncated multiplication-by-n polynomials of the formal group.        *)
(* ------------------------------------------------------------------------- *)

let ec_fmul_step = new_definition
 `ec_fmul_step (k:A ring) a b c N (g:(1->num)->A) =
        powser_trunc k N
         (poly_extend (k,poly_ring k (:1)) (poly_const k)
            (\i:num. if i = 0 then g else poly_var k one)
            (powser_trunc k N (ec_fgl k a b c)))`;;

let ec_fmul_poly = define
 `(ec_fmul_poly (k:A ring) a b c N 0 = poly_0 k) /\
  (ec_fmul_poly k a b c N (SUC n) =
        ec_fmul_step k a b c N (ec_fmul_poly k a b c N n))`;;

(* ------------------------------------------------------------------------- *)
(* Integrality and approximation of the multiplication polynomials.          *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The truncated multiplication polynomials P_n of the formal group          *)
(* (ec_fmul_poly) are polynomials in one variable with coefficients in every *)
(* subring containing a, b, c (EC_FMUL_POLY_INTEGRAL).                       *)
(* ------------------------------------------------------------------------- *)

let PMP_TRUNC_POLY = prove
 (`!(r:A ring) n (p:(1->num)->A).
        p IN ring_carrier(poly_ring r (:1))
        ==> powser_trunc r n p IN ring_carrier(poly_ring r (:1))`,
  MESON_TAC[POWSER_TRUNC_IN_CARRIER; FINITE_1; POLY_IN_POWSER_RING]);;

let PMP_FMUL_POLY_CARRIER = prove
 (`!(k:A ring) a b c N n.
        ec_fmul_poly k a b c N n IN ring_carrier(poly_ring k (:1))`,
  REPLICATE_TAC 5 GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[ec_fmul_poly; ec_fmul_step] THENL
   [MP_TAC(ISPEC `poly_ring (k:A ring) (:1)` RING_0) THEN
    REWRITE_TAC[CONJUNCT2 POLY_RING];
    MATCH_MP_TAC PMP_TRUNC_POLY THEN REWRITE_TAC[POLY_EXTEND]]);;

let PMP_COMPOSE_SUBRING = prove
 (`!(k:A ring) S a b c N (g:(1->num)->A).
        S subring_of k /\ a IN S /\ b IN S /\ c IN S /\
        g IN ring_carrier(poly_ring k (:1)) /\ (!m. g m IN S)
        ==> !m. poly_extend (k,poly_ring k (:1)) (poly_const k)
                  (\i:num. if i = 0 then g else poly_var k one)
                  (powser_trunc k N (ec_fgl k a b c)) m IN S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!m. ec_fgl (k:A ring) a b c m IN S` ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `S:A->bool`;
                   `m:num->num`] EC_FGL_INTEGRAL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. powser_trunc k N (ec_fgl (k:A ring) a b c) m IN S`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SVB_SUBRING_TRUNC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN S ==> x IN ring_carrier k` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[subring_of]) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `poly_ring (k:A ring) (:1)`;
    `poly_const (k:A ring):A->(1->num)->A`;
    `\i:num. if i = 0 then g else poly_var (k:A ring) one`;
    `powser_trunc k N (ec_fgl (k:A ring) a b c)`;
    `ring_carrier(poly_ring (k:A ring) (:1)) INTER
     {p:(1->num)->A | !m. p m IN S}`]
   POLY_EXTEND_IN_SUBRING) THEN
  ASM_SIMP_TAC[SUBRING_POLY_INTO_SUBRING; IN_INTER; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [GEN_TAC THEN ASM_SIMP_TAC[POLY_CONST] THEN
      MATCH_MP_TAC SVB_SUBRING_CONST THEN ASM_REWRITE_TAC[];
      GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[POLY_VAR; IN_UNIV] THEN
      MATCH_MP_TAC SVB_SUBRING_VAR THEN ASM_REWRITE_TAC[]];
    SIMP_TAC[]]);;

let EC_FMUL_POLY_INTEGRAL = prove
 (`!(k:A ring) S a b c N n (m:1->num).
        S subring_of k /\ a IN S /\ b IN S /\ c IN S
        ==> ec_fmul_poly k a b c N n m IN S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SPEC_TAC(`m:1->num`,`m:1->num`) THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ec_fmul_poly] THENL
   [ASM_SIMP_TAC[POLY_0; IN_SUBRING_0]; ALL_TAC] THEN
  REWRITE_TAC[ec_fmul_step] THEN MATCH_MP_TAC SVB_SUBRING_TRUNC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC PMP_COMPOSE_SUBRING THEN
  ASM_REWRITE_TAC[PMP_FMUL_POLY_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* At a point R of E_mu, P_n(t(R)) == t([n]R) mod P^((N+1) mu)               *)
(* (EC_FMUL_POLY_APPROX): t([n]R + R) == F^(N)(t([n]R), t(R)), F^(N) is      *)
(* 1-Lipschitz in its first argument, F^(N)(P_n(T), T) evaluated at t(R) is  *)
(* F^(N)(P_n(t(R)), t(R)), and truncation at degree N changes the value by   *)
(* an element of P^((N+1) mu).                                               *)
(* ------------------------------------------------------------------------- *)

let PMP_EVAL_COMPOSE = prove
 (`!(k:A ring) a b c N (g:(1->num)->A) t.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        g IN ring_carrier(poly_ring k (:1)) /\ t IN ring_carrier k
        ==> poly_evaluate k
             (poly_extend (k,poly_ring k (:1)) (poly_const k)
                (\i:num. if i = 0 then g else poly_var k one)
                (powser_trunc k N (ec_fgl k a b c)))
             (\i:1. t) =
            ec_fgl_eval k a b c N (poly_evaluate k g (\i:1. t)) t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `powser_trunc k N (ec_fgl k a b c) IN
    ring_carrier(poly_ring (k:A ring) (:num))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SVB_TRUNC_POLY01 THEN ASM_SIMP_TAC[EC_FGL_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `poly_ring (k:A ring) (:1)`; `k:A ring`;
     `poly_const (k:A ring):A->(1->num)->A`; `(:num)`;
     `\i:num. if i = 0 then g else poly_var (k:A ring) one`;
     `\p:(1->num)->A. poly_evaluate k p (\i:1. t)`;
     `powser_trunc k N (ec_fgl (k:A ring) a b c)`]
   POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EVALUATE THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN GEN_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[POLY_VAR; IN_UNIV]];
    DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
  REWRITE_TAC[ec_fgl_eval] THEN GEN_REWRITE_TAC RAND_CONV [poly_evaluate] THEN
  MATCH_MP_TAC POLY_EXTEND_EQ THEN EXISTS_TAC `(:num)` THEN
  ASM_REWRITE_TAC[o_THM; I_THM; IN_UNIV; POLY_EVALUATE] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[POLY_EVALUATE_CONST];
    GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[POLY_EVALUATE_VAR]]);;

let PMP_TRUNC_EVAL = prove
 (`!(k:A ring) P (q:(1->num)->A) N mu t.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        q IN ring_carrier(poly_ring k (:1)) /\ (!m. nf_pint k P (q m)) /\
        nf_pmult k P mu t
        ==> nf_pmult k P ((N + 1) * mu)
             (ring_sub k (poly_evaluate k q (\i:1. t))
                         (poly_evaluate k (powser_trunc k N q) (\i:1. t)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `powser_trunc k N q IN ring_carrier(poly_ring (k:A ring) (:1))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[PMP_TRUNC_POLY]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                 `poly_sub k q (powser_trunc k N q):(1->num)->A`; `(:1)`;
                 `\i:1. (t:A)`; `N:num`; `mu:num`] SVB_TRUNC_EVAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SVA_POLY_RING_ADD_SUB] THEN CONJ_TAC THENL
     [REWRITE_TAC[poly_sub; powser_trunc] THEN GEN_TAC THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[];
      GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:1->num` THEN
      REWRITE_TAC[powser_trunc; poly_sub; POLY_0] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_SUB_REFL THEN ASM_SIMP_TAC[]];
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    MATCH_MP_TAC POLY_EVALUATE_SUB THEN
    ASM_MESON_TAC[SVA_POLY_RING_POLYNOMIAL]]);;

let PMP_FGL_EVAL_LIPSCHITZ = prove
 (`!(k:A ring) P a b c N e x y t.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        nf_pint k P x /\ nf_pint k P y /\ nf_pint k P t /\
        nf_pmult k P e (ring_sub k x y)
        ==> nf_pmult k P e
             (ring_sub k (ec_fgl_eval k a b c N x t)
                         (ec_fgl_eval k a b c N y t))`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`a:A`; `b:A`; `c:A`; `t:A`] THEN
  REWRITE_TAC[ec_fgl_eval] THEN
  MATCH_MP_TAC NF_POLY_EVALUATE_LIPSCHITZ THEN EXISTS_TAC `(:num)` THEN
  ASM_SIMP_TAC[SVA_FGL_TRUNC_PINT; IN_UNIV] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SVB_TRUNC_POLY01 THEN ASM_SIMP_TAC[EC_FGL_IN_CARRIER];
    GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_SUB_REFL; NF_PMULT_ZERO]]);;

let PMP_APPROX_STEP = prove
 (`!(k:A ring) P a b c N mu R Q (g:(1->num)->A).
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\ 1 <= mu /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) R /\ nf_ec_filt k P mu R /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\ nf_ec_filt k P mu Q /\
        g IN ring_carrier(poly_ring k (:1)) /\ (!m. nf_pint k P (g m)) /\
        nf_pmult k P ((N + 1) * mu)
          (ring_sub k (nf_ec_tcoord k Q)
                      (poly_evaluate k g (\i:1. nf_ec_tcoord k R)))
        ==> nf_pmult k P ((N + 1) * mu)
             (ring_sub k
               (nf_ec_tcoord k (ec_add(k,ring_0 k,a,ring_0 k,b,c) R Q))
               (poly_evaluate k (ec_fmul_step k a b c N g)
                  (\i:1. nf_ec_tcoord k R)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`a:A`; `b:A`; `c:A`] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_add(k,ring_0 k,a,ring_0 k,b,c) R Q =
    ec_add(k,ring_0 k,a,ring_0 k,b,c) Q (R:(A#A)option)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EC_ADD_SYM THEN ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`;
                 `Q:(A#A)option`; `R:(A#A)option`; `mu:num`; `N:num`]
    EC_TCOORD_ADD_APPROX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `nf_ec_tcoord k (ec_add(k,ring_0 k,a,ring_0 k,b,c) Q R) IN
    ring_carrier (k:A ring)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NFF_TCOORD_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`a:A`; `b:A`; `c:A`] THEN
    MATCH_MP_TAC EC_CURVE_ADD THEN ASM_REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nf_pmult k P mu (nf_ec_tcoord k (R:(A#A)option)) /\
    nf_pmult k P mu (nf_ec_tcoord k (Q:(A#A)option))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SVA_FILT_TCOORD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `z = nf_ec_tcoord k (ec_add(k,ring_0 k,a,ring_0 k,b,c) Q
                         (R:(A#A)option))` THEN
  ABBREV_TAC `u = nf_ec_tcoord k (Q:(A#A)option)` THEN
  ABBREV_TAC `t = nf_ec_tcoord k (R:(A#A)option)` THEN
  SUBGOAL_THEN
   `nf_pint k P (t:A) /\ nf_pint k P (u:A) /\ t IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NF_PMULT_0] THEN
    REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC NF_PMULT_MONO THEN
      EXISTS_TAC `mu:num` THEN ASM_REWRITE_TAC[LE_0]) THEN
    ASM_SMT_TAC[NFF_PMULT_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `nf_pint k P (poly_evaluate k g (\i:1. (t:A)))` ASSUME_TAC
  THENL
   [MATCH_MP_TAC SVB_EVAL_PINT THEN EXISTS_TAC `(:1)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `q = poly_extend (k,poly_ring k (:1)) (poly_const k)
          (\i:num. if i = 0 then g else poly_var k one)
          (powser_trunc k N (ec_fgl (k:A ring) a b c))` THEN
  SUBGOAL_THEN
   `q IN ring_carrier(poly_ring (k:A ring) (:1)) /\ (!m. nf_pint k P (q m))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN REWRITE_TAC[POLY_EXTEND] THEN
    MP_TAC(ISPECL [`k:A ring`; `{x:A | nf_pint k P x}`; `a:A`; `b:A`;
                   `c:A`; `N:num`; `g:(1->num)->A`] PMP_COMPOSE_SUBRING) THEN
    ASM_SIMP_TAC[SVB_PINT_SUBRING; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_evaluate k q (\i:1. t) =
    ec_fgl_eval k a b c N (poly_evaluate k g (\i:1. t)) (t:A)`
  ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN MATCH_MP_TAC PMP_EVAL_COMPOSE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ec_fmul_step] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `q:(1->num)->A`; `N:num`;
                 `mu:num`; `t:A`] PMP_TRUNC_EVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `N:num`;
                 `(N + 1) * mu`; `u:A`; `poly_evaluate k g (\i:1. (t:A))`;
                 `t:A`] PMP_FGL_EVAL_LIPSCHITZ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!x y:A. ec_fgl_eval k a b c N x y IN ring_carrier k`
  ASSUME_TAC THENL [REWRITE_TAC[ec_fgl_eval; POLY_EVALUATE]; ALL_TAC] THEN
  MATCH_MP_TAC SVA_PMULT_TRANS THEN
  EXISTS_TAC `ec_fgl_eval k a b c N u (t:A)` THEN
  ASM_REWRITE_TAC[POLY_EVALUATE] THEN
  MATCH_MP_TAC SVA_PMULT_TRANS THEN
  EXISTS_TAC `ec_fgl_eval k a b c N (poly_evaluate k g (\i:1. t)) (t:A)` THEN
  ASM_REWRITE_TAC[POLY_EVALUATE]);;

let EC_FMUL_POLY_APPROX = prove
 (`!(k:A ring) P a b c N mu R n.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\ 1 <= mu /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) R /\ nf_ec_filt k P mu R
        ==> nf_pmult k P ((N + 1) * mu)
             (ring_sub k
               (nf_ec_tcoord k
                 (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) R n))
               (poly_evaluate k (ec_fmul_poly k a b c N n)
                  (\i:1. nf_ec_tcoord k R)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`a:A`; `b:A`; `c:A`] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                 `c:A`] EC_GROUP) THEN
  ASM_REWRITE_TAC[RING_0] THEN STRIP_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[group_pow; ec_fmul_poly] THENL
   [REWRITE_TAC[nf_ec_tcoord; POLY_EVALUATE_0] THEN
    SIMP_TAC[RING_SUB_REFL; RING_0; NF_PMULT_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `mu:num`; `a:A`; `b:A`; `c:A`;
                 `R:(A#A)option`; `n:num`] NFF_MUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC PMP_APPROX_STEP THEN
  ASM_REWRITE_TAC[PMP_FMUL_POLY_CARRIER] THEN GEN_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `{x:A | nf_pint k P x}`; `a:A`; `b:A`; `c:A`;
                 `N:num`; `n:num`; `m:1->num`] EC_FMUL_POLY_INTEGRAL) THEN
  ASM_SIMP_TAC[SVB_PINT_SUBRING; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The logarithm of the multiplication polynomials.                          *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Orders of univariate polynomials: products, powers, and substitution of   *)
(* series with zero constant term into polynomials with no low monomials.   *)
(* ------------------------------------------------------------------------- *)

let FLG_POLY_POWSER = prove
 (`!(k:A ring) (s:V->bool) p.
        p IN ring_carrier(poly_ring k s) ==> ring_powerseries k p`,
  MESON_TAC[SVA_POLY_RING_POLYNOMIAL; RING_POLYNOMIAL_IMP_POWERSERIES]);;

let FLG_ORDER_MUL = prove
 (`!(k:A ring) p q m n.
        p IN ring_carrier(poly_ring k (:1)) /\
        q IN ring_carrier(poly_ring k (:1)) /\
        (!i. i < m ==> coeff i p = ring_0 k) /\
        (!i. i < n ==> coeff i q = ring_0 k)
        ==> !i. i < m + n
                ==> coeff i (ring_mul (poly_ring k (:1)) p q) = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`; `q:(1->num)->A`;
                 `m:num`; `n:num`] SVW_COEFF_MUL_ORDER) THEN
  ASM_SIMP_TAC[POLY_IN_POWSER_RING] THEN
  REWRITE_TAC[POLY_RING_CLAUSES; POWSER_RING_CLAUSES]);;

let FLG_ORDER_PRODUCT = prove
 (`!(k:A ring) (f:K->(1->num)->A) (d:K->num) s.
        FINITE s /\
        (!i. i IN s ==> f i IN ring_carrier(poly_ring k (:1)) /\
                        !j. j < d i ==> coeff j (f i) = ring_0 k)
        ==> !j. j < nsum s d
                ==> coeff j (ring_product (poly_ring k (:1)) s f) =
                    ring_0 k`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  CONJ_TAC THENL [REWRITE_TAC[NSUM_CLAUSES; LT]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:K`; `s:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; NSUM_CLAUSES] THEN
  MATCH_MP_TAC FLG_ORDER_MUL THEN ASM_REWRITE_TAC[RING_PRODUCT] THEN
  USE_THEN "ih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let FLG_ORDER_POW = prove
 (`!(k:A ring) p n.
        p IN ring_carrier(poly_ring k (:1)) /\ coeff 0 p = ring_0 k
        ==> !j. j < n
                ==> coeff j (ring_pow (poly_ring k (:1)) p n) = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[COEFF_0]) THEN
  SUBGOAL_THEN `ring_powerseries k (p:(1->num)->A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FLG_POLY_POWSER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`; `n:num`;
                 `(\v:1. (j:num))`] SVC_POW_ORDER) THEN
  ASM_SIMP_TAC[MONOMIAL_DEG_UNIVARIATE] THEN
  REWRITE_TAC[POWSER_RING_CLAUSES; POLY_RING_CLAUSES; COEFF]);;

let FLG_EXTEND_ORDER = prove
 (`!(k:A ring) (p:(V->num)->A) s (x:V->(1->num)->A) N.
        p IN ring_carrier(poly_ring k s) /\
        (!m. ~(p m = ring_0 k) ==> N <= monomial_deg m) /\
        (!i. i IN s ==> x i IN ring_carrier(poly_ring k (:1)) /\
                        coeff 0 (x i) = ring_0 k)
        ==> !j. j < N
                ==> coeff j (poly_extend (k,poly_ring k (:1)) (poly_const k)
                                         x p) = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[poly_extend] THEN
  MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
   [`poly_ring (k:A ring) (:1)`; `\q:(1->num)->A. coeff j q = ring_0 k`]
   RING_SUM_CLOSED)) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[POLY_RING_CLAUSES; COEFF_POLY_0];
    SIMP_TAC[POLY_RING_CLAUSES; COEFF_POLY_ADD; RING_ADD_LZERO; RING_0];
    ALL_TAC] THEN
  X_GEN_TAC `m:V->num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(V->num)->A`; `s:V->bool`; `m:V->num`]
    SVV_POLY_MONOMIAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `j < 0 + monomial_deg(m:V->num)` MP_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `(j:num) < N /\ N <= d ==> j < 0 + d`) THEN
    ASM_SIMP_TAC[];
    SPEC_TAC(`j:num`,`j:num`)] THEN
  MATCH_MP_TAC FLG_ORDER_MUL THEN
  REWRITE_TAC[LT; RING_PRODUCT; POLY_CONST] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[POLY_MONOMIAL_IN_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[monomial_deg] THEN MATCH_MP_TAC FLG_ORDER_PRODUCT THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:V` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(x:V->(1->num)->A) i IN ring_carrier(poly_ring k (:1)) /\
    coeff 0 (x i) = ring_0 k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW; FLG_ORDER_POW]);;

(* ------------------------------------------------------------------------- *)
(* Composition with a polynomial commutes with substitution.                 *)
(* ------------------------------------------------------------------------- *)

let FLG_COMPOSE_SUM = prove
 (`!(r:A ring) (f:(1->num)->A) (g:(V->num)->A) s.
        f IN ring_carrier(poly_ring r (:1)) /\
        g IN ring_carrier(poly_ring r s) /\ g monomial_1 = ring_0 r
        ==> powser_compose r f g =
            ring_sum (poly_ring r s) (0..poly_deg r f)
              (\i. ring_mul (poly_ring r s) (poly_const r (coeff i f))
                            (ring_pow (poly_ring r s) g i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_powerseries r (g:(V->num)->A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FLG_POLY_POWSER]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_SUM o rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_MUL THEN
    ASM_SIMP_TAC[POLY_CONST; RING_POW; COEFF_IN_CARRIER_ALT;
                 RING_POLYNOMIAL];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[POLY_RING_CLAUSES] THEN
  ASM_SIMP_TAC[POWSER_MUL_CONST; COEFF_IN_CARRIER_ALT; RING_POLYNOMIAL;
               RING_POWERSERIES_POW] THEN
  REWRITE_TAC[poly_pow] THEN MATCH_MP_TAC SVC_COMPOSE_EXPAND THEN
  ASM_SIMP_TAC[COEFF_ABOVE_DEG; RING_POLYNOMIAL;
               RING_POLYNOMIAL_IMP_POWERSERIES]);;

let FLG_COMPOSE_EXTEND = prove
 (`!(k:A ring) (f:(1->num)->A) (g:(V->num)->A) s (x:V->(1->num)->A).
        f IN ring_carrier(poly_ring k (:1)) /\
        g IN ring_carrier(poly_ring k s) /\ g monomial_1 = ring_0 k /\
        (!i. i IN s ==> x i IN ring_carrier(poly_ring k (:1))) /\
        poly_extend (k,poly_ring k (:1)) (poly_const k) x g monomial_1 =
        ring_0 k
        ==> poly_extend (k,poly_ring k (:1)) (poly_const k) x
              (powser_compose k f g) =
            powser_compose k f
              (poly_extend (k,poly_ring k (:1)) (poly_const k) x g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `poly_ring (k:A ring) (:1)`; `s:V->bool`;
                 `poly_const k:A->(1->num)->A`; `x:V->(1->num)->A`]
    RING_HOMOMORPHISM_POLY_EXTEND) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN DISCH_TAC THEN
  ABBREV_TAC
   `ev = poly_extend (k,poly_ring k (:1)) (poly_const k)
                     (x:V->(1->num)->A)` THEN
  SUBGOAL_THEN `(ev:((V->num)->A)->(1->num)->A) g IN
                ring_carrier(poly_ring k (:1))` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[RING_HOMOMORPHISM; SUBSET;
                                FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:(1->num)->A`; `g:(V->num)->A`;
                 `s:V->bool`] FLG_COMPOSE_SUM) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:(1->num)->A`;
                 `(ev:((V->num)->A)->(1->num)->A) g`; `(:1)`]
    FLG_COMPOSE_SUM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
    (MATCH_MP RING_HOMOMORPHISM_SUM th) o lhand o snd)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    BETA_TAC THEN MATCH_MP_TAC RING_MUL THEN
    ASM_SIMP_TAC[POLY_CONST; RING_POW; COEFF_IN_CARRIER_ALT;
                 RING_POLYNOMIAL];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  SUBGOAL_THEN `coeff i (f:(1->num)->A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[COEFF_IN_CARRIER_ALT; RING_POLYNOMIAL]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
   ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                MATCH_MP RING_HOMOMORPHISM_POW th; POLY_CONST; RING_POW]) THEN
  EXPAND_TAC "ev" THEN
  MP_TAC(ISPECL [`k:A ring`; `poly_ring (k:A ring) (:1)`;
                 `poly_const k:A->(1->num)->A`; `x:V->(1->num)->A`;
                 `coeff i (f:(1->num)->A)`] POLY_EXTEND_CONST) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The multiplication polynomials are polynomials with zero constant term.   *)
(* ------------------------------------------------------------------------- *)

let FLG_LOW_DEG = prove
 (`!(k:A ring) (p:(V->num)->A) s.
        p IN ring_carrier(poly_ring k s) /\ p monomial_1 = ring_0 k
        ==> !m. ~(p m = ring_0 k) ==> 1 <= monomial_deg m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `m:V->num` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(V->num)->A`; `s:V->bool`; `m:V->num`]
    SVV_POLY_MONOMIAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN
  MP_TAC(ISPEC `m:V->num` MONOMIAL_DEG_EQ_0_ALT) THEN
  ASM_REWRITE_TAC[MONOMIAL] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[]);;

let FLG_COMPOSE_POLY = prove
 (`!(r:A ring) (f:(1->num)->A) (g:(V->num)->A) s.
        f IN ring_carrier(poly_ring r (:1)) /\
        g IN ring_carrier(poly_ring r s) /\ g monomial_1 = ring_0 r
        ==> powser_compose r f g IN ring_carrier(poly_ring r s)`,
  SIMP_TAC[FLG_COMPOSE_SUM; RING_SUM]);;

let FLG_TRUNC_PT = prove
 (`!(r:A ring) n (p:(V->num)->A) q m.
        powser_trunc r n p = powser_trunc r n q /\ monomial_deg m <= n
        ==> p m = q m`,
  REWRITE_TAC[SVC_TRUNC_EQ] THEN MESON_TAC[]);;

let FLG_SUBST_FACTS = prove
 (`!(k:A ring) (g:(1->num)->A) (i:num).
        g IN ring_carrier(poly_ring k (:1)) /\ coeff 0 g = ring_0 k
        ==> (if i = 0 then g else poly_var k one) IN
            ring_carrier(poly_ring k (:1)) /\
            coeff 0 (if i = 0 then g else poly_var k one) = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[POLY_VAR_UNIV; COEFF_POLY_VAR; ARITH_EQ]);;

let FLG_FGL_TRUNC = prove
 (`!(k:A ring) a b c N.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> powser_trunc k N (ec_fgl k a b c) IN
            ring_carrier(poly_ring k {0,1}) /\
            powser_trunc k N (ec_fgl k a b c) monomial_1 = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_FGL_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `N:num`; `ec_fgl k a b c:(num->num)->A`;
                   `{0,1}`] POWSER_TRUNC_IN_CARRIER) THEN
    ASM_SIMP_TAC[FINITE_INSERT; FINITE_EMPTY];
    ASM_SIMP_TAC[SVA_TRUNC_APPLY; MONOMIAL_DEG_1; LE_0; SVA_FGL_CONST]]);;

let FLG_TRUNC_POLY1 = prove
 (`!(k:A ring) N (q:(1->num)->A).
        q IN ring_carrier(poly_ring k (:1))
        ==> powser_trunc k N q IN ring_carrier(poly_ring k (:1)) /\
            coeff 0 (powser_trunc k N q) = coeff 0 q`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `N:num`; `q:(1->num)->A`; `(:1)`]
      POWSER_TRUNC_IN_CARRIER) THEN
    ASM_SIMP_TAC[POLY_IN_POWSER_RING; FINITE_1];
    REWRITE_TAC[SVC_COEFF_TRUNC; LE_0]]);;

let FLG_STEP_FACTS = prove
 (`!(k:A ring) a b c N g.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        g IN ring_carrier(poly_ring k (:1)) /\ coeff 0 g = ring_0 k
        ==> poly_extend (k,poly_ring k (:1)) (poly_const k)
              (\i:num. if i = 0 then g else poly_var k one)
              (powser_trunc k N (ec_fgl k a b c)) IN
            ring_carrier(poly_ring k (:1)) /\
            coeff 0 (poly_extend (k,poly_ring k (:1)) (poly_const k)
                      (\i:num. if i = 0 then g else poly_var k one)
                      (powser_trunc k N (ec_fgl k a b c))) = ring_0 k /\
            ec_fmul_step k a b c N g IN ring_carrier(poly_ring k (:1)) /\
            coeff 0 (ec_fmul_step k a b c N g) = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `N:num`]
    FLG_FGL_TRUNC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `poly_ring (k:A ring) (:1)`; `{0,1}`;
                 `poly_const k:A->(1->num)->A`;
                 `\i:num. if i = 0 then (g:(1->num)->A) else poly_var k one`]
    RING_HOMOMORPHISM_POLY_EXTEND) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; FLG_SUBST_FACTS] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(p /\ q) /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `poly_ring (k:A ring) {0,1}` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`k:A ring`; `powser_trunc k N (ec_fgl k a b c):(num->num)->A`;
        `{0,1}`;
        `\i:num. if i = 0 then (g:(1->num)->A) else poly_var k one`; `1`]
       FLG_EXTEND_ORDER) THEN
      ASM_SIMP_TAC[FLG_SUBST_FACTS] THEN ANTS_TAC THENL
       [MATCH_MP_TAC FLG_LOW_DEG THEN EXISTS_TAC `{0,1}` THEN
        ASM_REWRITE_TAC[ETA_AX];
        DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[ARITH_RULE `0 < 1`]]];
    STRIP_TAC THEN ASM_SIMP_TAC[ec_fmul_step; FLG_TRUNC_POLY1]]);;

let FLG_FMUL_POLY_BASIC = prove
 (`!(k:A ring) a b c N n.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> ec_fmul_poly k a b c N n IN ring_carrier(poly_ring k (:1)) /\
            coeff 0 (ec_fmul_poly k a b c N n) = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ec_fmul_poly] THENL
   [REWRITE_TAC[COEFF_POLY_0] THEN
    MP_TAC(ISPEC `poly_ring (k:A ring) (:1)` RING_0) THEN
    REWRITE_TAC[POLY_RING_CLAUSES];
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `N:num`;
                   `ec_fmul_poly k a b c N n:(1->num)->A`] FLG_STEP_FACTS) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Substituting (x0,x1) with zero constant terms into a truncated additive   *)
(* identity f(G) == f(T) + f(S).                                             *)
(* ------------------------------------------------------------------------- *)

let FLG_SUBST_ADD = prove
 (`!(k:A ring) (f:(1->num)->A) (G:(num->num)->A) (x:num->(1->num)->A) N.
        f IN ring_carrier(poly_ring k (:1)) /\
        G IN ring_carrier(poly_ring k {0,1}) /\ G monomial_1 = ring_0 k /\
        (!m. monomial_deg m <= N
             ==> powser_compose k f G m =
                 ring_add k (powser_compose k f (poly_var k 0) m)
                            (powser_compose k f (poly_var k 1) m)) /\
        (!i. i IN {0,1} ==> x i IN ring_carrier(poly_ring k (:1)) /\
                            coeff 0 (x i) = ring_0 k)
        ==> !m. monomial_deg m <= N
                ==> powser_compose k f
                      (poly_extend (k,poly_ring k (:1)) (poly_const k) x G) m =
                    ring_add k (powser_compose k f (x 0) m)
                               (powser_compose k f (x 1) m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `m:1->num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `poly_ring (k:A ring) (:1)`; `{0,1}`;
                 `poly_const k:A->(1->num)->A`; `x:num->(1->num)->A`]
    RING_HOMOMORPHISM_POLY_EXTEND) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(x:num->(1->num)->A) 0 IN ring_carrier(poly_ring k (:1)) /\
    coeff 0 (x 0) = ring_0 k /\
    x 1 IN ring_carrier(poly_ring k (:1)) /\ coeff 0 (x 1) = ring_0 k`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_var k 0 IN ring_carrier(poly_ring (k:A ring) {0,1}) /\
    poly_var k 1 IN ring_carrier(poly_ring (k:A ring) {0,1})`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[POLY_VAR; IN_INSERT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `poly_ring (k:A ring) (:1)`;
                 `poly_const k:A->(1->num)->A`; `x:num->(1->num)->A`; `0`]
    POLY_EXTEND_VAR) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN
  DISCH_THEN(LABEL_TAC "v0") THEN
  MP_TAC(ISPECL [`k:A ring`; `poly_ring (k:A ring) (:1)`;
                 `poly_const k:A->(1->num)->A`; `x:num->(1->num)->A`; `1`]
    POLY_EXTEND_VAR) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN
  DISCH_THEN(LABEL_TAC "v1") THEN
  ABBREV_TAC
   `ev = poly_extend (k,poly_ring k (:1)) (poly_const k)
                     (x:num->(1->num)->A)` THEN
  SUBGOAL_THEN
   `(ev:((num->num)->A)->(1->num)->A) G IN ring_carrier(poly_ring k (:1))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `poly_ring (k:A ring) {0,1}` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `coeff 0 ((ev:((num->num)->A)->(1->num)->A) G) = ring_0 k`
  ASSUME_TAC THENL
   [EXPAND_TAC "ev" THEN
    MP_TAC(ISPECL [`k:A ring`; `G:(num->num)->A`; `{0,1}`;
                   `x:num->(1->num)->A`; `1`] FLG_EXTEND_ORDER) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC FLG_LOW_DEG THEN EXISTS_TAC `{0,1}` THEN
      ASM_REWRITE_TAC[ETA_AX];
      DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[ARITH_RULE `0 < 1`]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `(ev:((num->num)->A)->(1->num)->A) G` COEFF_0) THEN
  MP_TAC(ISPEC `(x:num->(1->num)->A) 0` COEFF_0) THEN
  MP_TAC(ISPEC `(x:num->(1->num)->A) 1` COEFF_0) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(ASSUME_TAC o SYM)) THEN
  SUBGOAL_THEN
   `!h:(num->num)->A.
        h IN ring_carrier(poly_ring k {0,1}) /\ h monomial_1 = ring_0 k /\
        (ev:((num->num)->A)->(1->num)->A) h monomial_1 = ring_0 k
        ==> ev (powser_compose k f h) = powser_compose k f (ev h)`
  (LABEL_TAC "ce") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "ev" THEN
    MATCH_MP_TAC FLG_COMPOSE_EXTEND THEN EXISTS_TAC `{0,1}` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ev:((num->num)->A)->(1->num)->A) (powser_compose k f G) =
    powser_compose k f (ev G) /\
    ev (powser_compose k f (poly_var k 0)) =
    powser_compose k f ((x:num->(1->num)->A) 0) /\
    ev (powser_compose k f (poly_var k 1)) =
    powser_compose k f ((x:num->(1->num)->A) 1)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ALL_TAC;
      USE_THEN "v0" (fun th ->
        GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]);
      USE_THEN "v1" (fun th ->
        GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th])] THEN
    USE_THEN "ce" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[POLY_VAR_MONOMIAL_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `powser_compose k f (G:(num->num)->A) IN ring_carrier(poly_ring k {0,1}) /\
    powser_compose k f (poly_var k 0:(num->num)->A) IN
    ring_carrier(poly_ring k {0,1}) /\
    powser_compose k f (poly_var k 1:(num->num)->A) IN
    ring_carrier(poly_ring k {0,1})`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC FLG_COMPOSE_POLY THEN
    ASM_REWRITE_TAC[POLY_VAR_MONOMIAL_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `powser_compose k f ((ev:((num->num)->A)->(1->num)->A) G) IN
    ring_carrier(poly_ring k (:1)) /\
    powser_compose k f ((x:num->(1->num)->A) 0) IN
    ring_carrier(poly_ring k (:1)) /\
    powser_compose k f ((x:num->(1->num)->A) 1) IN
    ring_carrier(poly_ring k (:1))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC FLG_COMPOSE_POLY THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `C = powser_compose k f (G:(num->num)->A)` THEN
  ABBREV_TAC `C0 = powser_compose k f (poly_var k 0:(num->num)->A)` THEN
  ABBREV_TAC `C1 = powser_compose k f (poly_var k 1:(num->num)->A)` THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `ring_sub (poly_ring k {0,1}) C
      (ring_add (poly_ring k {0,1}) C0 C1):(num->num)->A`;
    `{0,1}`; `x:num->(1->num)->A`; `N + 1`] FLG_EXTEND_ORDER) THEN
  ASM_SIMP_TAC[RING_SUB; RING_ADD] THEN ANTS_TAC THENL
   [X_GEN_TAC `m':num->num` THEN
    REWRITE_TAC[POLY_RING_CLAUSES; poly_sub; poly_add] THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[ARITH_RULE `~(N + 1 <= d) <=> (d:num) <= N`] THEN
    DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC RING_SUB_REFL THEN MATCH_MP_TAC RING_ADD THEN
    CONJ_TAC THEN MATCH_MP_TAC POLY_MONOMIAL_IN_CARRIER THEN
    EXISTS_TAC `{0,1}` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `(m:1->num) one`) THEN
  REWRITE_TAC[GSYM SVL_FUN_COEFF] THEN
  SUBGOAL_THEN `(m:1->num) one < N + 1` (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `monomial_deg(m:1->num) <= N` THEN
    REWRITE_TAC[MONOMIAL_DEG_ONE] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
   ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                MATCH_MP RING_HOMOMORPHISM_ADD th; RING_ADD]) THEN
  REWRITE_TAC[POLY_RING_CLAUSES; poly_sub; poly_add] THEN
  SUBGOAL_THEN
   `powser_compose k f ((ev:((num->num)->A)->(1->num)->A) G) m IN
    ring_carrier k /\
    powser_compose k f ((x:num->(1->num)->A) 0) m IN ring_carrier k /\
    powser_compose k f ((x:num->(1->num)->A) 1) m IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC POLY_MONOMIAL_IN_CARRIER THEN
    EXISTS_TAC `(:1)` THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_ADD]]);;

(* ------------------------------------------------------------------------- *)
(* One step: l(P_(n+1)) == l(P_n) + l mod T^(N+1), and the target.           *)
(* ------------------------------------------------------------------------- *)

let FLG_COMPOSE_TRUNC_PT = prove
 (`!(r:A ring) N (f:(1->num)->A) (h:(V->num)->A) m.
        ring_powerseries r h /\ monomial_deg m <= N
        ==> powser_compose r f (powser_trunc r N h) m =
            powser_compose r (powser_trunc r N f) h m`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FLG_TRUNC_PT THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `N:num`] THEN
  ASM_REWRITE_TAC[ETA_AX] THEN
  TRANS_TAC EQ_TRANS `powser_trunc r N (powser_compose r f h):(V->num)->A`
  THEN CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SVC_COMPOSE_TRUNC_G THEN
    ASM_REWRITE_TAC[];
    MATCH_ACCEPT_TAC SVC_COMPOSE_TRUNC_F]);;

let FLG_STEP_CORE = prove
 (`!(k:A ring) a b c N g m.
        field k /\ ring_char k = 0 /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        g IN ring_carrier(poly_ring k (:1)) /\ coeff 0 g = ring_0 k /\
        monomial_deg m <= N
        ==> powser_compose k (ec_flog k a b c) (ec_fmul_step k a b c N g) m =
            ring_add k (powser_compose k (ec_flog k a b c) g m)
                       (ec_flog k a b c m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_FLOG_BASIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `N:num`]
    FLG_FGL_TRUNC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `N:num`;
                 `g:(1->num)->A`] FLG_STEP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `powser_trunc k N (ec_flog k a b c) IN
    ring_carrier(poly_ring (k:A ring) (:1))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `N:num`; `ec_flog k a b c:(1->num)->A`;
                   `(:1)`] POWSER_TRUNC_IN_CARRIER) THEN
    ASM_SIMP_TAC[FINITE_1];
    ALL_TAC] THEN
  REWRITE_TAC[ec_fmul_step] THEN
  ABBREV_TAC
   `E = poly_extend (k,poly_ring k (:1)) (poly_const k)
         (\i:num. if i = 0 then (g:(1->num)->A) else poly_var k one)
         (powser_trunc k N (ec_fgl k a b c))` THEN
  SUBGOAL_THEN `ring_powerseries k (E:(1->num)->A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FLG_POLY_POWSER]; ALL_TAC] THEN
  ASM_SIMP_TAC[FLG_COMPOSE_TRUNC_PT] THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `powser_trunc k N (ec_flog k a b c):(1->num)->A`;
                 `powser_trunc k N (ec_fgl k a b c):(num->num)->A`;
                 `\i:num. if i = 0 then (g:(1->num)->A) else poly_var k one`;
                 `N:num`] FLG_SUBST_ADD) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC SVA_FLOG_FGL_TRUNC THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[FLG_SUBST_FACTS]];
    DISCH_THEN(MP_TAC o SPEC `m:1->num`) THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN SUBST1_TAC] THEN
  BINOP_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FLG_TRUNC_PT THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `N:num`] THEN
    ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_ACCEPT_TAC SVC_COMPOSE_TRUNC_F;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `powser_trunc k N (ec_flog k a b c):(1->num)->A`; `one`]
    SVF_COMPOSE_VAR) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[FLG_POLY_POWSER]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[FORALL_ONE_THM] THEN
  REWRITE_TAC[GSYM SVL_FUN_COEFF] THEN ASM_SIMP_TAC[SVA_TRUNC_APPLY]);;

let EC_FMUL_POLY_FLOG = prove
 (`!(k:A ring) a b c N n.
        field k /\ ring_char k = 0 /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> powser_trunc k N
             (powser_compose k (ec_flog k a b c) (ec_fmul_poly k a b c N n)) =
            powser_trunc k N
             (\m:1->num. ring_mul k (ring_of_num k n) (ec_flog k a b c m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_FLOG_BASIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!m. ec_flog k a b c m IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[POWSER_MONOMIAL_IN_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[SVC_TRUNC_EQ] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[ec_fmul_poly] THEN ASM_SIMP_TAC[SVL_COMPOSE_ZERO] THEN
    ASM_SIMP_TAC[POLY_0; ring_of_num; RING_MUL_LZERO];
    ALL_TAC] THEN
  X_GEN_TAC `m:1->num` THEN DISCH_TAC THEN REWRITE_TAC[ec_fmul_poly] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `N:num`; `n:num`]
    FLG_FMUL_POLY_BASIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `N:num`;
                 `ec_fmul_poly k a b c N n:(1->num)->A`; `m:1->num`]
    FLG_STEP_CORE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[ring_of_num] THEN
  ASM_SIMP_TAC[RING_ADD_RDISTRIB; RING_OF_NUM; RING_1; RING_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* Coefficient congruences of the multiplication-by-p polynomial.            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Coefficients of powers of a univariate power series.                      *)
(* ------------------------------------------------------------------------- *)

let COF_COEFF_POW_0 = prove
 (`!(k:A ring) (g:(1->num)->A) j.
        coeff j (ring_pow (powser_ring k (:1)) g 0) =
        if j = 0 then ring_1 k else ring_0 k`,
  REWRITE_TAC[ring_pow; CONJUNCT2 POWSER_RING; COEFF_POLY_1]);;

let COF_COEFF_POW_SUC = prove
 (`!(k:A ring) (g:(1->num)->A) n j.
        coeff j (ring_pow (powser_ring k (:1)) g (SUC n)) =
        ring_sum k (0..j)
         (\a. ring_mul k (coeff a g)
                (coeff (j - a) (ring_pow (powser_ring k (:1)) g n)))`,
  REWRITE_TAC[ring_pow; CONJUNCT2 POWSER_RING; COEFF_POLY_MUL]);;

(* ------------------------------------------------------------------------- *)
(* For a graded family lev m ("multiples of level m", as q^m S) and g with   *)
(* zero constant term, all coefficients of level 0 and those of degree       *)
(* 1 <= i < min(p,J) of level 1: [T^j] g^n has level n for j < min(p,J),     *)
(* and [T^j] g^(n+1) has level n for j <= J, j < 2p (a product has at most   *)
(* one factor of degree >= p, and at most one of degree J).                  *)
(* ------------------------------------------------------------------------- *)

let COF_POW_COEFF_GRADED = prove
 (`!(k:A ring) (lev:num->A->bool) p J (g:(1->num)->A).
        (!m. lev m (ring_0 k)) /\ lev 0 (ring_1 k) /\
        (!m x y. lev m x /\ lev m y ==> lev m (ring_add k x y)) /\
        (!m n x y. lev m x /\ lev n y ==> lev (m + n) (ring_mul k x y)) /\
        coeff 0 g = ring_0 k /\ (!i. lev 0 (coeff i g)) /\
        (!i. 1 <= i /\ i < p /\ i < J ==> lev 1 (coeff i g))
        ==> (!n j. j < p /\ j < J
                   ==> lev n (coeff j (ring_pow (powser_ring k (:1)) g n))) /\
            (!n j. j <= J /\ j < 2 * p
                   ==> lev n (coeff j (ring_pow (powser_ring k (:1)) g
                                                (SUC n))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "z") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "o") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "add") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mul") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "g0") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gS") (LABEL_TAC "gq")) THEN
  SUBGOAL_THEN
   `(!n x y. lev 0 x /\ lev n y ==> lev n (ring_mul (k:A ring) x y)) /\
    (!n x y. lev 1 x /\ lev n y ==> lev (SUC n) (ring_mul (k:A ring) x y))`
  (CONJUNCTS_THEN2 (LABEL_TAC "mul0") (LABEL_TAC "mul1")) THENL
   [CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
     [USE_THEN "mul" (MP_TAC o SPECL [`0`; `n:num`; `x:A`; `y:A`]) THEN
      REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      USE_THEN "mul" (MP_TAC o SPECL [`1`; `n:num`; `x:A`; `y:A`]) THEN
      REWRITE_TAC[ARITH_RULE `1 + n = SUC n`] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m n j. lev (m:num) (ring_mul k (coeff 0 g)
                     (coeff j (ring_pow (powser_ring k (:1))
                                 (g:(1->num)->A) n)))`
  (LABEL_TAC "zt") THENL
   [REPEAT GEN_TAC THEN USE_THEN "g0" SUBST1_TAC THEN
    REWRITE_TAC[COEFF] THEN SIMP_TAC[RING_MUL_LZERO; SVC_POW_IN_CARRIER] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. lev 0 (coeff j (ring_pow (powser_ring k (:1)) (g:(1->num)->A) 0))`
  (LABEL_TAC "pow0") THENL
   [GEN_TAC THEN REWRITE_TAC[COF_COEFF_POW_0] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n j. j < p /\ j < J
          ==> lev n (coeff j (ring_pow (powser_ring k (:1))
                                (g:(1->num)->A) n))`
  (LABEL_TAC "i") THENL
   [INDUCT_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(LABEL_TAC "ih") THEN REPEAT STRIP_TAC THEN
    ONCE_REWRITE_TAC[COF_COEFF_POW_SUC] THEN
    MATCH_MP_TAC RING_SUM_CLOSED THEN REWRITE_TAC[IN_NUMSEG] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "add" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `a:num` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(a:num) = 0` THENL
     [FIRST_X_ASSUM SUBST1_TAC THEN USE_THEN "zt" MATCH_ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "mul1" MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "gq" MATCH_MP_TAC THEN ASM_ARITH_TAC;
      USE_THEN "ih" MATCH_MP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[COF_COEFF_POW_SUC] THEN
    MATCH_MP_TAC RING_SUM_CLOSED THEN REWRITE_TAC[IN_NUMSEG] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "add" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `a:num` THEN STRIP_TAC THEN
    USE_THEN "mul0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "ih") THEN REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[COF_COEFF_POW_SUC] THEN
  MATCH_MP_TAC RING_SUM_CLOSED THEN REWRITE_TAC[IN_NUMSEG] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "add" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `a:num` THEN STRIP_TAC THEN
  ASM_CASES_TAC `(a:num) = 0` THENL
   [FIRST_X_ASSUM SUBST1_TAC THEN USE_THEN "zt" MATCH_ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `(a:num) < p /\ (a:num) < J` THENL
   [USE_THEN "mul1" MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "gq" MATCH_MP_TAC THEN ASM_ARITH_TAC;
      USE_THEN "ih" MATCH_MP_TAC THEN ASM_ARITH_TAC];
    USE_THEN "mul0" MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      USE_THEN "i" MATCH_MP_TAC THEN ASM_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The instance lev m = q^m S for a subring S and q in S.                    *)
(* ------------------------------------------------------------------------- *)

let COF_POW_COEFF = prove
 (`!(k:A ring) S q p J (g:(1->num)->A).
        S subring_of k /\ q IN S /\
        coeff 0 g = ring_0 k /\ (!i. coeff i g IN S) /\
        (!i. 1 <= i /\ i < p /\ i < J
             ==> ?s. s IN S /\ coeff i g = ring_mul k q s)
        ==> !n j. j <= J /\ j < 2 * p
                  ==> ?s. s IN S /\
                          coeff j (ring_pow (powser_ring k (:1)) g (SUC n)) =
                          ring_mul k (ring_pow k q n) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\m x. ?s. s IN S /\ x = ring_mul (k:A ring) (ring_pow k q m) s`;
    `p:num`; `J:num`; `g:(1->num)->A`] COF_POW_COEFF_GRADED) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
  SUBGOAL_THEN `(q:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. coeff i (g:(1->num)->A) IN ring_carrier k`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN EXISTS_TAC `ring_0 k:A` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW];
    EXISTS_TAC `ring_1 k:A` THEN
    ASM_SIMP_TAC[RING_POW_0; RING_MUL_LID; RING_1];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `s1:A` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `s2:A` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(s1:A) IN ring_carrier k /\ (s2:A) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `ring_add k s1 s2:A` THEN
    ASM_SIMP_TAC[RING_ADD_LDISTRIB; RING_POW];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `s1:A` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `s2:A` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(s1:A) IN ring_carrier k /\ (s2:A) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `ring_mul k s1 s2:A` THEN
    ASM_SIMP_TAC[RING_POW_ADD] THEN
    MP_TAC(ISPECL [`k:A ring`; `q:A`; `m:num`] RING_POW) THEN
    MP_TAC(ISPECL [`k:A ring`; `q:A`; `n:num`] RING_POW) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(s1:A) IN ring_carrier k` THEN
    UNDISCH_TAC `(s2:A) IN ring_carrier k` THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN
    SPEC_TAC(`ring_pow k (q:A) m`,`u:A`) THEN
    SPEC_TAC(`ring_pow k (q:A) n`,`v:A`) THEN
    REPEAT STRIP_TAC THEN RING_TAC;
    ASM_REWRITE_TAC[];
    GEN_TAC THEN EXISTS_TAC `coeff i (g:(1->num)->A)` THEN
    ASM_SIMP_TAC[RING_POW_0; RING_MUL_LID];
    ASM_SIMP_TAC[RING_POW_1]]);;

(* ------------------------------------------------------------------------- *)
(* The truncated multiplication polynomials are polynomials with zero        *)
(* constant term.                                                            *)
(* ------------------------------------------------------------------------- *)

let COF_FMUL_POLY_CONST = prove
 (`!(k:A ring) a b c N n.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> coeff 0 (ec_fmul_poly k a b c N n) = ring_0 k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[COEFF_0] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[ec_fmul_poly; POLY_0]; ALL_TAC] THEN
  REWRITE_TAC[ec_fmul_poly; ec_fmul_step] THEN
  SIMP_TAC[SVA_TRUNC_APPLY; MONOMIAL_DEG_1; LE_0] THEN
  ABBREV_TAC `fg = powser_trunc k N (ec_fgl (k:A ring) a b c)` THEN
  SUBGOAL_THEN `fg IN ring_carrier(poly_ring (k:A ring) (:num))`
  ASSUME_TAC THENL
   [EXPAND_TAC "fg" THEN MATCH_MP_TAC SVB_TRUNC_POLY01 THEN
    ASM_SIMP_TAC[EC_FGL_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `(fg:(num->num)->A) monomial_1 = ring_0 k` ASSUME_TAC THENL
   [EXPAND_TAC "fg" THEN
    ASM_SIMP_TAC[SVA_TRUNC_APPLY; MONOMIAL_DEG_1; LE_0; SVA_FGL_CONST];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `poly_ring (k:A ring) (:1)`; `k:A ring`;
    `poly_const (k:A ring):A->(1->num)->A`; `(:num)`;
    `\i:num. if i = 0 then ec_fmul_poly (k:A ring) a b c N n
             else poly_var k one`;
    `\p:(1->num)->A. p monomial_1`; `fg:(num->num)->A`]
   POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST; RING_HOMOMORPHISM_MONOMIAL_1] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN
    GEN_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[PMP_FMUL_POLY_CARRIER; POLY_VAR; IN_UNIV];
    DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
  TRANS_TAC EQ_TRANS
   `poly_extend (k,k) I (\x:num. ring_0 k) (fg:(num->num)->A)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC POLY_EXTEND_EQ THEN EXISTS_TAC `(:num)` THEN
    ASM_REWRITE_TAC[o_THM; IN_UNIV; I_THM; poly_const] THEN
    MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `0`; `one`] COEFF_POLY_VAR) THEN
      REWRITE_TAC[COEFF_0; ARITH_EQ];
      SIMP_TAC[RING_0]];
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `(:num)`; `I:A->A`;
                   `fg:(num->num)->A`] POLY_EXTEND_AT_0) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_I; I_THM]]);;

(* ------------------------------------------------------------------------- *)
(* The coefficient form of l(P_n(T)) == n l(T) mod T^(N+1).                  *)
(* ------------------------------------------------------------------------- *)

let COF_FLOG_REL = prove
 (`!(k:A ring) a b c N n j.
        field k /\ ring_char k = 0 /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        j <= N
        ==> ring_sum k (0..j)
             (\i. ring_mul k (coeff i (ec_flog k a b c))
                    (coeff j (ring_pow (powser_ring k (:1))
                                (ec_fmul_poly k a b c N n) i))) =
            ring_mul k (ring_of_num k n) (coeff j (ec_flog k a b c))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `N:num`; `n:num`]
    EC_FMUL_POLY_FLOG) THEN
  ASM_REWRITE_TAC[SVC_TRUNC_EQ] THEN
  DISCH_THEN(MP_TAC o SPEC `\v:1. (j:num)`) THEN
  ASM_REWRITE_TAC[MONOMIAL_DEG_UNIVARIATE; powser_compose] THEN
  REWRITE_TAC[GSYM COEFF]);;

(* ------------------------------------------------------------------------- *)
(* Small facts: units 1/n at P, ring identities, sums of multiples of q,     *)
(* splitting off the first two terms of a sum.                               *)
(* ------------------------------------------------------------------------- *)

let COF_PINT_INV_NUM = prove
 (`!k:A ring P n.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ~(ring_char(nf_residue_field k P) divides n)
        ==> nf_pint k P (ring_inv k (ring_of_num k n))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_CHAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_num k n:A`]
    NF_PINT_UNIT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[GSYM NF_PMULT_0; NF_PMULT_NUM]; SIMP_TAC[]]);;

let COF_RING_SHIFT = prove
 (`!(k:A ring) x q u s.
        x IN ring_carrier k /\ q IN ring_carrier k /\
        u IN ring_carrier k /\ s IN ring_carrier k
        ==> ring_mul k x (ring_mul k (ring_mul k q u) s) =
            ring_mul k q (ring_mul k x (ring_mul k u s))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let COF_RING_CANCEL = prove
 (`!(k:A ring) w iq q u s.
        w IN ring_carrier k /\ iq IN ring_carrier k /\
        q IN ring_carrier k /\ u IN ring_carrier k /\ s IN ring_carrier k /\
        ring_mul k q iq = ring_1 k
        ==> ring_mul k (ring_mul k w iq)
             (ring_mul k (ring_mul k q (ring_mul k q u)) s) =
            ring_mul k q (ring_mul k w (ring_mul k u s))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let COF_RING_SOLVE = prove
 (`!(k:A ring) x y z q l t.
        x IN ring_carrier k /\ q IN ring_carrier k /\
        l IN ring_carrier k /\ t IN ring_carrier k /\
        ring_add k z (ring_add k x y) = ring_mul k q l /\
        y = ring_mul k q t /\ z = ring_0 k
        ==> x = ring_add k (ring_mul k q l) (ring_mul k q (ring_neg k t))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN RING_TAC);;

let COF_SUM_MULT = prove
 (`!(k:A ring) S q (f:K->A) s.
        S subring_of k /\ q IN ring_carrier k /\
        (!i. i IN s ==> ?t. t IN S /\ f i = ring_mul k q t)
        ==> ?t. t IN S /\ ring_sum k s f = ring_mul k q t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `\x. ?t. t IN S /\ x = ring_mul (k:A ring) q t`;
    `f:K->A`; `s:K->bool`] RING_SUM_CLOSED) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
  CONJ_TAC THENL
   [EXISTS_TAC `ring_0 k:A` THEN ASM_SIMP_TAC[RING_MUL_RZERO];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `t1:A` STRIP_ASSUME_TAC)
                      (X_CHOOSE_THEN `t2:A` STRIP_ASSUME_TAC)))) THEN
    EXISTS_TAC `ring_add k t1 t2:A` THEN
    SUBGOAL_THEN `(t1:A) IN ring_carrier k /\ (t2:A) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_ADD_LDISTRIB]]);;

let COF_RING_SUM_SPLIT2 = prove
 (`!(k:A ring) f j.
        2 <= j /\ (!i. f i IN ring_carrier k)
        ==> ring_sum k (0..j) f =
            ring_add k (f 0) (ring_add k (f 1) (ring_sum k (2..j) f))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `f:num->A`; `0`; `j:num`]
    RING_SUM_CLAUSES_LEFT) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:num->A`; `1`; `j:num`]
    RING_SUM_CLAUSES_LEFT) THEN
  ASM_REWRITE_TAC[LE_0; ADD_CLAUSES; ARITH_RULE `1 + 1 = (2:num)`] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* One term of l(P_p) at degree j < 2p: (w/n) p^(n-1) s is p times a         *)
(* P-integral element for 2 <= n < 2p (n = p is the only multiple of p).     *)
(* ------------------------------------------------------------------------- *)

let COF_TERM = prove
 (`!(k:A ring) P p n w s.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ring_char(nf_residue_field k P) = p /\
        ~(p = 2) /\ 2 <= n /\ n < 2 * p /\ nf_pint k P w /\ nf_pint k P s
        ==> ?t. nf_pint k P t /\
                ring_mul k (ring_div k w (ring_of_num k n))
                  (ring_mul k (ring_pow k (ring_of_num k p) (n - 1)) s) =
                ring_mul k (ring_of_num k p) t`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SVA_NUMBER_FIELD_CHAR) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_CHAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `3 <= (p:num)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier k /\ (s:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[nf_pint]; ALL_TAC] THEN
  ASM_CASES_TAC `(p:num) divides n` THENL
   [SUBGOAL_THEN `n:num = p` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC SSB_DIVIDES_SMALL THEN EXISTS_TAC `n:num` THEN
      ASM_REWRITE_TAC[LE_REFL] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    EXISTS_TAC
     `ring_mul k w (ring_mul k (ring_pow k (ring_of_num k p) (p - 3)) s):A`
    THEN CONJ_TAC THENL [NFR_PINT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `p - 1 = SUC(SUC(p - 3))` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[ring_pow; ring_div]] THEN
    MATCH_MP_TAC COF_RING_CANCEL THEN
    ASM_SIMP_TAC[RING_INV; RING_POW; RING_OF_NUM] THEN
    MATCH_MP_TAC FIELD_MUL_RINV THEN
    ASM_REWRITE_TAC[RING_OF_NUM; RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `n:num`] COF_PINT_INV_NUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  EXISTS_TAC
   `ring_mul k (ring_div k w (ring_of_num k n))
      (ring_mul k (ring_pow k (ring_of_num k p) (n - 2)) s):A` THEN
  CONJ_TAC THENL [REWRITE_TAC[ring_div] THEN NFR_PINT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `n - 1 = SUC(n - 2)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[ring_pow]] THEN
  MATCH_MP_TAC COF_RING_SHIFT THEN
  ASM_SIMP_TAC[RING_DIV; RING_POW; RING_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* The induction step on the degree j, 2 <= j < 2p: if g has P-integral      *)
(* coefficients and zero constant term, its coefficients of degree           *)
(* 1 <= i < min(p,j) are in pO, and g satisfies the degree-j relation of     *)
(* l(g) == p l, then [T^j] g - p l_j is in pO.                               *)
(* ------------------------------------------------------------------------- *)

let COF_FLOG_STEP = prove
 (`!(k:A ring) P a b c p j (g:(1->num)->A).
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ring_char(nf_residue_field k P) = p /\
        ~(p = 2) /\ nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        2 <= j /\ j < 2 * p /\
        g IN ring_carrier(powser_ring k (:1)) /\ coeff 0 g = ring_0 k /\
        (!i. nf_pint k P (coeff i g)) /\
        ring_sum k (0..j)
         (\i. ring_mul k (coeff i (ec_flog k a b c))
                (coeff j (ring_pow (powser_ring k (:1)) g i))) =
        ring_mul k (ring_of_num k p) (coeff j (ec_flog k a b c)) /\
        (!i. 1 <= i /\ i < p /\ i < j
             ==> ?s. nf_pint k P s /\
                     coeff i g = ring_mul k (ring_of_num k p) s)
        ==> ?s. nf_pint k P s /\
                coeff j g =
                ring_add k
                 (ring_mul k (ring_of_num k p) (coeff j (ec_flog k a b c)))
                 (ring_mul k (ring_of_num k p) s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SVA_NUMBER_FIELD_CHAR) THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\ (b:A) IN ring_carrier k /\
    (c:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[nf_pint]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] SVB_PINT_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `nf_pint k P (ring_of_num k p:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM NF_PMULT_0; NF_PMULT_NUM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_FLOG_BASIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))))) THEN
  SUBGOAL_THEN `!i. nf_pint k P (coeff i (ec_fdiff (k:A ring) a b c))`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[COEFF] THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `{x:A | nf_pint k P x}`;
                   `\v:1. (i:num)`] EC_FDIFF_INTEGRAL) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `{x:A | nf_pint k P x}`; `ring_of_num k p:A`;
                 `p:num`; `j:num`; `g:(1->num)->A`] COF_POW_COEFF) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(LABEL_TAC "pw") THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\i. ring_mul k (coeff i (ec_flog (k:A ring) a b c))
           (coeff j (ring_pow (powser_ring k (:1)) (g:(1->num)->A) i))`;
    `j:num`] COF_RING_SUM_SPLIT2) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN MATCH_MP_TAC RING_MUL THEN
    ASM_SIMP_TAC[SVW_COEFF_IN_CARRIER] THEN
    REWRITE_TAC[COEFF; SVC_POW_IN_CARRIER];
    DISCH_THEN SUBST_ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `{x:A | nf_pint k P x}`; `ring_of_num k p:A`;
    `\i. ring_mul k (coeff i (ec_flog (k:A ring) a b c))
           (coeff j (ring_pow (powser_ring k (:1)) (g:(1->num)->A) i))`;
    `2..j`] COF_SUM_MULT) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM; IN_NUMSEG] THEN ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    USE_THEN "pw" (MP_TAC o SPECL [`(i:num) - 1`; `j:num`]) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `SUC(i - 1) = i` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[SVL_FLOG_COEFF] THEN
    COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC COF_TERM THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `ring_mul k (coeff 1 (ec_flog k a b c))
      (coeff j (ring_pow (powser_ring k (:1)) (g:(1->num)->A) 1)) =
    coeff j g`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [ASM_SIMP_TAC[RING_POW_1; RING_MUL_LID; SVW_COEFF_IN_CARRIER];
    ALL_TAC] THEN
  EXISTS_TAC `ring_neg k t:A` THEN CONJ_TAC THENL
   [NFR_PINT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC COF_RING_SOLVE THEN
  EXISTS_TAC
   `ring_sum k (2..j)
     (\i. ring_mul k (coeff i (ec_flog (k:A ring) a b c))
            (coeff j (ring_pow (powser_ring k (:1)) (g:(1->num)->A) i)))` THEN
  EXISTS_TAC
   `ring_mul k (coeff 0 (ec_flog (k:A ring) a b c))
     (coeff j (ring_pow (powser_ring k (:1)) (g:(1->num)->A) 0))` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[SVW_COEFF_IN_CARRIER];
    REWRITE_TAC[RING_OF_NUM];
    ASM_SIMP_TAC[SVW_COEFF_IN_CARRIER];
    UNDISCH_TAC `nf_pint k P (t:A)` THEN SIMP_TAC[nf_pint];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_LZERO THEN
    REWRITE_TAC[COEFF; SVC_POW_IN_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* The coefficient congruences for any g satisfying the relations of         *)
(* l(g) == p l in degrees j < 2p, then for P_p.                              *)
(* ------------------------------------------------------------------------- *)

let COF_RING_SUM_01 = prove
 (`!(k:A ring) f.
        f 0 IN ring_carrier k /\ f 1 IN ring_carrier k
        ==> ring_sum k (0..1) f = ring_add k (f 0) (f 1)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `1 = SUC 0`; RING_SUM_CLAUSES_NUMSEG] THEN
  ASM_REWRITE_TAC[LE_0; GSYM(ARITH_RULE `1 = SUC 0`)]);;

let COF_RING_SUB_CANCEL = prove
 (`!(k:A ring) q iq w s.
        q IN ring_carrier k /\ iq IN ring_carrier k /\
        w IN ring_carrier k /\ s IN ring_carrier k /\
        ring_mul k q iq = ring_1 k
        ==> ring_sub k
             (ring_add k (ring_mul k q (ring_mul k w iq)) (ring_mul k q s))
             w =
            ring_mul k q s`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let COF_PRIME_COEFFS_ABS = prove
 (`!(k:A ring) P a b c p (g:(1->num)->A).
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ring_char(nf_residue_field k P) = p /\
        ~(p = 2) /\ nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        g IN ring_carrier(powser_ring k (:1)) /\ coeff 0 g = ring_0 k /\
        (!i. nf_pint k P (coeff i g)) /\
        (!j. j < 2 * p
             ==> ring_sum k (0..j)
                  (\i. ring_mul k (coeff i (ec_flog k a b c))
                         (coeff j (ring_pow (powser_ring k (:1)) g i))) =
                 ring_mul k (ring_of_num k p) (coeff j (ec_flog k a b c)))
        ==> coeff 1 g = ring_of_num k p /\
            (!j. 2 <= j /\ j < 2 * p /\ ~(p divides j)
                 ==> nf_pint k P (ring_div k (coeff j g) (ring_of_num k p))) /\
            nf_pint k P
             (ring_div k (ring_sub k (coeff p g)
                                     (coeff (p - 1) (ec_fdiff k a b c)))
                         (ring_of_num k p))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast ths) THEN LABEL_TAC "rel" (last ths)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SVA_NUMBER_FIELD_CHAR) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_CHAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `3 <= (p:num)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\ (b:A) IN ring_carrier k /\
    (c:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[nf_pint]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_FLOG_BASIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))))) THEN
  SUBGOAL_THEN `~(ring_of_num k p = ring_0 (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_RING_OF_NUM_EQ_0] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_of_num k p)
     (ring_inv k (ring_of_num k p)) = ring_1 (k:A ring)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!j. coeff j (g:(1->num)->A) IN ring_carrier k) /\
    (!j. coeff j (ec_flog (k:A ring) a b c) IN ring_carrier k) /\
    (!n j. coeff j (ring_pow (powser_ring k (:1)) (g:(1->num)->A) n) IN
           ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SVW_COEFF_IN_CARRIER] THEN
    REWRITE_TAC[COEFF; SVC_POW_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `coeff 1 g = ring_of_num k p:A` ASSUME_TAC THENL
   [USE_THEN "rel" (MP_TAC o SPEC `1`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `\i. ring_mul k (coeff i (ec_flog (k:A ring) a b c))
             (coeff 1 (ring_pow (powser_ring k (:1)) (g:(1->num)->A) i))`]
     COF_RING_SUM_01) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RING_POW_1; RING_MUL_LZERO; RING_MUL_LID; RING_ADD_LZERO;
                 RING_MUL_RID; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!J. J <= 2 * p
        ==> !i. 1 <= i /\ i < J /\ ~(p divides i)
                ==> ?s. nf_pint k P s /\
                        coeff i g = ring_mul k (ring_of_num k p) (s:A)`
  (LABEL_TAC "q") THENL
   [INDUCT_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(LABEL_TAC "ih") THEN DISCH_TAC THEN
    REMOVE_THEN "ih" MP_TAC THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(LABEL_TAC "ih")] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(i:num) < J` THENL
     [USE_THEN "ih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `i:num = J` SUBST_ALL_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `(J:num) = 1` THENL
     [EXISTS_TAC `ring_1 k:A` THEN CONJ_TAC THENL
       [NFR_PINT_TAC; ASM_SIMP_TAC[RING_MUL_RID; RING_OF_NUM]];
      ALL_TAC] THEN
    USE_THEN "rel" (MP_TAC o SPEC `J:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN
     `!i. 1 <= i /\ i < p /\ i < J
          ==> ?s. nf_pint k P s /\
                  coeff i g = ring_mul k (ring_of_num k p) (s:A)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "ih" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `p:num`;
                   `J:num`; `g:(1->num)->A`] COF_FLOG_STEP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `J:num`] COF_PINT_INV_NUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `nf_pint k P (coeff J (ec_flog (k:A ring) a b c))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[SVL_FLOG_COEFF; ring_div] THEN
      COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `nf_pint k P (coeff (J - 1) (ec_fdiff (k:A ring) a b c))`
      ASSUME_TAC THENL
       [REWRITE_TAC[COEFF] THEN
        MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`;
                       `{x:A | nf_pint k P x}`; `\v:1. (J:num) - 1`]
          EC_FDIFF_INTEGRAL) THEN
        ASM_SIMP_TAC[IN_ELIM_THM; SVB_PINT_SUBRING];
        NFR_PINT_TAC];
      ALL_TAC] THEN
    EXISTS_TAC `ring_add k (coeff J (ec_flog (k:A ring) a b c)) s` THEN
    CONJ_TAC THENL [NFR_PINT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_ADD_LDISTRIB THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN
    UNDISCH_TAC `nf_pint k P (s:A)` THEN SIMP_TAC[nf_pint];
    ALL_TAC] THEN
  USE_THEN "q" (MP_TAC o SPEC `2 * (p:num)`) THEN
  REWRITE_TAC[LE_REFL] THEN DISCH_THEN(LABEL_TAC "q2") THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "q2" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(s:A) IN ring_carrier k` ASSUME_TAC THENL
     [UNDISCH_TAC `nf_pint k P (s:A)` THEN SIMP_TAC[nf_pint];
      ASM_SIMP_TAC[PFORM_FIELD_MUL_DIV; RING_OF_NUM]];
    ALL_TAC] THEN
  USE_THEN "rel" (MP_TAC o SPEC `p:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i < p /\ i < p
        ==> ?s. nf_pint k P s /\
                coeff i g = ring_mul k (ring_of_num k p) (s:A)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "q2" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `p:num`;
                 `p:num`; `g:(1->num)->A`] COF_FLOG_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(s:A) IN ring_carrier k /\
    coeff (p - 1) (ec_fdiff (k:A ring) a b c) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `nf_pint k P (s:A)` THEN SIMP_TAC[nf_pint]; ALL_TAC] THEN
    MATCH_MP_TAC SVW_COEFF_IN_CARRIER THEN ASM_SIMP_TAC[EC_FDIFF_BASIC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~((p:num) = 0)` (fun th -> REWRITE_TAC[th; SVL_FLOG_COEFF])
  THENL
   [ASM_ARITH_TAC; REWRITE_TAC[ring_div]] THEN
  SUBGOAL_THEN
   `ring_sub k
     (ring_add k
       (ring_mul k (ring_of_num k p)
         (ring_mul k (coeff (p - 1) (ec_fdiff k a b c))
                     (ring_inv k (ring_of_num k p))))
       (ring_mul k (ring_of_num k p) s))
     (coeff (p - 1) (ec_fdiff k a b c)) =
    ring_mul k (ring_of_num (k:A ring) p) s`
  SUBST1_TAC THENL
   [MATCH_MP_TAC COF_RING_SUB_CANCEL THEN
    ASM_SIMP_TAC[RING_OF_NUM; RING_INV];
    REWRITE_TAC[GSYM ring_div] THEN
    ASM_SIMP_TAC[PFORM_FIELD_MUL_DIV; RING_OF_NUM]]);;

let EC_FMUL_POLY_PRIME_COEFFS = prove
 (`!(k:A ring) P a b c N p.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ring_char(nf_residue_field k P) = p /\
        ~(p = 2) /\ nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        2 * p <= N + 1
        ==> coeff 1 (ec_fmul_poly k a b c N p) = ring_of_num k p /\
            (!j. 2 <= j /\ j < 2 * p /\ ~(p divides j)
                 ==> nf_pint k P
                      (ring_div k (coeff j (ec_fmul_poly k a b c N p))
                                  (ring_of_num k p))) /\
            nf_pint k P
             (ring_div k
               (ring_sub k (coeff p (ec_fmul_poly k a b c N p))
                           (coeff (p - 1) (ec_fdiff k a b c)))
               (ring_of_num k p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SVA_NUMBER_FIELD_CHAR) THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\ (b:A) IN ring_carrier k /\
    (c:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[nf_pint]; ALL_TAC] THEN
  MATCH_MP_TAC COF_PRIME_COEFFS_ABS THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC POLY_IN_POWSER_RING THEN
    REWRITE_TAC[PMP_FMUL_POLY_CARRIER];
    MATCH_MP_TAC COF_FMUL_POLY_CONST THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN REWRITE_TAC[COEFF] THEN
    MP_TAC(ISPECL [`k:A ring`; `{x:A | nf_pint k P x}`; `a:A`; `b:A`;
                   `c:A`; `N:num`; `p:num`; `\v:1. (i:num)`]
      EC_FMUL_POLY_INTEGRAL) THEN
    ASM_SIMP_TAC[IN_ELIM_THM; SVB_PINT_SUBRING];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC COF_FLOG_REL THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The invariant differential and the Hasse invariant.                       *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Part 1: ring identities in an abstract ring.                              *)
(* ------------------------------------------------------------------------- *)

let HSE_ALG_V = prove
 (`!(R:B ring) t v a b c.
        t IN ring_carrier R /\ v IN ring_carrier R /\
        a IN ring_carrier R /\ b IN ring_carrier R /\ c IN ring_carrier R /\
        ec_tsform R a b c t (ring_mul R (ring_pow R t 3) v) =
        ring_mul R (ring_pow R t 3) v
        ==> ring_mul R (ring_pow R t 3) v =
            ring_mul R (ring_pow R t 3)
             (ring_add R (ring_1 R)
               (ring_add R (ring_mul R a (ring_mul R (ring_pow R t 2) v))
                 (ring_add R
                   (ring_mul R b
                     (ring_pow R (ring_mul R (ring_pow R t 2) v) 2))
                   (ring_mul R c
                     (ring_pow R (ring_mul R (ring_pow R t 2) v) 3)))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_tsform] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
  RING_TAC);;

let HSE_ALG_DS = prove
 (`!(R:B ring) t s om ds a b c.
        t IN ring_carrier R /\ s IN ring_carrier R /\
        om IN ring_carrier R /\ ds IN ring_carrier R /\
        a IN ring_carrier R /\ b IN ring_carrier R /\ c IN ring_carrier R /\
        ec_tsform R a b c t s = s /\
        ds =
        ring_add R
         (ring_mul R
           (ring_add R (ring_mul R (ring_of_num R 3) (ring_pow R t 2))
             (ring_add R
               (ring_mul R (ring_mul R (ring_of_num R 2) a)
                 (ring_mul R t s))
               (ring_mul R b (ring_pow R s 2))))
           (ring_1 R))
         (ring_mul R
           (ring_add R (ring_mul R a (ring_pow R t 2))
             (ring_add R
               (ring_mul R (ring_mul R (ring_of_num R 2) b)
                 (ring_mul R t s))
               (ring_mul R (ring_mul R (ring_of_num R 3) c)
                 (ring_pow R s 2))))
           ds) /\
        ring_mul R om
         (ring_sub R (ring_1 R)
           (ring_add R (ring_mul R a (ring_pow R t 2))
             (ring_add R
               (ring_mul R (ring_mul R (ring_of_num R 2) b)
                 (ring_mul R t s))
               (ring_mul R (ring_mul R (ring_of_num R 3) c)
                 (ring_pow R s 2))))) = ring_1 R
        ==> ring_mul R t ds =
            ring_add R s (ring_mul R (ring_of_num R 2) (ring_mul R om s))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_tsform] THEN STRIP_TAC THEN
  RING_TAC);;

let HSE_ALG_VOM = prove
 (`!(R:B ring) t s v om ds dv.
        t IN ring_carrier R /\ s IN ring_carrier R /\ v IN ring_carrier R /\
        om IN ring_carrier R /\ ds IN ring_carrier R /\
        dv IN ring_carrier R /\
        s = ring_mul R (ring_pow R t 3) v /\
        ds = ring_add R
              (ring_mul R
                (ring_mul R (ring_of_num R 3)
                  (ring_mul R (ring_pow R t 2) (ring_1 R))) v)
              (ring_mul R (ring_pow R t 3) dv) /\
        ring_mul R t ds =
        ring_add R s (ring_mul R (ring_of_num R 2) (ring_mul R om s))
        ==> ring_mul R (ring_pow R t 3)
             (ring_mul R (ring_of_num R 2) (ring_mul R om v)) =
            ring_mul R (ring_pow R t 3)
             (ring_add R (ring_mul R (ring_of_num R 2) v)
                         (ring_mul R t dv))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `ring_mul R t ds =
    ring_add R s (ring_mul R (ring_of_num R 2) (ring_mul R om s:B))` THEN
  ASM_REWRITE_TAC[] THEN RING_TAC);;

let HSE_ALG_OM = prove
 (`!(R:B ring) t v om dv U.
        t IN ring_carrier R /\ v IN ring_carrier R /\
        om IN ring_carrier R /\ dv IN ring_carrier R /\
        U IN ring_carrier R /\
        ring_mul R U v = ring_1 R /\
        ring_mul R (ring_of_num R 2) (ring_mul R om v) =
        ring_add R (ring_mul R (ring_of_num R 2) v) (ring_mul R t dv)
        ==> ring_mul R (ring_of_num R 2) om =
            ring_add R (ring_of_num R 2) (ring_mul R U (ring_mul R t dv))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN RING_TAC);;

let HSE_ALG_CORE = prove
 (`!(R:B ring) t U v dU dv nn um dun.
        t IN ring_carrier R /\ U IN ring_carrier R /\ v IN ring_carrier R /\
        dU IN ring_carrier R /\ dv IN ring_carrier R /\
        nn IN ring_carrier R /\ um IN ring_carrier R /\
        ring_mul R U v = ring_1 R /\
        ring_add R (ring_mul R dU v) (ring_mul R U dv) = ring_0 R /\
        dun = ring_mul R nn (ring_mul R um dU)
        ==> ring_mul R nn
             (ring_mul R
               (ring_add R (ring_of_num R 2)
                           (ring_mul R U (ring_mul R t dv)))
               (ring_mul R U um)) =
            ring_sub R
             (ring_mul R (ring_mul R (ring_of_num R 2) nn)
                         (ring_mul R U um))
             (ring_mul R t dun)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl)) THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Part 2: w = t^3 v, v = 1 + a Y + b Y^2 + c Y^3 with Y = t^2 v, and 2 *)
(* omega = 2 + U t v' for U = 1/v. *)
(* ------------------------------------------------------------------------- *)

let HSE_EULER_COEFF = prove
 (`!(k:A ring) p j.
        p IN ring_carrier(powser_ring k (:1))
        ==> coeff j (ring_mul (powser_ring k (:1)) (poly_var k one)
                      (powser_pderiv k one p)) =
            ring_mul k (ring_of_num k j) (coeff j p)`,
  REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM] THEN
  SIMP_TAC[SVD_VAR_PDERIV] THEN REWRITE_TAC[COEFF]);;

let HSE_V_EXISTS = prove
 (`!(k:A ring) a b c.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> ?v. v IN ring_carrier(powser_ring k (:1)) /\
                coeff 0 v = ring_1 k /\
                ec_wser k a b c =
                ring_mul (powser_ring k (:1))
                 (ring_pow (powser_ring k (:1)) (poly_var k one) 3) v`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_WSER_LOW) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_WSER_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ec_wser (k:A ring) a b c`,`s:(1->num)->A`) THEN
  GEN_TAC THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `\m:1->num. coeff (m one + 3) (s:(1->num)->A)` THEN
  SUBGOAL_THEN
   `!j. coeff j (\m:1->num. coeff (m one + 3) (s:(1->num)->A)) =
        coeff (j + 3) s`
  ASSUME_TAC THENL [REWRITE_TAC[COEFF]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\m:1->num. coeff (m one + 3) (s:(1->num)->A))
    IN ring_carrier(powser_ring k (:1))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SVW_POWSER1_CARRIER] THEN
    ASM_MESON_TAC[SVW_POWSER1_CARRIER];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN
  REWRITE_TAC[GSYM FUN_EQ_COEFF; POWSER_RING_CLAUSES] THEN
  X_GEN_TAC `j:num` THEN
  W(MP_TAC o PART_MATCH (lhand o rand) COEFF_POLY_VARPOW_MUL o
    rand o snd) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC
     `(\m:1->num. coeff (m one + 3) (s:(1->num)->A))
      IN ring_carrier(powser_ring k (:1))` THEN
    SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP (ARITH_RULE
     `j < 3 ==> j = 0 \/ j = 1 \/ j = 2`)) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC]);;

let HSE_T3_FACTS = prove
 (`!k:A ring.
        field k
        ==> integral_domain(powser_ring k (:1)) /\
            poly_var k one IN ring_carrier(powser_ring k (:1)) /\
            ring_pow (powser_ring k (:1)) (poly_var k one) 3
              IN ring_carrier(powser_ring k (:1)) /\
            ~(ring_pow (powser_ring k (:1)) (poly_var k one) 3 =
              ring_0 (powser_ring k (:1)))`,
  GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_POWSER_RING; FIELD_IMP_INTEGRAL_DOMAIN;
               POWSER_VAR_UNIV; RING_POW] THEN
  MATCH_MP_TAC SVL_POWSER_NONZERO THEN
  EXISTS_TAC `(\v:1. 3)` THEN
  SUBGOAL_THEN
   `coeff 3 (ring_pow (powser_ring k (:1)) (poly_var k one) 3) =
    ring_1 (k:A ring)`
  MP_TAC THENL
   [REWRITE_TAC[POWSER_RING_CLAUSES; COEFF_POLY_VARPOW];
    REWRITE_TAC[COEFF] THEN DISCH_THEN SUBST1_TAC] THEN
  ASM_MESON_TAC[field]);;

let HSE_V_EQ = prove
 (`!(k:A ring) a b c v.
        field k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        v IN ring_carrier(powser_ring k (:1)) /\
        ec_wser k a b c =
        ring_mul (powser_ring k (:1))
         (ring_pow (powser_ring k (:1)) (poly_var k one) 3) v
        ==> v =
            ring_add (powser_ring k (:1)) (ring_1 (powser_ring k (:1)))
             (ring_add (powser_ring k (:1))
               (ring_mul (powser_ring k (:1)) (poly_const k a)
                 (ring_mul (powser_ring k (:1))
                   (ring_pow (powser_ring k (:1)) (poly_var k one) 2) v))
               (ring_add (powser_ring k (:1))
                 (ring_mul (powser_ring k (:1)) (poly_const k b)
                   (ring_pow (powser_ring k (:1))
                     (ring_mul (powser_ring k (:1))
                       (ring_pow (powser_ring k (:1)) (poly_var k one) 2)
                       v) 2))
                 (ring_mul (powser_ring k (:1)) (poly_const k c)
                   (ring_pow (powser_ring k (:1))
                     (ring_mul (powser_ring k (:1))
                       (ring_pow (powser_ring k (:1)) (poly_var k one) 2)
                       v) 3))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP HSE_T3_FACTS) THEN
  SUBGOAL_THEN
   `poly_const k a IN ring_carrier(powser_ring (k:A ring) (:1)) /\
    poly_const k b IN ring_carrier(powser_ring (k:A ring) (:1)) /\
    poly_const k c IN ring_carrier(powser_ring (k:A ring) (:1))`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[POWSER_CONST]; ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC
   [`powser_ring (k:A ring) (:1)`;
    `ring_pow (powser_ring k (:1)) (poly_var (k:A ring) one) 3`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  MATCH_MP_TAC HSE_ALG_V THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `ec_wser k a b c =
    ring_mul (powser_ring k (:1))
     (ring_pow (powser_ring k (:1)) (poly_var k one) 3) (v:(1->num)->A)` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC EC_WSER_EQ THEN
  ASM_REWRITE_TAC[]);;

let HSE_COMPOSE_T = prove
 (`!(k:A ring) g.
        g IN ring_carrier(powser_ring k (:1))
        ==> powser_compose k g (poly_var k one) = g`,
  REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM] THEN
  SIMP_TAC[SVF_COMPOSE_VAR] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_ONE_THM] THEN X_GEN_TAC `m:1->num` THEN
  REWRITE_TAC[SVL_FUN_COEFF]);;

let HSE_FDIFF_MUL = prove
 (`!(k:A ring) a b c.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> ec_fdiff k a b c IN ring_carrier(powser_ring k (:1)) /\
            ring_mul (powser_ring k (:1)) (ec_fdiff k a b c)
             (ring_sub (powser_ring k (:1)) (ring_1 (powser_ring k (:1)))
               (ring_add (powser_ring k (:1))
                 (ring_mul (powser_ring k (:1)) (poly_const k a)
                   (ring_pow (powser_ring k (:1)) (poly_var k one) 2))
                 (ring_add (powser_ring k (:1))
                   (ring_mul (powser_ring k (:1))
                     (ring_mul (powser_ring k (:1))
                       (ring_of_num (powser_ring k (:1)) 2)
                       (poly_const k b))
                     (ring_mul (powser_ring k (:1)) (poly_var k one)
                       (ec_wser k a b c)))
                   (ring_mul (powser_ring k (:1))
                     (ring_mul (powser_ring k (:1))
                       (ring_of_num (powser_ring k (:1)) 3)
                       (poly_const k c))
                     (ring_pow (powser_ring k (:1))
                       (ec_wser k a b c) 2))))) =
            ring_1 (powser_ring k (:1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[EC_FDIFF_BASIC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`;
                 `poly_var k one:(1->num)->A`]
    (INST_TYPE [`:1`,`:V`] SVL_COMPOSE_FDIFF)) THEN
  ASM_SIMP_TAC[POWSER_VAR_UNIV; POLY_VAR_MONOMIAL_1; HSE_COMPOSE_T;
               EC_FDIFF_BASIC; EC_WSER_IN_CARRIER]);;

let HSE_WSER_DERIV = prove
 (`!(k:A ring) a b c.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> powser_pderiv k one (ec_wser k a b c) =
            ring_add (powser_ring k (:1))
             (ring_mul (powser_ring k (:1))
               (ring_add (powser_ring k (:1))
                 (ring_mul (powser_ring k (:1))
                   (ring_of_num (powser_ring k (:1)) 3)
                   (ring_pow (powser_ring k (:1)) (poly_var k one) 2))
                 (ring_add (powser_ring k (:1))
                   (ring_mul (powser_ring k (:1))
                     (ring_mul (powser_ring k (:1))
                       (ring_of_num (powser_ring k (:1)) 2)
                       (poly_const k a))
                     (ring_mul (powser_ring k (:1)) (poly_var k one)
                       (ec_wser k a b c)))
                   (ring_mul (powser_ring k (:1)) (poly_const k b)
                     (ring_pow (powser_ring k (:1))
                       (ec_wser k a b c) 2))))
               (ring_1 (powser_ring k (:1))))
             (ring_mul (powser_ring k (:1))
               (ring_add (powser_ring k (:1))
                 (ring_mul (powser_ring k (:1)) (poly_const k a)
                   (ring_pow (powser_ring k (:1)) (poly_var k one) 2))
                 (ring_add (powser_ring k (:1))
                   (ring_mul (powser_ring k (:1))
                     (ring_mul (powser_ring k (:1))
                       (ring_of_num (powser_ring k (:1)) 2)
                       (poly_const k b))
                     (ring_mul (powser_ring k (:1)) (poly_var k one)
                       (ec_wser k a b c)))
                   (ring_mul (powser_ring k (:1))
                     (ring_mul (powser_ring k (:1))
                       (ring_of_num (powser_ring k (:1)) 3)
                       (poly_const k c))
                     (ring_pow (powser_ring k (:1))
                       (ec_wser k a b c) 2))))
               (powser_pderiv k one (ec_wser k a b c)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `one`]
    (INST_TYPE [`:1`,`:V`] SVL_PDERIV_DERIVATION)) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`powser_ring (k:A ring) (:1)`; `powser_pderiv (k:A ring) one`;
    `poly_const k a:(1->num)->A`; `poly_const k b:(1->num)->A`;
    `poly_const k c:(1->num)->A`; `poly_var k one:(1->num)->A`;
    `ec_wser (k:A ring) a b c`] SVL_DERIV_TSFORM) THEN
  ASM_SIMP_TAC[POWSER_CONST; POWSER_VAR_UNIV; POWSER_PDERIV_CONST;
               POWSER_PDERIV_VAR; EC_WSER_IN_CARRIER] THEN
  ANTS_TAC THENL [REWRITE_TAC[POWSER_RING_CLAUSES]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_WSER_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV)
    [SYM th]) THEN
  REWRITE_TAC[POWSER_RING_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* Part 3: 2 omega = 2 + U t v' (omega = ec_fdiff, w = t^3 v, U v = 1).      *)
(* ------------------------------------------------------------------------- *)

let HSE_OM_EQ = prove
 (`!(k:A ring) a b c v U.
        field k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        v IN ring_carrier(powser_ring k (:1)) /\
        U IN ring_carrier(powser_ring k (:1)) /\
        ring_mul (powser_ring k (:1)) U v = ring_1 (powser_ring k (:1)) /\
        ec_wser k a b c =
        ring_mul (powser_ring k (:1))
         (ring_pow (powser_ring k (:1)) (poly_var k one) 3) v
        ==> ring_mul (powser_ring k (:1))
             (ring_of_num (powser_ring k (:1)) 2) (ec_fdiff k a b c) =
            ring_add (powser_ring k (:1))
             (ring_of_num (powser_ring k (:1)) 2)
             (ring_mul (powser_ring k (:1)) U
               (ring_mul (powser_ring k (:1)) (poly_var k one)
                 (powser_pderiv k one v)))`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 7 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP HSE_T3_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `one`]
    (INST_TYPE [`:1`,`:V`] SVL_PDERIV_DERIVATION)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `poly_const k a IN ring_carrier(powser_ring (k:A ring) (:1)) /\
    poly_const k b IN ring_carrier(powser_ring (k:A ring) (:1)) /\
    poly_const k c IN ring_carrier(powser_ring (k:A ring) (:1))`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[POWSER_CONST]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] HSE_FDIFF_MUL) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] HSE_WSER_DERIV) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_WSER_EQ) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_WSER_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ec_fdiff (k:A ring) a b c`,`om:(1->num)->A`) THEN
  SPEC_TAC(`ec_wser (k:A ring) a b c`,`s:(1->num)->A`) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`powser_ring (k:A ring) (:1)`; `poly_var k one:(1->num)->A`;
                 `s:(1->num)->A`; `om:(1->num)->A`;
                 `powser_pderiv k one (s:(1->num)->A)`;
                 `poly_const k a:(1->num)->A`; `poly_const k b:(1->num)->A`;
                 `poly_const k c:(1->num)->A`] HSE_ALG_DS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE ASM_SIMP_TAC[]);
    DISCH_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `powser_pderiv k one (s:(1->num)->A) =
    ring_add (powser_ring k (:1))
     (ring_mul (powser_ring k (:1))
       (ring_mul (powser_ring k (:1)) (ring_of_num (powser_ring k (:1)) 3)
         (ring_mul (powser_ring k (:1))
           (ring_pow (powser_ring k (:1)) (poly_var k one) 2)
           (ring_1 (powser_ring k (:1))))) v)
     (ring_mul (powser_ring k (:1))
       (ring_pow (powser_ring k (:1)) (poly_var k one) 3)
       (powser_pderiv k one v))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[ARITH_RULE `3 = SUC 2`] THEN
    ASM_SIMP_TAC[SVD_PDERIV_POW; POWSER_VAR_UNIV; POWSER_PDERIV_VAR] THEN
    REWRITE_TAC[POWSER_RING_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`powser_ring (k:A ring) (:1)`; `poly_var k one:(1->num)->A`;
                 `s:(1->num)->A`; `v:(1->num)->A`; `om:(1->num)->A`;
                 `powser_pderiv k one (s:(1->num)->A)`;
                 `powser_pderiv k one (v:(1->num)->A)`] HSE_ALG_VOM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE ASM_SIMP_TAC[]);
    DISCH_TAC] THEN
  MATCH_MP_TAC HSE_ALG_OM THEN
  EXISTS_TAC `v:(1->num)->A` THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC
   [`powser_ring (k:A ring) (:1)`;
    `ring_pow (powser_ring k (:1)) (poly_var (k:A ring) one) 3`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN RING_CARRIER_TAC THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Part 4: the coefficient of t^(2n) in (2 + U t v') U^n vanishes for        *)
(* n >= 1 (U v = 1), since t (U^n)' = -n U^n (U t v') and the coefficient of *)
(* t^j in t g' is j times that of g.                                         *)
(* ------------------------------------------------------------------------- *)

let HSE_COEFF_CMUL = prove
 (`!(k:A ring) c p j.
        c IN ring_carrier k /\ p IN ring_carrier(powser_ring k (:1))
        ==> coeff j (ring_mul (powser_ring k (:1)) (poly_const k c) p) =
            ring_mul k c (coeff j p)`,
  REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM] THEN
  SIMP_TAC[COEFF_POLY_LMUL]);;

let HSE_COEFF_SUB = prove
 (`!(k:A ring) p q j.
        coeff j (ring_sub (powser_ring k (:1)) p q) =
        ring_sub k (coeff j p) (coeff j q)`,
  REWRITE_TAC[POWSER_RING_CLAUSES; COEFF_POLY_SUB]);;

let HSE_CORE = prove
 (`!(k:A ring) v U n.
        field k /\ ring_char k = 0 /\
        v IN ring_carrier(powser_ring k (:1)) /\
        U IN ring_carrier(powser_ring k (:1)) /\
        ring_mul (powser_ring k (:1)) U v = ring_1 (powser_ring k (:1)) /\
        ~(n = 0)
        ==> coeff (2 * n)
             (ring_mul (powser_ring k (:1))
               (ring_add (powser_ring k (:1))
                 (ring_of_num (powser_ring k (:1)) 2)
                 (ring_mul (powser_ring k (:1)) U
                   (ring_mul (powser_ring k (:1)) (poly_var k one)
                     (powser_pderiv k one v))))
               (ring_pow (powser_ring k (:1)) U n)) =
            ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `n:num` num_CASES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `one`]
    (INST_TYPE [`:1`,`:V`] SVL_PDERIV_DERIVATION)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_add (powser_ring k (:1))
     (ring_mul (powser_ring k (:1)) (powser_pderiv k one U) v)
     (ring_mul (powser_ring k (:1)) U (powser_pderiv k one v)) =
    ring_0 (powser_ring (k:A ring) (:1))`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`U:(1->num)->A`; `v:(1->num)->A`]
     (CONJUNCT1(CONJUNCT2(ISPECL [`k:A ring`; `one`]
       (INST_TYPE [`:1`,`:V`] SVL_PDERIV_DERIVATION))))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[POWSER_RING_CLAUSES; GSYM POLY_CONST_1; POWSER_PDERIV_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `powser_pderiv k one (ring_pow (powser_ring k (:1)) U (SUC m)) =
    ring_mul (powser_ring k (:1)) (ring_of_num (powser_ring k (:1)) (SUC m))
     (ring_mul (powser_ring k (:1)) (ring_pow (powser_ring k (:1)) U m)
       (powser_pderiv k one (U:(1->num)->A)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[SVD_PDERIV_POW]; ALL_TAC] THEN
  MP_TAC(ISPECL [`powser_ring (k:A ring) (:1)`; `poly_var k one:(1->num)->A`;
                 `U:(1->num)->A`; `v:(1->num)->A`;
                 `powser_pderiv k one (U:(1->num)->A)`;
                 `powser_pderiv k one (v:(1->num)->A)`;
                 `ring_of_num (powser_ring k (:1)) (SUC m):(1->num)->A`;
                 `ring_pow (powser_ring k (:1)) U m:(1->num)->A`;
                 `powser_pderiv k one
                   (ring_pow (powser_ring k (:1)) U (SUC m)):(1->num)->A`]
    HSE_ALG_CORE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[POWSER_VAR_UNIV; RING_OF_NUM; RING_POW]; ALL_TAC] THEN
  REWRITE_TAC[GSYM(CONJUNCT2 ring_pow); GSYM RING_OF_NUM_MUL] THEN
  DISCH_THEN(MP_TAC o AP_TERM `coeff (2 * SUC m):((1->num)->A)->A`) THEN
  SUBGOAL_THEN
   `ring_add (powser_ring k (:1))
     (ring_of_num (powser_ring k (:1)) 2)
     (ring_mul (powser_ring k (:1)) U
       (ring_mul (powser_ring k (:1)) (poly_var k one)
         (powser_pderiv k one v)))
    IN ring_carrier(powser_ring (k:A ring) (:1))`
  MP_TAC THENL
   [RING_CARRIER_TAC THEN ASM_SIMP_TAC[POWSER_VAR_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow (powser_ring k (:1)) U (SUC m) IN
    ring_carrier(powser_ring (k:A ring) (:1))`
  MP_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SPEC_TAC(`ring_add (powser_ring k (:1))
     (ring_of_num (powser_ring k (:1)) 2)
     (ring_mul (powser_ring k (:1)) U
       (ring_mul (powser_ring k (:1)) (poly_var k one)
         (powser_pderiv k one v))):(1->num)->A`,`q:(1->num)->A`) THEN
  SPEC_TAC(`ring_pow (powser_ring k (:1)) U (SUC m):(1->num)->A`,
           `x:(1->num)->A`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  REWRITE_TAC[RING_OF_NUM_POWSER_RING] THEN
  ASM_SIMP_TAC[HSE_COEFF_CMUL; HSE_COEFF_SUB; HSE_EULER_COEFF; RING_OF_NUM;
               RING_MUL; SVW_COEFF_IN_CARRIER; RING_SUB_REFL] THEN
  SUBGOAL_THEN `~(ring_of_num k (SUC m) = ring_0 (k:A ring))` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_char (k:A ring) = 0` THEN
    SIMP_TAC[RING_CHAR_EQ_0; NOT_SUC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               RING_OF_NUM; SVW_COEFF_IN_CARRIER; RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Part 5: with Y = t^2 v, the coefficient of t^(2r) in (2                   *)
(* + U t v') U^r Y^i is 2 for i = r and 0 otherwise.                         *)
(* ------------------------------------------------------------------------- *)

let HSE_ALG_COMM3 = prove
 (`!(R:B ring) a b c.
        a IN ring_carrier R /\ b IN ring_carrier R /\ c IN ring_carrier R
        ==> ring_mul R (ring_mul R a b) c = ring_mul R b (ring_mul R a c)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let HSE_ALG_SHUFFLE = prove
 (`!(R:B ring) q u x y.
        q IN ring_carrier R /\ u IN ring_carrier R /\
        x IN ring_carrier R /\ y IN ring_carrier R
        ==> ring_mul R (ring_mul R q u) (ring_mul R x y) =
            ring_mul R x (ring_mul R q (ring_mul R u y))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let HSE_COEFF_TPOW = prove
 (`!(k:A ring) p n j.
        p IN ring_carrier(powser_ring k (:1))
        ==> coeff j (ring_mul (powser_ring k (:1))
                      (ring_pow (powser_ring k (:1)) (poly_var k one) n) p) =
            if j < n then ring_0 k else coeff (j - n) p`,
  REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM] THEN
  SIMP_TAC[COEFF_POLY_VARPOW_MUL]);;

let HSE_TERM = prove
 (`!(k:A ring) v U r i.
        field k /\ ring_char k = 0 /\
        v IN ring_carrier(powser_ring k (:1)) /\
        U IN ring_carrier(powser_ring k (:1)) /\
        ring_mul (powser_ring k (:1)) U v = ring_1 (powser_ring k (:1))
        ==> coeff (2 * r)
             (ring_mul (powser_ring k (:1))
               (ring_mul (powser_ring k (:1))
                 (ring_add (powser_ring k (:1))
                   (ring_of_num (powser_ring k (:1)) 2)
                   (ring_mul (powser_ring k (:1)) U
                     (ring_mul (powser_ring k (:1)) (poly_var k one)
                       (powser_pderiv k one v))))
                 (ring_pow (powser_ring k (:1)) U r))
               (ring_pow (powser_ring k (:1))
                 (ring_mul (powser_ring k (:1))
                   (ring_pow (powser_ring k (:1)) (poly_var k one) 2) v) i)) =
            if i = r then ring_of_num k 2 else ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_add (powser_ring k (:1))
     (ring_of_num (powser_ring k (:1)) 2)
     (ring_mul (powser_ring k (:1)) U
       (ring_mul (powser_ring k (:1)) (poly_var k one)
         (powser_pderiv k one v)))
    IN ring_carrier(powser_ring (k:A ring) (:1))`
  ASSUME_TAC THENL
   [RING_CARRIER_TAC THEN ASM_SIMP_TAC[POWSER_VAR_UNIV;
      POWSER_PDERIV_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_POW; RING_POW; POWSER_VAR_UNIV; RING_POW_POW] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) HSE_ALG_SHUFFLE o
    rand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW; POWSER_VAR_UNIV]; DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) HSE_COEFF_TPOW o lhand o snd) THEN
  ANTS_TAC THENL
   [RING_CARRIER_TAC THEN ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_CASES_TAC `(r:num) < i` THENL
   [ASM_SIMP_TAC[ARITH_RULE `(r:num) < i ==> 2 * r < 2 * i`;
                 ARITH_RULE `(r:num) < i ==> ~(i = r)`];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC o
    REWRITE_RULE[NOT_LT; LE_EXISTS]) THEN
  REWRITE_TAC[ARITH_RULE `~(2 * (i + n) < 2 * i) /\
                          2 * (i + n) - 2 * i = 2 * n /\
                          (i = i + n <=> n = 0)`] THEN
  ASM_SIMP_TAC[RING_POW_ADD] THEN
  SUBGOAL_THEN
   `ring_mul (powser_ring k (:1))
     (ring_mul (powser_ring k (:1)) (ring_pow (powser_ring k (:1)) U i)
       (ring_pow (powser_ring k (:1)) U n))
     (ring_pow (powser_ring k (:1)) v i) =
    ring_pow (powser_ring (k:A ring) (:1)) U n`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[HSE_ALG_COMM3; RING_POW; GSYM RING_MUL_POW] THEN
    ASM_REWRITE_TAC[RING_POW_ONE] THEN ASM_SIMP_TAC[RING_MUL_RID; RING_POW];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ALL_TAC; MATCH_MP_TAC HSE_CORE THEN ASM_REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[ring_pow; MULT_CLAUSES] THEN
  ASM_SIMP_TAC[RING_MUL_RID; COEFF_0] THEN
  SUBGOAL_THEN
   `ring_mul (powser_ring k (:1)) (poly_var k one) (powser_pderiv k one v)
      IN ring_carrier(powser_ring (k:A ring) (:1)) /\
    powser_pderiv k one v IN ring_carrier(powser_ring (k:A ring) (:1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; POWSER_VAR_UNIV; POWSER_PDERIV_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SVW_MONOMIAL_1_CLAUSES; RING_OF_NUM; RING_MUL;
               POWSER_VAR_UNIV] THEN
  REWRITE_TAC[POLY_VAR_MONOMIAL_1; RING_OF_NUM_POWSER_RING; poly_const] THEN
  MP_TAC(ISPECL [`k:A ring`; `U:(1->num)->A`; `0`] SVW_COEFF_IN_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `powser_pderiv k one (v:(1->num)->A)`; `0`]
    SVW_COEFF_IN_CARRIER) THEN
  ASM_REWRITE_TAC[COEFF_0] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_RZERO; RING_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* Part 6: coefficients of W ev(P), ev the evaluation at Y.                  *)
(* ------------------------------------------------------------------------- *)

let HSE_ALG_LCOMM = prove
 (`!(R:B ring) a b c.
        a IN ring_carrier R /\ b IN ring_carrier R /\ c IN ring_carrier R
        ==> ring_mul R a (ring_mul R b c) = ring_mul R b (ring_mul R a c)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let HSE_POWSER_IMP = prove
 (`!(k:A ring) p.
        p IN ring_carrier(powser_ring k (:1)) ==> ring_powerseries k p`,
  SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM]);;

let HSE_COEFF_EV = prove
 (`!(k:A ring) W Y P j r e.
        W IN ring_carrier(powser_ring k (:1)) /\
        Y IN ring_carrier(powser_ring k (:1)) /\
        P IN ring_carrier(poly_ring k (:1)) /\ e IN ring_carrier k /\
        (!i. coeff j (ring_mul (powser_ring k (:1)) W
                       (ring_pow (powser_ring k (:1)) Y i)) =
             if i = r then e else ring_0 k)
        ==> coeff j
             (ring_mul (powser_ring k (:1)) W
               (poly_extend (k,powser_ring k (:1)) (poly_const k)
                  (\i:1. Y) P)) =
            ring_mul k e (coeff r P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `powser_ring (k:A ring) (:1)`;
                 `poly_const (k:A ring):A->(1->num)->A`;
                 `\i:1. (Y:(1->num)->A)`; `P:(1->num)->A`]
    POLY_EXTEND_UNIVARIATE) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONST] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `!i. coeff i P IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC COEFF_IN_CARRIER_ALT THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. ring_mul (powser_ring k (:1)) (poly_const k (coeff i P))
          (ring_pow (powser_ring k (:1)) Y i) IN
        ring_carrier(powser_ring (k:A ring) (:1))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_MUL THEN
    ASM_SIMP_TAC[RING_POW; POWSER_CONST];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_SUM_LMUL; FINITE_NUMSEG] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) COEFF_POWSER_SUM o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC HSE_POWSER_IMP THEN ASM_SIMP_TAC[RING_MUL];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (0..poly_deg k P)
     (\x. if x = r then ring_mul k e (coeff r P) else ring_0 (k:A ring))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) HSE_ALG_LCOMM o
      rand o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_POW; POWSER_CONST]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[HSE_COEFF_CMUL; RING_MUL; RING_POW] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO] THEN
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[RING_SUM_DELTA; IN_NUMSEG; LE_0] THEN
    ASM_SIMP_TAC[RING_MUL] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:(1->num)->A`; `r:num`] COEFF_ABOVE_DEG) THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL; GSYM NOT_LE] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO]]);;

let HSE_COEFF_EV_POW = prove
 (`!(k:A ring) W Y pp V j r n e.
        W IN ring_carrier(powser_ring k (:1)) /\
        Y IN ring_carrier(powser_ring k (:1)) /\
        pp IN ring_carrier(poly_ring k (:1)) /\ e IN ring_carrier k /\
        poly_extend (k,powser_ring k (:1)) (poly_const k) (\i:1. Y) pp = V /\
        (!i. coeff j (ring_mul (powser_ring k (:1)) W
                       (ring_pow (powser_ring k (:1)) Y i)) =
             if i = r then e else ring_0 k)
        ==> coeff j (ring_mul (powser_ring k (:1)) W
                      (ring_pow (powser_ring k (:1)) V n)) =
            ring_mul k e (coeff r (ring_pow (poly_ring k (:1)) pp n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (is_var o rand o concl)) THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring k (:1),powser_ring k (:1))
     (poly_extend (k,powser_ring k (:1)) (poly_const k)
       (\i:1. (Y:(1->num)->A)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONST];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun th' ->
    REWRITE_TAC[GSYM(MATCH_MP (MATCH_MP RING_HOMOMORPHISM_POW th) th')])) THEN
  MATCH_MP_TAC HSE_COEFF_EV THEN ASM_SIMP_TAC[RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* Part 7: the reversed cubic 1 + a x + b x^2 + c x^3 (poly_recip of x^3     *)
(* + a x^2 + b x + c) and [x^r] phi^r = [x^(2r)] f^r.                        *)
(* ------------------------------------------------------------------------- *)

let HSE_RECIP_CUBIC = prove
 (`!(k:A ring) a b c.
        field k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> poly_recip k (ec_cubic(k,ring_0 k,a,ring_0 k,b,c)) =
            ring_add (poly_ring k (:1)) (ring_1 (poly_ring k (:1)))
             (ring_add (poly_ring k (:1))
               (ring_mul (poly_ring k (:1)) (poly_const k a)
                 (poly_var k one))
               (ring_add (poly_ring k (:1))
                 (ring_mul (poly_ring k (:1)) (poly_const k b)
                   (ring_pow (poly_ring k (:1)) (poly_var k one) 2))
                 (ring_mul (poly_ring k (:1)) (poly_const k c)
                   (ring_pow (poly_ring k (:1)) (poly_var k one) 3))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM FUN_EQ_COEFF] THEN
  X_GEN_TAC `d:num` THEN
  ASM_SIMP_TAC[COEFF_POLY_RECIP; EC_CUBIC_DEG; RING_0] THEN
  REWRITE_TAC[ec_cubic; POLY_RING_CLAUSES] THEN
  ASM_SIMP_TAC[COEFF_POLY_ADD; COEFF_POLY_LMUL; COEFF_POLY_VARPOW;
               COEFF_POLY_VAR; COEFF_POLY_CONST; COEFF_POLY_1;
               RING_POWERSERIES_POW; RING_POWERSERIES_VAR] THEN
  MP_TAC(ARITH_RULE `(d:num) = 0 \/ d = 1 \/ d = 2 \/ d = 3 \/ 3 < d`) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[ARITH_RULE `3 < d ==> ~(d <= 3) /\ ~(d = 0) /\ ~(d = 1) /\
                                     ~(d = 2) /\ ~(d = 3)`] THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_ADD_LZERO; RING_ADD_RZERO;
               RING_0; RING_1; RING_ADD; RING_MUL]);;

let HSE_RECIP_POW = prove
 (`!(k:A ring) f r.
        integral_domain k /\ f IN ring_carrier(poly_ring k (:1))
        ==> poly_recip k (ring_pow (poly_ring k (:1)) f r) =
            ring_pow (poly_ring k (:1)) (poly_recip k f) r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`r:num`,`r:num`) THEN
  INDUCT_TAC THEN
  REWRITE_TAC[ring_pow] THENL
   [REWRITE_TAC[POLY_RING_CLAUSES; POLY_RECIP_1]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[POLY_RING_CLAUSES] THEN MATCH_MP_TAC POLY_RECIP_MUL THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM RING_POLYNOMIAL]) THEN
  ASM_SIMP_TAC[RING_POLYNOMIAL_POW]);;

let HSE_RECIP_COEFF = prove
 (`!(k:A ring) a b c r.
        field k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> coeff r
             (ring_pow (poly_ring k (:1))
               (ring_add (poly_ring k (:1)) (ring_1 (poly_ring k (:1)))
                 (ring_add (poly_ring k (:1))
                   (ring_mul (poly_ring k (:1)) (poly_const k a)
                     (poly_var k one))
                   (ring_add (poly_ring k (:1))
                     (ring_mul (poly_ring k (:1)) (poly_const k b)
                       (ring_pow (poly_ring k (:1)) (poly_var k one) 2))
                     (ring_mul (poly_ring k (:1)) (poly_const k c)
                       (ring_pow (poly_ring k (:1)) (poly_var k one) 3)))))
               r) =
            coeff (2 * r)
             (ring_pow (poly_ring k (:1))
               (ec_cubic(k,ring_0 k,a,ring_0 k,b,c)) r)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                 `c:A`] EC_LINEAR_CUBIC) THEN
  ASM_REWRITE_TAC[RING_0] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] HSE_RECIP_CUBIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GSYM HSE_RECIP_POW] THEN
  REWRITE_TAC[COEFF_POLY_RECIP] THEN
  SUBGOAL_THEN
   `poly_deg (k:A ring) (ring_pow (poly_ring k (:1))
                 (ec_cubic(k,ring_0 k,a,ring_0 k,b,c)) r) = (r:num) * 3`
  SUBST1_TAC THENL
   [REWRITE_TAC[POLY_RING_CLAUSES] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_DEG_POW o lhand o snd) THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[EC_CUBIC_DEG];
    REWRITE_TAC[ARITH_RULE `(r:num) <= r * 3 /\ r * 3 - r = 2 * r`]]);;

(* ------------------------------------------------------------------------- *)
(* Part 8: [t^(2r)] omega = [x^r] (1 + a x + b x^2 + c x^3)^r.               *)
(* ------------------------------------------------------------------------- *)

let HSE_MAIN = prove
 (`!(k:A ring) a b c r.
        field k /\ ring_char k = 0 /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> coeff (2 * r) (ec_fdiff k a b c) =
            coeff r
             (ring_pow (poly_ring k (:1))
               (ring_add (poly_ring k (:1)) (ring_1 (poly_ring k (:1)))
                 (ring_add (poly_ring k (:1))
                   (ring_mul (poly_ring k (:1)) (poly_const k a)
                     (poly_var k one))
                   (ring_add (poly_ring k (:1))
                     (ring_mul (poly_ring k (:1)) (poly_const k b)
                       (ring_pow (poly_ring k (:1)) (poly_var k one) 2))
                     (ring_mul (poly_ring k (:1)) (poly_const k c)
                       (ring_pow (poly_ring k (:1)) (poly_var k one) 3)))))
               r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] HSE_V_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:(1->num)->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:(1->num)->A`] SVL_POWSER_INV_COEFF) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_inv (powser_ring k (:1)) (v:(1->num)->A)`,
           `U:(1->num)->A`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul (powser_ring k (:1)) U v = ring_1 (powser_ring (k:A ring) (:1))`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `ring_mul (powser_ring k (:1)) v (U:(1->num)->A)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[POWSER_RING_CLAUSES]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `v:(1->num)->A`;
                 `U:(1->num)->A`] HSE_OM_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `v:(1->num)->A`]
    HSE_V_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul (powser_ring k (:1))
     (ring_pow (powser_ring k (:1)) (poly_var k one) 2) v IN
    ring_carrier(powser_ring (k:A ring) (:1))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_POW; POWSER_VAR_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring k (:1),powser_ring k (:1))
     (poly_extend (k,powser_ring k (:1)) (poly_const k)
       (\i:1. ring_mul (powser_ring k (:1))
               (ring_pow (powser_ring k (:1)) (poly_var k one) 2)
               (v:(1->num)->A)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_extend (k,powser_ring k (:1)) (poly_const k)
       (\i:1. ring_mul (powser_ring k (:1))
               (ring_pow (powser_ring k (:1)) (poly_var k one) 2)
               (v:(1->num)->A))
     (ring_add (poly_ring k (:1)) (ring_1 (poly_ring k (:1)))
       (ring_add (poly_ring k (:1))
         (ring_mul (poly_ring k (:1)) (poly_const k a) (poly_var k one))
         (ring_add (poly_ring k (:1))
           (ring_mul (poly_ring k (:1)) (poly_const k b)
             (ring_pow (poly_ring k (:1)) (poly_var k one) 2))
           (ring_mul (poly_ring k (:1)) (poly_const k c)
             (ring_pow (poly_ring k (:1)) (poly_var k one) 3))))) = v`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THEN
    W(fun (asl,w) -> FIRST_ASSUM(fun hth ->
      let th = RING_HOMOMORPHISM_IMAGE_RULE hth (rand(lhand w)) in
      MP_TAC(itlist DISCH (hyp th) th))) THEN
    ASM_SIMP_TAC[POLY_CONST; POLY_VAR_UNIV; POLY_EXTEND_CONST;
                 POLY_EXTEND_VAR; RING_HOMOMORPHISM_POWSER_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add (poly_ring k (:1)) (ring_1 (poly_ring k (:1)))
     (ring_add (poly_ring k (:1))
       (ring_mul (poly_ring k (:1)) (poly_const k a) (poly_var k one))
       (ring_add (poly_ring k (:1))
         (ring_mul (poly_ring k (:1)) (poly_const k b)
           (ring_pow (poly_ring k (:1)) (poly_var k one) 2))
         (ring_mul (poly_ring k (:1)) (poly_const k c)
           (ring_pow (poly_ring k (:1)) (poly_var k one) 3))))
    IN ring_carrier(poly_ring (k:A ring) (:1))`
  ASSUME_TAC THENL
   [RING_CARRIER_TAC THEN ASM_REWRITE_TAC[POLY_CONST; POLY_VAR_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add (powser_ring k (:1))
     (ring_of_num (powser_ring k (:1)) 2)
     (ring_mul (powser_ring k (:1)) U
       (ring_mul (powser_ring k (:1)) (poly_var k one)
         (powser_pderiv k one v)))
    IN ring_carrier(powser_ring (k:A ring) (:1))`
  ASSUME_TAC THENL
   [RING_CARRIER_TAC THEN ASM_SIMP_TAC[POWSER_VAR_UNIV;
      POWSER_PDERIV_IN_CARRIER];
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `ring_of_num k 2:A`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_NUM] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `ring_char (k:A ring) = 0` THEN
    SIMP_TAC[RING_CHAR_EQ_0; ARITH_EQ];
    MATCH_MP_TAC SVW_COEFF_IN_CARRIER THEN ASM_SIMP_TAC[EC_FDIFF_BASIC];
    MATCH_MP_TAC COEFF_IN_CARRIER_ALT THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL; RING_POW];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `coeff (2 * r)
     (ring_mul (powser_ring k (:1)) (ring_of_num (powser_ring k (:1)) 2)
       (ec_fdiff (k:A ring) a b c))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RING_OF_NUM_POWSER_RING] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC HSE_COEFF_CMUL THEN ASM_SIMP_TAC[RING_OF_NUM; EC_FDIFF_BASIC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
    is_comb(lhand(concl th)) &&
    rand(lhand(concl th)) = `ec_fdiff (k:A ring) a b c`)) THEN
  W(fun (asl,w) ->
    let q = rand(lhand w) in
    SUBGOAL_THEN
     (mk_eq(q,mk_icomb(mk_icomb(`ring_mul (powser_ring (k:A ring) (:1))`,
        mk_icomb(mk_icomb(`ring_mul (powser_ring (k:A ring) (:1))`,q),
                 `ring_pow (powser_ring k (:1)) U (r:num):(1->num)->A`)),
        `ring_pow (powser_ring k (:1)) v (r:num):(1->num)->A`)))
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])) THENL
   [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_POW; GSYM RING_MUL_POW] THEN
    ASM_REWRITE_TAC[RING_POW_ONE] THEN ASM_SIMP_TAC[RING_MUL_RID];
    ALL_TAC] THEN
  MATCH_MP_TAC HSE_COEFF_EV_POW THEN
  EXISTS_TAC `ring_mul (powser_ring k (:1))
               (ring_pow (powser_ring k (:1)) (poly_var k one) 2)
               (v:(1->num)->A)` THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW; RING_OF_NUM] THEN
  GEN_TAC THEN MATCH_MP_TAC HSE_TERM THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Part 9: the target EC_FDIFF_HASSE.                                        *)
(* ------------------------------------------------------------------------- *)

let EC_FDIFF_HASSE = prove
 (`!(k:A ring) a b c n.
        field k /\ ring_char k = 0 /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        ODD n
        ==> coeff (n - 1) (ec_fdiff k a b c) =
            coeff (n - 1)
             (ring_pow (poly_ring k (:1))
                (ec_cubic(k,ring_0 k,a,ring_0 k,b,c)) ((n - 1) DIV 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `r:num` SUBST1_TAC o
    REWRITE_RULE[ODD_EXISTS]) THEN
  SUBGOAL_THEN `SUC(2 * r) - 1 = 2 * r /\ (2 * r) DIV 2 = r`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[ARITH_RULE `SUC(2 * r) - 1 = 2 * r`] THEN
    MATCH_MP_TAC DIV_MULT THEN ARITH_TAC;
    ASM_SIMP_TAC[HSE_MAIN; HSE_RECIP_COEFF]]);;

(* ------------------------------------------------------------------------- *)
(* Part 10: the model (0,b2,0,8 b4,16 b6), the reduction of the Hasse        *)
(* coefficient mod p, and the target EC_HASSE_TRACE_CONG.                    *)
(* ------------------------------------------------------------------------- *)

let HSE_DISC_MODEL = prove
 (`!A1 A2 A3 A4 A6:int.
        ec_disc(integer_ring,&0,ec_b2(integer_ring,A1,A2,A3,A4,A6),&0,
                &8 * ec_b4(integer_ring,A1,A2,A3,A4,A6),
                &16 * ec_b6(integer_ring,A1,A2,A3,A4,A6)) =
        &4096 * ec_disc(integer_ring,A1,A2,A3,A4,A6)`,
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8; ring_sub;
              INTEGER_RING; INTEGER_RING_OF_NUM; INTEGER_RING_POW] THEN
  CONV_TAC INT_RING);;

let HSE_RATIONAL_MODEL = prove
 (`!A1 A2 A3 A4 A6:int.
        ec_rational_model
         (real_of_int A1,real_of_int A2,real_of_int A3,real_of_int A4,
          real_of_int A6)
         (real_of_int(&0),real_of_int(ec_b2(integer_ring,A1,A2,A3,A4,A6)),
          real_of_int(&0),
          real_of_int(&8 * ec_b4(integer_ring,A1,A2,A3,A4,A6)),
          real_of_int(&16 * ec_b6(integer_ring,A1,A2,A3,A4,A6)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_rational_model] THEN
  MAP_EVERY EXISTS_TAC
   [`inv(&2)`; `&0`; `--(real_of_int A1) / &2`;
    `--(real_of_int A3) / &2`] THEN
  REWRITE_TAC[ec_cov; ec_b2; ec_b4; ec_b6; PAIR_EQ; RATIONAL_FIELD_CLAUSES;
              INTEGER_RING; INTEGER_RING_OF_NUM; INTEGER_RING_POW] THEN
  REWRITE_TAC[int_add_th; int_mul_th; int_pow_th; int_of_num_th] THEN
  SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_CLOSED; RATIONAL_REAL_OF_INT] THEN
  REWRITE_TAC[real_div; REAL_POW_INV; REAL_INV_INV] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REPEAT CONJ_TAC THEN CONV_TAC REAL_RING);;

let HSE_REDUCE_HASSE = prove
 (`!p B2 B4 B6.
        ring_of_int (integer_mod_ring p)
         (coeff (p - 1)
           (ring_pow (poly_ring integer_ring (:1))
              (ec_cubic(integer_ring,&0,B2,&0,B4,B6)) ((p - 1) DIV 2))) =
        ec_hasse (integer_mod_ring p) (B2 rem &p) (B4 rem &p) (B6 rem &p)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ec_hasse; INTEGER_MOD_RING_CHAR] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM COEFF_COMPOSE] THEN
  MP_TAC(ISPEC `integer_mod_ring p` RING_HOMOMORPHISM_INTEGER_RING_OF_INT) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `integer_mod_ring p`;
                 `ring_of_int (integer_mod_ring p)`; `(:1)`]
    RING_HOMOMORPHISM_POLY_RINGS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_POW) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`ec_cubic(integer_ring,&0,B2,&0,B4,B6)`; `(p - 1) DIV 2`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `&0:int`; `B2:int`; `&0:int`; `B4:int`;
                   `B6:int`] EC_LINEAR_CUBIC) THEN
    REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `integer_mod_ring p`;
                 `ring_of_int (integer_mod_ring p)`;
                 `&0:int`; `B2:int`; `&0:int`; `B4:int`; `B6:int`]
    ECFBASE_LINEAR_CUBIC) THEN
  ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  REWRITE_TAC[INTEGER_MOD_RING_OF_INT; INTEGER_MOD_RING_CLAUSES;
              INT_REM_ZERO]);;

let HSE_DISC_REM = prove
 (`!p B2 B4 B6:int.
        ec_disc(integer_mod_ring p,ring_0(integer_mod_ring p),B2 rem &p,
                ring_0(integer_mod_ring p),B4 rem &p,B6 rem &p) =
        ring_of_int (integer_mod_ring p)
         (ec_disc(integer_ring,&0,B2,&0,B4,B6))`,
  REWRITE_TAC[GSYM GXA_EC_DISC_INT_EQ] THEN
  REWRITE_TAC[INTEGER_MOD_RING_OF_INT; INT_REM_ZERO;
              INTEGER_MOD_RING_CLAUSES]);;

let EC_HASSE_TRACE_CONG = prove
 (`!A1 A2 A3 A4 A6 p.
        prime p /\ ~(p = 2) /\
        ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6))
        ==> ((&p:int) divides
              coeff (p - 1)
               (ring_pow (poly_ring integer_ring (:1))
                  (ec_cubic(integer_ring,&0,ec_b2(integer_ring,A1,A2,A3,A4,A6),
                            &0,&8 * ec_b4(integer_ring,A1,A2,A3,A4,A6),
                            &16 * ec_b6(integer_ring,A1,A2,A3,A4,A6)))
                  ((p - 1) DIV 2)) <=>
             (&p:int) divides
              ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,
                       A4 rem &p,A6 rem &p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~((&p:int) divides
      ec_disc(integer_ring,&0,ec_b2(integer_ring,A1,A2,A3,A4,A6),&0,
              &8 * ec_b4(integer_ring,A1,A2,A3,A4,A6),
              &16 * ec_b6(integer_ring,A1,A2,A3,A4,A6)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[HSE_DISC_MODEL; PRIME_INT_DIVPROD_EQ] THEN
    REWRITE_TAC[GSYM num_divides] THEN
    MP_TAC(SPECL [`12`; `p:num`; `2`] PRIME_DIVEXP) THEN
    ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2] THEN
    CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `&0:int`;
    `ec_b2(integer_ring,A1,A2,A3,A4,A6)`; `&0:int`;
    `&8 * ec_b4(integer_ring,A1,A2,A3,A4,A6)`;
    `&16 * ec_b6(integer_ring,A1,A2,A3,A4,A6)`; `p:num`]
   EC_TRACE_INTEGRAL_MODEL_INVARIANT) THEN
  ASM_REWRITE_TAC[HSE_RATIONAL_MODEL; INT_REM_ZERO] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM(REWRITE_RULE[INTEGER_MOD_RING_CHAR]
    (ISPEC `integer_mod_ring p` RING_OF_INT_EQ_0))] THEN
  REWRITE_TAC[HSE_REDUCE_HASSE] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p`;
    `ec_b2(integer_ring,A1,A2,A3,A4,A6) rem &p`;
    `(&8 * ec_b4(integer_ring,A1,A2,A3,A4,A6)) rem &p`;
    `(&16 * ec_b6(integer_ring,A1,A2,A3,A4,A6)) rem &p`]
   EC_TRACE_HASSE_INVARIANT) THEN
  SUBGOAL_THEN
   `!x. x rem &p IN ring_carrier(integer_mod_ring p)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INTEGER_MOD_RING_OF_INT; RING_OF_INT]; ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
                 INTEGER_MOD_RING_CHAR; PRIME_IMP_NZ] THEN
    ASM_REWRITE_TAC[HSE_DISC_REM; RING_OF_INT_EQ_0; INTEGER_MOD_RING_CHAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_hasse (integer_mod_ring p)
     (ec_b2(integer_ring,A1,A2,A3,A4,A6) rem &p)
     ((&8 * ec_b4(integer_ring,A1,A2,A3,A4,A6)) rem &p)
     ((&16 * ec_b6(integer_ring,A1,A2,A3,A4,A6)) rem &p) IN
    ring_carrier(integer_mod_ring p)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_hasse] THEN MATCH_MP_TAC COEFF_IN_CARRIER_ALT THEN
    REWRITE_TAC[GSYM IN_POLY_RING_UNIV] THEN MATCH_MP_TAC RING_POW THEN
    MP_TAC(ISPECL
     [`integer_mod_ring p`; `ring_0(integer_mod_ring p)`;
      `ec_b2(integer_ring,A1,A2,A3,A4,A6) rem &p`;
      `ring_0(integer_mod_ring p)`;
      `(&8 * ec_b4(integer_ring,A1,A2,A3,A4,A6)) rem &p`;
      `(&16 * ec_b6(integer_ring,A1,A2,A3,A4,A6)) rem &p`]
     EC_LINEAR_CUBIC) THEN
    ASM_SIMP_TAC[RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p - 1) DIV (p - 1) = 1` ASSUME_TAC THENL
   [MATCH_MP_TAC DIV_REFL THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARD_INTEGER_MOD_RING; INTEGER_MOD_RING_CHAR; PRIME_IMP_NZ;
               RING_POW_1] THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 INTEGER_MOD_RING_CLAUSES))] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Height one at ordinary primes.                                            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Part 1: elementary facts. The only multiple of p in [2, 2p) is p; a       *)
(* finite sum of elements of P^n is in P^n; splitting two terms off a sum;   *)
(* P_n is a polynomial of degree at most N, and its value at t is            *)
(* sum_(d <= N) c_d t^d.                                                     *)
(* ------------------------------------------------------------------------- *)

let OGD_NDIV = prove
 (`!p j. 2 <= j /\ j < 2 * p /\ ~(j = p) ==> ~(p divides j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` SUBST_ALL_TAC) THEN
  UNDISCH_TAC `p * q < 2 * p` THEN
  REWRITE_TAC[ARITH_RULE `2 * (p:num) = p * 2`; LT_MULT_LCANCEL] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
   (ARITH_RULE `~((p:num) = 0) /\ q < 2 ==> q = 0 \/ q = 1`)) THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MULT_CLAUSES]) THEN ASM_ARITH_TAC);;

let OGD_PMULT_SUM = prove
 (`!(k:A ring) P n (f:num->A) s.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ FINITE s /\
        (!d. d IN s ==> nf_pmult k P n (f d))
        ==> nf_pmult k P n (ring_sum k s f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  REPLICATE_TAC 3 DISCH_TAC THEN
  SPEC_TAC(`s:num->bool`,`s:num->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[RING_SUM_CLAUSES; NF_PMULT_ZERO; FORALL_IN_INSERT] THEN
  MAP_EVERY X_GEN_TAC [`d:num`; `s:num->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(f:num->A) d IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[NFF_PMULT_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES] THEN MATCH_MP_TAC NF_PMULT_ADD THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

let OGD_RING_SUM_SPLIT = prove
 (`!(r:A ring) (s:num->bool) f i j v.
        FINITE s /\ i IN s /\ j IN s /\ ~(i = j) /\
        (!d. d IN s ==> f d IN ring_carrier r) /\ v IN ring_carrier r
        ==> ring_sum r s f =
            ring_add r
             (ring_sum r s (\d. if d = i then ring_0 r
                                else if d = j then ring_sub r (f j) v
                                else f d))
             (ring_add r (f i) v)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_add r ((f:num->A) i) v =
    ring_add r (ring_sum r s (\d. if d = i then f i else ring_0 r))
               (ring_sum r s (\d. if d = j then v else ring_0 (r:A ring)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RING_SUM_DELTA] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!d:num. d IN s
        ==> (if d = i then ring_0 r
             else if d = j then ring_sub r ((f:num->A) j) v else f d)
            IN ring_carrier r /\
            (if d = i then f i else ring_0 r) IN ring_carrier r /\
            (if d = j then v else ring_0 r) IN ring_carrier (r:A ring)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_0; RING_SUB];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `\d:num. if d = i then (f:num->A) i else ring_0 (r:A ring)`;
                 `\d:num. if d = j then v else ring_0 (r:A ring)`;
                 `s:num->bool`] RING_SUM_ADD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM) THEN BETA_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`;
    `\d. if d = i then ring_0 r
         else if d = j then ring_sub r (f j) v else (f:num->A) d`;
    `\d:num. ring_add r (if d = i then (f:num->A) i else ring_0 r)
                        (if d = j then v else ring_0 (r:A ring))`;
    `s:num->bool`] RING_SUM_ADD) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_ADD]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  ASM_CASES_TAC `d:num = i` THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[RING_ADD_LZERO; RING_ADD_RZERO; RING_0]; ALL_TAC] THEN
  ASM_CASES_TAC `d:num = j` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `(f:num->A) j IN ring_carrier r` MP_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `(v:A) IN ring_carrier r` THEN POP_ASSUM_LIST(K ALL_TAC) THEN
    SPEC_TAC(`(f:num->A) j`,`x:A`) THEN REPEAT STRIP_TAC THEN RING_TAC;
    ASM_SIMP_TAC[RING_ADD_LZERO; RING_ADD_RZERO; RING_0]]);;

let OGD_FMUL_POLY_FACTS = prove
 (`!(k:A ring) a b c N n.
        ec_fmul_poly k a b c N n IN ring_carrier(poly_ring k (:1)) /\
        poly_deg k (ec_fmul_poly k a b c N n) <= N`,
  REPLICATE_TAC 5 GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[ec_fmul_poly] THENL
   [REWRITE_TAC[POLY_DEG_0; LE_0] THEN
    MP_TAC(ISPEC `poly_ring (k:A ring) (:1)` RING_0) THEN
    REWRITE_TAC[CONJUNCT2 POLY_RING];
    ALL_TAC] THEN
  REWRITE_TAC[ec_fmul_step] THEN
  ABBREV_TAC
   `q = poly_extend (k,poly_ring k (:1)) (poly_const k)
          (\i:num. if i = 0 then ec_fmul_poly k a b c N n
                   else poly_var k one)
          (powser_trunc k N (ec_fgl k a b c)):(1->num)->A` THEN
  SUBGOAL_THEN `q IN ring_carrier(poly_ring (k:A ring) (:1))` ASSUME_TAC
  THENL [EXPAND_TAC "q" THEN REWRITE_TAC[POLY_EXTEND]; ALL_TAC] THEN
  SUBGOAL_THEN
   `powser_trunc k N q IN ring_carrier(poly_ring (k:A ring) (:1))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[POWSER_TRUNC_IN_CARRIER; FINITE_1; POLY_IN_POWSER_RING];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC POLY_DEG_LE_COEFF THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `powser_trunc k N q IN ring_carrier(poly_ring (k:A ring) (:1))` THEN
    SIMP_TAC[POLY_RING; IN_ELIM_THM; ring_polynomial];
    REWRITE_TAC[COEFF; powser_trunc; MONOMIAL_DEG_UNIVARIATE] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]]);;

let OGD_FMUL_EVAL_SUM = prove
 (`!(k:A ring) a b c N n t.
        t IN ring_carrier k
        ==> poly_evaluate k (ec_fmul_poly k a b c N n) (\i:1. t) =
            ring_sum k (0..N)
             (\d. ring_mul k (coeff d (ec_fmul_poly k a b c N n))
                             (ring_pow k t d))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM poly_eval] THEN
  MATCH_MP_TAC POLY_EVAL_COEFF THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `N:num`; `n:num`]
    OGD_FMUL_POLY_FACTS) THEN
  SIMP_TAC[POLY_RING; IN_ELIM_THM] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: for R in E_mu[p] with t = t(R), P_p(t) = sum c_j t^j              *)
(* (N = 2p) is in P^((2p+1) mu) and c_0 is too (R = O); the terms other than *)
(* p t and w t^p (w = w_(p-1), c_p = w + p d_p) lie in P^B for               *)
(* B <= min(e + 2 mu, 2p mu), so p t + w t^p is in P^B.                      *)
(* ------------------------------------------------------------------------- *)

let OGD_TERM_BOUND = prove
 (`!(k:A ring) P r p mu B t w (Q:(1->num)->A) d.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ 3 <= p /\
        nf_pmult k P r (ring_of_num k p) /\ ~(ring_of_num k p = ring_0 k) /\
        nf_pmult k P mu t /\ nf_pint k P w /\
        (!j. nf_pint k P (coeff j Q)) /\
        nf_pmult k P ((2 * p + 1) * mu) (coeff 0 Q) /\
        (!j. 2 <= j /\ j < 2 * p /\ ~(p divides j)
             ==> nf_pint k P (ring_div k (coeff j Q) (ring_of_num k p))) /\
        nf_pint k P
         (ring_div k (ring_sub k (coeff p Q) w) (ring_of_num k p)) /\
        B <= r + 2 * mu /\ B <= 2 * p * mu /\ d <= 2 * p
        ==> nf_pmult k P B
             (if d = 1 then ring_0 k
              else if d = p
              then ring_sub k (ring_mul k (coeff p Q) (ring_pow k t p))
                              (ring_mul k w (ring_pow k t p))
              else ring_mul k (coeff d Q) (ring_pow k t d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PMULT_CARRIER o
    check (fun th -> rand(concl th) = `t:A`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = `w:A`)) THEN
  SUBGOAL_THEN `!j. nf_pmult k P (j * mu) (ring_pow k (t:A) j)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NF_PMULT_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. coeff j (Q:(1->num)->A) IN ring_carrier k`
  ASSUME_TAC THENL [ASM_MESON_TAC[NFF_PINT_CARRIER]; ALL_TAC] THEN
  ASM_CASES_TAC `(d:num) = 1` THEN ASM_REWRITE_TAC[NF_PMULT_ZERO] THEN
  ASM_CASES_TAC `(d:num) = p` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN
     `ring_sub k (ring_mul k (coeff p Q) (ring_pow k t p))
                 (ring_mul k w (ring_pow k t p)) =
      ring_mul k (ring_sub k (coeff p Q) w) (ring_pow k (t:A) p)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUB_RDISTRIB THEN
      ASM_SIMP_TAC[RING_POW];
      ALL_TAC] THEN
    MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `(r:num) + p * mu` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `(r:num) + 2 * mu` THEN
      ASM_REWRITE_TAC[LE_ADD_LCANCEL; LE_MULT_RCANCEL] THEN
      UNDISCH_TAC `3 <= (p:num)` THEN ARITH_TAC;
      MATCH_MP_TAC NF_PMULT_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CNT_PMULT_FROM_DIV THEN
      EXISTS_TAC `ring_of_num k p:A` THEN
      ASM_SIMP_TAC[RING_SUB; RING_OF_NUM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(d:num) = 0 \/ (2 <= d /\ d < 2 * p) \/ d = 2 * p`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`(d:num) <= 2 * p`; `~((d:num) = 1)`] THEN
    ARITH_TAC;
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MATCH_MP_TAC NF_PMULT_MONO THEN
    EXISTS_TAC `(2 * p + 1) * mu + 0 * (mu:num)` THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `(B:num) <= 2 * p * mu` THEN ARITH_TAC;
      MATCH_MP_TAC NF_PMULT_MUL THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `(r:num) + d * mu` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `(r:num) + 2 * mu` THEN
      ASM_REWRITE_TAC[LE_ADD_LCANCEL; LE_MULT_RCANCEL];
      MATCH_MP_TAC NF_PMULT_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CNT_PMULT_FROM_DIV THEN
      EXISTS_TAC `ring_of_num k p:A` THEN
      ASM_SIMP_TAC[RING_OF_NUM] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC OGD_NDIV THEN ASM_REWRITE_TAC[]];
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `0 + (2 * p) * (mu:num)` THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `(B:num) <= 2 * p * mu` THEN ARITH_TAC;
      MATCH_MP_TAC NF_PMULT_MUL THEN ASM_REWRITE_TAC[NF_PMULT_0]]]);;

let OGD_PT_WT_PMULT = prove
 (`!(k:A ring) P a b c p R mu B.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ring_char(nf_residue_field k P) = p /\
        ~(p = 2) /\ nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
        R IN ec_tors(k,ring_0 k,a,ring_0 k,b,c) p /\
        1 <= mu /\ nf_ec_filt k P mu R /\
        B <= ramification_index (integer_ring,ring_of_integers k)
               (ring_of_int k) P + 2 * mu /\
        B <= 2 * p * mu
        ==> nf_pmult k P B
             (ring_add k (ring_mul k (ring_of_num k p) (nf_ec_tcoord k R))
                (ring_mul k (coeff (p - 1) (ec_fdiff k a b c))
                            (ring_pow k (nf_ec_tcoord k R) p)))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `r = ramification_index (integer_ring,ring_of_integers k)
                    (ring_of_int k) (P:A->bool)` THEN
  ABBREV_TAC `t = nf_ec_tcoord k (R:(A#A)option)` THEN
  ABBREV_TAC `w = coeff (p - 1) (ec_fdiff k a b (c:A))` THEN
  ABBREV_TAC `Q = ec_fmul_poly k a b c (2 * p) p:(1->num)->A` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun v -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = v))) [`a:A`; `b:A`; `c:A`] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_CHAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT2)) THEN
  SUBGOAL_THEN `3 <= p /\ ~(p = 0)` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    UNDISCH_TAC `~(p = 2)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num k p IN ring_carrier k /\
    ~(ring_of_num k p = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_OF_NUM; RING_OF_NUM_EQ_0] THEN
    FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [number_field] o
      check (fun th -> concl th = `number_field (k:A ring)`)) THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `nf_pmult k P r (ring_of_num k p:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NF_PMULT_VALUATION; INT_LE_REFL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `mu:num`; `R:(A#A)option`]
    SVA_FILT_TCOORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PMULT_CARRIER o
    check (fun th -> rand(concl th) = `t:A`)) THEN
  SUBGOAL_THEN `nf_pint k P (w:A)` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN REWRITE_TAC[COEFF] THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `{x:A | nf_pint k P x}`;
                   `\v:1. p - 1`] EC_FDIFF_INTEGRAL) THEN
    ASM_SIMP_TAC[SVB_PINT_SUBRING; IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = `w:A`)) THEN
  SUBGOAL_THEN `!j. nf_pint k P (coeff j (Q:(1->num)->A))` ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "Q" THEN REWRITE_TAC[COEFF] THEN
    MP_TAC(ISPECL [`k:A ring`; `{x:A | nf_pint k P x}`; `a:A`; `b:A`;
                   `c:A`; `2 * p`; `p:num`; `\v:1. (j:num)`]
      EC_FMUL_POLY_INTEGRAL) THEN
    ASM_SIMP_TAC[SVB_PINT_SUBRING; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. coeff j (Q:(1->num)->A) IN ring_carrier k`
  ASSUME_TAC THENL [ASM_MESON_TAC[NFF_PINT_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `2 * p`;
                 `p:num`] EC_FMUL_POLY_PRIME_COEFFS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) NONE p =
    NONE:(A#A)option`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                   `c:A`] EC_GROUP) THEN
    ASM_REWRITE_TAC[RING_0] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 th))]) THEN
    REWRITE_TAC[GROUP_POW_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `2 * p`;
                 `mu:num`; `NONE:(A#A)option`; `p:num`]
    EC_FMUL_POLY_APPROX) THEN
  ASM_REWRITE_TAC[CONJUNCT1 ec_curve; CONJUNCT1 nf_ec_filt;
                  CONJUNCT1 nf_ec_tcoord] THEN
  MP_TAC(ISPECL [`k:A ring`; `(:1)`; `Q:(1->num)->A`] POLY_EVALUATE_AT_0) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "Q" THEN REWRITE_TAC[OGD_FMUL_POLY_FACTS]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(Q:(1->num)->A) monomial_1 = coeff 0 Q` SUBST1_TAC THENL
   [REWRITE_TAC[COEFF_0]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP NF_PMULT_NEG) THEN
  ASM_SIMP_TAC[RING_SUB_LZERO; RING_NEG_NEG] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `2 * p`;
                 `mu:num`; `R:(A#A)option`; `p:num`]
    EC_FMUL_POLY_APPROX) THEN
  UNDISCH_TAC `R IN ec_tors(k:A ring,ring_0 k,a,ring_0 k,b,c) p` THEN
  REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[CONJUNCT1 nf_ec_tcoord] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `2 * p`; `p:num`; `t:A`]
    OGD_FMUL_EVAL_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `0..2 * p`;
    `\d. ring_mul k (coeff d Q) (ring_pow k t d):A`; `1:num`; `p:num`;
    `ring_mul k w (ring_pow k t p):A`] OGD_RING_SUM_SPLIT)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; NFF_PINT_CARRIER] THEN
    UNDISCH_TAC `3 <= p` THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RING_POW_1] THEN
  ABBREV_TAC
   `g = ring_sum k (0..2 * p)
         (\d. if d = 1 then ring_0 k
              else if d = p
              then ring_sub k (ring_mul k (coeff p Q) (ring_pow k t p))
                              (ring_mul k w (ring_pow k t p))
              else ring_mul k (coeff d Q) (ring_pow k t d)):A` THEN
  ABBREV_TAC
   `z = ring_add k (ring_mul k (ring_of_num k p) t)
                   (ring_mul k w (ring_pow k t p)):A` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `nf_pmult k P B (g:A)` ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN MATCH_MP_TAC OGD_PMULT_SUM THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0] THEN
    X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC OGD_TERM_BOUND THEN EXISTS_TAC `r:num` THEN
    EXISTS_TAC `mu:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:A) IN ring_carrier k /\ (z:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "g" THEN REWRITE_TAC[RING_SUM];
      EXPAND_TAC "z" THEN RING_CARRIER_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `z = ring_sub k (ring_neg k (ring_sub k (ring_0 k) (ring_add k g z)))
                   (g:A)`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(g:A) IN ring_carrier k`; `(z:A) IN ring_carrier k`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT DISCH_TAC THEN RING_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NF_PMULT_SUB THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NF_PMULT_NEG THEN
  MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `(2 * p + 1) * (mu:num)` THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(B:num) <= 2 * p * mu` THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Part 4: the level of a nonzero p-torsion point of exact level mu.         *)
(* With e = v_P(p): p t has valuation e + mu. If w is a P-unit, w t^p has    *)
(* valuation p mu, so e + mu = p mu (else p t + w t^p would have valuation  *)
(* min(e + mu, p mu)), and p / t^(p-1) == -w mod P. If w is in P and         *)
(* e <= (p - 1) mu, p t is the only term of least valuation.                 *)
(* ------------------------------------------------------------------------- *)

let OGD_FACTOR_ID = prove
 (`!k:A ring u s t w.
        u IN ring_carrier k /\ s IN ring_carrier k /\ t IN ring_carrier k /\
        w IN ring_carrier k
        ==> ring_add k (ring_mul k (ring_mul k u s) t)
                       (ring_mul k w (ring_mul k t s)) =
            ring_mul k (ring_mul k t s) (ring_add k u w)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let OGD_ADD_SUB_ID = prove
 (`!k:A ring x y.
        x IN ring_carrier k /\ y IN ring_carrier k
        ==> x = ring_sub k (ring_add k x y) y /\
            ring_sub k x (ring_neg k y) = ring_add k x y`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let EC_FILT_GOOD_TORSION_LEVEL = prove
 (`!(k:A ring) P a b c p R mu.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ring_char(nf_residue_field k P) = p /\
        ~(p = 2) /\ nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
        R IN ec_tors(k,ring_0 k,a,ring_0 k,b,c) p /\ ~(R = NONE) /\
        1 <= mu /\ nf_ec_filt k P mu R /\
        ~nf_pmult k P (mu + 1) (nf_ec_tcoord k R)
        ==> (~nf_pmult k P 1 (coeff (p - 1) (ec_fdiff k a b c))
             ==> (p - 1) * mu =
                 ramification_index (integer_ring,ring_of_integers k)
                   (ring_of_int k) P /\
                 nf_pint k P
                  (ring_div k (ring_of_num k p)
                              (ring_pow k (nf_ec_tcoord k R) (p - 1))) /\
                 nf_residue k P
                  (ring_div k (ring_of_num k p)
                              (ring_pow k (nf_ec_tcoord k R) (p - 1))) =
                 nf_residue k P
                  (ring_neg k (coeff (p - 1) (ec_fdiff k a b c)))) /\
            (nf_pmult k P 1 (coeff (p - 1) (ec_fdiff k a b c))
             ==> (p - 1) * mu <
                 ramification_index (integer_ring,ring_of_integers k)
                   (ring_of_int k) P)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `r = ramification_index (integer_ring,ring_of_integers k)
                    (ring_of_int k) (P:A->bool)` THEN
  ABBREV_TAC `t = nf_ec_tcoord k (R:(A#A)option)` THEN
  ABBREV_TAC `w = coeff (p - 1) (ec_fdiff k a b (c:A))` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun v -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = v))) [`a:A`; `b:A`; `c:A`] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_CHAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT2)) THEN
  SUBGOAL_THEN `3 <= p /\ ~(p = 0)` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    UNDISCH_TAC `~(p = 2)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num k p IN ring_carrier k /\
    ~(ring_of_num k p = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_OF_NUM; RING_OF_NUM_EQ_0] THEN
    FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [number_field] o
      check (fun th -> concl th = `number_field (k:A ring)`)) THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `mu:num`; `R:(A#A)option`]
    SVA_FILT_TCOORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `mu:num`; `t:A`]
    NWA_PMULT_EXACT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PMULT_CARRIER o
    check (fun th -> rand(concl th) = `t:A`)) THEN
  SUBGOAL_THEN `nf_pint k P (w:A)` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN REWRITE_TAC[COEFF] THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `{x:A | nf_pint k P x}`;
                   `\v:1. p - 1`] EC_FDIFF_INTEGRAL) THEN
    ASM_SIMP_TAC[SVB_PINT_SUBRING; IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = `w:A`)) THEN
  SUBGOAL_THEN
   `!B. B <= r + 2 * mu /\ B <= 2 * p * mu
        ==> nf_pmult k P B
             (ring_add k (ring_mul k (ring_of_num k p) t)
                         (ring_mul k w (ring_pow k (t:A) p)))`
  (LABEL_TAC "key") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `p:num`;
                   `R:(A#A)option`; `mu:num`; `B:num`] OGD_PT_WT_PMULT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p * mu = 0) /\ mu <= p * mu` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MULT_EQ_0] THEN CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`~(p = 0)`; `1 <= mu`] THEN ARITH_TAC;
      GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `mu = 1 * mu`] THEN
      REWRITE_TAC[LE_MULT_RCANCEL] THEN UNDISCH_TAC `3 <= p` THEN
      ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_num k p:A`; `t:A`;
                 `&r:int`; `&mu:int`] CNT_VAL_MUL) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_ADD] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `t:A`; `&mu:int`; `p:num`]
    CNT_VAL_POW) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_MUL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `nf_pmult k P (p * mu) (ring_pow k (t:A) p)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NF_PMULT_VALUATION; INT_LE_REFL]; ALL_TAC] THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(p - 1) * mu + mu = p * mu` ASSUME_TAC THENL
     [SUBGOAL_THEN `p = SUC(p - 1)`
       (fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [th]) THENL
       [UNDISCH_TAC `3 <= p` THEN ARITH_TAC; REWRITE_TAC[MULT_CLAUSES]];
      ALL_TAC] THEN
    REMOVE_THEN "key" (MP_TAC o SPEC `r + mu + 1`) THEN ANTS_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`r <= (p - 1) * mu`; `(p - 1) * mu + mu = p * mu`; `1 <= mu`;
        `~(p * mu = 0)`] THEN
      SPEC_TAC(`(p - 1) * mu`,`x:num`) THEN
      SPEC_TAC(`(p:num) * mu`,`y:num`) THEN
      ARITH_TAC;
      DISCH_TAC] THEN
    SUBGOAL_THEN `nf_pmult k P (r + mu + 1) (ring_mul k w (ring_pow k t p):A)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `1 + p * mu` THEN
      CONJ_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`r <= (p - 1) * mu`; `(p - 1) * mu + mu = p * mu`] THEN
        SPEC_TAC(`(p - 1) * mu`,`x:num`) THEN
        SPEC_TAC(`(p:num) * mu`,`y:num`) THEN ARITH_TAC;
        MATCH_MP_TAC NF_PMULT_MUL THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `r + mu + 1`;
     `ring_add k (ring_mul k (ring_of_num k p) t)
                 (ring_mul k w (ring_pow k t p)):A`;
     `ring_mul k w (ring_pow k t p):A`] NF_PMULT_SUB) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_mul k (ring_of_num k p) t:A`;
                   `ring_mul k w (ring_pow k t p):A`] OGD_ADD_SUB_ID) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_POW]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    ASM_SIMP_TAC[NF_PMULT_VALUATION] THEN
    REWRITE_TAC[INT_OF_NUM_LE] THEN ARITH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `w:A`] NF_PINT_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `w:A`; `ring_pow k t p:A`;
                 `&0:int`; `&(p * mu):int`] CNT_VAL_MUL) THEN
  ASM_REWRITE_TAC[INT_ADD_LID] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(r:num) + mu = p * mu` ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `~(x < y) /\ ~(y < x) ==> (x:num) = y`) THEN
    CONJ_TAC THEN DISCH_TAC THENL
     [USE_THEN "key" (MP_TAC o SPEC `r + mu + 1`) THEN ANTS_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`r + mu < (p:num) * mu`; `1 <= mu`] THEN
        SPEC_TAC(`(p:num) * mu`,`y:num`) THEN ARITH_TAC;
        DISCH_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `r + mu:num`; `p * mu:num`;
        `r + mu + 1:num`; `ring_mul k (ring_of_num k p) t:A`;
        `ring_mul k w (ring_pow k t p):A`] CNT_PMULT_ADD_DISTINCT) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
        UNDISCH_TAC `r + mu < (p:num) * mu` THEN ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[ARITH_RULE `(a:num) <= MIN b c <=> a <= b /\ a <= c`] THEN
      ARITH_TAC;
      USE_THEN "key" (MP_TAC o SPEC `p * mu + 1`) THEN ANTS_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`(p:num) * mu < r + mu`; `~(p * mu = 0)`] THEN
        SPEC_TAC(`(p:num) * mu`,`y:num`) THEN ARITH_TAC;
        DISCH_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `r + mu:num`; `p * mu:num`;
        `p * mu + 1:num`; `ring_mul k (ring_of_num k p) t:A`;
        `ring_mul k w (ring_pow k t p):A`] CNT_PMULT_ADD_DISTINCT) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
        UNDISCH_TAC `(p:num) * mu < r + mu` THEN ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[ARITH_RULE `(a:num) <= MIN b c <=> a <= b /\ a <= c`] THEN
      ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p - 1) * mu = r` ASSUME_TAC THENL
   [UNDISCH_TAC `(r:num) + mu = p * mu` THEN UNDISCH_TAC `3 <= p` THEN
    REWRITE_TAC[RIGHT_SUB_DISTRIB; MULT_CLAUSES] THEN ARITH_TAC;
    ASM_REWRITE_TAC[]] THEN
  ABBREV_TAC `u = ring_div k (ring_of_num k p) (ring_pow k t (p - 1)):A` THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `t:A`; `&mu:int`; `p - 1`]
    CNT_VAL_POW) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_MUL] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_num k p:A`;
    `ring_pow k t (p - 1):A`; `&r:int`; `&r:int`] CNT_VAL_DIV) THEN
  ASM_REWRITE_TAC[INT_SUB_REFL] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`] CNT_VAL_ZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "key" (MP_TAC o SPEC `(p:num) * mu + mu`) THEN ANTS_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`(r:num) + mu = p * mu`; `(mu:num) <= p * mu`] THEN
    SPEC_TAC(`(p:num) * mu`,`y:num`) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k (ring_mul k (ring_of_num k p) t)
               (ring_mul k w (ring_pow k t p)) =
    ring_mul k (ring_pow k t p) (ring_add k u w):A`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `ring_of_num k p = ring_mul k u (ring_pow k t (p - 1)):A`
    SUBST1_TAC THENL
     [EXPAND_TAC "u" THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC FIELD_DIV_RMUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_pow k t p = ring_mul k t (ring_pow k t (p - 1)):A`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `p = SUC(p - 1)`
       (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
       [UNDISCH_TAC `3 <= p` THEN ARITH_TAC; REWRITE_TAC[ring_pow]];
      ALL_TAC] THEN
    MATCH_MP_TAC OGD_FACTOR_ID THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `p * mu:num`; `mu:num`;
                 `ring_pow k t p:A`; `ring_add k u w:A`] CNT_PMULT_CANCEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_ADD; RING_POW]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`; `ring_neg k w:A`]
    NF_RESIDUE_EQ) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A`; `w:A`] OGD_ADD_SUB_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `mu:num` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Part 5: counting E_1[p] when w is a P-unit: every nonzero point has exact *)
(* level e / (p - 1), and the ratios of the t-coordinates to one of them are *)
(* distinct (p - 1)-th roots of unity mod P (CNT_TCOORD_DIFF,                *)
(* CNT_RATIO_ROOT).                                                          *)
(* ------------------------------------------------------------------------- *)

let OGD_LEVEL_EXISTS = prove
 (`!(k:A ring) P a b c q R.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ring_char(nf_residue_field k P) = q /\
        ~(q = 2) /\ nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
        ~nf_pmult k P 1 (coeff (q - 1) (ec_fdiff k a b c)) /\
        R IN ec_tors(k,ring_0 k,a,ring_0 k,b,c) q /\ ~(R = NONE) /\
        nf_ec_filt k P 1 R
        ==> ?mu. 1 <= mu /\
                 (q - 1) * mu =
                 ramification_index (integer_ring,ring_of_integers k)
                   (ring_of_int k) P /\
                 nf_ec_filt k P mu R /\
                 ~nf_pmult k P (mu + 1) (nf_ec_tcoord k R) /\
                 nf_pint k P
                  (ring_div k (ring_of_num k q)
                              (ring_pow k (nf_ec_tcoord k R) (q - 1))) /\
                 nf_residue k P
                  (ring_div k (ring_of_num k q)
                              (ring_pow k (nf_ec_tcoord k R) (q - 1))) =
                 nf_residue k P
                  (ring_neg k (coeff (q - 1) (ec_fdiff k a b c)))`,
  REPEAT GEN_TAC THEN SPEC_TAC(`R:(A#A)option`,`R:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x:A,y:A))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `SOME(x:A,y:A) IN ec_tors(k,ring_0 k,a,ring_0 k,b,c) q` THEN
    SIMP_TAC[ec_tors; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `x:A`; `y:A`]
    NF_EC_FILT_MAXLEVEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `nu:num` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  EXISTS_TAC `nu:num` THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `q:num`;
                 `SOME(x:A,y:A)`; `nu:num`] EC_FILT_GOOD_TORSION_LEVEL) THEN
  ASM_REWRITE_TAC[nf_ec_tcoord; option_DISTINCT] THEN SIMP_TAC[]);;

let OGD_CARD_NONZERO = prove
 (`!(k:A ring) P a b c q.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ring_char(nf_residue_field k P) = q /\
        ~(q = 2) /\ nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
        ~nf_pmult k P 1 (coeff (q - 1) (ec_fdiff k a b c))
        ==> FINITE {R | R IN ec_tors(k,ring_0 k,a,ring_0 k,b,c) q /\
                        nf_ec_filt k P 1 R /\ ~(R = NONE)} /\
            CARD {R | R IN ec_tors(k,ring_0 k,a,ring_0 k,b,c) q /\
                      nf_ec_filt k P 1 R /\ ~(R = NONE)} <= q - 1`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `w = coeff (q - 1) (ec_fdiff k a b (c:A))` THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun v -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = v))) [`a:A`; `b:A`; `c:A`] THEN
  SUBGOAL_THEN `nf_pint k P (w:A)` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN REWRITE_TAC[COEFF] THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `{x:A | nf_pint k P x}`;
                   `\v:1. q - 1`] EC_FDIFF_INTEGRAL) THEN
    ASM_SIMP_TAC[SVB_PINT_SUBRING; IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = `w:A`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_CHAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `3 <= q` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    UNDISCH_TAC `~(q = 2)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (ec_tors(k:A ring,ring_0 k,a,ring_0 k,b,c) q)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                   `c:A`; `q:num`] EC_TORSION_CARD_LE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_0] THEN UNDISCH_TAC `3 <= q` THEN ARITH_TAC;
      SIMP_TAC[ec_tors]];
    ALL_TAC] THEN
  ABBREV_TAC
   `S = {R | R IN ec_tors(k:A ring,ring_0 k,a,ring_0 k,b,c) q /\
             nf_ec_filt k P 1 R /\ ~(R = NONE)}` THEN
  SUBGOAL_THEN `FINITE (S:(A#A)option->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `ec_tors(k:A ring,ring_0 k,a,ring_0 k,b,c) q` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "S" THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `S:(A#A)option->bool = {}` THENL
   [ASM_REWRITE_TAC[CARD_CLAUSES; LE_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `R0:(A#A)option` o
    REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
  SUBGOAL_THEN
   `R0 IN ec_tors(k:A ring,ring_0 k,a,ring_0 k,b,c) q /\
    nf_ec_filt k P 1 R0 /\ ~(R0 = NONE)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(R0:(A#A)option) IN S` THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `q:num`;
                 `R0:(A#A)option`] OGD_LEVEL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `mu:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!R. R IN (S:(A#A)option->bool)
        ==> nf_pmult (k:A ring) P mu (nf_ec_tcoord k R) /\
            nf_ec_filt k P mu R /\
            ~nf_pmult k P (mu + 1) (nf_ec_tcoord k R) /\
            nf_pint k P
             (ring_div k (ring_of_num k q)
                         (ring_pow k (nf_ec_tcoord k R) (q - 1))) /\
            nf_residue k P
             (ring_div k (ring_of_num k q)
                         (ring_pow k (nf_ec_tcoord k R) (q - 1))) =
            nf_residue k P (ring_neg k w)`
  (LABEL_TAC "all") THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `R:(A#A)option` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `q:num`;
                   `R:(A#A)option`] OGD_LEVEL_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `nu:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `nu:num = mu` SUBST_ALL_TAC THENL
     [UNDISCH_TAC
       `(q - 1) * nu = ramification_index (integer_ring,ring_of_integers k)
                         (ring_of_int k) (P:A->bool)` THEN
      UNDISCH_TAC
       `(q - 1) * mu = ramification_index (integer_ring,ring_of_integers k)
                         (ring_of_int k) (P:A->bool)` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[EQ_MULT_LCANCEL] THEN
      UNDISCH_TAC `3 <= q` THEN ARITH_TAC;
      ASM_SIMP_TAC[SVA_FILT_TCOORD]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `w:A`] NF_PINT_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_neg k w:A`] CNT_VAL_ZERO) THEN
  ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0; NUMBER_FIELD_VALUATION_NEG] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`nf_residue_field (k:A ring) P`; `q - 1`]
    ROOTS_OF_UNITY_BOUND) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NF_RESIDUE_FIELD; FIELD_IMP_INTEGRAL_DOMAIN] THEN
    UNDISCH_TAC `3 <= q` THEN ARITH_TAC;
    STRIP_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC
   `CARD {z | z IN ring_carrier(nf_residue_field (k:A ring) P) /\
              ring_pow (nf_residue_field k P) z (q - 1) =
              ring_1 (nf_residue_field k P)}` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC
   `CARD (IMAGE (\R. nf_residue k P
                      (ring_div k (nf_ec_tcoord k R)
                                  (nf_ec_tcoord k (R0:(A#A)option))))
                (S:(A#A)option->bool))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`x:(A#A)option`; `y:(A#A)option`] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!Q. Q IN ec_tors(k:A ring,ring_0 k,a,ring_0 k,b,c) q /\
          nf_ec_filt k P 1 Q /\ ~(Q = NONE)
          ==> nf_ec_filt k P mu Q /\
              ~nf_pmult k P (mu + 1) (nf_ec_tcoord k Q)`
    ASSUME_TAC THENL
     [X_GEN_TAC `Q:(A#A)option` THEN STRIP_TAC THEN
      USE_THEN "all" (MP_TAC o SPEC `Q:(A#A)option`) THEN
      EXPAND_TAC "S" THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY (fun t -> UNDISCH_TAC (mk_comb(mk_comb(`(IN):(A#A)option->
        ((A#A)option->bool)->bool`,t),`S:(A#A)option->bool`)) THEN
      EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC)
     [`x:(A#A)option`; `y:(A#A)option`] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `q:num`;
                   `mu:num`; `x:(A#A)option`; `y:(A#A)option`]
      CNT_TCOORD_DIFF) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY (fun t -> USE_THEN "all" (MP_TAC o SPEC t) THEN
      EXPAND_TAC "S" THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[IN_ELIM_THM]; STRIP_TAC])
     [`x:(A#A)option`; `y:(A#A)option`; `R0:(A#A)option`] THEN
    MAP_EVERY (fun t -> MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `q:num`;
        `ring_neg k w:A`;
        `nf_ec_tcoord k (R0:(A#A)option)`; t; `mu:num`] CNT_RATIO_ROOT) THEN
      ASM_REWRITE_TAC[RING_OF_NUM] THEN STRIP_TAC)
     [`nf_ec_tcoord k (x:(A#A)option)`;
      `nf_ec_tcoord k (y:(A#A)option)`] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `mu:num`;
                   `nf_ec_tcoord k (R0:(A#A)option)`] NWA_PMULT_EXACT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PMULT_CARRIER o
      check (fun th -> rand(concl th) = t)))
     [`nf_ec_tcoord k (x:(A#A)option)`;
      `nf_ec_tcoord k (y:(A#A)option)`;
      `nf_ec_tcoord k (R0:(A#A)option)`] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
      `ring_div k (nf_ec_tcoord k x) (nf_ec_tcoord k R0):A`;
      `ring_div k (nf_ec_tcoord k y) (nf_ec_tcoord k R0):A`]
      NF_RESIDUE_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_sub k (nf_ec_tcoord k x) (nf_ec_tcoord k y) =
      ring_mul k (nf_ec_tcoord k R0)
       (ring_sub k (ring_div k (nf_ec_tcoord k x) (nf_ec_tcoord k R0))
                   (ring_div k (nf_ec_tcoord k y) (nf_ec_tcoord k R0))):A`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_SUB_LDISTRIB; RING_DIV; FIELD_DIV_LMUL];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `mu:num`; `1`;
      `nf_ec_tcoord k (R0:(A#A)option)`;
      `ring_sub k (ring_div k (nf_ec_tcoord k x) (nf_ec_tcoord k R0))
                  (ring_div k (nf_ec_tcoord k y) (nf_ec_tcoord k R0)):A`]
      NF_PMULT_MUL) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CARD_SUBSET THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
    MAP_EVERY (fun t -> USE_THEN "all" (MP_TAC o SPEC t) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC])
     [`R:(A#A)option`; `R0:(A#A)option`] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `q:num`;
      `ring_neg k w:A`;
      `nf_ec_tcoord k (R0:(A#A)option)`; `nf_ec_tcoord k (R:(A#A)option)`;
      `mu:num`] CNT_RATIO_ROOT) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[NF_RESIDUE]]);;

let EC_FILT_GOOD_TORSION_CARD = prove
 (`!(k:A ring) P a b c p.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ring_char(nf_residue_field k P) = p /\
        ~(p = 2) /\ nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
        ~nf_pmult k P 1 (coeff (p - 1) (ec_fdiff k a b c))
        ==> FINITE {R | R IN ec_tors(k,ring_0 k,a,ring_0 k,b,c) p /\
                        nf_ec_filt k P 1 R} /\
            CARD {R | R IN ec_tors(k,ring_0 k,a,ring_0 k,b,c) p /\
                      nf_ec_filt k P 1 R} <= p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `p:num`]
    OGD_CARD_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_CHAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ o CONJUNCT1) THEN
  MATCH_MP_TAC(MESON[FINITE_SUBSET; CARD_SUBSET; LE_TRANS]
   `!s t:(A#A)option->bool n.
        FINITE t /\ CARD t <= n /\ s SUBSET t
        ==> FINITE s /\ CARD s <= n`) THEN
  EXISTS_TAC
   `(NONE:(A#A)option) INSERT
    {R | R IN ec_tors(k,ring_0 k,a,ring_0 k,b,c) p /\
         nf_ec_filt k P 1 R /\ ~(R = NONE)}` THEN
  ASM_SIMP_TAC[FINITE_INSERT; CARD_CLAUSES; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`~(p = 0)`;
      `CARD {R | R IN ec_tors(k:A ring,ring_0 k,a,ring_0 k,b,c) p /\
                 nf_ec_filt k P 1 R /\ ~(R = NONE)} <= p - 1`] THEN
    ARITH_TAC;
    REWRITE_TAC[SUBSET; IN_INSERT; IN_ELIM_THM] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Part 6: over Q-bar. The Hasse coefficient of an integral cubic maps to   *)
(* that of its image in any ring; for y^2 = x^3 + a x^2 + b x + c with      *)
(* integers a, b, c and p odd not dividing the Hasse coefficient, at most p *)
(* points of E[p] are O or have x not in v (EC_VREDUCE_NUMBER_FIELD,        *)
(* EC_FDIFF_HASSE and EC_FILT_GOOD_TORSION_CARD in a number field, as in    *)
(* ASM_NODAL_KERNEL_CARD). For p = 2: an odd trace forces a1 odd            *)
(* (EC_SUPERSINGULAR_CHAR2), so 2 does not divide c4.                       *)
(* ------------------------------------------------------------------------- *)

let OGD_CUBIC_POW_INT = prove
 (`!(K:A ring) a b c n d.
        coeff d (ring_pow (poly_ring K (:1))
                   (ec_cubic(K,ring_0 K,ring_of_int K a,ring_0 K,
                             ring_of_int K b,ring_of_int K c)) n) =
        ring_of_int K
         (coeff d (ring_pow (poly_ring integer_ring (:1))
                     (ec_cubic(integer_ring,&0,a,&0,b,c)) n))`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM COEFF_COMPOSE] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPEC `K:A ring` RING_HOMOMORPHISM_INTEGER_RING_OF_INT) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `K:A ring`; `ring_of_int (K:A ring)`;
                 `(:1)`] RING_HOMOMORPHISM_POLY_RINGS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_POW) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`ec_cubic(integer_ring,&0,a,&0,b,c)`; `n:num`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `&0:int`; `a:int`; `&0:int`; `b:int`;
                   `c:int`] EC_LINEAR_CUBIC) THEN
    REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `K:A ring`; `ring_of_int (K:A ring)`;
                 `&0:int`; `a:int`; `&0:int`; `b:int`; `c:int`]
    ECFBASE_LINEAR_CUBIC) THEN
  ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REWRITE_TAC[RING_OF_INT_0]);;

let OGD_SHORT_KERNEL_CARD = prove
 (`!(k:A ring) a b c p v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,&0,a,&0,b,c) = &0) /\
        prime p /\ ~(p = 2) /\
        ~((&p:int) divides
          coeff (p - 1)
           (ring_pow (poly_ring integer_ring (:1))
              (ec_cubic(integer_ring,&0,a,&0,b,c)) ((p - 1) DIV 2))) /\
        valuation_lies_over k (v,m) p
        ==> FINITE {R | R IN ec_tors (k,ring_0 k,ring_of_int k a,ring_0 k,
                                      ring_of_int k b,ring_of_int k c) p /\
                        (R = NONE \/ ?x y. R = SOME(x,y) /\ ~(x IN v))} /\
            CARD {R | R IN ec_tors (k,ring_0 k,ring_of_int k a,ring_0 k,
                                    ring_of_int k b,ring_of_int k c) p /\
                      (R = NONE \/ ?x y. R = SOME(x,y) /\ ~(x IN v))} <= p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `&0:int`; `a:int`; `&0:int`; `b:int`; `c:int`;
                 `p:num`; `p:num`; `v:A->bool`; `m:A->bool`]
    EC_VREDUCE_NUMBER_FIELD) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ; RING_OF_INT_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `e:A->bool`]
    ASM_NF_INT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:int`; `b:int`; `c:int`; `p:num`; `v:A->bool`;
                 `m:A->bool`; `e:A->bool`] ASM_KERNEL_TRANSFER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `field(subfield_generated k (e:A->bool)) /\
    ring_char(subfield_generated k (e:A->bool)) = 0`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; RING_CHAR_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc(subfield_generated k e,ring_0 k,ring_of_int k a,ring_0 k,
              ring_of_int k b,ring_of_int k c) = ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`; `&0:int`; `a:int`;
                   `&0:int`; `b:int`; `c:int`] GXA_EC_DISC_INT) THEN
    ASM_REWRITE_TAC[RING_OF_INT_SUBFIELD_GENERATED; RING_OF_INT_0;
                    CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~nf_pmult (subfield_generated k e)
      (m INTER ring_carrier(ring_of_integers
                             (subfield_generated k (e:A->bool)))) 1
      (coeff (p - 1)
        (ec_fdiff (subfield_generated k e) (ring_of_int k a)
                  (ring_of_int k b) (ring_of_int k c)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`; `ring_of_int k a:A`;
                   `ring_of_int k b:A`; `ring_of_int k c:A`; `p:num`]
      EC_FDIFF_HASSE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `!z. ring_of_int k z IN (e:A->bool)`
       (fun th -> REWRITE_TAC[th]) THENL
       [GEN_TAC THEN
        MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`; `z:int`]
          RING_OF_INT) THEN
        ASM_REWRITE_TAC[RING_OF_INT_SUBFIELD_GENERATED];
        ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_ODD o
        check (fun th -> concl th = `prime p`)) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`; `a:int`; `b:int`;
                   `c:int`; `(p - 1) DIV 2`; `p - 1`] OGD_CUBIC_POW_INT) THEN
    REWRITE_TAC[RING_OF_INT_SUBFIELD_GENERATED] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`;
                 `m INTER ring_carrier(ring_of_integers
                                       (subfield_generated k (e:A->bool)))`;
                 `ring_of_int k a:A`; `ring_of_int k b:A`; `ring_of_int k c:A`;
                 `p:num`] EC_FILT_GOOD_TORSION_CARD) THEN
  REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let OGD_TWO_C4 = prove
 (`!A1 A2 A3 A4 A6.
        ~((&2:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        ~((&2:int) divides
          ec_trace(integer_mod_ring 2,A1 rem &2,A2 rem &2,A3 rem &2,
                   A4 rem &2,A6 rem &2))
        ==> ~((&2:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`2`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`]
    GXB_FQ) THEN
  ASM_REWRITE_TAC[PRIME_2] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_mod_ring 2`; `A1 rem &2`; `A2 rem &2`; `A3 rem &2`;
                 `A4 rem &2`; `A6 rem &2`] EC_SUPERSINGULAR_CHAR2) THEN
  ASM_REWRITE_TAC[ec_supersingular; INTEGER_MOD_RING_CLAUSES;
                  INT_REM_EQ_0] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `~((&2:int) divides A1)` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC INT_PRIME_DIVPOW THEN EXISTS_TAC `4` THEN
  REWRITE_TAC[INT_PRIME; PRIME_2] THEN
  UNDISCH_TAC `(&2:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)` THEN
  REWRITE_TAC[ec_c4; ec_b2; ec_b4; ring_sub; INTEGER_RING;
              INTEGER_RING_OF_NUM; INTEGER_RING_POW; int_divides] THEN
  DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN
  EXISTS_TAC
   `d - (&4 * A1 pow 2 * A2 + &8 * A2 pow 2 - &24 * A4 - &12 * A1 * A3):int`
  THEN POP_ASSUM MP_TAC THEN CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* Part 7: over Q-bar at a good prime p with p !| a_p, at most p points of   *)
(* E[p] are O or have x not in v (p odd: the model (0, b2, 0, 8 b4, 16 b6)   *)
(* of X = 4x, Y = 8y + 4 A1 x + 4 A3, whose Hasse coefficient is a_p mod p   *)
(* by EC_HASSE_TRACE_CONG; p = 2: EC_TWO_TORSION_KERNEL_CARD), so some point *)
(* of E[p] other than O has x in v.                                          *)
(* ------------------------------------------------------------------------- *)

let EC_ORDINARY_KERNEL_CARD = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        ~((&p:int) divides
          ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,
                   A4 rem &p,A6 rem &p)) /\
        valuation_lies_over k (v,m) p
        ==> FINITE {R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6) p /\
                        (R = NONE \/ ?x y. R = SOME(x,y) /\ ~(x IN v))} /\
            CARD {R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,ring_of_int k A4,
                                    ring_of_int k A6) p /\
                      (R = NONE \/ ?x y. R = SOME(x,y) /\ ~(x IN v))} <= p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `p = 2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MATCH_MP_TAC(ISPEC `k:A ring` EC_TWO_TORSION_KERNEL_CARD) THEN
    EXISTS_TAC `m:A->bool` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC OGD_TWO_C4 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  ABBREV_TAC `a = ec_b2(integer_ring,A1,A2,A3,A4,A6)` THEN
  ABBREV_TAC `b = &8 * ec_b4(integer_ring,A1,A2,A3,A4,A6)` THEN
  ABBREV_TAC `c = &16 * ec_b6(integer_ring,A1,A2,A3,A4,A6)` THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `&0:int`; `a:int`; `b:int`; `c:int`]
    ASM_COV_SHIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
    CONV_TAC NUM_REDUCE_CONV THEN MAP_EVERY EXPAND_TAC ["a"; "b"; "c"] THEN
    REWRITE_TAC[ec_b2; ec_b4; ec_b6; INTEGER_RING; INTEGER_RING_OF_NUM;
                INTEGER_RING_POW] THEN
    REPEAT CONJ_TAC THEN CONV_TAC INT_RING;
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:int`; `b:int`; `c:int`; `p:num`;
                 `v:A->bool`; `m:A->bool`] OGD_SHORT_KERNEL_CARD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `ec_disc(integer_ring,&0,a,&0,b,c) =
        &4096 * ec_disc(integer_ring,A1,A2,A3,A4,A6)`
      SUBST1_TAC THENL
       [MAP_EVERY EXPAND_TAC ["a"; "b"; "c"] THEN
        REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8; ring_sub;
                    INTEGER_RING; INTEGER_RING_OF_NUM; INTEGER_RING_POW] THEN
        CONV_TAC INT_RING;
        ASM_REWRITE_TAC[INT_ENTIRE] THEN CONV_TAC INT_REDUCE_CONV];
      MP_TAC(ISPECL [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
                     `p:num`] EC_HASSE_TRACE_CONG) THEN
      ASM_REWRITE_TAC[]];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `ring_of_int k a:A`;
                 `ring_0 k:A`; `ring_of_int k b:A`; `ring_of_int k c:A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `ring_of_num k 2:A`;
                 `ring_neg k (ring_of_int k (&0)):A`; `ring_of_int k A1:A`;
                 `ring_mul k (ring_of_num k 4) (ring_of_int k A3):A`;
                 `p:num`] QGB_EC_COV_TORS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_0; RING_OF_INT; RING_OF_NUM; RING_NEG; RING_MUL] THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
    CONV_TAC NUM_REDUCE_CONV;
    DISCH_TAC] THEN
  MATCH_MP_TAC(MESON[FINITE_SUBSET; FINITE_IMAGE; CARD_SUBSET_IMAGE;
                     LE_TRANS]
   `!(f:(A#A)option->(A#A)option) s t n.
        s SUBSET IMAGE f t /\ FINITE t /\ CARD t <= n
        ==> FINITE s /\ CARD s <= n`) THEN
  EXISTS_TAC
   `ec_cov_point k (ring_of_num k 2,ring_neg k (ring_of_int k (&0)),
                    ring_of_int k A1,
                    ring_mul k (ring_of_num k 4) (ring_of_int (k:A ring) A3))`
  THEN
  EXISTS_TAC
   `{R | R IN ec_tors (k,ring_0 k,ring_of_int k a,ring_0 k,
                       ring_of_int k b,ring_of_int (k:A ring) c) p /\
         (R = NONE \/ ?x y. R = SOME(x,y) /\ ~(x IN v))}` THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
  X_GEN_TAC `R:(A#A)option` THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `R0:(A#A)option`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  EXISTS_TAC `R0:(A#A)option` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
  SPEC_TAC(`R0:(A#A)option`,`R0:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_cov_point;
              option_DISTINCT; option_INJ; PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`X:A`; `Y:A`] THEN
  REWRITE_TAC[RIGHT_EXISTS_AND_THM; UNWIND_THM1; EXISTS_REFL;
              GSYM CONJ_ASSOC] THEN
  ONCE_REWRITE_TAC[CONTRAPOS_THM] THEN
  DISCH_TAC THEN MATCH_MP_TAC ASM_VAL_QUARTER THEN
  EXISTS_TAC `m:A->bool` THEN EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[]);;

let EC_TORSION_INTEGRAL_ORDINARY = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        ~((&p:int) divides
          ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,
                   A4 rem &p,A6 rem &p)) /\
        valuation_lies_over k (v,m) p
        ==> ?x y. SOME(x,y) IN
                  ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6) p /\
                  x IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM; DE_MORGAN_THM]) THEN
  SUBGOAL_THEN
   `{R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) p /\
         (R = NONE \/ ?x y. R = SOME(x,y) /\ ~(x IN v))} =
    ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int (k:A ring) A6) p`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT;
                option_INJ; PAIR_EQ] THEN
    REWRITE_TAC[RIGHT_EXISTS_AND_THM; UNWIND_THM1; EXISTS_REFL;
                GSYM CONJ_ASSOC] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`]
    EC_ORDINARY_KERNEL_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `p:num`] EC_TORSION_CARD) THEN
  ASM_SIMP_TAC[RING_OF_INT; GXA_EC_DISC_INT; DIVIDES_ZERO; PRIME_IMP_NZ] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2 o REWRITE_RULE[GSYM ec_tors]) THEN
  REWRITE_TAC[EXP_2; NOT_LE] THEN
  MATCH_MP_TAC(ARITH_RULE `2 <= l /\ 2 * l <= l * l ==> l < l * l`) THEN
  ASM_SIMP_TAC[LE_MULT_RCANCEL; PRIME_GE_2]);;

(* ------------------------------------------------------------------------- *)
(* A Galois-stable line excludes supersingular primes.                       *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Part 1: a line in E[p] is cyclic, generated by any of its nonzero         *)
(* points (Lagrange, CARD E[p] = p^2 over an algebraically closed field of   *)
(* characteristic 0).                                                        *)
(* ------------------------------------------------------------------------- *)

let SLN_SUBGROUP_PRIME_CYCLIC = prove
 (`!G (h:A->bool) t x p.
        h subgroup_of G /\ t subgroup_of G /\ h SUBSET t /\
        FINITE t /\ CARD t = p EXP 2 /\ prime p /\ ~(h = t) /\
        x IN h /\ group_element_order G x = p
        ==> h = {group_pow G x n | n < p}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier(subgroup_generated G {x:A}))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_CYCLIC_SUBGROUP_ORDER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `x:A`] FINITE_CYCLIC_SUBGROUP_EXPLICIT) THEN
  MP_TAC(ISPECL [`G:A group`; `x:A`] CARD_CYCLIC_SUBGROUP_ORDER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC I [EQ_SYM_EQ] THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
  SUBGOAL_THEN `FINITE(h:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated G {x:A}) SUBSET h`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN ASM SET_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `p <= CARD(h:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[CARD_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`subgroup_generated G (t:A->bool)`; `h:A->bool`]
    LAGRANGE_THEOREM) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               SUBGROUP_OF_SUBGROUP_GENERATED] THEN
  MP_TAC(SPEC `p:num` (INST [`2`,`k:num`] DIVIDES_PRIMEPOW)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[ARITH_RULE `i <= 2 <=> i = 0 \/ i = 1 \/ i = 2`] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THENL
   [UNDISCH_TAC `p <= CARD(h:A->bool)` THEN ASM_REWRITE_TAC[EXP] THEN
    MP_TAC(SPEC `p:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ASM_REWRITE_TAC[EXP_1];
    UNDISCH_TAC `~(h:A->bool = t)` THEN
    MATCH_MP_TAC(TAUT `q ==> ~q ==> r`) THEN
    MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[]]);;

(* A Galois-stable line N: some nonzero R in N generates it.                 *)

let SLN_LINE_CYCLIC = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p N.
        algebraically_closed_field k /\ ring_char k = 0 /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ prime p /\
        N subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) /\
        N SUBSET ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6) p /\
        ~(N = {NONE}) /\
        ~(N = ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) p)
        ==> ?x y. SOME(x,y) IN N /\
                  N = {group_pow (ec_group (k,ring_of_int k A1,
                                            ring_of_int k A2,
                                            ring_of_int k A3,
                                            ring_of_int k A4,
                                            ring_of_int k A6)) (SOME(x,y)) n |
                       n < p}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXA_EC_DISC_INT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`] EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `p:num`] EC_TORSION_CARD) THEN
  ASM_REWRITE_TAC[RING_OF_INT; GSYM ec_tors] THEN ANTS_TAC THENL
   [REWRITE_TAC[DIVIDES_ZERO] THEN ASM_MESON_TAC[PRIME_IMP_NZ];
    STRIP_TAC] THEN
  SUBGOAL_THEN `(NONE:(A#A)option) IN N` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `NONE:(A#A)option`)) THEN
    MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?x y. SOME(x:A,y:A) IN N` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(N = {NONE:(A#A)option})` THEN
    REWRITE_TAC[EXTENSION; IN_SING; NOT_FORALL_THM] THEN
    REWRITE_TAC[EXISTS_OPTION_THM; EXISTS_PAIR_THM; option_DISTINCT] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6) (SOME(x:A,y:A)) /\
    group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        ring_of_int k A4,ring_of_int k A6)) (SOME(x,y)) p =
    NONE`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `N SUBSET ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        ring_of_int k A4,ring_of_int (k:A ring) A6) p` THEN
    REWRITE_TAC[SUBSET; ec_tors; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_element_order (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6)) (SOME(x:A,y:A)) = p`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6)`;
                   `SOME(x:A,y:A)`; `p:num`]
      GROUP_ELEMENT_ORDER_UNIQUE_PRIME) THEN
    ASM_REWRITE_TAC[IN; option_DISTINCT];
    ALL_TAC] THEN
  MATCH_MP_TAC SLN_SUBGROUP_PRIME_CYCLIC THEN
  EXISTS_TAC `ec_tors(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int (k:A ring) A6) p` THEN
  ASM_SIMP_TAC[EC_TORS_SUBGROUP; RING_OF_INT]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: at a good supersingular prime p (p | a_p) the reduced curve       *)
(* over the residue field of v has no nonzero p-torsion                      *)
(* (EC_SUPERSINGULAR_PTRIV), so a nonzero p-torsion point has x not in v.    *)
(* ------------------------------------------------------------------------- *)

let SLN_SUPERSINGULAR_NONINT = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p v m x y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        (&p:int) divides
          ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,
                   A4 rem &p,A6 rem &p) /\
        valuation_lies_over k (v,m) p /\
        SOME(x,y) IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) p
        ==> ~(x IN v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`]
    ORA_VREDUCE_GOOD) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `kv = quotient_ring (subring_generated k v) (m:A->bool)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `field(kv:(A->bool)ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`]
    GXB_FQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `kv:(A->bool)ring`;
                 `ring_of_int (kv:(A->bool)ring)`;
                 `A1 rem &p`; `A2 rem &p`; `A3 rem &p`; `A4 rem &p`;
                 `A6 rem &p`] EC_SUPERSINGULAR_PTRIV) THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_INTEGER_MOD_RING_OF_INT;
                  ec_supersingular] THEN
  MP_TAC(ISPEC `kv:(A->bool)ring` RING_OF_INT_REM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[ec_ptriv] THEN
  DISCH_THEN(MP_TAC o SPEC `ec_vreduce k v m (SOME(x:A,y:A))`) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6) (SOME(x:A,y:A)) /\
    group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        ring_of_int k A4,ring_of_int k A6)) (SOME(x,y)) p =
    NONE`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `SOME(x:A,y:A) IN
      ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) p` THEN
    SIMP_TAC[ec_tors; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`] EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`kv:(A->bool)ring`; `ring_of_int kv A1:A->bool`;
                 `ring_of_int kv A2:A->bool`; `ring_of_int kv A3:A->bool`;
                 `ring_of_int kv A4:A->bool`; `ring_of_int kv A6:A->bool`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `~r /\ p /\ q ==> ~(p /\ q ==> r)`) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `SOME(x:A,y:A)` o check (is_forall o concl))
    THEN ASM_REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
    ASM_SMT_TAC[];
    UNDISCH_TAC
     `group_homomorphism
       (ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6),
        ec_group(kv:(A->bool)ring,ring_of_int kv A1,ring_of_int kv A2,
                 ring_of_int kv A3,ring_of_int kv A4,ring_of_int kv A6))
       (ec_vreduce (k:A ring) v m)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `SOME(x:A,y:A)` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[IN];
    MP_TAC(ISPECL
     [`ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int (k:A ring) A6)`;
      `ec_group(kv:(A->bool)ring,ring_of_int kv A1,ring_of_int kv A2,
                ring_of_int kv A3,ring_of_int kv A4,ring_of_int kv A6)`;
      `ec_vreduce (k:A ring) v m`] GROUP_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`SOME(x:A,y:A)`; `p:num`]) THEN
    ASM_REWRITE_TAC[IN] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ec_vreduce]]);;

(* ------------------------------------------------------------------------- *)
(* Part 3: the field of a nonzero point R of a stable line. If every Galois  *)
(* conjugate of R is a multiple jR (j < p), the fixed field L of the         *)
(* stabilizer of R in a finite Galois subfield containing E[p] is Galois     *)
(* over Q (the stabilizer is normal), contains the coordinates of R, and     *)
(* Gal(L/Q) embeds in the nonzero multiples of R by s |-> s(R), so           *)
(* [L:Q] <= p - 1.                                                           *)
(* ------------------------------------------------------------------------- *)

let SLN_EC_MAP_O = prove
 (`!(f:B->C) (g:A->B) P. ec_map (f o g) P = ec_map f (ec_map g P)`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; o_THM]);;

let SLN_CARD_IMAGE_LE = prove
 (`!(f:A->B) (g:A->C) s t.
        FINITE t /\ (!x. x IN s ==> g x IN t) /\
        (!x y. x IN s /\ y IN s /\ g x = g y ==> f x = f y)
        ==> CARD(IMAGE f s) <= CARD t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUNCTION_FACTORS_LEFT_GEN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `h:C->B`))) THEN
  SUBGOAL_THEN `IMAGE (f:A->B) s = IMAGE (h:C->B) (IMAGE (g:A->C) s)`
  SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (g:A->C) s SUBSET t` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(IMAGE (g:A->C) s)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  TRANS_TAC LE_TRANS `CARD(IMAGE (g:A->C) s)` THEN
  ASM_SIMP_TAC[CARD_IMAGE_LE; CARD_SUBSET]);;

(* The nonzero multiples jR, j < p, number at most p - 1.                    *)

let SLN_MULTIPLES_CARD = prove
 (`!G (x:A) p.
        ~(p = 0)
        ==> FINITE({group_pow G x n | n < p} DELETE group_id G) /\
            CARD({group_pow G x n | n < p} DELETE group_id G) <= p - 1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[SIMPLE_IMAGE_GEN] THEN
  SUBGOAL_THEN `FINITE(IMAGE (\n. group_pow G (x:A) n) {n | n < p})`
  ASSUME_TAC THENL [SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT]; ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_DELETE; CARD_DELETE] THEN
  SUBGOAL_THEN `group_id G IN IMAGE (\n. group_pow G (x:A) n) {n | n < p}`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `0` THEN
    ASM_REWRITE_TAC[group_pow] THEN ASM_ARITH_TAC;
    MATCH_MP_TAC(ARITH_RULE `(a:num) <= p ==> a - 1 <= p - 1`) THEN
    MP_TAC(ISPECL [`\n. group_pow G (x:A) n`; `{n:num | n < p}`]
      CARD_IMAGE_LE) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT]]);;

let SLN_GALOIS_DEGREE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p x y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ prime p /\
        SOME(x,y) IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) p /\
        (!g. g IN group_carrier
                   (galois_group(subfield_generated k {},k) I)
             ==> ?n. n < p /\
                     ec_map g (SOME(x,y)) =
                     group_pow (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                          ring_of_int k A3,ring_of_int k A4,
                                          ring_of_int k A6)) (SOME(x,y)) n)
        ==> ?e. e IN finite_galois_subfields
                      (subfield_generated k {},k) I /\
                x IN e /\ y IN e /\
                extension_degree(subfield_generated k {},
                                 subfield_generated k e) I <= p - 1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "conj"))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXA_EC_DISC_INT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
              (galois_group(subfield_generated k {},k) I)
        ==> group_automorphism
             (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,
                        ring_of_int k A6)) (ec_map (g:A->A))`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`;
                   `I:A->A`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `g:A->A`]
      EC_GALOIS_GROUP_EC_MAP) THEN
    ASM_REWRITE_TAC[I_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`] EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  ABBREV_TAC
   `G = galois_group(subfield_generated k {},k) (I:A->A)` THEN
  ABBREV_TAC `EG = ec_group (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6)` THEN
  SUBGOAL_THEN
   `SOME(x:A,y:A) IN group_carrier EG /\
    group_pow EG (SOME(x:A,y:A)) p = NONE`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `SOME(x:A,y:A) IN
      ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) p` THEN
    ASM_REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN SIMP_TAC[IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!f g. f IN group_carrier G /\ g IN group_carrier G
           ==> (f:A->A) o g IN group_carrier G) /\
    (!f. f IN group_carrier G ==> inverse(f:A->A) IN group_carrier G) /\
    (!f. f IN group_carrier G
         ==> (f:A->A) o inverse f = I /\ inverse f o f = I) /\
    (!f z. f IN group_carrier G
           ==> (f:A->A) (inverse f z) = z /\ inverse f (f z) = z)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN
    SIMP_TAC[GALOIS_GROUP_COMPOSE; GALOIS_GROUP_INVERSE] THEN
    SMT_TAC[GALOIS_GROUP_PERMUTES; PERMUTES_INVERSES_o; PERMUTES_INVERSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g n. g IN group_carrier G
          ==> ec_map (g:A->A) (group_pow EG (SOME(x:A,y:A)) n) =
              group_pow EG (ec_map g (SOME(x,y))) n`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:A->A` o check (is_forall o concl) o
      check (can (find_term ((=) `group_automorphism:
        ((A#A)option)group->((A#A)option->(A#A)option)->bool`)) o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[group_endomorphism] o
      MATCH_MP GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM) THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`] GXA_GALOIS_COORDS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e0:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o SPECL [`x:A`; `y:A`]))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `ts = {g | g IN group_carrier G /\
              ec_map (g:A->A) (SOME(x:A,y:A)) = SOME(x,y)}` THEN
  SUBGOAL_THEN
   `!g. g IN ts <=>
        g IN group_carrier G /\ ec_map (g:A->A) (SOME(x:A,y:A)) = SOME(x,y)`
  (LABEL_TAC "tsiff") THENL
   [EXPAND_TAC "ts" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `e0:A->bool`; `ts:(A->A)->bool`]
    GPD_FIXED_SUBFIELD_GALOIS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`f:A->A`; `g:A->A`] THEN STRIP_TAC THEN
    EXISTS_TAC `inverse (f:A->A) o (g:A->A) o f` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[] THEN
      USE_THEN "conj" (MP_TAC o SPEC `f:A->A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
      REWRITE_TAC[SLN_EC_MAP_O] THEN
      SUBGOAL_THEN
       `ec_map (g:A->A) (ec_map f (SOME(x:A,y:A))) = ec_map f (SOME(x,y))`
      SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[GSYM SLN_EC_MAP_O] THEN ASM_SIMP_TAC[GRA_EC_MAP_I];
      REWRITE_TAC[FUN_EQ_THM; o_THM] THEN ASM_SIMP_TAC[]];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `(!g. g IN group_carrier G /\
         ec_map (g:A->A) (SOME(x:A,y:A)) = SOME(x,y) ==> g IN ts) /\
    (!g. g IN ts ==> ec_map (g:A->A) (SOME(x:A,y:A)) = SOME(x,y))`
  (CONJUNCTS_THEN2 (LABEL_TAC "ts1") (LABEL_TAC "ts2")) THENL
   [USE_THEN "tsiff" (fun th -> REWRITE_TAC[th]) THEN MESON_TAC[];
    REMOVE_THEN "tsiff" (K ALL_TAC)] THEN
  ABBREV_TAC `L = {z | z IN e0 /\ !g. g IN ts ==> (g:A->A) z = z}` THEN
  SUBGOAL_THEN
   `!z. z IN L <=> z IN e0 /\ !g. g IN ts ==> (g:A->A) z = z`
  (LABEL_TAC "Liff") THENL
   [EXPAND_TAC "L" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN L /\ (y:A) IN L` STRIP_ASSUME_TAC THENL
   [USE_THEN "Liff" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `g:A->A` THEN
    DISCH_THEN(fun th -> USE_THEN "ts2" (fun th2 ->
      MP_TAC(MATCH_MP th2 th))) THEN
    REWRITE_TAC[ec_map; option_INJ; PAIR_EQ] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z g. z IN L /\ g IN ts ==> (g:A->A) z = z`
  (LABEL_TAC "Lfix") THENL
   [USE_THEN "Liff" (fun th -> REWRITE_TAC[th]) THEN MESON_TAC[];
    REMOVE_THEN "Liff" (K ALL_TAC)] THEN
  EXISTS_TAC `L:A->bool` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `L:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                 `subfield_generated k (L:A->bool)`]
    GALOIS_EXTENSION_EQ_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `L:A->bool`] QBAR_RESTRICTION) THEN
  ASM_REWRITE_TAC[group_epimorphism] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o CONJUNCT2) THEN
  TRANS_TAC LE_TRANS
   `CARD({group_pow EG (SOME(x:A,y:A)) n | n < p} DELETE group_id EG)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`EG:((A#A)option)group`; `SOME(x:A,y:A)`; `p:num`]
      SLN_MULTIPLES_CARD) THEN
    ASM_SIMP_TAC[]] THEN
  MATCH_MP_TAC SLN_CARD_IMAGE_LE THEN
  EXISTS_TAC `\f:A->A. ec_map f (SOME(x:A,y:A))` THEN
  ASM_SIMP_TAC[SLN_MULTIPLES_CARD] THEN CONJ_TAC THENL
   [X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
    USE_THEN "conj" (MP_TAC o SPEC `f:A->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[IN_DELETE; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ec_map] THEN ASM_REWRITE_TAC[option_DISTINCT]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`f1:A->A`; `f2:A->A`] THEN BETA_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `inverse (f1:A->A) o (f2:A->A) IN ts` ASSUME_TAC THENL
   [USE_THEN "ts1" MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SLN_EC_MAP_O] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      rator(lhs(concl th)) = `ec_map (f1:A->A)`)) THEN
    REWRITE_TAC[GSYM SLN_EC_MAP_O] THEN ASM_SIMP_TAC[GRA_EC_MAP_I];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:A` THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `inverse f1 ((f2:A->A) z) = z` MP_TAC THENL
   [USE_THEN "Lfix" (MP_TAC o SPECL
     [`z:A`; `inverse (f1:A->A) o (f2:A->A)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[o_THM]];
    DISCH_THEN(MP_TAC o AP_TERM `f1:A->A`) THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Part 4: the model y^2 = x^3 + b2 x^2 + 8 b4 x + 16 b6 (X = 4x,            *)
(* Y = 8y + 4 A1 x + 4 A3: ASM_COV_SHIFT with r = 0), the Hasse coefficient  *)
(* over a number field as the image of the integer one, and the level        *)
(* contradiction: (p - 1) mu < e (EC_FILT_GOOD_TORSION_LEVEL) against        *)
(* e <= [L:Q] <= p - 1.                                                      *)
(* ------------------------------------------------------------------------- *)

let SLN_SHIFT_COV = prove
 (`!A1 A2 A3 A4 A6:int.
        ec_b2(integer_ring,A1,A2,A3,A4,A6) =
        &3 * &0 + (A1 pow 2 + &4 * A2) /\
        &8 * ec_b4(integer_ring,A1,A2,A3,A4,A6) =
        &3 * &0 pow 2 + &2 * (A1 pow 2 + &4 * A2) * &0 +
        &8 * (&2 * A4 + A1 * A3) /\
        &16 * ec_b6(integer_ring,A1,A2,A3,A4,A6) =
        &0 pow 3 + (A1 pow 2 + &4 * A2) * &0 pow 2 +
        &8 * (&2 * A4 + A1 * A3) * &0 + &16 * (A3 pow 2 + &4 * A6)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ec_b2; ec_b4; ec_b6; INTEGER_RING; INTEGER_RING_OF_NUM;
              INTEGER_RING_POW] THEN
  REPEAT CONJ_TAC THEN CONV_TAC INT_RING);;

(* A point of E[p] with coordinates in a subfield e containing Q and x not   *)
(* in v gives a point of the shifted model with the same properties.        *)

let SLN_SHIFT_POINT = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p v m e x y.
        field k /\ ring_char k = 0 /\ prime p /\ ~(p = 2) /\
        valuation_lies_over k (v,m) p /\
        e subfield_of k /\
        ring_carrier(subfield_generated k {}) SUBSET e /\
        x IN e /\ y IN e /\ ~(x IN v) /\
        SOME(x,y) IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) p
        ==> ?X Y. SOME(X,Y) IN
                  ec_tors (k,ring_0 k,
                           ring_of_int k (ec_b2(integer_ring,A1,A2,A3,A4,A6)),
                           ring_0 k,
                           ring_of_int k
                            (&8 * ec_b4(integer_ring,A1,A2,A3,A4,A6)),
                           ring_of_int k
                            (&16 * ec_b6(integer_ring,A1,A2,A3,A4,A6))) p /\
                  X IN e /\ Y IN e /\ ~(X IN v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `&0:int`; `ec_b2(integer_ring,A1,A2,A3,A4,A6)`;
                 `&8 * ec_b4(integer_ring,A1,A2,A3,A4,A6)`;
                 `&16 * ec_b6(integer_ring,A1,A2,A3,A4,A6)`]
    ASM_COV_SHIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO; SLN_SHIFT_COV] THEN
    CONV_TAC NUM_REDUCE_CONV;
    DISCH_TAC] THEN
  ABBREV_TAC `a = ec_b2(integer_ring,A1,A2,A3,A4,A6)` THEN
  ABBREV_TAC `b = &8 * ec_b4(integer_ring,A1,A2,A3,A4,A6)` THEN
  ABBREV_TAC `c = &16 * ec_b6(integer_ring,A1,A2,A3,A4,A6)` THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `ring_of_int k a:A`; `ring_0 k:A`;
                 `ring_of_int k b:A`; `ring_of_int k c:A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `ring_of_num k 2:A`;
                 `ring_neg k (ring_of_int k (&0)):A`; `ring_of_int k A1:A`;
                 `ring_mul k (ring_of_num k 4) (ring_of_int k A3):A`;
                 `p:num`] QGB_EC_COV_TORS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_0; RING_OF_INT; RING_OF_NUM; RING_NEG; RING_MUL] THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
    CONV_TAC NUM_REDUCE_CONV;
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `?X Y. SOME(X,Y) IN ec_tors (k,ring_0 k,ring_of_int k a,ring_0 k,
                                ring_of_int k b,ring_of_int k c) p /\
          ec_cov_point k (ring_of_num k 2,ring_neg k (ring_of_int k (&0)),
                          ring_of_int k A1,
                          ring_mul k (ring_of_num k 4) (ring_of_int k A3))
                       (SOME(X,Y)) = SOME(x:A,y:A)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `SOME(x:A,y:A) IN
      ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) p` THEN
    FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `R0:(A#A)option` MP_TAC) THEN
    SPEC_TAC(`R0:(A#A)option`,`R0:(A#A)option`) THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
    REWRITE_TAC[CONJUNCT1 ec_cov_point; option_DISTINCT] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(X:A) IN ring_carrier k /\ (Y:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `SOME(X:A,Y:A) IN ec_tors (k,ring_0 k,ring_of_int k a,ring_0 k,
                                ring_of_int k b,ring_of_int k c) p` THEN
    SIMP_TAC[ec_tors; IN_ELIM_THM; ec_curve];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_uncov_point k (ring_of_num k 2,ring_neg k (ring_of_int k (&0)),
                     ring_of_int k A1,
                     ring_mul k (ring_of_num k 4) (ring_of_int k A3))
                  (SOME(x:A,y:A)) = SOME(X,Y)`
  MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `SOME(x:A,y:A)`)) THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_num k 2:A`;
                   `ring_neg k (ring_of_int k (&0)):A`; `ring_of_int k A1:A`;
                   `ring_mul k (ring_of_num k 4) (ring_of_int k A3):A`;
                   `X:A`; `Y:A`] EC_COV_UNCOV) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_OF_INT; RING_OF_NUM; RING_NEG; RING_MUL] THEN
      ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
      CONV_TAC NUM_REDUCE_CONV;
      SIMP_TAC[]];
    REWRITE_TAC[ec_uncov_point; option_INJ; PAIR_EQ] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o GSYM)] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_IMP_SUBRING_OF) THEN
  MAP_EVERY EXISTS_TAC [`X:A`; `Y:A`] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT(FIRST
     [FIRST_ASSUM ACCEPT_TAC; CONJ_TAC;
      MATCH_MP_TAC IN_SUBRING_ADD; MATCH_MP_TAC IN_SUBRING_MUL;
      MATCH_MP_TAC IN_SUBRING_NEG; MATCH_MP_TAC IN_SUBRING_POW;
      MATCH_MP_TAC IN_SUBRING_NUM; MATCH_MP_TAC IN_SUBRING_INT]);
    REPEAT(FIRST
     [FIRST_ASSUM ACCEPT_TAC; CONJ_TAC;
      MATCH_MP_TAC IN_SUBRING_ADD; MATCH_MP_TAC IN_SUBRING_MUL;
      MATCH_MP_TAC IN_SUBRING_NEG; MATCH_MP_TAC IN_SUBRING_POW;
      MATCH_MP_TAC IN_SUBRING_NUM; MATCH_MP_TAC IN_SUBRING_INT]);
    DISCH_TAC THEN
    UNDISCH_TAC `~((x:A) IN v)` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `SOME(x:A,y:A)`)) THEN
    REWRITE_TAC[ec_cov_point; option_INJ; PAIR_EQ] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    MATCH_MP_TAC ASM_VAL_QUARTER THEN
    MAP_EVERY EXISTS_TAC [`m:A->bool`; `p:num`] THEN ASM_REWRITE_TAC[]]);;

(* The Hasse coefficient of an integral cubic, mapped into any ring.         *)

let SLN_ARITH = prove
 (`!e f d p nu:num.
        (p - 1) * nu < e /\ 1 <= nu /\ e * f <= d /\ 1 <= f /\ d <= p - 1
        ==> F`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(p - 1) * 1 <= (p - 1) * nu /\ e * 1 <= e * f` MP_TAC THENL
   [ASM_REWRITE_TAC[LE_MULT_LCANCEL]; ASM_ARITH_TAC]);;

(* The contradiction at a nonzero point of E'[p] outside v with coordinates  *)
(* in a finite Galois subfield of degree at most p - 1, if p divides the     *)
(* Hasse coefficient.                                                        *)

let SLN_LEVEL_CONTRA = prove
 (`!(k:A ring) a b c p v m e X Y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,&0,a,&0,b,c) = &0) /\
        prime p /\ ~(p = 2) /\
        (&p:int) divides
          coeff (p - 1)
           (ring_pow (poly_ring integer_ring (:1))
              (ec_cubic(integer_ring,&0,a,&0,b,c)) ((p - 1) DIV 2)) /\
        valuation_lies_over k (v,m) p /\
        e IN finite_galois_subfields(subfield_generated k {},k) I /\
        X IN e /\ Y IN e /\ ~(X IN v) /\
        SOME(X,Y) IN ec_tors (k,ring_0 k,ring_of_int k a,ring_0 k,
                              ring_of_int k b,ring_of_int k c) p /\
        extension_degree(subfield_generated k {},
                         subfield_generated k e) I <= p - 1
        ==> F`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_0 k,ring_of_int k a,ring_0 k,ring_of_int k b,
              ring_of_int k c) (SOME(X:A,Y:A))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `SOME(X:A,Y:A) IN ec_tors (k,ring_0 k,ring_of_int k a,ring_0 k,
                                ring_of_int k b,ring_of_int k c) p` THEN
    SIMP_TAC[ec_tors; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `e:A->bool`]
    QBAR_PRIME_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers(subfield_generated k e))
      (m INTER ring_carrier(ring_of_integers
                              (subfield_generated k (e:A->bool))))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `e:A->bool`]
    ASM_NF_INT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `e:A->bool`;
                 `X:A`] GFA_PINT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[th] o
    check (fun th' -> concl th' = `~((X:A) IN v)`))) THEN
  MP_TAC(REWRITE_RULE[RING_OF_INT_0] (ISPECL
   [`k:A ring`; `&0:int`; `a:int`; `&0:int`; `b:int`; `c:int`;
    `e:A->bool`] GXA_SUBFIELD_CURVE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `SOME(X:A,Y:A) IN
    ec_tors (subfield_generated k e,ring_0 k,ring_of_int k a,ring_0 k,
             ring_of_int k b,ring_of_int k c) p`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `SOME(X:A,Y:A) IN ec_tors (k,ring_0 k,ring_of_int k a,ring_0 k,
                                ring_of_int k b,ring_of_int k c) p` THEN
    REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ec_curve(subfield_generated k e,ring_0 k,ring_of_int k a,ring_0 k,
               ring_of_int k b,ring_of_int k c) (SOME(X:A,Y:A))`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc(subfield_generated k e,ring_0 k,ring_of_int k a,ring_0 k,
              ring_of_int k b,ring_of_int k c) = ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`; `&0:int`; `a:int`;
                   `&0:int`; `b:int`; `c:int`] GXA_EC_DISC_INT) THEN
    ASM_REWRITE_TAC[RING_OF_INT_SUBFIELD_GENERATED; RING_OF_INT_0;
                    CONJUNCT2 SUBFIELD_GENERATED;
                    RING_CHAR_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  ABBREV_TAC
   `P = m INTER ring_carrier(ring_of_integers
                              (subfield_generated k (e:A->bool)))` THEN
  SUBGOAL_THEN `ring_of_num (subfield_generated k e) p IN (P:A->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN
    REWRITE_TAC[RING_OF_NUM_SUBFIELD_GENERATED; IN_INTER] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; INT_DIVIDES_REFL];
      MP_TAC(ISPEC `subfield_generated k (e:A->bool)` NFV_INTEGERS) THEN
      REWRITE_TAC[RING_OF_NUM_SUBFIELD_GENERATED] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nf_ec_filt (subfield_generated k e) P 1 (SOME(X:A,Y:A))`
  ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[CONJUNCT2 SUBFIELD_GENERATED] (ISPECL
     [`subfield_generated k (e:A->bool)`; `P:A->bool`;
      `ring_of_int k a:A`; `ring_of_int k b:A`;
      `ring_of_int k c:A`; `X:A`; `Y:A`] NF_EC_FILT_POINT)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[CONJUNCT2 SUBFIELD_GENERATED] (ISPECL
   [`subfield_generated k (e:A->bool)`; `P:A->bool`;
    `ring_of_int k a:A`; `ring_of_int k b:A`; `ring_of_int k c:A`;
    `X:A`; `Y:A`] NF_EC_FILT_MAXLEVEL)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `nu:num` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(REWRITE_RULE[REWRITE_RULE[RING_OF_INT_SUBFIELD_GENERATED]
   (ISPEC `subfield_generated k (e:A->bool)` OGD_CUBIC_POW_INT)] (ISPECL
   [`subfield_generated k (e:A->bool)`; `ring_of_int k a:A`;
    `ring_of_int k b:A`; `ring_of_int k c:A`; `p:num`] EC_FDIFF_HASSE)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; RING_CHAR_SUBFIELD_GENERATED;
                 RING_OF_INT_IN_SUBFIELD_GENERATED] THEN
    ASM_SMT_TAC[PRIME_ODD];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `nf_pmult (subfield_generated k e) P 1
     (coeff (p - 1) (ec_fdiff (subfield_generated k (e:A->bool))
                       (ring_of_int k a) (ring_of_int k b) (ring_of_int k c)))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(p - 1) * nu <
    ramification_index
     (integer_ring,ring_of_integers(subfield_generated k (e:A->bool)))
     (ring_of_int(subfield_generated k e)) P`
  ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[CONJUNCT2 SUBFIELD_GENERATED; nf_ec_tcoord] (ISPECL
     [`subfield_generated k (e:A->bool)`; `P:A->bool`;
      `ring_of_int k a:A`; `ring_of_int k b:A`;
      `ring_of_int k c:A`; `p:num`; `SOME(X:A,Y:A)`; `nu:num`]
      EC_FILT_GOOD_TORSION_LEVEL)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[option_DISTINCT]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[PRIME_SUBFIELD_SUBFIELD_GENERATED] (ISPECL
   [`subfield_generated k (e:A->bool)`; `P:A->bool`; `p:num`]
    NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS_Q)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL
   [`ramification_index
      (integer_ring,ring_of_integers(subfield_generated k (e:A->bool)))
      (ring_of_int(subfield_generated k e)) P`;
    `residue_degree
      (integer_ring,ring_of_integers(subfield_generated k (e:A->bool)))
      (ring_of_int(subfield_generated k e)) P`;
    `extension_degree(subfield_generated k {},
                      subfield_generated k (e:A->bool)) I`;
    `p:num`; `nu:num`] SLN_ARITH) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Part 5: a Galois-stable line in E[p] at a good odd prime p forces         *)
(* p !| a_p. If p | a_p, a nonzero point R = (x,y) of the line has x not in  *)
(* v at a place v over p (SLN_SUPERSINGULAR_NONINT), its coordinates lie in  *)
(* a finite Galois subfield of degree at most p - 1 (SLN_GALOIS_DEGREE), and *)
(* the shifted point contradicts the level bound (SLN_LEVEL_CONTRA).         *)
(* ------------------------------------------------------------------------- *)

let EC_STABLE_LINE_ORDINARY = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p N.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~(p = 2) /\
        ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        N subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) /\
        N SUBSET ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6) p /\
        ~(N = {NONE}) /\
        ~(N = ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) p) /\
        (!g R. g IN group_carrier
                     (galois_group(subfield_generated k {},k) I) /\
               R IN N
               ==> ec_map g R IN N)
        ==> ~((&p:int) divides
              ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,
                       A4 rem &p,A6 rem &p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_VALUATION_OVER_PRIME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `m:A->bool`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `valuation_lies_over (k:A ring) (v,m) p` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALUATION_LIES_OVER_PRIME]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `N:(A#A)option->bool`]
    SLN_LINE_CYCLIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A`
    (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)))) THEN
  SUBGOAL_THEN
   `SOME(x:A,y:A) IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6) p`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(N:(A#A)option->bool) SUBSET
      ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) p` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`; `x:A`; `y:A`]
    SLN_SUPERSINGULAR_NONINT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `x:A`; `y:A`] SLN_GALOIS_DEGREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`g:A->A`; `SOME(x:A,y:A)`] o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=)
          `ec_map:(A->A)->(A#A)option->(A#A)option`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
       [SYM(check (fun th -> is_eq(concl th) &&
                             rhs(concl th) = `N:(A#A)option->bool`) th)])
    THEN
    REWRITE_TAC[IN_ELIM_THM];
    DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`; `e:A->bool`;
                 `x:A`; `y:A`] SLN_SHIFT_POINT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `X:A` (X_CHOOSE_THEN `Y:A` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `p:num`]
    EC_HASSE_TRACE_CONG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc(integer_ring,&0,ec_b2(integer_ring,A1,A2,A3,A4,A6),&0,
              &8 * ec_b4(integer_ring,A1,A2,A3,A4,A6),
              &16 * ec_b6(integer_ring,A1,A2,A3,A4,A6)) = &0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[HSE_DISC_MODEL; INT_ENTIRE] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ec_b2(integer_ring,A1,A2,A3,A4,A6)`;
                 `&8 * ec_b4(integer_ring,A1,A2,A3,A4,A6)`;
                 `&16 * ec_b6(integer_ring,A1,A2,A3,A4,A6)`; `p:num`;
                 `v:A->bool`; `m:A->bool`; `e:A->bool`; `X:A`; `Y:A`]
    SLN_LEVEL_CONTRA) THEN
  ASM_REWRITE_TAC[]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecordinary_iface;;
type_invention_error := ellport_ecordinary_tie;;
