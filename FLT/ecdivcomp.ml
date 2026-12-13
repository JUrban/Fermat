(* ========================================================================= *)
(* Division polynomials of a Weierstrass curve at a root of prePsi_p, or of  *)
(* L = prePsi_(p^k) / prePsi_(p^(k-1)): Phi_a / PsiSq_a maps such a root to  *)
(* a root of the same polynomial.                                            *)
(*                                                                           *)
(* Let p be an odd prime, r a commutative ring with p * Delta a unit, x a    *)
(* root of prePsi_p in r and a an integer prime to p. Then PsiSq_a(x) is a   *)
(* unit (EC_PSISQ_UNIT_OF_PREPSI_ROOT) and prePsi_p(Phi_a(x) / PsiSq_a(x)) = *)
(* 0 (EC_PREPSI_ROOT_COMP). Over an algebraically closed field this follows  *)
(* from the points of order p (EC_PREPSI_ROOT_COMP_ALGCLOSED); in general    *)
(* from the universal case, the localization of Z[t0,...,t4] at the powers   *)
(* of p * Delta: there prePsi_p divides the homogenized prePsi_p(Phi_a,      *)
(* PsiSq_a) (POLY_EVAL_HOMOGENIZE gives the dehomogenization), by a root     *)
(* count in an algebraic closure, and evaluation maps that to r.             *)
(*                                                                           *)
(* For any prime p (p = 2 included) and any k, with p * Delta a unit in r, L *)
(* in r[X] with prePsi_(p^k) = prePsi_(p^(k-1)) * L, x a root of L in r and  *)
(* a an integer prime to p, PsiSq_a(x) is a unit and L(Phi_a(x) /            *)
(* PsiSq_a(x)) = 0 (EC_PREPSI_POW_QUOTIENT_ROOT_COMP), by the same route:    *)
(* algebraically closed fields (EC_PREPSI_POW_QUOTIENT_ROOT_COMP_ALGCLOSED), *)
(* then the universal case (EC_DISC_UNIT_UNIVERSAL_DOMAIN), with             *)
(* EC_PREPSI_HOMOMORPHIC_IMAGE and EC_PSISQ_MAP_EVAL.                        *)
(*                                                                           *)
(* For p an odd prime and L as above, at a root x of L in r,                 *)
(* PsiSq_(p^(k-1))(x) is a unit and prePsi_p(Phi_(p^(k-1))(x) /              *)
(* PsiSq_(p^(k-1))(x)) = 0 (EC_PREPSI_POW_PRIMITIVE_ROOT_COMP), by the same  *)
(* route (algebraically closed fields first, from the points of order p^k),  *)
(* with the helpers placed before EC_PREPSI_POW_QUOTIENT_ROOT_COMP.          *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 16 theorems of this file are kept.   *)

needs "FLT/ecdivdeg.ml";;

(* ------------------------------------------------------------------------- *)
(* Roots of prePsi_p under Phi_a / PsiSq_a: any commutative ring.            *)
(* ------------------------------------------------------------------------- *)

  (* PsiSq commutes with a ring homomorphism at a point. *)
let EC_PSISQ_MAP_EVAL = prove
   (`!(r:A ring) (s:B ring) (h:A->B) a1 a2 a3 a4 a6 (n:int) (z:B).
      ring_homomorphism(r,s) h /\
      a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
      a4 IN ring_carrier r /\ a6 IN ring_carrier r /\ z IN ring_carrier s
      ==> poly_eval s (h o ec_psisq (r,a1,a2,a3,a4,a6) n) z =
          poly_eval s (ec_psisq (s,h a1,h a2,h a3,h a4,h a6) n) z`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[poly_eval] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `(\v:1. z):1->B`;
                   `ec_psisq (r:A ring,a1,a2,a3,a4,a6) n`]
      POLY_EXTEND_EVALUATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    ASM_SIMP_TAC[EC_PSISQ_EXTEND] THEN REWRITE_TAC[poly_eval]);;


(* ------------------------------------------------------------------------- *)
(* Roots of L = prePsi_(p^k) / prePsi_(p^(k-1)) under Phi_a / PsiSq_a.       *)
(* ------------------------------------------------------------------------- *)

(* prePsi commutes with the coefficientwise image under a ring *)
(* homomorphism. *)
let EC_PREPSI_HOMOMORPHIC_IMAGE = prove
 (`!(r:A ring) (s:B ring) (h:A->B) a1 a2 a3 a4 a6 (n:int).
    ring_homomorphism(r,s) h /\
    a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
    a4 IN ring_carrier r /\ a6 IN ring_carrier r
    ==> h o ec_prepsi (r,a1,a2,a3,a4,a6) n =
        ec_prepsi (s,h a1,h a2,h a3,h a4,h a6) n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\i:1. poly_var (s:B ring) one) = poly_var s` ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `i:1` THEN BETA_TAC THEN
    AP_TERM_TAC THEN MESON_TAC[one];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) a1 IN ring_carrier s /\ h a2 IN ring_carrier s /\
    h a3 IN ring_carrier s /\ h a4 IN ring_carrier s /\
    h a6 IN ring_carrier s`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,poly_ring (s:B ring) (:1)) (poly_const s o (h:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) o ec_prepsi (r,a1,a2,a3,a4,a6) n IN
    ring_carrier(poly_ring s (:1))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
    EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[EC_PREPSI_IN_POLY];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `poly_ring (s:B ring) (:1)`;
                 `(poly_const (s:B ring) o (h:A->B)):A->(1->num)->B`;
                 `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:int`;
                 `poly_var (s:B ring) one`] EC_PREPSI_EXTEND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[POLY_VAR_UNIV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B ring`; `poly_ring (s:B ring) (:1)`;
                 `(poly_const (s:B ring)):B->(1->num)->B`;
                 `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `n:int`;
                 `poly_var (s:B ring) one`] EC_PREPSI_EXTEND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[POLY_VAR_UNIV; RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `poly_ring (s:B ring) (:1)`;
                 `h:A->B`; `(poly_const (s:B ring)):B->(1->num)->B`;
                 `(poly_var (s:B ring)):1->(1->num)->B`;
                 `ec_prepsi (r:A ring,a1,a2,a3,a4,a6) n`]
    POLY_EXTEND_COMPOSE_COEFFS) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[POLY_EXTEND_ID; EC_PREPSI_IN_POLY]);;
