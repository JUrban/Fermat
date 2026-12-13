(* ========================================================================= *)
(* Irreducible binomials: X^n - a is irreducible over a field k when an      *)
(* additive valuation-like map v has v(a) coprime to n, and it is then the   *)
(* minimal polynomial of an n-th root of a in a field extension.             *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 4 theorems of this file are kept.    *)

needs "Library/fieldtheory.ml";;
needs "Algebra/integral.ml";;

(* ------------------------------------------------------------------------- *)
(* For a field k, 0 < n and a in k, the binomial X^n - a is a monic          *)
(* polynomial of degree n in one variable over k.                            *)
(* ------------------------------------------------------------------------- *)

let POLY_X_POW_SUB_CONST_MONIC_DEG = prove
 (`!(k:A ring) n a.
        field k /\ 0 < n /\ a IN ring_carrier k
        ==> poly_sub k (poly_pow k (poly_var k one) n) (poly_const k a) IN
              ring_carrier(poly_ring k (:1)) /\
            monic k (poly_sub k (poly_pow k (poly_var k one) n)
                                (poly_const k a)) /\
            poly_deg k (poly_sub k (poly_pow k (poly_var k one) n)
                                   (poly_const k a)) = n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_1 k:A = ring_0 k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_deg k (poly_sub k (poly_pow k (poly_var k one) n)
                           (poly_const k (a:A))) = n`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_DEG_SUB_CONST; RING_POLYNOMIAL_POW;
                 RING_POLYNOMIAL_VAR; POLY_DEG_VAR_POW];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[monic] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[POLY_RING; IN_ELIM_THM; SUBSET_UNIV; RING_POLYNOMIAL_SUB;
                 RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR;
                 RING_POLYNOMIAL_CONST];
    ASM_SIMP_TAC[COEFF_POLY_SUB; COEFF_POLY_VARPOW; COEFF_POLY_CONST;
                 RING_SUB_RZERO; RING_1; LT_NZ;
                 ARITH_RULE `0 < (n:num) ==> ~(n = 0)`]]);;

(* ------------------------------------------------------------------------- *)
(* Evaluating the binomial X^n - a at z along a ring homomorphism h          *)
(* gives z^n - h(a).                                                         *)
(* ------------------------------------------------------------------------- *)

let POLY_EXTEND_X_POW_SUB_CONST = prove
 (`!(h:A->B) k l n a z.
        ring_homomorphism(k,l) h /\ a IN ring_carrier k /\
        z IN ring_carrier l
        ==> poly_extend (k,l) h (\v:1. z)
              (poly_sub k (poly_pow k (poly_var k one) n) (poly_const k a)) =
            ring_sub l (ring_pow l z n) (h a)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[POLY_EXTEND_SUB; RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR;
               RING_POLYNOMIAL_CONST; POLY_EXTEND_POW; POLY_EXTEND_VAR;
               POLY_EXTEND_CONST]);;
