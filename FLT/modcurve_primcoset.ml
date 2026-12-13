(* ========================================================================= *)
(* Primitive coset representatives and the coset polynomial.                 *)
(*                                                                           *)
(* modular_primcosetreps N: the triples (a,b,d) of numbers <= N with         *)
(* a * d = N, b < d and gcd(a,gcd(b,d)) = 1,                                 *)
(* with IN_MODULAR_PRIMCOSETREPS                                             *)
(* and FINITE_MODULAR_PRIMCOSETREPS. The coset conjugate                     *)
(* laurent_cosetconj k c f t is                                              *)
(* laurent_cosetsubst k c a b f at a triple t = (a,b,d) with a nonzero       *)
(* (LAURENT_COSETCONJ_TRIPLE) and 0 otherwise; the coset polynomial          *)
(* laurent_cosetpoly k c N f is the product of X - laurent_cosetconj k c f t *)
(* over the t in modular_primcosetreps N, a polynomial over k((q)).          *)
(*                                                                           *)
(* The file needs FLT/modcurve_phigen.ml.                                    *)
(* ========================================================================= *)

needs "FLT/modcurve_phigen.ml";;

(* ------------------------------------------------------------------------- *)
(* Primitive coset representatives.                                          *)
(* ------------------------------------------------------------------------- *)

let MODULAR_PRIMCOSETREPS = new_definition
 `modular_primcosetreps (N:num) =
        {(a:num,b:num,d:num) | a <= N /\ b <= N /\ d <= N /\ a * d = N /\
                               b < d /\ gcd(a,gcd(b,d)) = 1}`;;

let IN_MODULAR_PRIMCOSETREPS = prove
 (`!N a b d.
        ~(N = 0)
        ==> ((a,b,d) IN modular_primcosetreps N <=>
             a * d = N /\ b < d /\ gcd(a,gcd(b,d)) = 1)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULAR_PRIMCOSETREPS; IN_ELIM_THM; PAIR_EQ] THEN
  EQ_TAC THENL [MESON_TAC[]; STRIP_TAC] THEN
  MAP_EVERY EXISTS_TAC [`a:num`; `b:num`; `d:num`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (fun th -> rand(concl th) = `N:num`)) THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  MAP_EVERY (fun t -> STRUCT_CASES_TAC(SPEC t num_CASES))
   [`a:num`; `d:num`] THEN
  REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC);;

let FINITE_MODULAR_PRIMCOSETREPS = prove
 (`!N. FINITE(modular_primcosetreps N)`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `(0..N) CROSS ((0..N) CROSS (0..N))` THEN
  SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG] THEN
  REWRITE_TAC[SUBSET; FORALL_PAIR_THM; MODULAR_PRIMCOSETREPS; IN_ELIM_THM;
              PAIR_EQ; IN_CROSS; IN_NUMSEG] THEN
  MESON_TAC[LE_0]);;

(* ------------------------------------------------------------------------- *)
(* Coset conjugates and the coset polynomial.                                *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COSETCONJ = new_definition
 `laurent_cosetconj (k:A ring) (c:A) f (t:num#num#num) =
        if FST t = 0 then ring_0 (laurent_field k)
        else laurent_cosetsubst k c (FST t) (FST(SND t)) f`;;

let LAURENT_COSETCONJ_TRIPLE = prove
 (`!(k:A ring) c f a b d.
        ~(a = 0)
        ==> laurent_cosetconj k c f (a,b,d) = laurent_cosetsubst k c a b f`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LAURENT_COSETCONJ; FST; SND]);;

let LAURENT_COSETPOLY = new_definition
 `laurent_cosetpoly (k:A ring) (c:A) N f =
        ring_product (poly_ring (laurent_field k) (:1))
                     (modular_primcosetreps N)
          (\t. poly_sub (laurent_field k) (poly_var (laurent_field k) one)
                        (poly_const (laurent_field k)
                                    (laurent_cosetconj k c f t)))`;;
