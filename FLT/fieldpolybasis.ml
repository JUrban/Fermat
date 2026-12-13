(* ========================================================================= *)
(* The degree of a field with a basis of fractions over k[y], with no new    *)
(* constant. Elements s_0, ..., s_(n-1) of a field e over k, closed under    *)
(* products over k[y] (a multiplication table with coefficients in k[y]),    *)
(* independent over k[y], with every element of e a quotient of two          *)
(* k[y]-combinations, give [e:k(y)] = n.                                     *)
(*                                                                           *)
(* Route: a common denominator of finitely many elements of k(y)             *)
(* (FINITE_SUBSET_SUBFIELD_GENERATED_DENOMINATOR, IMAGE_POLY_EXTEND_1) turns *)
(* independence over k[y] into independence over k(y)                        *)
(* (POLY_EXTEND_INDEPENDENT_FRACTIONS); the k(y)-span W of the s_i is closed *)
(* under products (RING_SPAN_MUL_CLOSED_GENERATORS), and for v in W nonzero, *)
(* v W is spanned by the independent set v s_0, ..., v s_(n-1) of size n     *)
(* inside W (RING_INDEPENDENT_IMAGE_RING_MUL,                                *)
(* RING_SUM_INDEPENDENT_FAMILY_INJECTIVE), so v W = W                        *)
(* (RING_SPAN_FINITE_INDEPENDENT_DIVIDES, from RING_SPAN_IMAGE_MUL,          *)
(* RING_INDEPENDENT_INSERT, RING_INDEPENDENT_LE_SPAN); z v = u with u, v in  *)
(* W then puts z in W, and the s_i are a free basis (FREE_BASIS_FIELD,       *)
(* FREE_BASIS_EXTENSION_DEGREE). Neither y transcendental nor n >= 1 is      *)
(* needed.                                                                   *)
(*                                                                           *)
(* The families are num-indexed on {i | i < n}; c(y) is poly_extend (k,e) h  *)
(* (\u:1. y) c with c in poly_ring k (:1); c = 0 is c i = 0 for i < n. Every *)
(* hypothesis is used.                                                       *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 5 theorems of this file is kept.     *)

needs "Library/fieldtheory.ml";;

(* ------------------------------------------------------------------------- *)
(* Spans closed under products; a basis of fractions over k[y]               *)
(* ------------------------------------------------------------------------- *)

(* Multiplication by a nonzero v maps an independent set to an independent   *)
(* set                                                                       *)
let RING_INDEPENDENT_IMAGE_RING_MUL = prove
 (`!k l (h:A->B) s v.
        integral_domain l /\ ring_homomorphism (k,l) h /\
        v IN ring_carrier l /\ ~(v = ring_0 l) /\
        ring_independent (k,l) h s
        ==> ring_independent (k,l) h (IMAGE (ring_mul l v) s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_INDEPENDENT_IMP_SUBSET) THEN
  SUBGOAL_THEN `IMAGE (ring_mul l v) s SUBSET ring_carrier (l:B ring)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[RING_MUL; SUBSET];
    ALL_TAC] THEN
  UNDISCH_TAC `ring_independent (k,l) (h:A->B) s` THEN
  ASM_REWRITE_TAC[ring_independent; ring_dependent] THEN
  REWRITE_TAC[EXISTS_IN_IMAGE; CONTRAPOS_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `a:B` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!x y. x IN s /\ y IN s /\ ring_mul l v x = ring_mul l v y
          ==> (x:B) = y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`l:B ring`; `v:B`] THEN ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ring_mul l v) s DELETE ring_mul l v a =
    IMAGE (ring_mul l (v:B)) (s DELETE a)`
  SUBST_ALL_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `(!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\ a IN s
      ==> IMAGE f s DELETE f a = IMAGE (f:B->B) (s DELETE a)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `s DELETE (a:B)`; `v:B`]
    RING_SPAN_IMAGE_MUL) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST_ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_IMAGE]) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(a:B) = b`
   (fun th -> SUBST_ALL_TAC th THEN ASM_REWRITE_TAC[]) THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`l:B ring`; `v:B`] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SUBSET; RING_SPAN_SUBSET]);;
