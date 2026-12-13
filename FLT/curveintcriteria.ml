(* ========================================================================= *)
(* An integrality criterion over the maximal ideal of a valuation subring,   *)
(* and constancy from values at pairs of places in general position, two     *)
(* theorems with no new constant: VALUATION_SUBRING_MONIC_EVAL_INTEGRALITY   *)
(* and CURVE_CONSTANT_OF_VALUE_PAIRS_GENERAL_POSITION.                       *)
(*                                                                           *)
(* The integrality criterion: the monic p splits over the algebraically      *)
(* closed l as the product of the X - a(i)                                   *)
(* (ALGEBRAICALLY_CLOSED_MONIC_POLY_SPLITS); each a(i) is a root of p        *)
(* (POLY_ROOTS_SPLIT), so it is integral over av and lies in av              *)
(* (VALUATION_SUBRING_INTEGRAL_ELEMENT), and it lies in the maximal ideal,   *)
(* since p takes unit values at the units of av when only its leading        *)
(* coefficient is a unit (VALUATION_SUBRING_POLY_EVAL_DOMINANT,              *)
(* VALUATION_SUBRING_MONIC_ROOT_IN_MAXIMAL). Then f p(t) is f times the      *)
(* product of the factors t - h(a(i)) (POLY_EXTEND_LINEAR_FACTORS_PRODUCT),  *)
(* and the cancellation hypothesis at c = a(n), a(n - 1), ... peels the      *)
(* factors off one at a time (SUBRING_CANCEL_LINEAR_FACTORS, induction on    *)
(* n). The full splitting avoids the coefficients of a cofactor.             *)
(*                                                                           *)
(* Constancy: g2 = h c2 by the second hypothesis; at each pair the common    *)
(* value c has h c = h c2, since a nonzero constant has order 0              *)
(* (CURVE_HAS_VALUE_CONST_EQ); so g1 - h c2 satisfies the order bounds of    *)
(* L(u1) (CURVE_ORD_SUB_CONST_LOWER) and has the value 0 at the first place  *)
(* of every pair, and the first hypothesis gives g1 = h c2.                  *)
(*                                                                           *)
(* The valuation subring is a set av with valuation_subring l av, its        *)
(* maximal ideal the elements of av that are 0 or not invertible in av; a    *)
(* polynomial over it is a polynomial over l with coefficients in av. Some   *)
(* hypotheses are kept where the proofs do not need them: FINITE ss, FINITE  *)
(* u1, FINITE u2 and the places of u2 in the constancy theorem; f IN         *)
(* ring_carrier ff follows from the cancellation hypothesis at c = 0.        *)
(* ALGEBRAICALLY_CLOSED_MONIC_POLY_SPLITS is FLT/qbarcompletion.ml's         *)
(* ALGEBRAICALLY_CLOSED_FIELD_MONIC_SPLITS, outside this closure.            *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 8 theorems of this file are kept.    *)

needs "FLT/curveplace.ml";;

(* ------------------------------------------------------------------------- *)
(* Constants and values at places; constancy in general position             *)
(* ------------------------------------------------------------------------- *)

(* Subtracting a constant keeps a lower order bound N <= 0.                  *)
let CURVE_ORD_SUB_CONST_LOWER = prove
 (`!k l (h:A->B) w g c (N:int).
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        g IN ring_carrier l /\ c IN ring_carrier k /\
        N <= &0 /\ N <= curve_ord l w g
        ==> N <= curve_ord l w (ring_sub l g (h c))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `N:int`;
                 `g:B`; `(h:A->B) c`] CURVE_APPROX_NEAR_SUB) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `c:A`]
    CURVE_ORD_CONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[CURVE_ORD_0]);;

(* A constant h c has the value of h d at a place only if h c = h d.         *)
let CURVE_HAS_VALUE_CONST_EQ = prove
 (`!k l (h:A->B) w c d.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        c IN ring_carrier k /\ d IN ring_carrier k
        ==> (h c = h d \/ &0 < curve_ord l w (ring_sub l (h c) (h d)) <=>
             h c = h d)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `(h:A->B) c = h d` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_homomorphism(k,l) (h:A->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_SUB
    (ASSUME `ring_homomorphism(k,l) (h:A->B)`))] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_sub k c d:A`] CURVE_ORD_CONST) THEN
  ASM_SIMP_TAC[RING_SUB; INT_LT_REFL]);;

let CURVE_CONSTANT_OF_VALUE_PAIRS_GENERAL_POSITION = prove
 (`!k l (h:A->B) ss u1 u2 g1 g2.
        field_extension (k,l) h /\
        FINITE ss /\
        (!s. s IN ss
             ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s)) /\
        FINITE u1 /\ (!v. v IN u1 ==> curve_place (k,l) h v) /\
        FINITE u2 /\ (!v. v IN u2 ==> curve_place (k,l) h v) /\
        (!g. g IN ring_carrier l /\
             (!v. curve_place (k,l) h v /\ ~(v IN u1)
                  ==> &0 <= curve_ord l v g) /\
             (!v. v IN u1 ==> -- &1 <= curve_ord l v g) /\
             (!s. s IN ss
                  ==> g IN FST s /\
                      (g = h(ring_0 k) \/
                       &0 < curve_ord l (FST s) (ring_sub l g (h(ring_0 k)))))
             ==> g = ring_0 l) /\
        (!g. g IN ring_carrier l /\
             (!v. curve_place (k,l) h v /\ ~(v IN u2)
                  ==> &0 <= curve_ord l v g) /\
             (!v. v IN u2 ==> -- &1 <= curve_ord l v g)
             ==> ?c. c IN ring_carrier k /\ g = h c) /\
        g1 IN ring_carrier l /\ g2 IN ring_carrier l /\
        (!v. curve_place (k,l) h v /\ ~(v IN u1) ==> &0 <= curve_ord l v g1) /\
        (!v. v IN u1 ==> -- &1 <= curve_ord l v g1) /\
        (!v. curve_place (k,l) h v /\ ~(v IN u2) ==> &0 <= curve_ord l v g2) /\
        (!v. v IN u2 ==> -- &1 <= curve_ord l v g2) /\
        (!s. s IN ss
             ==> ?c. c IN ring_carrier k /\
                     (g1 IN FST s /\
                      (g1 = h c \/
                       &0 < curve_ord l (FST s) (ring_sub l g1 (h c)))) /\
                     (g2 IN SND s /\
                      (g2 = h c \/
                       &0 < curve_ord l (SND s) (ring_sub l g2 (h c)))))
        ==> ?c. c IN ring_carrier k /\ g1 = h c /\ g2 = h c`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,c) -> if n = "" then ALL_TAC else LABEL_TAC n c)
     (zip ["fe"; ""; "pss"; ""; "pu1"; ""; ""; "gp1"; "gp2";
           "g1"; "g2"; "g1a"; "g1b"; "g2a"; "g2b"; "val"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN `ring_homomorphism(k,l) (h:A->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REMOVE_THEN "gp2" (MP_TAC o SPEC `g2:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c2:A`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  EXISTS_TAC `c2:A` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `g1:B`; `(h:A->B) c2`] RING_SUB_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REMOVE_THEN "gp1" MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUB];
    X_GEN_TAC `v:B->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC CURVE_ORD_SUB_CONST_LOWER THEN EXISTS_TAC `k:A ring` THEN
    ASM_SIMP_TAC[INT_LE_REFL];
    X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_ORD_SUB_CONST_LOWER THEN EXISTS_TAC `k:A ring` THEN
    ASM_SIMP_TAC[INT_ARITH `-- &1:int <= &0`];
    ALL_TAC] THEN
  X_GEN_TAC `s:(B->bool)#(B->bool)` THEN DISCH_TAC THEN
  USE_THEN "pss" (fun th -> STRIP_ASSUME_TAC
   (MATCH_MP th (ASSUME `(s:(B->bool)#(B->bool)) IN ss`))) THEN
  USE_THEN "val" (fun th -> MP_TAC
   (MATCH_MP th (ASSUME `(s:(B->bool)#(B->bool)) IN ss`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  SUBGOAL_THEN `(h:A->B) c = h c2` SUBST_ALL_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `SND(s:(B->bool)#(B->bool))`; `c2:A`; `c:A`]
      CURVE_HAS_VALUE_CONST_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
    (ASSUME `ring_homomorphism(k,l) (h:A->B)`)] THEN
  ASM_SIMP_TAC[RING_SUB_RZERO; RING_SUB; RING_SUB_EQ_0] THEN
  MP_TAC(MATCH_MP CURVE_PLACE_IMP
   (ASSUME `curve_place (k,l) (h:A->B) (FST(s:(B->bool)#(B->bool)))`)) THEN
  STRIP_TAC THEN MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SIMP_TAC[]);;
