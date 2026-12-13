(* ========================================================================= *)
(* Hilbert's lower bound for the order of dx in wild ramification, with no   *)
(* new constant. For k algebraically closed of characteristic p, m finite    *)
(* Galois over l, x in l of order 1 at the restriction v of a place w of m,  *)
(* and p^a dividing e = ord_w(x), ord_w(dx) >= (e - 1) + (p^a - 1).          *)
(*                                                                           *)
(* Route: the stabilizer of w in Gal(m/l) has e elements (w has degree 1, so *)
(* f = 1), and e divides ord_w on its fixed field, over which m is Galois    *)
(* with group the stabilizer (Artin), so that w is alone over its            *)
(* restriction there (CURVE_GALOIS_STABILIZER_FIXED_ORD_DIVIDES).            *)
(* With t the uniformizer and D the derivation with D t = 1                  *)
(* (curvekahler.ml's CURVE_UNIFORMIZER_DERIVATION), D z has order at least d *)
(* = ord_w(D x) for z in the fixed field integral at w (z = c + x z',        *)
(* induction on min(n,d); CURVE_DERIVATION_SUBFIELD_ORD_BOUND). The orbit    *)
(* polynomial f, the product over the stabilizer of X - s t, has its         *)
(* coefficients in the fixed field and integral at w, f(t) = 0, and its      *)
(* constant term has order e, so its D has order exactly d. Applying D to    *)
(* f(t) = 0 (DERIVATION_POLY_EVAL) gives f'(t) = -(sum of t^i D(c_i)), of    *)
(* order d, and f'(t) is the product of the t - s t, s <> I                  *)
(* (Library/ring_det.ml's POLY_EVAL_DERIV_RING_PRODUCT_X_MINUS). Each factor *)
(* has order >= 1, and >= 2 when chi(s) = 1, chi(s) the value of s t / t at  *)
(* w, multiplicative on the stabilizer. A subgroup of order p^a              *)
(* (SYLOW_THEOREM) lies in the kernel of chi, since z^(p^a) = 1 forces z = 1 *)
(* in characteristic p (FIELD_CHAR_POW_EQ_1), and the count gives the bound  *)
(* (CURVE_GALOIS_WILD_LOCAL_COUNT). dx is nonzero since m is separable over  *)
(* k(x) (CURVE_ORD_ONE_SEPARATING_IMAGE).                                    *)
(*                                                                           *)
(* The fields k, l, m come with h and j, and k maps to m by j o h; the       *)
(* restriction v of w is {y | y IN ring_carrier l /\ j y IN w}; ord_w(dx) is *)
(* curve_ord m w (curve_kahler_coeff (k,m) (j o h) (curve_uniformizer m w)   *)
(* (kahler_d (k,m) (j o h) (j x))). Every hypothesis of the main statement   *)
(* is used. The order calculus (y = 0 or n <= ord y) is curveplace.ml's      *)
(* CURVE_APPROX_NEAR_ADD, _SUB, _MUL and CURVE_APPROX_DISJ_LE, and           *)
(* curvepoles.ml's CURVE_APPROX_NEAR_SUM.                                    *)
(* ========================================================================= *)

needs "FLT/curvegaloiscover.ml";;
needs "FLT/curvekahler.ml";;

(* ------------------------------------------------------------------------- *)
(* The exact order of a sum                                                  *)
(* ------------------------------------------------------------------------- *)

(* x + y has the order of x when y is 0 or of larger order                   *)
let CURVE_ORD_ADD_DOMINANT = prove
 (`!k m (hm:A->C) w x y.
        curve_place (k,m) hm w /\ x IN ring_carrier m /\ ~(x = ring_0 m) /\
        y IN ring_carrier m /\
        (y = ring_0 m \/ curve_ord m w x + &1 <= curve_ord m w y)
        ==> ~(ring_add m x y = ring_0 m) /\
            curve_ord m w (ring_add m x y) = curve_ord m w x`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `y:C = ring_0 m` THEN ASM_SIMP_TAC[RING_ADD_RZERO] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `w:C->bool`; `x:C`; `y:C`]
    CURVE_ORD_ADD_STRICT) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; DISCH_TAC] THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ring_neg m x:C = y` (SUBST_ALL_TAC o SYM) THENL
   [ASM_MESON_TAC[RING_ADD_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `w:C->bool`; `x:C`]
    CURVE_ORD_NEG) THEN
  ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Derivations of sums and of values of polynomials                          *)
(* ------------------------------------------------------------------------- *)

(* a derivation of s into itself commutes with finite sums                   *)
let DERIVATION_RING_SUM = prove
 (`!k s (h:A->B) D (f:K->B) tt.
        derivation (k,s) h (ring_module s) D /\ FINITE tt /\
        (!i. i IN tt ==> f i IN ring_carrier s)
        ==> D(ring_sum s tt f) = ring_sum s tt (\i. D(f i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP DERIVATION_0) THEN
  REWRITE_TAC[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DERIVATION_RING_MODULE] o
    check (fun th -> rand(concl th) = `D:B->B`)) THEN
  SPEC_TAC(`tt:K->bool`,`tt:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; FORALL_IN_INSERT; RING_SUM]);;

(* the terms c_i D(x^i) of D(p(x)), shifted by one index                     *)
let DERIVATION_POW_SUM_SHIFT = prove
 (`!k s (h:A->B) D (c:num->B) x n.
        ring_homomorphism (k,s) h /\ derivation (k,s) h (ring_module s) D /\
        x IN ring_carrier s /\ (!i. c i IN ring_carrier s)
        ==> ring_add s
             (ring_sum s (0..n) (\i. ring_mul s (c i) (D(ring_pow s x i))))
             (ring_mul s (ring_mul s (ring_mul s (ring_of_num s (n + 1))
                (c(n + 1))) (ring_pow s x n)) (D x)) =
            ring_sum s (0..n)
             (\i. ring_mul s (ring_mul s (ring_mul s (ring_of_num s (i + 1))
                    (c(i + 1))) (ring_pow s x i)) (D x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DERIVATION_RING_MODULE] o
    check (fun th -> rand(concl th) = `D:B->B`)) THEN
  SUBGOAL_THEN `(D:B->B) (ring_1 s) = ring_0 s` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP RING_HOMOMORPHISM_1) THEN
    ASM_SIMP_TAC[RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. ring_mul s (c(SUC i)) ((D:B->B)(ring_pow s x (SUC i))) =
        ring_mul s (ring_mul s (ring_mul s (ring_of_num s (i + 1))
          (c(i + 1))) (ring_pow s x i)) (D x)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `D:B->B`; `x:B`; `i:num`]
      DERIVATION_RING_MODULE_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ADD1] THEN
    MATCH_MP_TAC(RING_RULE
     `!r a b c d:A. ring_mul r a (ring_mul r b (ring_mul r c d)) =
                    ring_mul r (ring_mul r (ring_mul r b a) c) d`) THEN
    ASM_SIMP_TAC[RING_OF_NUM; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. ring_mul s (ring_mul s (ring_mul s (ring_of_num s (i + 1))
          (c(i + 1))) (ring_pow s x i)) ((D:B->B) x) IN ring_carrier s`
  ASSUME_TAC THENL
   [GEN_TAC THEN REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[RING_OF_NUM; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. ring_mul s (c i) ((D:B->B)(ring_pow s x i)) IN ring_carrier s`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG; ring_pow] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_LZERO] THEN
    ASM_MESON_TAC[RING_ADD_LZERO; RING_POW; ring_pow];
    ASM_SIMP_TAC[RING_SUM_CLAUSES_NUMSEG; LE_0; RING_MUL; RING_POW;
                 RING_OF_NUM] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV)
      [SYM th]) THEN
    MATCH_MP_TAC(GSYM RING_ADD_ASSOC) THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; RING_OF_NUM; RING_SUM]]);;

(* D(p(x)) = p'(x) D x + the sum of x^i D(c_i), c_i the coefficients         *)
(* of p (D need not vanish on the coefficients)                              *)
let DERIVATION_POLY_EVAL = prove
 (`!k s (h:A->B) D p x.
        ring_homomorphism (k,s) h /\ derivation (k,s) h (ring_module s) D /\
        p IN ring_carrier(poly_ring s (:1)) /\ x IN ring_carrier s
        ==> D(poly_eval s p x) =
            ring_add s (ring_mul s (poly_eval s (poly_deriv s p) x) (D x))
             (ring_sum s (0..poly_deg s p)
               (\i. ring_mul s (ring_pow s x i) (D(coeff i p))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DERIVATION_RING_MODULE] o
    check (fun th -> rand(concl th) = `D:B->B`)) THEN
  SUBGOAL_THEN `ring_polynomial s (p:(1->num)->B)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_POLYNOMIAL]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. coeff i (p:(1->num)->B) IN ring_carrier s` ASSUME_TAC THENL
   [ASM_SIMP_TAC[COEFF_IN_CARRIER_ALT]; ALL_TAC] THEN
  ABBREV_TAC `N = poly_deg s (p:(1->num)->B)` THEN
  MP_TAC(ISPECL [`s:B ring`; `x:B`; `p:(1->num)->B`] POLY_EVAL_EXPAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`s:B ring`; `poly_deriv s (p:(1->num)->B)`; `x:B`; `N:num`]
    POLY_EVAL_COEFF) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POLYNOMIAL_POLY_DERIV] THEN
    MP_TAC(ISPECL [`s:B ring`; `p:(1->num)->B`] POLY_DEG_DERIV_LE) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[COEFF_POLY_DERIV] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `D:B->B`;
                 `\i. ring_mul s (coeff i (p:(1->num)->B)) (ring_pow s x i)`;
                 `0..N`] DERIVATION_RING_SUM) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_POW] THEN
  DISCH_THEN SUBST1_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_ADD o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_POW]; DISCH_THEN SUBST1_TAC]
       THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `D:B->B`;
     `\i. coeff i (p:(1->num)->B)`; `x:B`; `N:num`] DERIVATION_POW_SUM_SHIFT))
         THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `coeff (N + 1) (p:(1->num)->B) = ring_0 s` SUBST1_TAC THENL
   [MATCH_MP_TAC COEFF_ABOVE_DEG THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_LZERO; RING_OF_NUM; RING_POW;
               RING_ADD_RZERO; RING_SUM; RING_MUL] THEN
  DISCH_THEN(K ALL_TAC) THEN
  MATCH_MP_TAC RING_SUM_RMUL THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_POW; RING_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* The orbit polynomial                                                      *)
(* ------------------------------------------------------------------------- *)

(* the coefficients of a product of the X - a_i, all a_i in a subring w,     *)
(* lie in w                                                                  *)
let COEFF_RING_PRODUCT_X_MINUS_SUBRING = prove
 (`!(r:A ring) w (a:K->A) s.
        w subring_of r /\ FINITE s /\ (!i. i IN s ==> a i IN w)
        ==> !n. coeff n (ring_product (poly_ring r (:1)) s
                  (\i. poly_sub r (poly_var r one) (poly_const r (a i)))) IN
                      w`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(w:A->bool) SUBSET ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[subring_of]; ALL_TAC] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[RING_PRODUCT_CLAUSES; POLY_RING_CLAUSES; COEFF_POLY_1;
              NOT_IN_EMPTY] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`b:K`; `t:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(fun ith -> STRIP_TAC THEN MP_TAC ith) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(a:K->A) b IN ring_carrier r` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; POLY_X_MINUS_A_IN_CARRIER] THEN
  REWRITE_TAC[POLY_RING_CLAUSES] THEN X_GEN_TAC `n:num` THEN
  W(MP_TAC o PART_MATCH (lhand o rand) COEFF_POLY_MUL_X_MINUS o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN
    REWRITE_TAC[GSYM POLY_RING_CLAUSES; RING_PRODUCT];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [COND_CASES_TAC THEN ASM_SIMP_TAC[IN_SUBRING_0];
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]]);;

(* the coefficients of the product over a group G of ring endomorphisms      *)
(* of the X - g t lie in the fixed field of G (repeated roots allowed,       *)
(* unlike RING_PRODUCT_X_MINUS_A_IN_FIXED_FIELD)                             *)
let COEFF_RING_PRODUCT_X_MINUS_FIXED = prove
 (`!(r:A ring) (G:(A->A)->bool) t.
        FINITE G /\ t IN ring_carrier r /\
        (!f. f IN G ==> ring_homomorphism (r,r) f) /\
        (!f g. f IN G /\ g IN G ==> f o g IN G) /\
        (!f. f IN G ==> ?f'. f' IN G /\ f' o f = I /\ f o f' = I)
        ==> !n. coeff n (ring_product (poly_ring r (:1)) G
                  (\g. poly_sub r (poly_var r one) (poly_const r (g t))))
                IN fixed_field r G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!g:A->A. g IN G ==> g t IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ABBREV_TAC `P = ring_product (poly_ring r (:1)) G
     (\g. poly_sub r (poly_var r one) (poly_const r ((g:A->A) t)))` THEN
  SUBGOAL_THEN `P IN ring_carrier(poly_ring (r:A ring) (:1))` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[RING_PRODUCT]; ALL_TAC] THEN
  SUBGOAL_THEN `!f:A->A. f IN G ==> f o P = (P:(1->num)->A)` ASSUME_TAC THENL
   [X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?f'. f' IN G /\ f' o f = I /\ (f:A->A) o f' = I`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(r,r) (f:A->A)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `r:A ring`; `f:A->A`; `(:1)`]
      RING_HOMOMORPHISM_POLY_RINGS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o ISPECL
     [`\g:A->A. poly_sub r (poly_var r one) (poly_const (r:A ring) (g t))`;
      `G:(A->A)->bool`] o MATCH_MP RING_HOMOMORPHISM_PRODUCT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[POLY_X_MINUS_A_IN_CARRIER]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "P" THEN
    TRANS_TAC EQ_TRANS
     `ring_product (poly_ring r (:1)) G
        (\g. poly_sub r (poly_var r one)
                        (poly_const (r:A ring) ((f:A->A) ((g:A->A) t))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
      REWRITE_TAC[o_THM] THEN
      MP_TAC(ISPECL [`r:A ring`; `r:A ring`; `f:A->A`;
                     `poly_var (r:A ring) (one:1)`;
                     `poly_const (r:A ring) ((g:A->A) t):(1->num)->A`]
        POLY_COMPOSE_HOMOMORPHISM_SUB) THEN
      ASM_SIMP_TAC[RING_POWERSERIES_VAR; RING_POWERSERIES_CONST] THEN
      DISCH_THEN SUBST1_TAC THEN BINOP_TAC THENL
       [MATCH_MP_TAC POLY_COMPOSE_HOMOMORPHISM_VAR;
        MATCH_MP_TAC POLY_COMPOSE_HOMOMORPHISM_CONST] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`poly_ring (r:A ring) (:1)`; `\g:A->A. (f:A->A) o g`;
                   `\u:A->A. poly_sub r (poly_var r one)
                                (poly_const (r:A ring) (u t))`;
                   `G:(A->A)->bool`] RING_PRODUCT_IMAGE) THEN
    ANTS_TAC THENL
     [MAP_EVERY X_GEN_TAC [`u:A->A`; `u':A->A`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o AP_TERM `\v:A->A. (f':A->A) o v` o
        check (fun th -> is_eq(concl th) && is_comb(lhs(concl th)))) THEN
      ASM_REWRITE_TAC[o_ASSOC; I_O_ID];
      ALL_TAC] THEN
    SUBGOAL_THEN `IMAGE (\g:A->A. (f:A->A) o g) G = G` SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE] THEN
      X_GEN_TAC `u:A->A` THEN EQ_TAC THENL
       [STRIP_TAC THEN ASM_SIMP_TAC[];
        DISCH_TAC THEN EXISTS_TAC `(f':A->A) o (u:A->A)` THEN
        ASM_SIMP_TAC[o_ASSOC; I_O_ID]];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FIXED_FIELD] THEN CONJ_TAC THENL
   [MATCH_MP_TAC COEFF_IN_CARRIER_ALT THEN ASM_REWRITE_TAC[RING_POLYNOMIAL];
    X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(f:A->A) (coeff n P) = coeff n (f o P)` SUBST1_TAC THENL
     [REWRITE_TAC[COEFF_COMPOSE]; ASM_SIMP_TAC[]]]);;

(* for I in G: f(t) = 0, f'(t) is the product of the t - s t, s in G         *)
(* DELETE I, and the constant term is the product of the -s t                *)
let RING_PRODUCT_X_MINUS_ORBIT_FACTS = prove
 (`!(m:C ring) (G:(C->C)->bool) t.
        integral_domain m /\ FINITE G /\ I IN G /\ t IN ring_carrier m /\
        (!s. s IN G ==> s t IN ring_carrier m)
        ==> ring_product (poly_ring m (:1)) G
              (\s. poly_sub m (poly_var m one) (poly_const m (s t)))
            IN ring_carrier (poly_ring m (:1)) /\
            poly_eval m (ring_product (poly_ring m (:1)) G
              (\s. poly_sub m (poly_var m one) (poly_const m (s t)))) t =
            ring_0 m /\
            poly_eval m (poly_deriv m (ring_product (poly_ring m (:1)) G
              (\s. poly_sub m (poly_var m one) (poly_const m (s t))))) t =
            ring_product m (G DELETE I) (\s. ring_sub m t (s t)) /\
            coeff 0 (ring_product (poly_ring m (:1)) G
              (\s. poly_sub m (poly_var m one) (poly_const m (s t)))) =
            ring_product m G (\s. ring_neg m (s t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!a x:C. a IN ring_carrier m /\ x IN ring_carrier m
            ==> poly_eval m (poly_sub m (poly_var m one) (poly_const m a)) x =
                ring_sub m x a`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[POLY_EVAL_SUB; RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST;
                 POLY_EVAL_VAR; POLY_EVAL_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:C. x IN ring_carrier m
          ==> poly_eval m (ring_product (poly_ring m (:1)) G
                (\s. poly_sub m (poly_var m one) (poly_const m (s t)))) x =
              ring_product m G (\s:C->C. ring_sub m x (s t))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_EVAL_RING_PRODUCT o
      lhand o snd) THEN
    ASM_SIMP_TAC[POLY_X_MINUS_A_IN_CARRIER] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_PRODUCT_EQ THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[RING_PRODUCT];
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_PRODUCT_EQ_0] THEN
    EXISTS_TAC `I:C->C` THEN ASM_SIMP_TAC[I_THM; RING_SUB_REFL];
    MP_TAC(BETA_RULE(ISPECL [`m:C ring`; `\s:C->C. s (t:C)`;
                             `G:(C->C)->bool`; `I:C->C`]
      POLY_EVAL_DERIV_RING_PRODUCT_X_MINUS)) THEN
    ASM_REWRITE_TAC[I_THM];
    MP_TAC(ISPECL [`m:C ring`;
                   `ring_product (poly_ring m (:1)) G
                     (\s. poly_sub m (poly_var m one)
                           (poly_const m ((s:C->C) t)))`] POLY_EVAL_AT_0) THEN
    REWRITE_TAC[RING_PRODUCT] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_0] THEN
    MATCH_MP_TAC RING_PRODUCT_EQ THEN ASM_SIMP_TAC[RING_SUB_LZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The stabilizer of a place and its fixed field                             *)
(* ------------------------------------------------------------------------- *)

(* the stabilizer of a set w in a Galois group is a subgroup                 *)
let GALOIS_GROUP_SET_STABILIZER_SUBGROUP = prove
 (`!l m (j:B->C) (w:C->bool).
        {s | s IN group_carrier(galois_group (l,m) j) /\ IMAGE s w = w}
        subgroup_of galois_group (l,m) j`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`galois_group (l:B ring,m:C ring) (j:B->C)`; `(:C->bool)`;
                 `IMAGE:(C->C)->(C->bool)->(C->bool)`; `w:C->bool`]
    SUBGROUP_OF_GROUP_STABILIZER) THEN
  REWRITE_TAC[GALOIS_GROUP_ACTION; IN_UNIV; group_stabilizer]);;

(* at a place w of degree 1, the order of the stabilizer of w divides        *)
(* the order of every element of its fixed field: m is Galois over the       *)
(* fixed field with group the stabilizer (ARTIN_FIXED_FIELD), and the        *)
(* stabilizer card e f there is the ramification index                       *)
let CURVE_GALOIS_STABILIZER_FIXED_ORD_DIVIDES = prove
 (`!k l m (h:A->B) (j:B->C) w z.
        field_extension (k,l) h /\ finite_extension (l,m) j /\
        galois_extension (l,m) j /\ curve_place (k,m) (j o h) w /\
        curve_place_degree (k,m) (j o h) w = 1 /\
        z IN fixed_field m
              {s | s IN group_carrier(galois_group (l,m) j) /\ IMAGE s w = w}
        ==> &(CARD {s | s IN group_carrier(galois_group (l,m) j) /\
                        IMAGE s w = w}) divides curve_ord m w z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `G = {s | s IN group_carrier(galois_group (l,m) (j:B->C)) /\
                       IMAGE s w = w}` THEN
  SUBGOAL_THEN `G subgroup_of galois_group (l:B ring,m:C ring) (j:B->C)`
  ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[GALOIS_GROUP_SET_STABILIZER_SUBGROUP];
       ALL_TAC] THEN
  SUBGOAL_THEN `!s:C->C. s IN G ==> IMAGE s w = w` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (l:B ring,m:C ring) j` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `field (m:C ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (k:A ring,m:C ring) ((j:B->C) o (h:A->B))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (G:(C->C)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(galois_group (l:B ring,m:C ring) (j:B->C))` THEN
    ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN EXPAND_TAC "G" THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `m:C ring`; `G:(C->C)->bool`]
    GALOIS_GROUP_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:C ring`; `G:(C->C)->bool`] ARTIN_FIXED_FIELD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [SUBGROUP_OF_GALOIS_GROUP]) THEN
    ASM_SMT_TAC[SUBSET; GALOIS_GROUP_RING_AUTOMORPHISM];
    STRIP_TAC] THEN
  ABBREV_TAC `zf = subfield_generated m (fixed_field m (G:(C->C)->bool))` THEN
  SUBGOAL_THEN `ring_carrier zf = fixed_field m (G:(C->C)->bool)` ASSUME_TAC
  THENL
   [EXPAND_TAC "zf" THEN MATCH_MP_TAC CARRIER_SUBFIELD_GENERATED_SUBFIELD THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (zf:C ring,m) I` ASSUME_TAC THENL
   [EXPAND_TAC "zf" THEN ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (k:A ring,zf:C ring) ((j:B->C) o (h:A->B))`
  ASSUME_TAC THENL
   [EXPAND_TAC "zf" THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
      check (fun th -> is_binary "SUBSET" (concl th) &&
                       rand(concl th) = `fixed_field m (G:(C->C)->bool)`)) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
      FIELD_EXTENSION_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_place (k,m) ((I:C->C) o (j:B->C) o (h:A->B)) w`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[I_O_ID]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_place_degree (k,m) ((I:C->C) o (j:B->C) o (h:A->B)) w =
      1`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[I_O_ID]; ALL_TAC] THEN
  ABBREV_TAC `wZ = {y:C | y IN ring_carrier zf /\ I y IN w}` THEN
  SUBGOAL_THEN `curve_place (k,zf) ((j:B->C) o (h:A->B)) wZ` ASSUME_TAC THENL
   [EXPAND_TAC "wZ" THEN MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN
    EXISTS_TAC `m:C ring` THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:C. y IN ring_carrier zf ==> (I y IN w <=> y IN wZ)`
  ASSUME_TAC THENL
   [EXPAND_TAC "wZ" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `zf:C ring`; `m:C ring`; `(j:B->C) o (h:A->B)`;
                 `I:C->C`; `w:C->bool`] CURVE_GALOIS_STABILIZER_CARD) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `zf:C ring`; `m:C ring`; `(j:B->C) o (h:A->B)`;
                 `I:C->C`; `wZ:C->bool`; `w:C->bool`]
    CURVE_INERTIA_DEGREE_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[MULT_CLAUSES] THEN
  SUBGOAL_THEN `{s | s IN G /\ IMAGE s w = w} = (G:(C->C)->bool)`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `s:C->C` THEN EQ_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `zf:C ring`; `m:C ring`; `(j:B->C) o (h:A->B)`;
                 `I:C->C`; `wZ:C->bool`; `w:C->bool`; `z:C`]
    CURVE_ORD_RESTRICT) THEN
  ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[int_divides] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The derivation on the fixed field                                         *)
(* ------------------------------------------------------------------------- *)

(* for z in zs integral at w, D z is 0 or of order at least min(n,d), d      *)
(* the order of D xx: z = c + xx z' with z' in zs integral at w, as          *)
(* orders in zs that are positive are at least ord xx                        *)
let CURVE_DERIVATION_SUBFIELD_ORD_STEP = prove
 (`!k m (hm:A->C) w D zs xx.
        field_extension (k,m) hm /\ curve_place (k,m) hm w /\
        curve_place_degree (k,m) hm w = 1 /\
        derivation (k,m) hm (ring_module m) D /\
        (!f. f IN w ==> D f IN w) /\
        zs subfield_of m /\ (!c. c IN ring_carrier k ==> hm c IN zs) /\
        xx IN zs /\ ~(xx = ring_0 m) /\ &1 <= curve_ord m w xx /\
        (!z. z IN zs /\ ~(z = ring_0 m) /\ &1 <= curve_ord m w z
             ==> curve_ord m w xx <= curve_ord m w z)
        ==> !n z. z IN zs /\ z IN w
                  ==> D z = ring_0 m \/
                      min (&n) (curve_ord m w (D xx)) <= curve_ord m w (D z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "dw") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "gap"))))))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DERIVATION_RING_MODULE] o
    check (fun th -> rand(concl th) = `D:C->C`)) THEN
  SUBGOAL_THEN `!y:C. y IN zs ==> y IN ring_carrier m` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!y:C. y IN w ==> y IN ring_carrier m` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(xx:C) IN ring_carrier m` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(xx:C) IN w` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_SIMP_TAC[] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `d = curve_ord m w ((D:C->C) xx)` THEN
  SUBGOAL_THEN `&0 <= d:int` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`]
      CURVE_PLACE_ORD_NONNEG) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  INDUCT_TAC THENL
     [REPEAT STRIP_TAC THEN DISJ2_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `w:C->bool`;
                     `(D:C->C) z`] CURVE_PLACE_ORD_NONNEG) THEN
      ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `z:C` THEN STRIP_TAC THEN
    ABBREV_TAC `c = curve_eval (k,m) (hm:A->C) w z` THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
     [EXPAND_TAC "c" THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `(hm:A->C) c IN zs` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(hm:A->C) c IN ring_carrier m /\ (z:C) IN ring_carrier m`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub m z ((hm:A->C) c) IN zs` ASSUME_TAC THENL
     [MATCH_MP_TAC IN_SUBFIELD_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub m z ((hm:A->C) c) = ring_0 m \/
      curve_ord m w xx <= curve_ord m w (ring_sub m z (hm c))`
    ASSUME_TAC THENL
     [ASM_CASES_TAC `z = (hm:A->C) c` THENL
       [DISJ1_TAC THEN ASM_SIMP_TAC[RING_SUB_REFL]; DISJ2_TAC] THEN
      USE_THEN "gap" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SUB_EQ_0] THEN
      MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `w:C->bool`; `z:C`;
                     `c:A`] CURVE_EVAL_EQ_CONST) THEN
      ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    ABBREV_TAC `y = ring_sub m z ((hm:A->C) c)` THEN
    SUBGOAL_THEN `(y:C) IN ring_carrier m` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?z'. z' IN zs /\ z' IN w /\
           z = ring_add m ((hm:A->C) c) (ring_mul m xx z')`
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `ring_mul m (y:C) (ring_inv m xx)` THEN
      SUBGOAL_THEN `ring_inv m (xx:C) IN ring_carrier m /\
                    ~(ring_inv m xx = ring_0 m)` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_mul m (y:C) (ring_inv m xx) IN zs` ASSUME_TAC THENL
       [MATCH_MP_TAC IN_SUBFIELD_MUL THEN ASM_SIMP_TAC[IN_SUBFIELD_INV];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_mul m xx (ring_mul m (y:C) (ring_inv m xx)) = y`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`m:C ring`; `xx:C`] FIELD_MUL_RINV) THEN
        ASM_SIMP_TAC[] THEN
        MP_TAC(ISPECL [`m:C ring`; `xx:C`; `y:C`; `ring_inv m (xx:C)`]
         (RING_RULE `!r x y z:A. ring_mul r x z = ring_1 r
                      ==> ring_mul r x (ring_mul r y z) = y`)) THEN
        ASM_SIMP_TAC[RING_INV];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_CASES_TAC `y = ring_0 (m:C ring)` THEN
        ASM_SIMP_TAC[RING_MUL_LZERO; RING_INV] THEN
        MATCH_MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`]
          CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
        ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
        MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `w:C->bool`; `y:C`;
                       `ring_inv m (xx:C)`] CURVE_ORD_MUL) THEN
        MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `w:C->bool`;
                       `xx:C`] CURVE_ORD_INV) THEN
        ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        DISCH_THEN SUBST1_TAC THEN
        UNDISCH_TAC
         `y = ring_0 m \/ curve_ord m w xx <= curve_ord m w (y:C)` THEN
        ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
        UNDISCH_TAC `ring_sub m z ((hm:A->C) c) = y` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        MATCH_MP_TAC(RING_RULE
         `!r a b:A. b = ring_add r a (ring_sub r b a)`) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `z:C`)) THEN
    SUBGOAL_THEN `(z':C) IN ring_carrier m /\ (D:C->C) z' IN ring_carrier m /\
                  D xx IN ring_carrier m /\ xx IN ring_carrier m`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    SUBGOAL_THEN
     `ring_add m (ring_mul m xx ((D:C->C) z')) (ring_mul m z' (D xx))
      IN ring_carrier m`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_ADD_LZERO] THEN
    MATCH_MP_TAC CURVE_APPROX_NEAR_ADD THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `hm:A->C`] THEN
    ASM_SIMP_TAC[RING_MUL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_APPROX_DISJ_LE THEN
      EXISTS_TAC `curve_ord m w (xx:C) + min (&n) d` THEN CONJ_TAC THENL
       [MATCH_MP_TAC CURVE_APPROX_NEAR_MUL THEN
        MAP_EVERY EXISTS_TAC [`k:A ring`; `hm:A->C`] THEN
        ASM_SIMP_TAC[INT_LE_REFL];
        REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN ASM_INT_ARITH_TAC];
      MATCH_MP_TAC CURVE_APPROX_DISJ_LE THEN
      EXISTS_TAC `&0 + d:int` THEN CONJ_TAC THENL
       [MATCH_MP_TAC CURVE_APPROX_NEAR_MUL THEN
        MAP_EVERY EXISTS_TAC [`k:A ring`; `hm:A->C`] THEN
        ASM_SIMP_TAC[INT_LE_REFL] THEN
        MATCH_MP_TAC(TAUT `q ==> p \/ q`) THEN
        MATCH_MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`]
          CURVE_PLACE_ORD_NONNEG) THEN
        ASM_REWRITE_TAC[];
        INT_ARITH_TAC]]);;

(* hence D z is 0 or of order at least ord(D xx)                             *)
let CURVE_DERIVATION_SUBFIELD_ORD_BOUND = prove
 (`!k m (hm:A->C) w D zs xx.
        field_extension (k,m) hm /\ curve_place (k,m) hm w /\
        curve_place_degree (k,m) hm w = 1 /\
        derivation (k,m) hm (ring_module m) D /\
        (!f. f IN w ==> D f IN w) /\
        zs subfield_of m /\ (!c. c IN ring_carrier k ==> hm c IN zs) /\
        xx IN zs /\ ~(xx = ring_0 m) /\ &1 <= curve_ord m w xx /\
        (!z. z IN zs /\ ~(z = ring_0 m) /\ &1 <= curve_ord m w z
             ==> curve_ord m w xx <= curve_ord m w z)
        ==> !z. z IN zs /\ z IN w
                ==> D z = ring_0 m \/
                    curve_ord m w (D xx) <= curve_ord m w (D z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_DERIVATION_SUBFIELD_ORD_STEP) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  X_GEN_TAC `z:C` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(xx:C) IN ring_carrier m` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(xx:C) IN w` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= curve_ord m w ((D:C->C) xx)` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`]
      CURVE_PLACE_ORD_NONNEG) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`num_of_int(curve_ord m w ((D:C->C) xx))`; `z:C`]) THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT] THEN
  REWRITE_TAC[INT_ARITH `min (d:int) d = d`]);;

(* an element c0 of zs with the order of xx has D c0 of order exactly        *)
(* ord(D xx): c0 = xx u with u a unit in zs                                  *)
let CURVE_DERIVATION_SUBFIELD_ORD_EXACT = prove
 (`!k m (hm:A->C) w D zs xx c0.
        field_extension (k,m) hm /\ curve_place (k,m) hm w /\
        curve_place_degree (k,m) hm w = 1 /\
        derivation (k,m) hm (ring_module m) D /\
        (!f. f IN w ==> D f IN w) /\
        zs subfield_of m /\ (!c. c IN ring_carrier k ==> hm c IN zs) /\
        xx IN zs /\ ~(xx = ring_0 m) /\ &1 <= curve_ord m w xx /\
        (!z. z IN zs /\ ~(z = ring_0 m) /\ &1 <= curve_ord m w z
             ==> curve_ord m w xx <= curve_ord m w z) /\
        ~(D xx = ring_0 m) /\
        c0 IN zs /\ ~(c0 = ring_0 m) /\ curve_ord m w c0 = curve_ord m w xx
        ==> ~(D c0 = ring_0 m) /\
            curve_ord m w (D c0) = curve_ord m w (D xx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `w:C->bool`; `D:C->C`;
                 `zs:C->bool`; `xx:C`] CURVE_DERIVATION_SUBFIELD_ORD_BOUND)
                     THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DERIVATION_RING_MODULE] o
    check (fun th -> rand(concl th) = `D:C->C`)) THEN
  SUBGOAL_THEN `!y:C. y IN zs ==> y IN ring_carrier m` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(xx:C) IN ring_carrier m /\ (c0:C) IN ring_carrier m`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?u. u IN zs /\ u IN w /\ ~(u = ring_0 m) /\ curve_ord m w u = &0 /\
        c0 = ring_mul m xx (u:C)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `ring_mul m (c0:C) (ring_inv m xx)` THEN
    SUBGOAL_THEN `ring_inv m (xx:C) IN ring_carrier m /\
                  ~(ring_inv m xx = ring_0 m)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul m (c0:C) (ring_inv m xx) IN zs` ASSUME_TAC THENL
     [MATCH_MP_TAC IN_SUBFIELD_MUL THEN ASM_SIMP_TAC[IN_SUBFIELD_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_mul m (c0:C) (ring_inv m xx) = ring_0 m)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_MUL_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN `curve_ord m w (ring_mul m (c0:C) (ring_inv m xx)) = &0`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `w:C->bool`; `c0:C`;
                     `ring_inv m (xx:C)`] CURVE_ORD_MUL) THEN
      MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `w:C->bool`;
                     `xx:C`] CURVE_ORD_INV) THEN
      ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`]
        CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      ASM_SIMP_TAC[RING_MUL; RING_INV; INT_LE_REFL];
      MP_TAC(ISPECL [`m:C ring`; `xx:C`] FIELD_MUL_RINV) THEN
      ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`m:C ring`; `xx:C`; `c0:C`; `ring_inv m (xx:C)`]
       (RING_RULE `!r x y z:A. ring_mul r x z = ring_1 r
                    ==> y = ring_mul r x (ring_mul r y z)`)) THEN
      ASM_SIMP_TAC[RING_INV]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `c0:C`)) THEN
  SUBGOAL_THEN `(u:C) IN ring_carrier m /\ (D:C->C) u IN ring_carrier m /\
                D xx IN ring_carrier m`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `ring_add m (ring_mul m xx ((D:C->C) u)) (ring_mul m u (D xx)) =
    ring_add m (ring_mul m u (D xx)) (ring_mul m xx (D u))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_ADD_SYM THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_ord m w (ring_mul m u ((D:C->C) xx)) = curve_ord m w (D xx)`
  (SUBST1_TAC o SYM) THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `w:C->bool`; `u:C`;
                   `(D:C->C) xx`] CURVE_ORD_MUL) THEN
    ASM_SIMP_TAC[INT_ADD_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_mul m u ((D:C->C) xx) = ring_0 m)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_MUL_EQ_0]; ALL_TAC] THEN
  MATCH_MP_TAC CURVE_ORD_ADD_DOMINANT THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `hm:A->C`] THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  MATCH_MP_TAC CURVE_APPROX_DISJ_LE THEN
  EXISTS_TAC `curve_ord m w (xx:C) + curve_ord m w ((D:C->C) xx)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_APPROX_NEAR_MUL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `hm:A->C`] THEN
    ASM_SIMP_TAC[INT_LE_REFL];
    MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `w:C->bool`; `u:C`;
                   `(D:C->C) xx`] CURVE_ORD_MUL) THEN
    ASM_SIMP_TAC[] THEN ASM_INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Separability over k(x)                                                    *)
(* ------------------------------------------------------------------------- *)

(* x of order 1 at a place of l, m finite and separable over l, and m        *)
(* finite over k(j x): m is separable over k(j x), since j maps k(x)         *)
(* onto k(j x) and l is separable over k(x) (CURVE_ORD_ONE_SEPARATING)       *)
let CURVE_ORD_ONE_SEPARATING_IMAGE = prove
 (`!k l m (h:A->B) (j:B->C) x v.
        perfect_field k /\ field_extension (k,l) h /\
        finite_extension (l,m) j /\ separable_extension (l,m) j /\
        x IN ring_carrier l /\
        finite_extension
         (subfield_generated m (j x INSERT IMAGE (j o h) (ring_carrier k)),m)
         I /\
        curve_place (k,l) h v /\ curve_ord l v x = &1
        ==> separable_extension
             (subfield_generated m
               (j x INSERT IMAGE (j o h) (ring_carrier k)),m) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field_extension (l:B ring,m:C ring) j` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `field (l:B ring) /\ field (m:C ring) /\
                ring_monomorphism (l,m) (j:B->C)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  ABBREV_TAC `S = (x:B) INSERT IMAGE (h:A->B) (ring_carrier k)` THEN
  SUBGOAL_THEN `(S:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[INSERT_SUBSET] THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(j:B->C) x INSERT IMAGE (j o (h:A->B)) (ring_carrier k) =
    IMAGE j (S:B->bool)`
  SUBST_ALL_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[IMAGE_CLAUSES; IMAGE_o]; ALL_TAC] THEN
  ABBREV_TAC `Kx = subfield_generated l (S:B->bool)` THEN
  SUBGOAL_THEN `field (Kx:B ring)` ASSUME_TAC THENL
   [EXPAND_TAC "Kx" THEN ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (Kx:B ring,l) I` ASSUME_TAC THENL
   [EXPAND_TAC "Kx" THEN ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated m (IMAGE (j:B->C) S)) =
    IMAGE j (ring_carrier Kx)`
  ASSUME_TAC THENL
   [EXPAND_TAC "Kx" THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "Kx" THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `K1 = subfield_generated m (IMAGE (j:B->C) S)` THEN
  SUBGOAL_THEN `field_extension (Kx:B ring,m:C ring) j` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:B->B`; `j:B->C`; `Kx:B ring`; `l:B ring`; `m:C ring`]
      FIELD_EXTENSION_TRANS) THEN
    ASM_REWRITE_TAC[I_O_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (Kx:B ring,K1:C ring) j` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:B->C`; `Kx:B ring`; `m:C ring`;
                   `ring_carrier(K1:C ring)`]
      FIELD_EXTENSION_INTO_SUBFIELD_GENERATED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[SUBSET_REFL]; ALL_TAC] THEN
    EXPAND_TAC "K1" THEN REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_isomorphism (Kx:B ring,K1:C ring) j` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_ISOMORPHISM_MONOMORPHISM] THEN
    MATCH_MP_TAC FIELD_EXTENSION_IMP_MONOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (K1:C ring,m) I` ASSUME_TAC THENL
   [EXPAND_TAC "K1" THEN ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `finite_extension (Kx:B ring,l) I` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:B->B`; `j:B->C`; `Kx:B ring`; `l:B ring`; `m:C ring`]
      FINITE_EXTENSION_TRANS_EQ) THEN
    ASM_REWRITE_TAC[I_O_ID] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`j:B->C`; `I:C->C`; `Kx:B ring`; `K1:C ring`; `m:C ring`]
      FINITE_EXTENSION_TRANS) THEN
    ASM_REWRITE_TAC[I_O_ID] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `v:B->bool`; `x:B`]
    CURVE_ORD_ONE_SEPARATING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `subfield_generated l (S:B->bool) = Kx` THEN
    EXPAND_TAC "S" THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`j:B->C`; `I:C->C`; `Kx:B ring`; `K1:C ring`;
                       `m:C ring`] SEPARABLE_EXTENSION_INTERMEDIATE) THEN
  ASM_REWRITE_TAC[I_O_ID] THEN
  MP_TAC(ISPECL [`I:B->B`; `j:B->C`; `Kx:B ring`; `l:B ring`; `m:C ring`]
    SEPARABLE_EXTENSION_TRANS_EQ) THEN
  ASM_REWRITE_TAC[I_O_ID]);;

(* ------------------------------------------------------------------------- *)
(* The character of the stabilizer                                           *)
(* ------------------------------------------------------------------------- *)

(* for s an automorphism fixing w, s t / t is a unit at w                    *)
let CURVE_AUTOMORPHISM_UNIFORMIZER_RATIO_UNIT = prove
 (`!k m (hm:A->C) w t s.
        field_extension (k,m) hm /\ curve_place (k,m) hm w /\
        t IN ring_carrier m /\ curve_ord m w t = &1 /\
        ring_automorphism m s /\ IMAGE s w = w
        ==> s t IN ring_carrier m /\ ~(s t = ring_0 m) /\
            curve_ord m w (s t) = &1 /\
            ring_mul m (s t) (ring_inv m t) IN w /\
            ~(ring_mul m (s t) (ring_inv m t) = ring_0 m) /\
            curve_ord m w (ring_mul m (s t) (ring_inv m t)) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `ring_homomorphism (m,m) (s:C->C)` ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[ring_endomorphism]
      RING_AUTOMORPHISM_IMP_ENDOMORPHISM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(t = ring_0 (m:C ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `curve_ord m w (t:C) = &1` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:C->C) t IN ring_carrier m` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_ord m w ((s:C->C) t) = &1` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `s:C->C`; `w:C->bool`;
                   `t:C`] CURVE_ORD_IMAGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((s:C->C) t = ring_0 m)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `curve_ord m w ((s:C->C) t) = &1` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv m (t:C) IN ring_carrier m /\
                ~(ring_inv m t = ring_0 m)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_ord m w (ring_mul m ((s:C->C) t) (ring_inv m t)) = &0`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `w:C->bool`;
                   `(s:C->C) t`; `ring_inv m (t:C)`] CURVE_ORD_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `w:C->bool`;
                   `t:C`] CURVE_ORD_INV) THEN
    ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_MUL_EQ_0] THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`]
    CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
  ASM_SIMP_TAC[RING_MUL; INT_LE_REFL]);;

(* chi(s) = the value of s t / t at w is multiplicative                      *)
let CURVE_AUTOMORPHISM_UNIFORMIZER_RATIO_MUL = prove
 (`!k m (hm:A->C) w t s s'.
        field_extension (k,m) hm /\ curve_place (k,m) hm w /\
        curve_place_degree (k,m) hm w = 1 /\
        t IN ring_carrier m /\ curve_ord m w t = &1 /\
        ring_automorphism m s /\
        (!c. c IN ring_carrier k ==> s(hm c) = hm c) /\ IMAGE s w = w /\
        ring_automorphism m s' /\ IMAGE s' w = w
        ==> curve_eval (k,m) hm w (ring_mul m ((s o s') t) (ring_inv m t)) =
            ring_mul k
             (curve_eval (k,m) hm w (ring_mul m (s t) (ring_inv m t)))
             (curve_eval (k,m) hm w (ring_mul m (s' t) (ring_inv m t)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `w:C->bool`; `t:C`;
                 `s:C->C`] CURVE_AUTOMORPHISM_UNIFORMIZER_RATIO_UNIT) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `w:C->bool`; `t:C`;
                 `s':C->C`] CURVE_AUTOMORPHISM_UNIFORMIZER_RATIO_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `ring_homomorphism (m,m) (s:C->C)` ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[ring_endomorphism]
      RING_AUTOMORPHISM_IMP_ENDOMORPHISM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv m (t:C) IN ring_carrier m` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `(s:C->C) ((s':C->C) t) IN ring_carrier m` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(s:C->C) (ring_mul m ((s':C->C) t) (ring_inv m t)) =
    ring_mul m (s (s' t)) (ring_inv m (s t))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`m:C ring`; `m:C ring`; `s:C->C`] RING_HOMOMORPHISM_MUL)
       THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    AP_TERM_TAC THEN
    MP_TAC(ISPECL [`m:C ring`; `m:C ring`; `s:C->C`]
      FIELD_HOMOMORPHISM_INV) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul m (((s:C->C) o (s':C->C)) t) (ring_inv m t) =
    ring_mul m (s (ring_mul m (s' t) (ring_inv m t)))
               (ring_mul m (s t) (ring_inv m t))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[o_THM] THEN
    MP_TAC(ISPECL [`m:C ring`; `(s:C->C) t`] FIELD_MUL_LINV) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`m:C ring`; `(s:C->C) ((s':C->C) t)`;
                   `ring_inv m ((s:C->C) t)`; `(s:C->C) t`;
                   `ring_inv m (t:C)`]
     (RING_RULE `!r a b c d:A. ring_mul r b c = ring_1 r
                  ==> ring_mul r a d =
                      ring_mul r (ring_mul r a b) (ring_mul r c d)`)) THEN
    ASM_SIMP_TAC[RING_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:C->C) (ring_mul m ((s':C->C) t) (ring_inv m t)) IN w`
  ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (s:C->C) w = w` THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `w:C->bool`;
                 `(s:C->C) (ring_mul m ((s':C->C) t) (ring_inv m t))`;
                 `ring_mul m ((s:C->C) t) (ring_inv m t)`] CURVE_EVAL_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `s:C->C`; `I:A->A`;
                 `w:C->bool`; `ring_mul m ((s':C->C) t) (ring_inv m t)`]
    CURVE_EVAL_IMAGE) THEN
  ASM_SIMP_TAC[RING_AUTOMORPHISM_I; I_THM; RING_MUL] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_MUL_SYM THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]);;

(* chi(s) = 1 gives ord(t - s t) >= 2                                        *)
let CURVE_AUTOMORPHISM_UNIFORMIZER_RATIO_KERNEL = prove
 (`!k m (hm:A->C) w t s.
        field_extension (k,m) hm /\ curve_place (k,m) hm w /\
        curve_place_degree (k,m) hm w = 1 /\
        t IN ring_carrier m /\ curve_ord m w t = &1 /\
        ring_automorphism m s /\ IMAGE s w = w /\
        curve_eval (k,m) hm w (ring_mul m (s t) (ring_inv m t)) = ring_1 k
        ==> ring_sub m t (s t) = ring_0 m \/
            &2 <= curve_ord m w (ring_sub m t (s t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `w:C->bool`; `t:C`;
                 `s:C->C`] CURVE_AUTOMORPHISM_UNIFORMIZER_RATIO_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `(hm:A->C) (ring_1 k) = ring_1 m` ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM; RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(t = ring_0 (m:C ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `curve_ord m w (t:C) = &1` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub m t ((s:C->C) t) =
    ring_mul m t (ring_sub m (ring_1 m) (ring_mul m (s t) (ring_inv m t)))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`m:C ring`; `t:C`] FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`m:C ring`; `t:C`; `(s:C->C) t`; `ring_inv m (t:C)`]
     (RING_RULE `!r t a b:A. ring_mul r t b = ring_1 r
                  ==> ring_sub r t a =
                      ring_mul r t (ring_sub r (ring_1 r) (ring_mul r a b))`))
    THEN ASM_SIMP_TAC[RING_INV];
    ALL_TAC] THEN
  ABBREV_TAC `u = ring_mul m ((s:C->C) t) (ring_inv m t)` THEN
  SUBGOAL_THEN `(u:C) IN ring_carrier m` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub m (ring_1 m) u = ring_0 m \/
    &1 <= curve_ord m w (ring_sub m (ring_1 m) (u:C))`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `u = ring_1 (m:C ring)` THENL
     [ASM_SIMP_TAC[RING_SUB_REFL; RING_1]; DISJ2_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `w:C->bool`; `u:C`;
                   `ring_1 k:A`] CURVE_EVAL_EQ_CONST) THEN
    ASM_REWRITE_TAC[RING_1] THEN
    MP_TAC(ISPECL [`m:C ring`; `u:C`; `ring_1 m:C`] RING_NEG_SUB) THEN
    ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `w:C->bool`;
                   `ring_sub m (u:C) (ring_1 m)`] CURVE_ORD_NEG) THEN
    ASM_SIMP_TAC[RING_SUB; RING_1] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC CURVE_APPROX_DISJ_LE THEN EXISTS_TAC `&1 + &1:int` THEN
  CONJ_TAC THENL [ALL_TAC; INT_ARITH_TAC] THEN
  MATCH_MP_TAC CURVE_APPROX_NEAR_MUL THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `hm:A->C`] THEN
  ASM_SIMP_TAC[RING_SUB; RING_1; INT_LE_REFL]);;

(* chi of a power is the power of chi                                        *)
let CURVE_AUTOMORPHISM_UNIFORMIZER_RATIO_POW = prove
 (`!k l m (h:A->B) (j:B->C) w t s n.
        field_extension (k,l) h /\ field_extension (l,m) j /\
        curve_place (k,m) (j o h) w /\
        curve_place_degree (k,m) (j o h) w = 1 /\
        t IN ring_carrier m /\ curve_ord m w t = &1 /\
        s IN group_carrier(galois_group (l,m) j) /\ IMAGE s w = w
        ==> curve_eval (k,m) (j o h) w
             (ring_mul m (group_pow (galois_group (l,m) j) s n t)
                         (ring_inv m t)) =
            ring_pow k
             (curve_eval (k,m) (j o h) w (ring_mul m (s t) (ring_inv m t)))
             n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field_extension (k:A ring,m:C ring) ((j:B->C) o (h:A->B))`
  ASSUME_TAC THENL [ASM_MESON_TAC[FIELD_EXTENSION_TRANS]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN
   `!f c. f IN group_carrier(galois_group (l,m) (j:B->C)) /\
          c IN ring_carrier k
          ==> f (((j:B->C) o (h:A->B)) c) = (j o h) c`
  ASSUME_TAC THENL
   [REWRITE_TAC[o_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GALOIS_GROUP_FIXES THEN EXISTS_TAC `l:B ring` THEN
    ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. group_pow (galois_group (l,m) (j:B->C)) s n IN
        group_carrier(galois_group (l,m) j) /\
        IMAGE (group_pow (galois_group (l,m) j) s n) w = w`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[GROUP_POW] THEN
    REWRITE_TAC[group_pow; CONJUNCT2 GALOIS_GROUP; IMAGE_I] THEN
    ASM_REWRITE_TAC[IMAGE_o];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(t = ring_0 (m:C ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `curve_ord m w (t:C) = &1` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[group_pow; CONJUNCT2 GALOIS_GROUP; I_THM; ring_pow] THEN
    ASM_SIMP_TAC[FIELD_MUL_RINV] THEN MATCH_MP_TAC CURVE_EVAL_1 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[group_pow; CONJUNCT2 GALOIS_GROUP; ring_pow] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC CURVE_AUTOMORPHISM_UNIFORMIZER_RATIO_MUL THEN ASM_SIMP_TAC[]
      THEN
  ASM_SMT_TAC[GALOIS_GROUP_RING_AUTOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* Counting                                                                  *)
(* ------------------------------------------------------------------------- *)

(* the sum over G DELETE i0 of values >= 1, >= 2 on P0 DELETE i0             *)
let ISUM_DELETE_LOWER_BOUND_COUNT = prove
 (`!(G:X->bool) P0 (f:X->int) i0.
        FINITE G /\ P0 SUBSET G /\ i0 IN P0 /\
        (!s. s IN G DELETE i0 ==> &1 <= f s) /\
        (!s. s IN P0 DELETE i0 ==> &2 <= f s)
        ==> &(CARD G) - &1 + (&(CARD P0) - &1) <= isum (G DELETE i0) f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (P0:X->bool) /\ (i0:X) IN G` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= CARD (G:X->bool) /\ 1 <= CARD (P0:X->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; CARD_EQ_0] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  TRANS_TAC INT_LE_TRANS
   `isum ((G:X->bool) DELETE i0) (\s. &1 + (if s IN P0 then &1 else &0))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[ISUM_ADD; FINITE_DELETE; ISUM_CONST] THEN
    REWRITE_TAC[GSYM ISUM_RESTRICT_SET] THEN
    SUBGOAL_THEN `{s | s IN (G:X->bool) DELETE i0 /\ s IN P0} = P0 DELETE i0`
    SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[ISUM_CONST; FINITE_DELETE; CARD_DELETE; INT_OF_NUM_SUB] THEN
    INT_ARITH_TAC;
    MATCH_MP_TAC ISUM_LE THEN ASM_SIMP_TAC[FINITE_DELETE] THEN
    X_GEN_TAC `s:X` THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [MATCH_MP_TAC(INT_ARITH `&2 <= x ==> &1 + &1 <= x:int`) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
      MATCH_MP_TAC(INT_ARITH `&1 <= x ==> &1 + &0 <= x:int`) THEN
      ASM_SIMP_TAC[]]]);;

(* the local count at w: with the stabilizer G, its fixed field, xx of       *)
(* order CARD G there, and P0 in the kernel of chi,                          *)
(* (CARD G - 1) + (CARD P0 - 1) <= ord(D xx)                                 *)
let CURVE_GALOIS_WILD_LOCAL_COUNT = prove
 (`!k m (hm:A->C) w D t (G:(C->C)->bool) P0 xx.
        field_extension (k,m) hm /\ curve_place (k,m) hm w /\
        curve_place_degree (k,m) hm w = 1 /\
        derivation (k,m) hm (ring_module m) D /\ D t = ring_1 m /\
        (!f. f IN w ==> D f IN w) /\
        t IN ring_carrier m /\ curve_ord m w t = &1 /\
        FINITE G /\ I IN G /\
        (!s. s IN G ==> ring_automorphism m s /\
                        (!c. c IN ring_carrier k ==> s(hm c) = hm c) /\
                        IMAGE s w = w) /\
        (!s s'. s IN G /\ s' IN G ==> s o s' IN G) /\
        (!s. s IN G ==> ?s'. s' IN G /\ s' o s = I /\ s o s' = I) /\
        fixed_field m G subfield_of m /\
        (!c. c IN ring_carrier k ==> hm c IN fixed_field m G) /\
        xx IN fixed_field m G /\ ~(D xx = ring_0 m) /\
        curve_ord m w xx = &(CARD G) /\
        (!z. z IN fixed_field m G ==> &(CARD G) divides curve_ord m w z) /\
        P0 SUBSET G /\ I IN P0 /\
        (!s. s IN P0
             ==> curve_eval (k,m) hm w (ring_mul m (s t) (ring_inv m t)) =
                 ring_1 k)
        ==> &(CARD G) - &1 + (&(CARD P0) - &1) <= curve_ord m w (D xx)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DERIVATION_RING_MODULE] o
    check (fun th -> rand(concl th) = `D:C->C`)) THEN
  SUBGOAL_THEN `ring_homomorphism (k,m) (hm:A->C)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `(D:C->C) (ring_0 m) = ring_0 m` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP DERIVATION_0 o
      check (fun th -> rand(concl th) = `D:C->C`)) THEN
    REWRITE_TAC[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:C. y IN fixed_field m G ==> y IN ring_carrier m`
  ASSUME_TAC THENL [SIMP_TAC[IN_FIXED_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `!y:C. y IN w ==> y IN ring_carrier m` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(xx:C) IN ring_carrier m` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= CARD(G:(C->C)->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; CARD_EQ_0] THEN
    ASM_SMT_TAC[NOT_IN_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= curve_ord m w (xx:C)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `~(xx = ring_0 (m:C ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `curve_ord m w (xx:C) = &(CARD(G:(C->C)->bool))` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN
    UNDISCH_TAC `1 <= CARD(G:(C->C)->bool)` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:C. z IN fixed_field m G /\ ~(z = ring_0 m) /\ &1 <= curve_ord m w z
          ==> curve_ord m w xx <= curve_ord m w z`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:C` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&(CARD(G:(C->C)->bool)) divides curve_ord m w (z:C)`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN
    ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `w:C->bool`; `D:C->C`;
                 `fixed_field m (G:(C->C)->bool)`; `xx:C`]
    CURVE_DERIVATION_SUBFIELD_ORD_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!s:C->C. s IN G
             ==> s t IN ring_carrier m /\ ~(s t = ring_0 m) /\
                 curve_ord m w (s t) = &1 /\ s t IN w`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:C->C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `w:C->bool`; `t:C`;
                   `s:C->C`] CURVE_AUTOMORPHISM_UNIFORMIZER_RATIO_UNIT) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:C ring`; `G:(C->C)->bool`; `t:C`]
    RING_PRODUCT_X_MINUS_ORBIT_FACTS) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:C ring`; `G:(C->C)->bool`; `t:C`]
    COEFF_RING_PRODUCT_X_MINUS_FIXED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `f:C->C` THEN DISCH_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[ring_endomorphism]
      RING_AUTOMORPHISM_IMP_ENDOMORPHISM) THEN
    ASM_SIMP_TAC[];
    DISCH_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`m:C ring`; `w:C->bool`; `\s:C->C. s (t:C)`;
                           `G:(C->C)->bool`]
    COEFF_RING_PRODUCT_X_MINUS_SUBRING)) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `P = ring_product (poly_ring m (:1)) G
          (\s. poly_sub m (poly_var m one) (poly_const m ((s:C->C) t)))` THEN
  SUBGOAL_THEN
   `~(coeff 0 (P:(1->num)->C) = ring_0 m) /\
    curve_ord m w (coeff 0 P) = &(CARD(G:(C->C)->bool))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_DOMAIN_PRODUCT_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN]
         THEN
      REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `s:C->C` THEN
      ASM_CASES_TAC `(s:C->C) IN G` THEN ASM_SIMP_TAC[RING_NEG_EQ_0];
      MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `w:C->bool`;
                               `G:(C->C)->bool`;
                               `\s:C->C. ring_neg m (s (t:C))`]
        CURVE_ORD_RING_PRODUCT)) THEN
      ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0] THEN DISCH_THEN SUBST1_TAC THEN
      TRANS_TAC EQ_TRANS `isum (G:(C->C)->bool) (\s. &1)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `s:C->C` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `w:C->bool`;
                       `(s:C->C) t`] CURVE_ORD_NEG) THEN
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[ISUM_CONST; INT_MUL_RID]]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `coeff 0 (P:(1->num)->C)`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `w:C->bool`; `D:C->C`;
                 `fixed_field m (G:(C->C)->bool)`; `xx:C`;
                 `coeff 0 (P:(1->num)->C)`]
                     CURVE_DERIVATION_SUBFIELD_ORD_EXACT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `N = poly_deg m (P:(1->num)->C)` THEN
  SUBGOAL_THEN
   `~(ring_sum m (0..N)
       (\i. ring_mul m (ring_pow m t i) ((D:C->C)(coeff i P))) = ring_0 m) /\
    curve_ord m w
     (ring_sum m (0..N)
       (\i. ring_mul m (ring_pow m t i) ((D:C->C)(coeff i P)))) =
    curve_ord m w ((D:C->C) xx)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!i. ring_mul m (ring_pow m t i) ((D:C->C)(coeff i P)) IN
          ring_carrier m`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_POW];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES_LEFT; LE_0; ADD_CLAUSES] THEN
    REWRITE_TAC[ring_pow] THEN
    ASM_SIMP_TAC[RING_MUL_LID] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `curve_ord m w ((D:C->C) xx)`)) THEN
    MATCH_MP_TAC CURVE_ORD_ADD_DOMINANT THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `hm:A->C`] THEN
    ASM_SIMP_TAC[RING_SUM] THEN
    MATCH_MP_TAC CURVE_APPROX_NEAR_SUM THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `hm:A->C`] THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CURVE_APPROX_DISJ_LE THEN
    EXISTS_TAC `&i + curve_ord m w ((D:C->C) xx)` THEN CONJ_TAC THENL
     [ALL_TAC;
      MP_TAC(ASSUME `curve_ord m w ((D:C->C) (coeff 0 P)) =
                      curve_ord m w (D xx)`) THEN
      UNDISCH_TAC `1 <= (i:num)` THEN REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
      INT_ARITH_TAC] THEN
    SUBGOAL_THEN `curve_ord m w (ring_pow m (t:C) i) = &i` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `w:C->bool`; `t:C`;
                     `i:num`] CURVE_ORD_POW) THEN
      ASM_SIMP_TAC[INT_MUL_RID];
      ALL_TAC] THEN
    MATCH_MP_TAC CURVE_APPROX_NEAR_MUL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `hm:A->C`] THEN
    ASM_SIMP_TAC[RING_POW; INT_LE_REFL];
    ALL_TAC] THEN
  ABBREV_TAC
   `A = ring_sum m (0..N)
          (\i. ring_mul m (ring_pow m t i) ((D:C->C)(coeff i P)))` THEN
  MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `D:C->C`;
                 `P:(1->num)->C`; `t:C`] DERIVATION_POLY_EVAL) THEN
  ASM_SIMP_TAC[RING_MUL_RID; POLY_EVAL; RING_PRODUCT] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  ABBREV_TAC
   `Q = ring_product m (G DELETE I) (\s:C->C. ring_sub m t (s t))` THEN
  SUBGOAL_THEN `(Q:C) IN ring_carrier m /\ (A:C) IN ring_carrier m`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN EXPAND_TAC "A" THEN
    REWRITE_TAC[RING_PRODUCT; RING_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_neg m (A:C) = Q` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_RNEG_UNIQUE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(Q = ring_0 m) /\ curve_ord m w (Q:C) = curve_ord m w ((D:C->C) xx)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `ring_neg m (A:C) = Q`)) THEN
    ASM_SIMP_TAC[RING_NEG_EQ_0] THEN
    MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `w:C->bool`;
                   `A:C`] CURVE_ORD_NEG) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s:C->C. s IN G DELETE I ==> ~(ring_sub m t (s t) = ring_0 m)`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:C->C` THEN DISCH_TAC THEN
    UNDISCH_TAC `~(Q = ring_0 (m:C ring))` THEN
    UNDISCH_TAC
     `ring_product m (G DELETE I) (\s:C->C. ring_sub m t (s t)) = Q` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SIMP_TAC[INTEGRAL_DOMAIN_PRODUCT_EQ_0; FINITE_DELETE;
             MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN (ASSUME `field (m:C ring)`);
             ASSUME `FINITE (G:(C->C)->bool)`] THEN
    MESON_TAC[ASSUME `(s:C->C) IN G DELETE I`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_ord m w (Q:C) =
    isum (G DELETE I) (\s:C->C. curve_ord m w (ring_sub m t (s t)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_product m (G DELETE I) (\s:C->C. ring_sub m t (s t)) = Q` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`]
      CURVE_ORD_RING_PRODUCT) THEN
    ASM_SIMP_TAC[FINITE_DELETE] THEN X_GEN_TAC `s:C->C` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_SUB THEN ASM_SMT_TAC[IN_DELETE];
    ALL_TAC] THEN
  UNDISCH_TAC `curve_ord m w (Q:C) = curve_ord m w ((D:C->C) xx)` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL [`G:(C->C)->bool`; `P0:(C->C)->bool`;
    `\s:C->C. curve_ord m w (ring_sub m t (s t))`; `I:C->C`]
    ISUM_DELETE_LOWER_BOUND_COUNT)) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `s:C->C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(s:C->C) IN G` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_DELETE]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `w:C->bool`; `&1:int`;
                   `t:C`; `(s:C->C) t`] CURVE_APPROX_NEAR_SUB) THEN
    ASM_SIMP_TAC[INT_LE_REFL];
    X_GEN_TAC `s:C->C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(s:C->C) IN G /\ s IN P0 /\ ~(s = I)` STRIP_ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `w:C->bool`; `t:C`;
                   `s:C->C`] CURVE_AUTOMORPHISM_UNIFORMIZER_RATIO_KERNEL) THEN
    ASM_SIMP_TAC[IN_DELETE]]);;

(* ------------------------------------------------------------------------- *)
(* Hilbert's lower bound in wild ramification                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_ORD_DIFF_D_GALOIS_WILD_LOWER = prove
 (`!k l m (h:A->B) (j:B->C) p x w a.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        finite_extension (l,m) j /\ galois_extension (l,m) j /\
        prime p /\ ring_char k = p /\
        x IN ring_carrier l /\
        finite_extension
         (subfield_generated m
           (j x INSERT IMAGE (j o h) (ring_carrier k)),m) I /\
        curve_place (k,m) (j o h) w /\
        curve_ord l {y | y IN ring_carrier l /\ j y IN w} x = &1 /\
        (&p:int) pow a divides curve_ord m w (j x)
        ==> curve_ord m w (j x) - &1 + ((&p:int) pow a - &1) <=
            curve_ord m w
             (curve_kahler_coeff (k,m) (j o h) (curve_uniformizer m w)
               (kahler_d (k,m) (j o h) (j x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field_extension (l:B ring,m:C ring) j` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (k:A ring,m:C ring) ((j:B->C) o (h:A->B))`
  ASSUME_TAC THENL [ASM_SMT_TAC[FIELD_EXTENSION_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN `field (k:A ring) /\ perfect_field k` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT] THEN
    ASM_SMT_TAC[field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `(j:B->C) x IN ring_carrier m` ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_place_degree (k,m) ((j:B->C) o (h:A->B)) w = 1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `(j:B->C) o (h:A->B)`;
                   `(j:B->C) x`; `w:C->bool`]
      CURVE_PLACE_RATIONAL_ALGCLOSED) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `v = {y | y IN ring_carrier l /\ (j:B->C) y IN w}` THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) v` ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN
    EXISTS_TAC `m:C ring` THEN ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN ring_carrier l ==> ((j:B->C) y IN w <=> y IN v)`
  ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`] CURVE_RAMIFICATION_INDEX_POS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`; `x:B`] CURVE_ORD_RESTRICT) THEN
  ASM_REWRITE_TAC[INT_MUL_RID] THEN
  ABBREV_TAC
   `e = ramification_index (subring_generated l v,subring_generated m w)
          (j:B->C) {y | y IN w /\ (y = ring_0 m \/ ~(ring_inv m y IN w))}` THEN
  DISCH_TAC THEN DISCH_TAC THEN
  ABBREV_TAC
   `G = {s | s IN group_carrier(galois_group (l,m) (j:B->C)) /\
             IMAGE s w = w}` THEN
  SUBGOAL_THEN `CARD (G:(C->C)->bool) = e` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`; `j:B->C`;
                   `w:C->bool`] CURVE_GALOIS_STABILIZER_CARD) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`; `w:C->bool`] CURVE_INERTIA_DEGREE_RATIONAL)
                       THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[MULT_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `G subgroup_of galois_group (l:B ring,m:C ring) (j:B->C)`
  ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[GALOIS_GROUP_SET_STABILIZER_SUBGROUP];
       ALL_TAC] THEN
  SUBGOAL_THEN
   `!s:C->C. s IN G
             ==> s IN group_carrier(galois_group (l,m) (j:B->C)) /\
                 IMAGE s w = w`
  ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (G:(C->C)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(galois_group (l:B ring,m:C ring) (j:B->C))` THEN
    ASM_SIMP_TAC[FINITE_GALOIS_GROUP; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(I:C->C) IN G /\ (!s s'. s IN G /\ s' IN G ==> s o s' IN G) /\
    (!s. s IN G ==> ?s'. s' IN G /\ s' o s = I /\ s o s' = (I:C->C))`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of] o check (fun th ->
      concl th = `G subgroup_of galois_group (l:B ring,m:C ring) (j:B->C)`))
    THEN REWRITE_TAC[CONJUNCT2 GALOIS_GROUP] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `s:C->C` THEN DISCH_TAC THEN
    EXISTS_TAC `inverse (s:C->C)` THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`s:C->C`; `ring_carrier (m:C ring)`]
      PERMUTES_INVERSES_o) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[IN_GALOIS_GROUP]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s:C->C. s IN G
             ==> ring_automorphism m s /\
                 (!c. c IN ring_carrier k
                      ==> s(((j:B->C) o (h:A->B)) c) = (j o h) c) /\
                 IMAGE s w = w`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:C->C` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(s:C->C) IN group_carrier(galois_group (l,m) (j:B->C)) /\
      IMAGE s w = w`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_RING_AUTOMORPHISM];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC GALOIS_GROUP_FIXES THEN
      EXISTS_TAC `l:B ring` THEN
      ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                    RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `m:C ring`; `G:(C->C)->bool`]
    GALOIS_GROUP_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN `!y. y IN ring_carrier l ==> (j:B->C) y IN fixed_field m G`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
      check (fun th -> is_binary "SUBSET" (concl th))) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k
        ==> ((j:B->C) o (h:A->B)) c IN fixed_field m G`
  ASSUME_TAC THENL
   [REWRITE_TAC[o_THM] THEN REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `(j:B->C) x IN fixed_field m G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:C. z IN fixed_field m G
          ==> &(CARD(G:(C->C)->bool)) divides curve_ord m w z`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`; `j:B->C`;
                   `w:C->bool`; `z:C`]
                       CURVE_GALOIS_STABILIZER_FIXED_ORD_DIVIDES) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `(j:B->C) o (h:A->B)`; `w:C->bool`]
    CURVE_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `t = curve_uniformizer m (w:C->bool)` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `(j:B->C) o (h:A->B)`; `(j:B->C) x`;
                 `w:C->bool`; `t:C`] CURVE_UNIFORMIZER_DERIVATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:C->C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `curve_kahler_coeff (k,m) ((j:B->C) o (h:A->B)) t
     (kahler_d (k,m) (j o h) (j x)) = (D:C->C) (j x)`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((D:C->C) ((j:B->C) x) = ring_0 m)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`; `j:B->C`;
                   `x:B`; `v:B->bool`] CURVE_ORD_ONE_SEPARATING_IMAGE) THEN
    ASM_SIMP_TAC[GALOIS_IMP_SEPARABLE_EXTENSION] THEN DISCH_TAC THEN
    SUBGOAL_THEN `transcendental_over (k,m) ((j:B->C) o (h:A->B)) (j x)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_ORD_TRANSCENDENTAL THEN EXISTS_TAC `w:C->bool` THEN
      ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `(j:B->C) o (h:A->B)`;
                   `(j:B->C) x`] KAHLER_D_BASIS_SEPARABLE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `(j:B->C) o (h:A->B)`;
                   `(j:B->C) x`; `w:C->bool`; `t:C`; `(j:B->C) x`]
      CURVE_KAHLER_COEFF_D_NONZERO) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p EXP a) divides e` ASSUME_TAC THENL
   [UNDISCH_TAC `(&p:int) pow a divides curve_ord m w ((j:B->C) x)` THEN
    ASM_REWRITE_TAC[INT_OF_NUM_POW; GSYM num_divides];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier (subgroup_generated (galois_group (l,m) (j:B->C)) G) =
    (G:(C->C)->bool) /\
    group_id (subgroup_generated (galois_group (l,m) j) G) = I /\
    group_pow (subgroup_generated (galois_group (l,m) j) G) =
    group_pow (galois_group (l,m) j)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 GROUP_POW_SUBGROUP_GENERATED] THEN
    REWRITE_TAC[SUBGROUP_GENERATED; CONJUNCT2 GALOIS_GROUP];
    ALL_TAC] THEN
  ABBREV_TAC `Gs = subgroup_generated (galois_group (l,m) (j:B->C)) G` THEN
  MP_TAC(ISPECL [`Gs:(C->C)group`; `p:num`; `a:num`] SYLOW_THEOREM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P0:(C->C)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(P0:(C->C)->bool) SUBSET G /\ (I:C->C) IN P0`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of] o check (fun th ->
      concl th = `(P0:(C->C)->bool) subgroup_of Gs`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s:C->C. s IN P0
             ==> curve_eval (k,m) ((j:B->C) o (h:A->B)) w
                  (ring_mul m (s t) (ring_inv m t)) = ring_1 k`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:C->C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(s:C->C) IN G` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_pow (galois_group (l,m) (j:B->C)) s (p EXP a) = I`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`subgroup_generated Gs (P0:(C->C)->bool)`; `s:C->C`]
        GROUP_POW_GROUP_ORDER) THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   GROUP_POW_SUBGROUP_GENERATED] THEN
      REWRITE_TAC[SUBGROUP_GENERATED] THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[FINITE_SUBSET];
      ALL_TAC] THEN
    MATCH_MP_TAC FIELD_CHAR_POW_EQ_1 THEN EXISTS_TAC `a:num` THEN
    ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`; `j:B->C`;
                   `w:C->bool`; `t:C`; `s:C->C`; `p EXP a`]
                       CURVE_AUTOMORPHISM_UNIFORMIZER_RATIO_POW) THEN
    ASM_SIMP_TAC[I_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `~(t = ring_0 (m:C ring))` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `curve_ord m w (t:C) = &1` THEN
      ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul m t (ring_inv m t) = ring_1 (m:C ring)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[field_extension];
      MATCH_MP_TAC CURVE_EVAL_1 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `(j:B->C) o (h:A->B)`; `w:C->bool`;
                 `D:C->C`; `t:C`; `G:(C->C)->bool`; `P0:(C->C)->bool`;
                 `(j:B->C) x`] CURVE_GALOIS_WILD_LOCAL_COUNT) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_POW]);;
