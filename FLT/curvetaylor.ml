(* ========================================================================= *)
(* Taylor coefficients at a rational place, with no new constant. For a      *)
(* uniformizer t at v every f in v expands as the sum of h(c_q) t^q: the     *)
(* recursion rr 0 = f, rr (r + 1) = (rr r - h(curve_eval (rr r))) t^-1 gives *)
(* the remainders, and c_r = curve_eval (rr r). The theorems: the shift of   *)
(* the recursion; vanishing coefficients; constants; membership; sums,       *)
(* multiples, products and inverses; and the Taylor series and the           *)
(* uniqueness of a root of the series. Further: jet matrices at a confluent  *)
(* pattern of rational places, the determinant under multiplication and its  *)
(* unit criterion.                                                           *)
(*                                                                           *)
(* A step of the recursion stays in v when ord t = 1                         *)
(* (CURVE_TAYLOR_STEP_IN_PLACE), so every remainder lies in v; while the     *)
(* coefficients vanish the remainders are f t^-q (CURVE_ORD_MUL_INV_POW),    *)
(* which gives the orders. Sums and multiples follow by induction with       *)
(* CURVE_EVAL_ADD and CURVE_EVAL_SMUL, products from a closed form of the    *)
(* remainders of f g (CURVE_TAYLOR_REM_MUL, with no t t^-1 = 1), and         *)
(* inverses from the product with s^-1 and a triangular system               *)
(* (RING_SUM_TRIANGULAR_UNIQUE). With one remainder function for all         *)
(* elements (CURVE_TAYLOR_REM_EXISTS, CURVE_TAYLOR_REM_UNIQUE), the series   *)
(* map is a ring homomorphism from v to powser_ring k (:1) sending h c to    *)
(* poly_const k c (CURVE_TAYLOR_SERIES_HOMOMORPHISM), so it commutes with    *)
(* the evaluation of polynomials (POLY_EXTEND_SUBRING_HOMOMORPHISM).         *)
(*                                                                           *)
(* The remainders of an element are a sequence rr : num -> B given by its    *)
(* recursion as hypotheses, rr 0 = f and rr(SUC p) = (rr p - h(curve_eval    *)
(* (k,l) h v (rr p))) t^-1, one for each element expanded (no constant is    *)
(* defined; a constant would replace these hypotheses); the coefficient c_r  *)
(* is curve_eval (k,l) h v (rr r). Some hypotheses are kept where the proofs *)
(* do not need them. For jets, the families are num families on {i | i < M}; *)
(* the jet matrix of f at (P,t,e) is (\i j. curve_eval (k,l) h (P i) (rf i j *)
(* (e i))) on {i | i < M} with the remainder sequences rf i j of f j at P i; *)
(* a confluent pattern is given by its three conditions with the             *)
(* multiplicity of P i the CARD of {j | j < M /\ P j = P i}; the divisor D   *)
(* is given by dest_frag D w = dest_frag A w - &(CARD {i | i < M /\ P i =    *)
(* w}); independence says that a k-combination of the f j that is 0 has zero *)
(* coefficients, and the span of the f j meeting L(D) in 0 says that a       *)
(* k-combination of the f j in L(D) is 0.                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 22 of the 37 theorems of this file are kept.  *)

needs "FLT/curveresidue.ml";;
needs "FLT/localrings.ml";;
needs "FLT/curvelspace.ml";;

(* ------------------------------------------------------------------------- *)
(* Vanishing coefficients                                                    *)
(* ------------------------------------------------------------------------- *)

let CURVE_TAYLOR_REM_OF_COEFFS_ZERO = prove
 (`!k l (h:A->B) v t f rf e.
        field_extension (k,l) h /\ curve_place (k,l) h v /\
        t IN ring_carrier l /\ f IN ring_carrier l /\
        rf 0 = f /\
        (!p. rf(SUC p) =
             ring_mul l (ring_sub l (rf p) (h(curve_eval (k,l) h v (rf p))))
                      (ring_inv l t)) /\
        (!q. q < e ==> curve_eval (k,l) h v (rf q) = ring_0 k)
        ==> rf e = ring_mul l f (ring_pow l (ring_inv l t) e)`,
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SPEC_TAC(`e:num`,`e:num`) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `ring_inv l t IN ring_carrier (l:B ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  INDUCT_TAC THENL
   [DISCH_TAC THEN ASM_SIMP_TAC[ring_pow; RING_MUL_RID]; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `curve_eval (k,l) (h:A->B) v (rf(e:num)) = ring_0 k`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(rf:num->B) e = ring_mul l f (ring_pow l (ring_inv l t) e)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (is_imp o concl)) THEN
    X_GEN_TAC `q:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow l (ring_inv l t) e IN ring_carrier (l:B ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ring_pow] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
  ASM_SIMP_TAC[RING_MUL; RING_SUB_RZERO] THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Constants                                                                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_TAYLOR_COEFF_CONST = prove
 (`!k l (h:A->B) v t c rf n.
        field_extension (k,l) h /\ curve_place (k,l) h v /\
        t IN ring_carrier l /\ c IN ring_carrier k /\
        rf 0 = h c /\
        (!p. rf(SUC p) =
             ring_mul l (ring_sub l (rf p) (h(curve_eval (k,l) h v (rf p))))
                      (ring_inv l t))
        ==> curve_eval (k,l) h v (rf n) = if n = 0 then c else ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `ring_inv l t IN ring_carrier (l:B ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_eval (k,l) (h:A->B) v (ring_0 l) = ring_0 k`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_0 th)]) THEN
    MATCH_MP_TAC CURVE_EVAL_CONST THEN ASM_REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. (rf:num->B)(SUC n) = ring_0 l` (LABEL_TAC "z") THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[] THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `c:A`]
        CURVE_EVAL_CONST) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_SUB_REFL; RING_MUL_LZERO];
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
      ASM_SIMP_TAC[RING_SUB_REFL; RING_MUL_LZERO; RING_0]];
    ALL_TAC] THEN
  STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THEN
  REMOVE_THEN "z" (fun th -> REWRITE_TAC[NOT_SUC; th]) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CURVE_EVAL_CONST THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Membership and orders at a rational place                                 *)
(* ------------------------------------------------------------------------- *)

(* One step of the recursion stays in a rational place when ord t = 1        *)
let CURVE_TAYLOR_STEP_IN_PLACE = prove
 (`!k l (h:A->B) v t x.
        field_extension (k,l) h /\ curve_place (k,l) h v /\
        curve_place_degree (k,l) h v = 1 /\
        t IN ring_carrier l /\ curve_ord l v t = &1 /\ x IN v
        ==> ring_mul l (ring_sub l x (h(curve_eval (k,l) h v x)))
                       (ring_inv l t) IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  ABBREV_TAC `c = curve_eval (k,l) (h:A->B) v x` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l /\ (h:A->B) c IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(t:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `curve_ord l v (t:B) = &1` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv l t IN ring_carrier (l:B ring) /\ ~(ring_inv l t = ring_0 l)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `x = (h:A->B) c` THENL
   [ASM_SIMP_TAC[RING_SUB_REFL; RING_MUL_LZERO]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `x:B`; `c:A`]
    CURVE_EVAL_EQ_CONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC CURVE_PLACE_MEM_OF_ORD_NONNEG THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
  ASM_SIMP_TAC[RING_MUL; RING_SUB] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                 `ring_sub l x ((h:A->B) c)`; `ring_inv l t:B`]
    CURVE_ORD_MUL) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `t:B`]
    CURVE_ORD_INV) THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN
  DISCH_THEN(K ALL_TAC) THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `&0 < curve_ord l v (ring_sub l x ((h:A->B) c))` THEN
  INT_ARITH_TAC);;

let CURVE_TAYLOR_REM_IN_PLACE = prove
 (`!k l (h:A->B) v t f rf r.
        field_extension (k,l) h /\ curve_place (k,l) h v /\
        curve_place_degree (k,l) h v = 1 /\
        t IN ring_carrier l /\ curve_ord l v t = &1 /\ f IN v /\
        rf 0 = f /\
        (!p. rf(SUC p) =
             ring_mul l (ring_sub l (rf p) (h(curve_eval (k,l) h v (rf p))))
                      (ring_inv l t))
        ==> rf r IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`r:num`,`r:num`) THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CURVE_TAYLOR_STEP_IN_PLACE THEN ASM_REWRITE_TAC[]);;

(* f (t^-1)^n is nonzero, of order ord f - n, when ord t = 1                 *)
let CURVE_ORD_MUL_INV_POW = prove
 (`!k l (h:A->B) v t f n.
        curve_place (k,l) h v /\
        t IN ring_carrier l /\ curve_ord l v t = &1 /\
        f IN ring_carrier l /\ ~(f = ring_0 l)
        ==> ring_mul l f (ring_pow l (ring_inv l t) n) IN ring_carrier l /\
            ~(ring_mul l f (ring_pow l (ring_inv l t) n) = ring_0 l) /\
            curve_ord l v (ring_mul l f (ring_pow l (ring_inv l t) n)) =
            curve_ord l v f - &n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `~(t:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `curve_ord l v (t:B) = &1` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv l t IN ring_carrier (l:B ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow l (ring_inv l t) n IN ring_carrier (l:B ring) /\
    ~(ring_pow l (ring_inv l t) n = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; FIELD_INV_EQ_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `f:B`;
                 `ring_pow l (ring_inv l t) n:B`] CURVE_ORD_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                 `ring_inv l t:B`; `n:num`] CURVE_ORD_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `t:B`]
    CURVE_ORD_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC);;

let CURVE_TAYLOR_COEFFS_ZERO_IFF_ORD = prove
 (`!k l (h:A->B) v t f rf e.
        field_extension (k,l) h /\ curve_place (k,l) h v /\
        curve_place_degree (k,l) h v = 1 /\
        t IN ring_carrier l /\ curve_ord l v t = &1 /\
        f IN v /\ ~(f = ring_0 l) /\
        rf 0 = f /\
        (!p. rf(SUC p) =
             ring_mul l (ring_sub l (rf p) (h(curve_eval (k,l) h v (rf p))))
                      (ring_inv l t))
        ==> ((!q. q < e ==> curve_eval (k,l) h v (rf q) = ring_0 k) <=>
             &e <= curve_ord l v f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `(f:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `t:B`;
                   `f:B`; `rf:num->B`; `e:num`]
      CURVE_TAYLOR_REM_OF_COEFFS_ZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `t:B`;
                   `f:B`; `rf:num->B`; `e:num`]
      CURVE_TAYLOR_REM_IN_PLACE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `t:B`;
                   `f:B`; `e:num`] CURVE_ORD_MUL_INV_POW) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                   `ring_mul l f (ring_pow l (ring_inv l t) e):B`]
      CURVE_PLACE_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC num_WF THEN BETA_TAC THEN
  X_GEN_TAC `q:num` THEN DISCH_THEN(LABEL_TAC "ih") THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!m. m < (q:num) ==> curve_eval (k,l) (h:A->B) v ((rf:num->B) m) =
                        ring_0 k`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    REMOVE_THEN "ih" (MP_TAC o SPEC `m:num`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `t:B`;
                 `f:B`; `rf:num->B`; `q:num`]
    CURVE_TAYLOR_REM_OF_COEFFS_ZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `t:B`;
                 `f:B`; `rf:num->B`; `q:num`]
    CURVE_TAYLOR_REM_IN_PLACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `t:B`;
                 `f:B`; `q:num`] CURVE_ORD_MUL_INV_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                 `ring_mul l f (ring_pow l (ring_inv l t) q):B`]
    CURVE_EVAL_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `(q:num) < e` THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
  UNDISCH_TAC `&e <= curve_ord l v (f:B)` THEN INT_ARITH_TAC);;

let CURVE_TAYLOR_COEFF_ORD_NONZERO = prove
 (`!k l (h:A->B) v t f rf.
        field_extension (k,l) h /\ curve_place (k,l) h v /\
        curve_place_degree (k,l) h v = 1 /\
        t IN ring_carrier l /\ curve_ord l v t = &1 /\
        f IN v /\ ~(f = ring_0 l) /\
        rf 0 = f /\
        (!p. rf(SUC p) =
             ring_mul l (ring_sub l (rf p) (h(curve_eval (k,l) h v (rf p))))
                      (ring_inv l t))
        ==> ~(curve_eval (k,l) h v (rf(num_of_int(curve_ord l v f))) =
              ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `(f:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `f:B`]
    CURVE_PLACE_ORD_NONNEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&(num_of_int(curve_ord l v (f:B))) = curve_ord l v f`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `t:B`;
                 `f:B`; `rf:num->B`; `num_of_int(curve_ord l v (f:B))`]
    CURVE_TAYLOR_COEFFS_ZERO_IFF_ORD) THEN
  ASM_REWRITE_TAC[INT_LE_REFL] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `t:B`;
                 `f:B`; `rf:num->B`; `num_of_int(curve_ord l v (f:B))`]
    CURVE_TAYLOR_REM_OF_COEFFS_ZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `t:B`;
                 `f:B`; `num_of_int(curve_ord l v (f:B))`]
    CURVE_ORD_MUL_INV_POW) THEN
  ASM_REWRITE_TAC[INT_SUB_REFL] THEN STRIP_TAC THEN
  MATCH_MP_TAC CURVE_EVAL_NONZERO THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Finite sums and a triangular system                                       *)
(* ------------------------------------------------------------------------- *)

(* the top term of a sum over 0..n *)
let RING_SUM_NUMSEG_LAST_LT = prove
 (`!r (f:num->A) n.
        f n IN ring_carrier r
        ==> ring_sum r (0..n) f = ring_add r (f n) (ring_sum r {i | i < n} f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `0..n = n INSERT {i:num | i < n}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_NUMSEG; IN_INSERT; IN_ELIM_THM] THEN ARITH_TAC;
    ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL]]);;

(* sum of c_i (x_i - y_i) u = (sum of c_i x_i - sum of c_i y_i) u *)
let RING_SUM_MUL_SUB_RMUL = prove
 (`!r s (c:K->A) x y u.
        FINITE s /\ u IN ring_carrier r /\
        (!i. i IN s
             ==> c i IN ring_carrier r /\ x i IN ring_carrier r /\
                 y i IN ring_carrier r)
        ==> ring_sum r s
             (\i. ring_mul r (c i) (ring_mul r (ring_sub r (x i) (y i)) u)) =
            ring_mul r
             (ring_sub r (ring_sum r s (\i. ring_mul r (c i) (x i)))
                         (ring_sum r s (\i. ring_mul r (c i) (y i)))) u`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM RING_SUM_SUB; RING_MUL] THEN
  SUBGOAL_THEN
   `!i. i IN s
        ==> ring_sub r (ring_mul r ((c:K->A) i) (x i))
                       (ring_mul r (c i) (y i)) IN ring_carrier r`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_SUM_RMUL] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(RING_RULE
   `!r (a:A) b d u.
      ring_mul r a (ring_mul r (ring_sub r b d) u) =
      ring_mul r (ring_sub r (ring_mul r a b) (ring_mul r a d)) u`) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Evaluation at a rational place                                            *)
(* ------------------------------------------------------------------------- *)

(* the facts about a place used below *)
let CURVE_PLACE_EVAL_BASICS = prove
 (`!k l (h:A->B) v.
        field_extension (k,l) h /\ curve_place (k,l) h v
        ==> field k /\ field l /\ ring_homomorphism(k,l) h /\
            v subring_of l /\ (!x. x IN v ==> x IN ring_carrier l) /\
            (!c. c IN ring_carrier k ==> h c IN v) /\
            (!c. c IN ring_carrier k ==> h c IN ring_carrier l) /\
            (!x. h(curve_eval (k,l) h v x) IN v) /\
            (!x. h(curve_eval (k,l) h v x) IN ring_carrier l) /\
            curve_eval (k,l) h v (ring_0 l) = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `ring_homomorphism(k,l) (h:A->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN ring_carrier k ==> (h:A->B) c IN v` ASSUME_TAC THENL
   [ASM_SMT_TAC[curve_place]; ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN ring_carrier k ==> (h:A->B) c IN ring_carrier l`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[CURVE_EVAL_IN_CARRIER] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[field_extension];
    ASM SET_TAC[];
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
      [SYM(MATCH_MP RING_HOMOMORPHISM_0 th)]) THEN
    MATCH_MP_TAC CURVE_EVAL_CONST THEN ASM_REWRITE_TAC[RING_0]]);;

(* evaluation of h(c) x at a rational place *)
let CURVE_EVAL_SMUL = prove
 (`!k l (h:A->B) v c x.
        field_extension (k,l) h /\ curve_place (k,l) h v /\
        curve_place_degree (k,l) h v = 1 /\ c IN ring_carrier k /\ x IN v
        ==> curve_eval (k,l) h v (ring_mul l (h c) x) =
            ring_mul k c (curve_eval (k,l) h v x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
    CURVE_PLACE_EVAL_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CURVE_EVAL_MUL; CURVE_EVAL_CONST]);;

(* evaluation of a finite sum of elements of v at a rational place *)
let CURVE_EVAL_RING_SUM_RATIONAL = prove
 (`!k l (h:A->B) v (u:K->B) s.
        field_extension (k,l) h /\ curve_place (k,l) h v /\
        curve_place_degree (k,l) h v = 1 /\
        FINITE s /\ (!i. i IN s ==> u i IN v)
        ==> ring_sum l s u IN v /\
            curve_eval (k,l) h v (ring_sum l s u) =
            ring_sum k s (\i. curve_eval (k,l) h v (u i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
    CURVE_PLACE_EVAL_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN BETA_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_CLAUSES; IN_SUBRING_0]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:K`; `s:K->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; CURVE_EVAL_IN_CARRIER; IN_SUBRING_ADD;
               CURVE_EVAL_ADD]);;

(* ------------------------------------------------------------------------- *)
(* Sums and multiples                                                        *)
(* ------------------------------------------------------------------------- *)

let CURVE_TAYLOR_REM_ADD = prove
 (`!k l (h:A->B) v t f g rf rg rs r.
        field_extension (k,l) h /\ curve_place (k,l) h v /\
        curve_place_degree (k,l) h v = 1 /\
        t IN ring_carrier l /\ curve_ord l v t = &1 /\ f IN v /\ g IN v /\
        rf 0 = f /\
        (!p. rf(SUC p) =
             ring_mul l (ring_sub l (rf p) (h(curve_eval (k,l) h v (rf p))))
                      (ring_inv l t)) /\
        rg 0 = g /\
        (!p. rg(SUC p) =
             ring_mul l (ring_sub l (rg p) (h(curve_eval (k,l) h v (rg p))))
                      (ring_inv l t)) /\
        rs 0 = ring_add l f g /\
        (!p. rs(SUC p) =
             ring_mul l (ring_sub l (rs p) (h(curve_eval (k,l) h v (rs p))))
                      (ring_inv l t))
        ==> rs r = ring_add l (rf r) (rg r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
    CURVE_PLACE_EVAL_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `t:B`;
                 `f:B`; `rf:num->B`] CURVE_TAYLOR_REM_IN_PLACE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `t:B`;
                 `g:B`; `rg:num->B`] CURVE_TAYLOR_REM_IN_PLACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`r:num`,`r:num`) THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[CURVE_EVAL_ADD] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                                     CURVE_EVAL_IN_CARRIER]) THEN
  MATCH_MP_TAC(RING_RULE
   `!r (a:B) b c d u.
      ring_mul r (ring_sub r (ring_add r a b) (ring_add r c d)) u =
      ring_add r (ring_mul r (ring_sub r a c) u)
                 (ring_mul r (ring_sub r b d) u)`) THEN
  ASM_SIMP_TAC[RING_INV; CURVE_EVAL_IN_CARRIER]);;

let CURVE_TAYLOR_COEFF_ADD = prove
 (`!k l (h:A->B) v t f g rf rg rs r.
        field_extension (k,l) h /\ curve_place (k,l) h v /\
        curve_place_degree (k,l) h v = 1 /\
        t IN ring_carrier l /\ curve_ord l v t = &1 /\ f IN v /\ g IN v /\
        rf 0 = f /\
        (!p. rf(SUC p) =
             ring_mul l (ring_sub l (rf p) (h(curve_eval (k,l) h v (rf p))))
                      (ring_inv l t)) /\
        rg 0 = g /\
        (!p. rg(SUC p) =
             ring_mul l (ring_sub l (rg p) (h(curve_eval (k,l) h v (rg p))))
                      (ring_inv l t)) /\
        rs 0 = ring_add l f g /\
        (!p. rs(SUC p) =
             ring_mul l (ring_sub l (rs p) (h(curve_eval (k,l) h v (rs p))))
                      (ring_inv l t))
        ==> curve_eval (k,l) h v (rs r) =
            ring_add k (curve_eval (k,l) h v (rf r))
                       (curve_eval (k,l) h v (rg r))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `t:B`;
                 `f:B`; `g:B`; `rf:num->B`; `rg:num->B`; `rs:num->B`;
                 `r:num`] CURVE_TAYLOR_REM_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `t:B`;
                 `f:B`; `rf:num->B`; `r:num`] CURVE_TAYLOR_REM_IN_PLACE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `t:B`;
                 `g:B`; `rg:num->B`; `r:num`] CURVE_TAYLOR_REM_IN_PLACE) THEN
  ASM_SIMP_TAC[CURVE_EVAL_ADD]);;

(* ------------------------------------------------------------------------- *)
(* Products and inverses                                                     *)
(* ------------------------------------------------------------------------- *)

(* the remainders of a product f g, with c_i(f) the coefficients of f *)
let CURVE_TAYLOR_REM_MUL = prove
 (`!k l (h:A->B) v t f g rf rg rs.
        field_extension (k,l) h /\ curve_place (k,l) h v /\
        curve_place_degree (k,l) h v = 1 /\
        t IN ring_carrier l /\ curve_ord l v t = &1 /\ f IN v /\ g IN v /\
        rf 0 = f /\
        (!p. rf(SUC p) =
             ring_mul l (ring_sub l (rf p) (h(curve_eval (k,l) h v (rf p))))
                      (ring_inv l t)) /\
        rg 0 = g /\
        (!p. rg(SUC p) =
             ring_mul l (ring_sub l (rg p) (h(curve_eval (k,l) h v (rg p))))
                      (ring_inv l t)) /\
        rs 0 = ring_mul l f g /\
        (!p. rs(SUC p) =
             ring_mul l (ring_sub l (rs p) (h(curve_eval (k,l) h v (rs p))))
                      (ring_inv l t))
        ==> !n. rs n =
                ring_add l
                 (ring_sum l {i | i < n}
                   (\i. ring_mul l (h(curve_eval (k,l) h v (rf i)))
                                   (rg(n - i))))
                 (ring_mul l (rf n) g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
    CURVE_PLACE_EVAL_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `t:B`;
                 `f:B`; `rf:num->B`] CURVE_TAYLOR_REM_IN_PLACE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `t:B`;
                 `g:B`; `rg:num->B`] CURVE_TAYLOR_REM_IN_PLACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!i. (rf:num->B) i IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. (rg:num->B) i IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[NUMSEG_CLAUSES_LT; RING_SUM_CLAUSES; RING_ADD_LZERO;
                 RING_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
   `\i. ring_mul l ((h:A->B)(curve_eval (k,l) h v ((rf:num->B) i)))
                   ((rg:num->B)(n - i))`;
   `{i:num | i < n}`] CURVE_EVAL_RING_SUM_RATIONAL) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_SUBRING_MUL; CURVE_EVAL_SMUL;
               CURVE_EVAL_IN_CARRIER; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `{i:num | i < n}`;
   `\i. curve_eval (k,l) (h:A->B) v ((rf:num->B) i)`;
   `\i. curve_eval (k,l) (h:A->B) v ((rg:num->B)(n - i))`]
   RING_HOMOMORPHISM_SUM_MUL) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; CURVE_EVAL_IN_CARRIER] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[CURVE_EVAL_ADD; CURVE_EVAL_MUL; IN_SUBRING_MUL] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                 MATCH_MP RING_HOMOMORPHISM_MUL th;
                 RING_SUM; RING_MUL; CURVE_EVAL_IN_CARRIER]) THEN
  REWRITE_TAC[NUMSEG_CLAUSES_LT] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL;
               RING_MUL] THEN
  REWRITE_TAC[ARITH_RULE `SUC n - n = SUC 0`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sum l {i | i < n}
     (\i. ring_mul l ((h:A->B)(curve_eval (k,l) h v ((rf:num->B) i)))
                     ((rg:num->B)(SUC n - i))) =
    ring_mul l
     (ring_sub l
       (ring_sum l {i | i < n}
         (\i. ring_mul l (h(curve_eval (k,l) h v (rf i))) (rg(n - i))))
       (ring_sum l {i | i < n}
         (\i. ring_mul l (h(curve_eval (k,l) h v (rf i)))
                         (h(curve_eval (k,l) h v (rg(n - i)))))))
     (ring_inv l t)`
  SUBST1_TAC THENL
   [W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_MUL_SUB_RMUL o
      rand o snd) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_INV] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    AP_TERM_TAC THEN
    SUBGOAL_THEN `SUC n - i = SUC(n - i)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC(RING_RULE
   `!r (s1:B) s2 x g a b u.
      ring_mul r (ring_sub r (ring_add r s1 (ring_mul r x g))
                             (ring_add r s2 (ring_mul r a b))) u =
      ring_add r (ring_add r (ring_mul r a (ring_mul r (ring_sub r g b) u))
                             (ring_mul r (ring_sub r s1 s2) u))
                 (ring_mul r (ring_mul r (ring_sub r x a) u) g)`) THEN
  ASM_SIMP_TAC[RING_SUM; RING_INV]);;

let CURVE_TAYLOR_COEFF_MUL = prove
 (`!k l (h:A->B) v t f g rf rg rs r.
        field_extension (k,l) h /\ curve_place (k,l) h v /\
        curve_place_degree (k,l) h v = 1 /\
        t IN ring_carrier l /\ curve_ord l v t = &1 /\ f IN v /\ g IN v /\
        rf 0 = f /\
        (!p. rf(SUC p) =
             ring_mul l (ring_sub l (rf p) (h(curve_eval (k,l) h v (rf p))))
                      (ring_inv l t)) /\
        rg 0 = g /\
        (!p. rg(SUC p) =
             ring_mul l (ring_sub l (rg p) (h(curve_eval (k,l) h v (rg p))))
                      (ring_inv l t)) /\
        rs 0 = ring_mul l f g /\
        (!p. rs(SUC p) =
             ring_mul l (ring_sub l (rs p) (h(curve_eval (k,l) h v (rs p))))
                      (ring_inv l t))
        ==> curve_eval (k,l) h v (rs r) =
            ring_sum k (0..r)
             (\i. ring_mul k (curve_eval (k,l) h v (rf i))
              (curve_eval (k,l) h v (rg(r - i))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `t:B`;
                 `f:B`; `g:B`; `rf:num->B`; `rg:num->B`; `rs:num->B`]
    CURVE_TAYLOR_REM_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SPEC `r:num`) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
    CURVE_PLACE_EVAL_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `t:B`;
                 `f:B`; `rf:num->B`] CURVE_TAYLOR_REM_IN_PLACE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `t:B`;
                 `g:B`; `rg:num->B`] CURVE_TAYLOR_REM_IN_PLACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
   `\i. ring_mul l ((h:A->B)(curve_eval (k,l) h v ((rf:num->B) i)))
                   ((rg:num->B)(r - i))`;
   `{i:num | i < r}`] CURVE_EVAL_RING_SUM_RATIONAL) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_SUBRING_MUL; CURVE_EVAL_SMUL;
               CURVE_EVAL_IN_CARRIER; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[CURVE_EVAL_ADD; CURVE_EVAL_MUL; IN_SUBRING_MUL] THEN
  ASM_SIMP_TAC[RING_SUM_NUMSEG_LAST_LT; RING_MUL; CURVE_EVAL_IN_CARRIER;
               SUB_REFL] THEN
  MATCH_MP_TAC RING_ADD_SYM THEN
  ASM_SIMP_TAC[RING_SUM; RING_MUL; CURVE_EVAL_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Remainder sequences and the series map                                    *)
(* ------------------------------------------------------------------------- *)

(* every element has a remainder sequence, chosen as a function of it *)
let CURVE_TAYLOR_REM_EXISTS = prove
 (`!k l (h:A->B) v t.
        ?R. !x. R x 0 = x /\
                !p. R x (SUC p) =
                    ring_mul l (ring_sub l (R x p)
                                  (h(curve_eval (k,l) h v (R x p))))
                               (ring_inv l t)`,
  REPEAT GEN_TAC THEN
  MP_TAC(GEN `x:B` (ISPECL
   [`x:B`;
    `\(y:B) (n:num).
       ring_mul l (ring_sub l y ((h:A->B)(curve_eval (k,l) h v y)))
                  (ring_inv l t)`] num_RECURSION)) THEN
  REWRITE_TAC[SKOLEM_THM]);;

(* the series of any sequence of values is a power series *)
let CURVE_TAYLOR_SERIES_IN_CARRIER = prove
 (`!k l (h:A->B) v (rf:num->B).
        (\m:1->num. curve_eval (k,l) h v (rf (m one))) IN
        ring_carrier(powser_ring k (:1))`,
  REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV] THEN
  REWRITE_TAC[RING_POWERSERIES_COEFF; COEFF; CURVE_EVAL_IN_CARRIER]);;

(* the series of a constant h c is poly_const k c *)
let CURVE_TAYLOR_SERIES_CONST = prove
 (`!k l (h:A->B) v t R c.
        field_extension (k,l) h /\ curve_place (k,l) h v /\
        t IN ring_carrier l /\ c IN ring_carrier k /\
        (!x. R x 0 = x /\
             !p. R x (SUC p) =
                 ring_mul l (ring_sub l (R x p)
                               (h(curve_eval (k,l) h v (R x p))))
                            (ring_inv l t))
        ==> (\m:1->num. curve_eval (k,l) h v (R (h c) (m one))) =
            poly_const k c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [GSYM FUN_EQ_COEFF] THEN
  X_GEN_TAC `d:num` THEN REWRITE_TAC[COEFF_POLY_CONST] THEN
  REWRITE_TAC[COEFF] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `t:B`;
                 `c:A`; `(R:B->num->B) ((h:A->B) c)`; `d:num`]
    CURVE_TAYLOR_COEFF_CONST) THEN
  ASM_REWRITE_TAC[]);;

(* the series map is a ring homomorphism on the place *)
let CURVE_TAYLOR_SERIES_HOMOMORPHISM = prove
 (`!k l (h:A->B) v t R.
        field_extension (k,l) h /\ curve_place (k,l) h v /\
        curve_place_degree (k,l) h v = 1 /\
        t IN ring_carrier l /\ curve_ord l v t = &1 /\
        (!x. R x 0 = x /\
             !p. R x (SUC p) =
                 ring_mul l (ring_sub l (R x p)
                               (h(curve_eval (k,l) h v (R x p))))
                            (ring_inv l t))
        ==> ring_homomorphism (subring_generated l v,powser_ring k (:1))
              (\x m:1->num. curve_eval (k,l) h v (R x (m one)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  REWRITE_TAC[RING_HOMOMORPHISM] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; CONJUNCT2 POWSER_RING] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; CURVE_TAYLOR_SERIES_IN_CARRIER];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `t:B`;
                   `R:B->num->B`; `ring_1 k:A`] CURVE_TAYLOR_SERIES_CONST) THEN
    ASM_REWRITE_TAC[RING_1; poly_1] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]);
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    GEN_REWRITE_TAC I [GSYM FUN_EQ_COEFF] THEN X_GEN_TAC `d:num` THEN
    REWRITE_TAC[COEFF_POLY_ADD] THEN REWRITE_TAC[COEFF] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `t:B`;
                   `x:B`; `y:B`; `(R:B->num->B) x`; `(R:B->num->B) y`;
                   `(R:B->num->B) (ring_add l x y)`; `d:num`]
      CURVE_TAYLOR_COEFF_ADD) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    GEN_REWRITE_TAC I [GSYM FUN_EQ_COEFF] THEN X_GEN_TAC `d:num` THEN
    REWRITE_TAC[COEFF_POLY_MUL] THEN REWRITE_TAC[COEFF] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `t:B`;
                   `x:B`; `y:B`; `(R:B->num->B) x`; `(R:B->num->B) y`;
                   `(R:B->num->B) (ring_mul l x y)`; `d:num`]
      CURVE_TAYLOR_COEFF_MUL) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The series of a polynomial expression                                     *)
(* ------------------------------------------------------------------------- *)

(* a ring map on a subring w commutes with evaluation at points of w *)
let POLY_EXTEND_SUBRING_HOMOMORPHISM = prove
 (`!r l (w:B->bool) t (h0:A->B) (f:B->C) s (x:V->B) p.
        ring_homomorphism(r,l) h0 /\ w subring_of l /\
        (!c. c IN ring_carrier r ==> h0 c IN w) /\
        (!i. i IN s ==> x i IN w) /\
        ring_homomorphism(subring_generated l w,t) f /\
        p IN ring_carrier(poly_ring r s)
        ==> poly_extend (r,l) h0 x p IN w /\
            f(poly_extend (r,l) h0 x p) =
            poly_extend (r,t) (f o h0) (f o x) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(r,subring_generated l w) (h0:A->B)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `w:B->bool`; `h0:A->B`;
                 `s:V->bool`; `x:V->B`; `p:(V->num)->A`]
    POLY_EXTEND_INTO_SUBRING_GENERATED) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `subring_generated l (w:B->bool)`;
                   `h0:A->B`; `p:(V->num)->A`; `x:V->B`] POLY_EXTEND) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    MP_TAC(ISPECL [`r:A ring`; `subring_generated l (w:B->bool)`;
                   `t:C ring`; `h0:A->B`; `s:V->bool`; `x:V->B`; `f:B->C`;
                   `p:(V->num)->A`] POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE;
                 CARRIER_SUBRING_GENERATED_SUBRING]]);;

let CURVE_TAYLOR_SERIES_COORDINATE = prove
 (`!k l (h:A->B) v z t rz.
        field_extension (k,l) h /\ curve_place (k,l) h v /\
        curve_place_degree (k,l) h v = 1 /\ z IN v /\
        t = ring_sub l z (h(curve_eval (k,l) h v z)) /\ curve_ord l v t = &1 /\
        rz 0 = z /\
        (!p. rz(SUC p) =
             ring_mul l (ring_sub l (rz p) (h(curve_eval (k,l) h v (rz p))))
                      (ring_inv l t))
        ==> (\m:1->num. curve_eval (k,l) h v (rz (m one))) =
            ring_add (powser_ring k (:1))
                (poly_const k (curve_eval (k,l) h v z)) (poly_var k one)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(z:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B)(curve_eval (k,l) h v z) IN ring_carrier l`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `~(t:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_THEN(fun th -> UNDISCH_TAC `curve_ord l v (t:B) = &1` THEN
                         REWRITE_TAC[th; CURVE_ORD_0]) THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `t:B`)) THEN
  SUBGOAL_THEN
   `!n. curve_eval (k,l) (h:A->B) v (rz (SUC n)) =
        if n = 0 then ring_1 k else ring_0 k`
  (LABEL_TAC "ev") THENL
   [X_GEN_TAC `n:num` THEN
    MATCH_MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
       `v:B->bool`; `t:B`; `ring_1 k:A`; `\n. (rz:num->B) (SUC n)`]
       CURVE_TAYLOR_COEFF_CONST)) THEN
    ASM_REWRITE_TAC[RING_1] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    ASM_SIMP_TAC[FIELD_MUL_RINV];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [GSYM FUN_EQ_COEFF] THEN
  REWRITE_TAC[CONJUNCT2 POWSER_RING; COEFF_POLY_ADD; COEFF_POLY_CONST;
              COEFF_POLY_VAR] THEN
  REWRITE_TAC[COEFF] THEN
  X_GEN_TAC `d:num` THEN STRUCT_CASES_TAC(SPEC `d:num` num_CASES) THENL
   [ASM_REWRITE_TAC[ARITH_RULE `~((0:num) = 1)`] THEN
    ASM_SIMP_TAC[RING_ADD_RZERO; CURVE_EVAL_IN_CARRIER];
    USE_THEN "ev" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[NOT_SUC; ARITH_RULE `SUC n = 1 <=> n = 0`] THEN
    COND_CASES_TAC THEN SIMP_TAC[RING_ADD_LZERO; RING_0; RING_1]]);;
