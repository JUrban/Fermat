(* ========================================================================= *)
(* Halving a point of order 2 on a curve with three roots, at a place: the   *)
(* valuations along the tower of halves, and inertia moving the tower (for   *)
(* the Frey curve at the prime p dividing a, b or c).                        *)
(*                                                                           *)
(* A Weierstrass curve over a field k whose 2-division polynomial is         *)
(* 4 (x - r1)(x - r2)(x - r3) (b2 = -4(r1 + r2 + r3), b4 = 2(r1 r2 + r1 r3   *)
(* + r2 r3), b6 = -4 r1 r2 r3) has the duplication formula at the root r1    *)
(*                                                                           *)
(*   (x(2P) - r1) 4 (x - r1)(x - r2)(x - r3) =                               *)
(*   ((x - r1)^2 - (r2 - r1)(r3 - r1))^2      (EC_DUPLICATION_ROOT)          *)
(*                                                                           *)
(* from EC_DUPLICATION_IDENTITY; for y^2 = x(x - A)(x + B) and r1 = 0 it is  *)
(* x(2P) 4 x (x - A)(x + B) = (x^2 + A B)^2. For a real valuation w of k     *)
(* (additive on products, min (w x) (w y) <= w(x + y)) with w(2) = 0,        *)
(* w(r2 - r1) = N0 > 0 and w(r3 - r1) = 0:                                   *)
(*                                                                           *)
(*   if 2 P = P' and 0 < w(x(P') - r1) < N0 then w(x(P) - r1) is half of     *)
(*   w(x(P') - r1) or N0 minus that half; if x(P') = r1 it is N0 / 2         *)
(*   (REAL_VALUATION_HALVING, EC_HALVING_VALUATION)                          *)
(*   along a tower P_0 = (r1,y0), 2 P_(n+1) = P_n: w(x(P_n) - r1) =          *)
(*   j N0 / 2^n with j odd, j < 2^n, for n >= 1                              *)
(*   (EC_HALVING_TOWER_VALUATION)                                            *)
(*                                                                           *)
(* At a place (v,m) of an algebraic closure of Q over an odd prime p, with   *)
(* w the real valuation of the place (VALUATION_LIES_OVER_REAL_VALUATION:    *)
(* ALGEBRAIC_VALUATION_SUBRING_RANK_ONE, w(p) = 1): an element fixed by the  *)
(* inertia group has an integral value (QBAR_INERTIA_FIXED_VALUATION, from   *)
(* QBAR_INERTIA_GROUP_FIXED_UNIT); an element fixed by the inertia elements  *)
(* that fix a square root s of a rational number has a value in (1/2) Z      *)
(* (QBAR_INERTIA_QUADRATIC_FIXED_VALUATION: if tau in the inertia group      *)
(* moves s, then c tau(c) is fixed by the whole inertia group and tau keeps  *)
(* the value). So if N0 = n0 is an integer and index 2 n0 + 1 < n, some      *)
(* inertia element fixing s moves x(P_n) (EC_HALVING_TOWER_INERTIA), and     *)
(* for the Frey curve at p dividing a, with P_0 = (0,0) and n0 = p ord_p a   *)
(* (FREY_HALVING_TOWER_INERTIA; _B and _C for p dividing b and c, where      *)
(* only the labelling of the three roots 0, a^p/4, -b^p/4 changes).          *)
(*                                                                           *)
(* Numeral priorities: real on top, num below, pinned after the needs line;  *)
(* the interface and the type invention flag of the caller are restored at   *)
(* the end.                                                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 20 theorems of this file are kept.  *)

let mg_frey_halving_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Elliptic/ecmultred.ml";;

let mg_frey_halving_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A real valuation on a field. The rules that follow from w(x y) = w x + w  *)
(* y and min (w x) (w y) <= w(x + y) on nonzero elements: w(1) = 0, w(-x) =  *)
(* w x, powers, products of nonzero elements, and the value of a difference  *)
(* (the smaller value when the values differ).                               *)
(* ------------------------------------------------------------------------- *)

let REAL_VALUATION_RULES = prove
 (`!(k:A ring) (w:A->real).
        field k /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k)
               ==> w(ring_mul k x y) = w x + w y) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k) /\
               ~(ring_add k x y = ring_0 k)
               ==> min (w x) (w y) <= w(ring_add k x y))
        ==> w(ring_1 k) = &0 /\
            (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
                 ==> w(ring_neg k x) = w x) /\
            (!x n. x IN ring_carrier k /\ ~(x = ring_0 k)
                   ==> w(ring_pow k x n) = &n * w x) /\
            (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                   ~(x = ring_0 k) /\ ~(y = ring_0 k)
                   ==> ring_mul k x y IN ring_carrier k /\
                       ~(ring_mul k x y = ring_0 k)) /\
            (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                   ~(x = ring_0 k) /\ ~(y = ring_0 k) /\ w x < w y
                   ==> ~(ring_sub k x y = ring_0 k) /\
                       w(ring_sub k x y) = w x) /\
            (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                   ~(x = ring_0 k) /\ ~(y = ring_0 k) /\ w y < w x
                   ==> ~(ring_sub k x y = ring_0 k) /\
                       w(ring_sub k x y) = w y) /\
            (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                   ~(x = ring_0 k) /\ ~(y = ring_0 k) /\
                   ~(ring_sub k x y = ring_0 k)
                   ==> min (w x) (w y) <= w(ring_sub k x y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (LABEL_TAC "mul") (LABEL_TAC "ult"))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `(w:A->real)(ring_1 k) = &0` ASSUME_TAC THENL
   [USE_THEN "mul" (MP_TAC o SPECL [`ring_1 k:A`; `ring_1 k:A`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL]; ALL_TAC] THEN
    SIMP_TAC[RING_MUL_LID; RING_1] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:A->real)(ring_neg k (ring_1 k)) = &0` ASSUME_TAC THENL
   [USE_THEN "mul" (MP_TAC o SPECL
     [`ring_neg k (ring_1 k):A`; `ring_neg k (ring_1 k):A`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_NEG; RING_1; RING_NEG_EQ_0; FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    SIMP_TAC[RING_MUL_LNEG; RING_MUL_RNEG; RING_NEG_NEG; RING_NEG; RING_1;
             RING_MUL_LID] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> (w:A->real)(ring_neg k x) = w x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "mul" (MP_TAC o SPECL [`ring_neg k (ring_1 k):A`; `x:A`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_NEG; RING_1; RING_NEG_EQ_0; FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LNEG; RING_1; RING_MUL_LID] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x n. x IN ring_carrier k /\ ~(x = ring_0 k)
          ==> (w:A->real)(ring_pow k x n) = &n * w x`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN
    INDUCT_TAC THEN ASM_REWRITE_TAC[ring_pow; REAL_MUL_LZERO] THEN
    USE_THEN "mul" (MP_TAC o SPECL [`x:A`; `ring_pow k x n:A`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
          ~(x = ring_0 k) /\ ~(y = ring_0 k)
          ==> ring_mul k x y IN ring_carrier (k:A ring) /\
              ~(ring_mul k x y = ring_0 k)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
          ~(x = ring_0 k) /\ ~(y = ring_0 k) /\ (w:A->real) x < w y
          ==> ~(ring_add k x y = ring_0 k) /\ w(ring_add k x y) = w x`
  (LABEL_TAC "addlt") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_ADD_EQ_0] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
      UNDISCH_TAC `(w:A->real) x < w(ring_neg k x)` THEN
      ASM_SIMP_TAC[REAL_LT_REFL];
      DISCH_TAC] THEN
    REMOVE_THEN "ult" (fun th ->
      MP_TAC(SPECL [`x:A`; `y:A`] th) THEN
      MP_TAC(SPECL [`ring_add k x y:A`; `ring_neg k y:A`] th)) THEN
    ASM_SIMP_TAC[RING_ADD; RING_NEG; RING_NEG_EQ_0;
                 GSYM RING_ADD_ASSOC; RING_ADD_RNEG; RING_ADD_RZERO] THEN
    UNDISCH_TAC `(w:A->real) x < w y` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ring_sub] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [USE_THEN "addlt" (MP_TAC o SPECL [`x:A`; `ring_neg k y:A`]) THEN
    ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0];
    USE_THEN "addlt" (MP_TAC o SPECL [`ring_neg k y:A`; `x:A`]) THEN
    SUBGOAL_THEN
     `ring_add k (ring_neg k y) x:A = ring_add k x (ring_neg k y)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_ADD_SYM THEN ASM_SIMP_TAC[RING_NEG]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0];
    SUBGOAL_THEN `(w:A->real) y = w(ring_neg k y)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "ult" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0]]);;

(* ------------------------------------------------------------------------- *)
(* The valuation arithmetic of the halving equation                          *)
(* z' c z (z - a)(z - b) = (z^2 - a b)^2 with w c = 0 < w a and w b = 0      *)
(* (z = x(P) - r1, z' = x(2P) - r1, a = r2 - r1, b = r3 - r1, c = 4): z is   *)
(* not 0; if z' = 0 then 2 w z = w a; if 0 < w z' < w a then 2 w z is w z'   *)
(* or 2 w a - w z'. With t = w z: w(z^2 - a b) is 2 t if 2 t < w a and w a   *)
(* if w a < 2 t, w(z - a) is t if t < w a and w a if w a < t, w(z - b) is t  *)
(* if t < 0 and 0 if 0 < t, and the equation gives w z' + t + w(z - a) +     *)
(* w(z - b) = 2 w(z^2 - a b).                                                *)
(* ------------------------------------------------------------------------- *)

let REAL_VALUATION_HALVING = prove
 (`!(k:A ring) (w:A->real) c a b z z'.
        field k /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k)
               ==> w(ring_mul k x y) = w x + w y) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k) /\
               ~(ring_add k x y = ring_0 k)
               ==> min (w x) (w y) <= w(ring_add k x y)) /\
        c IN ring_carrier k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
        z IN ring_carrier k /\ z' IN ring_carrier k /\
        ~(c = ring_0 k) /\ w c = &0 /\ ~(a = ring_0 k) /\ &0 < w a /\
        ~(b = ring_0 k) /\ w b = &0 /\
        ring_mul k z'
          (ring_mul k c
            (ring_mul k z (ring_mul k (ring_sub k z a) (ring_sub k z b)))) =
        ring_pow k (ring_sub k (ring_pow k z 2) (ring_mul k a b)) 2
        ==> ~(z = ring_0 k) /\
            (z' = ring_0 k ==> &2 * w z = w a) /\
            (~(z' = ring_0 k) /\ &0 < w z' /\ w z' < w a
             ==> &2 * w z = w z' \/ &2 * w z = &2 * w a - w z')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`] REAL_VALUATION_RULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "w1") (CONJUNCTS_THEN2
    (LABEL_TAC "wneg") (CONJUNCTS_THEN2 (LABEL_TAC "wpow")
    (CONJUNCTS_THEN2 (LABEL_TAC "nz") (CONJUNCTS_THEN2 (LABEL_TAC "sublt")
    (CONJUNCTS_THEN2 (LABEL_TAC "subgt") (LABEL_TAC "submin"))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_X_ASSUM(LABEL_TAC "eq" o check (fun th ->
    is_eq(concl th) && type_of(lhs(concl th)) = `:A`)) THEN
  SUBGOAL_THEN `~(z:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `ring_pow k (ring_mul k a b) 2:A = ring_0 k` MP_TAC THENL
     [RING_TAC_ON `:A`; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; INTEGRAL_DOMAIN_MUL_EQ_0;
                 RING_MUL; ARITH_EQ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_pow k (ring_sub k (ring_pow k z 2) (ring_mul k a b)) 2:A =
      ring_0 k`
    MP_TAC THENL [RING_TAC_ON `:A`; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; RING_SUB_EQ_0; RING_SUB;
                 RING_POW; RING_MUL; ARITH_EQ] THEN
    DISCH_THEN(MP_TAC o AP_TERM `w:A->real`) THEN
    ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    STRIP_TAC] THEN
  SUBGOAL_THEN `~(a:A = b)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `&0 < (w:A->real) b` THEN
    ASM_REWRITE_TAC[REAL_LT_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_sub k z a:A = ring_0 k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_pow k (ring_mul k a (ring_sub k a b)) 2:A = ring_0 k`
    MP_TAC THENL [RING_TAC_ON `:A`; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; INTEGRAL_DOMAIN_MUL_EQ_0;
                 RING_SUB_EQ_0; RING_MUL; RING_SUB; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_sub k z b:A = ring_0 k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_pow k (ring_mul k b (ring_sub k b a)) 2:A = ring_0 k`
    MP_TAC THENL [RING_TAC_ON `:A`; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; INTEGRAL_DOMAIN_MUL_EQ_0;
                 RING_SUB_EQ_0; RING_MUL; RING_SUB; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k z a IN ring_carrier k /\ ring_sub k z b IN ring_carrier k /\
    ring_pow k z 2 IN ring_carrier k /\ ring_mul k a b IN ring_carrier k /\
    ring_sub k (ring_pow k z 2) (ring_mul k a b) IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_POW; RING_MUL]; ALL_TAC] THEN
  USE_THEN "nz" (MP_TAC o SPECL [`ring_sub k z a:A`; `ring_sub k z b:A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "nz" (MP_TAC o SPECL
   [`z:A`; `ring_mul k (ring_sub k z a) (ring_sub k z b):A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "nz" (MP_TAC o SPECL
   [`c:A`;
    `ring_mul k z (ring_mul k (ring_sub k z a) (ring_sub k z b)):A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `~(ring_sub k (ring_pow k z 2) (ring_mul k a b):A = ring_0 k)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_mul k z'
        (ring_mul k c
          (ring_mul k z (ring_mul k (ring_sub k z a) (ring_sub k z b)))):A =
      ring_0 k`
    MP_TAC THENL [RING_TAC_ON `:A`; ALL_TAC] THEN
    REMOVE_THEN "eq" (K ALL_TAC) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0];
    ALL_TAC] THEN
  USE_THEN "eq" (MP_TAC o AP_TERM `w:A->real`) THEN
  ASM_SIMP_TAC[] THEN
  REMOVE_THEN "sublt" (fun lt -> REMOVE_THEN "subgt" (fun gt ->
    REMOVE_THEN "submin" (fun mn ->
      MAP_EVERY (fun (x,y) ->
        MP_TAC(SPECL [x; y] lt) THEN MP_TAC(SPECL [x; y] gt) THEN
        MP_TAC(SPECL [x; y] mn))
       [`ring_pow k z 2:A`,`ring_mul k a b:A`; `z:A`,`a:A`;
        `z:A`,`b:A`]))) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; INTEGRAL_DOMAIN_MUL_EQ_0;
               ARITH_EQ] THEN
  UNDISCH_TAC `&0 < (w:A->real) z'` THEN
  UNDISCH_TAC `(w:A->real) z' < w a` THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The duplication formula at a root of the 2-division polynomial 4 (x -     *)
(* r1)(x - r2)(x - r3), from EC_DUPLICATION_IDENTITY (x(2P) psi2 = phi2)     *)
(* and EC_B_RELATION (4 b8 = b2 b6 - b4^2): psi2 is the product and phi2 -   *)
(* r1 psi2 is the square.                                                    *)
(* ------------------------------------------------------------------------- *)

let EC_DUPLICATION_ROOT = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 r1 r2 r3 x y x' y'.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        r1 IN ring_carrier k /\ r2 IN ring_carrier k /\ r3 IN ring_carrier k /\
        ec_b2(k,a1,a2,a3,a4,a6) =
        ring_neg k (ring_mul k (ring_of_num k 4)
                     (ring_add k r1 (ring_add k r2 r3))) /\
        ec_b4(k,a1,a2,a3,a4,a6) =
        ring_mul k (ring_of_num k 2)
          (ring_add k (ring_mul k r1 r2)
            (ring_add k (ring_mul k r1 r3) (ring_mul k r2 r3))) /\
        ec_b6(k,a1,a2,a3,a4,a6) =
        ring_neg k (ring_mul k (ring_of_num k 4)
                     (ring_mul k r1 (ring_mul k r2 r3))) /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x,y)) /\ x' IN ring_carrier k /\
        ec_add(k,a1,a2,a3,a4,a6) (SOME(x,y)) (SOME(x,y)) = SOME(x',y')
        ==> ring_mul k (ring_sub k x' r1)
              (ring_mul k (ring_of_num k 4)
                (ring_mul k (ring_sub k x r1)
                  (ring_mul k (ring_sub k x r2) (ring_sub k x r3)))) =
            ring_pow k
              (ring_sub k (ring_pow k (ring_sub k x r1) 2)
                 (ring_mul k (ring_sub k r2 r1) (ring_sub k r3 r1))) 2`,
  let lemma = prove
   (`!k a1 a3 x y:A.
        a1 IN ring_carrier k /\ a3 IN ring_carrier k /\
        x IN ring_carrier k /\ y IN ring_carrier k
        ==> ring_add k (ring_mul k (ring_of_num k 2) y)
                       (ring_add k (ring_mul k a1 x) a3) =
            ring_add k y (ring_add k y (ring_add k (ring_mul k a1 x) a3))`,
    RING_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ y IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(k:A ring,a1,a2,a3,a4,a6) (SOME(x,y))` THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_add k (ring_mul k (ring_of_num k 2) y)
                 (ring_add k (ring_mul k a1 x) a3):A = ring_0 k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a3:A`; `x:A`; `y:A`] lemma) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ec_add(k:A ring,a1,a2,a3,a4,a6) (SOME(x,y)) (SOME(x,y)) = NONE`
    MP_TAC THENL
     [REWRITE_TAC[EC_ADD_EQ_NONE] THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[option_DISTINCT]];
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `ring_of_num k 4:A`] THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN REPEAT CONJ_TAC THENL
   [SUBST1_TAC(ARITH_RULE `4 = 2 * 2`) THEN
    ASM_SIMP_TAC[RING_OF_NUM_MUL; INTEGRAL_DOMAIN_MUL_EQ_0; RING_OF_NUM];
    RING_CARRIER_TAC;
    RING_CARRIER_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `x':A`; `y':A`] EC_DUPLICATION_IDENTITY) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_B_RELATION) THEN
  ASM_REWRITE_TAC[ec_psi2; ec_phi2] THEN
  SUBGOAL_THEN `ec_b8(k:A ring,a1,a2,a3,a4,a6) IN ring_carrier k` MP_TAC
  THENL
   [REWRITE_TAC[ec_b8] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && type_of(lhs(concl th)) = `:A`))) THEN
  SPEC_TAC(`ec_b8(k:A ring,a1,a2,a3,a4,a6)`,`b8:A`) THEN
  GEN_TAC THEN REPEAT DISCH_TAC THEN RING_TAC_ON `:A`);;

(* ------------------------------------------------------------------------- *)
(* The halving step on the curve. If 2 P = P', the close root r2 has w(r2 -  *)
(* r1) = N0 > 0 and the far root r3 has w(r3 - r1) = 0, then x(P) is not     *)
(* r1; w(x(P) - r1) = N0 / 2 if x(P') = r1; and it is half of w(x(P') - r1)  *)
(* or N0 minus that half if 0 < w(x(P') - r1) < N0.                          *)
(* ------------------------------------------------------------------------- *)

let EC_HALVING_VALUATION = prove
 (`!(k:A ring) (w:A->real) a1 a2 a3 a4 a6 r1 r2 r3 x y x' y'.
        field k /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k)
               ==> w(ring_mul k x y) = w x + w y) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k) /\
               ~(ring_add k x y = ring_0 k)
               ==> min (w x) (w y) <= w(ring_add k x y)) /\
        ~(ring_of_num k 2 = ring_0 k) /\ w(ring_of_num k 2) = &0 /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        r1 IN ring_carrier k /\ r2 IN ring_carrier k /\ r3 IN ring_carrier k /\
        ec_b2(k,a1,a2,a3,a4,a6) =
        ring_neg k (ring_mul k (ring_of_num k 4)
                     (ring_add k r1 (ring_add k r2 r3))) /\
        ec_b4(k,a1,a2,a3,a4,a6) =
        ring_mul k (ring_of_num k 2)
          (ring_add k (ring_mul k r1 r2)
            (ring_add k (ring_mul k r1 r3) (ring_mul k r2 r3))) /\
        ec_b6(k,a1,a2,a3,a4,a6) =
        ring_neg k (ring_mul k (ring_of_num k 4)
                     (ring_mul k r1 (ring_mul k r2 r3))) /\
        ~(r2 = r1) /\ &0 < w(ring_sub k r2 r1) /\
        ~(r3 = r1) /\ w(ring_sub k r3 r1) = &0 /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x,y)) /\ x' IN ring_carrier k /\
        ec_add(k,a1,a2,a3,a4,a6) (SOME(x,y)) (SOME(x,y)) = SOME(x',y')
        ==> ~(x = r1) /\
            (x' = r1 ==> &2 * w(ring_sub k x r1) = w(ring_sub k r2 r1)) /\
            (~(x' = r1) /\ &0 < w(ring_sub k x' r1) /\
             w(ring_sub k x' r1) < w(ring_sub k r2 r1)
             ==> &2 * w(ring_sub k x r1) = w(ring_sub k x' r1) \/
                 &2 * w(ring_sub k x r1) =
                 &2 * w(ring_sub k r2 r1) - w(ring_sub k x' r1))`,
  let lemma = prove
   (`!k x p q:A.
        x IN ring_carrier k /\ p IN ring_carrier k /\ q IN ring_carrier k
        ==> ring_sub k (ring_sub k x p) (ring_sub k q p) = ring_sub k x q`,
    RING_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `r1:A`; `r2:A`; `r3:A`; `x:A`; `y:A`; `x':A`; `y':A`]
    EC_DUPLICATION_ROOT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(k:A ring,a1,a2,a3,a4,a6) (SOME(x,y))` THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_of_num k 4:A = ring_0 k) /\ (w:A->real)(ring_of_num k 4) = &0`
  STRIP_ASSUME_TAC THENL
   [SUBST1_TAC(ARITH_RULE `4 = 2 * 2`) THEN REWRITE_TAC[RING_OF_NUM_MUL] THEN
    ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_OF_NUM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `ring_of_num k 4:A`; `ring_sub k r2 r1:A`;
    `ring_sub k r3 r1:A`; `ring_sub k x r1:A`; `ring_sub k x' r1:A`]
   REAL_VALUATION_HALVING) THEN
  ASM_SIMP_TAC[lemma; RING_OF_NUM; RING_SUB; RING_SUB_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* The tower of halves. P_0 = (r1,y0), 2 P_(n+1) = P_n: for n >= 1, x(P_n)   *)
(* is not r1 and 2^n w(x(P_n) - r1) = j N0 with j odd and j < 2^n, N0 =      *)
(* w(r2 - r1). By induction with EC_HALVING_VALUATION: the value lam = j     *)
(* N0 / 2^n lies strictly between 0 and N0, and the next value is lam / 2    *)
(* = j N0 / 2^(n+1) or N0 - lam / 2 =                                        *)
(* (2^(n+1) - j) N0 / 2^(n+1).                                               *)
(* ------------------------------------------------------------------------- *)

let EC_HALVING_TOWER_VALUATION = prove
 (`!(k:A ring) (w:A->real) a1 a2 a3 a4 a6 r1 r2 r3 y0
    (pt:num->(A#A)option).
        field k /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k)
               ==> w(ring_mul k x y) = w x + w y) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k) /\
               ~(ring_add k x y = ring_0 k)
               ==> min (w x) (w y) <= w(ring_add k x y)) /\
        ~(ring_of_num k 2 = ring_0 k) /\ w(ring_of_num k 2) = &0 /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        r1 IN ring_carrier k /\ r2 IN ring_carrier k /\ r3 IN ring_carrier k /\
        ec_b2(k,a1,a2,a3,a4,a6) =
        ring_neg k (ring_mul k (ring_of_num k 4)
                     (ring_add k r1 (ring_add k r2 r3))) /\
        ec_b4(k,a1,a2,a3,a4,a6) =
        ring_mul k (ring_of_num k 2)
          (ring_add k (ring_mul k r1 r2)
            (ring_add k (ring_mul k r1 r3) (ring_mul k r2 r3))) /\
        ec_b6(k,a1,a2,a3,a4,a6) =
        ring_neg k (ring_mul k (ring_of_num k 4)
                     (ring_mul k r1 (ring_mul k r2 r3))) /\
        ~(r2 = r1) /\ &0 < w(ring_sub k r2 r1) /\
        ~(r3 = r1) /\ w(ring_sub k r3 r1) = &0 /\
        pt 0 = SOME(r1,y0) /\
        (!i. ec_curve(k,a1,a2,a3,a4,a6) (pt i)) /\
        (!i. ec_add(k,a1,a2,a3,a4,a6) (pt(SUC i)) (pt(SUC i)) = pt i)
        ==> !n. 1 <= n
                ==> ?x y j. pt n = SOME(x,y) /\ ~(x = r1) /\
                            ODD j /\ j < 2 EXP n /\
                            &2 pow n * w(ring_sub k x r1) =
                            &j * w(ring_sub k r2 r1)`,
  let lemma = prove
   (`!m j q t:real.
        &0 < m /\ &1 <= j /\ j < m /\ &0 < q /\ m * t = j * q
        ==> &0 < t /\ t < q`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `t = (j * q) / m` SUBST1_TAC THENL
     [POP_ASSUM MP_TAC THEN UNDISCH_TAC `&0 < m` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_LT_LDIV_EQ; REAL_MUL_LZERO] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
      GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REWRITE_TAC[]]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let n = length ths in
    LABEL_TAC "dbl" (el (n - 1) ths) THEN
    LABEL_TAC "crv" (el (n - 2) ths) THEN
    LABEL_TAC "p0" (el (n - 3) ths) THEN
    MAP_EVERY ASSUME_TAC (fst(chop_list (n - 3) ths))) THEN
  SUBGOAL_THEN
   `!i x' y'.
        (pt:num->(A#A)option) i = SOME(x',y')
        ==> ?x y. pt(SUC i) = SOME(x,y) /\
                  ~(x = r1) /\
                  (x' = r1
                   ==> &2 * (w:A->real)(ring_sub k x r1) =
                       w(ring_sub k r2 r1)) /\
                  (~(x' = r1) /\ &0 < w(ring_sub k x' r1) /\
                   w(ring_sub k x' r1) < w(ring_sub k r2 r1)
                   ==> &2 * w(ring_sub k x r1) = w(ring_sub k x' r1) \/
                       &2 * w(ring_sub k x r1) =
                       &2 * w(ring_sub k r2 r1) - w(ring_sub k x' r1))`
  (LABEL_TAC "step") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "dbl" (MP_TAC o SPEC `i:num`) THEN
    USE_THEN "crv" (MP_TAC o SPEC `SUC i`) THEN
    USE_THEN "crv" (MP_TAC o SPEC `i:num`) THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN
    SPEC_TAC(`(pt:num->(A#A)option) (SUC i)`,`q:(A#A)option`) THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN CONJ_TAC THENL
     [REWRITE_TAC[ec_add; option_DISTINCT]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `(x':A) IN ring_carrier k` ASSUME_TAC THENL
     [UNDISCH_TAC `ec_curve(k:A ring,a1,a2,a3,a4,a6) (SOME(x',y'))` THEN
      SIMP_TAC[ec_curve];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `w:A->real`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
      `r1:A`; `r2:A`; `r3:A`; `x:A`; `y:A`; `x':A`; `y':A`]
     EC_HALVING_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ?x y j. (pt:num->(A#A)option)(SUC n) = SOME(x,y) /\ ~(x = r1) /\
                ODD j /\ j < 2 EXP (SUC n) /\
                &2 pow (SUC n) * (w:A->real)(ring_sub k x r1) =
                &j * w(ring_sub k r2 r1)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [USE_THEN "step" (MP_TAC o SPECL [`0`; `r1:A`; `y0:A`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A`
        STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`x:A`; `y:A`; `1`] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN
      UNDISCH_TAC
       `&2 * (w:A->real)(ring_sub k x r1) = w(ring_sub k r2 r1)` THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `x':A` (X_CHOOSE_THEN `y':A`
      (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `1 <= j` ASSUME_TAC THENL
     [REWRITE_TAC[ARITH_RULE `1 <= j <=> ~(j = 0)`] THEN
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `ODD 0` THEN REWRITE_TAC[ODD];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&0 < (w:A->real)(ring_sub k x' r1) /\
      w(ring_sub k x' r1) < w(ring_sub k r2 r1)`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC lemma THEN
      MAP_EVERY EXISTS_TAC [`&2 pow (SUC n)`; `&j:real`] THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LT; REAL_OF_NUM_LE;
                  EXP_LT_0; ARITH_EQ] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `j < 2 EXP (SUC(SUC n))` ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[EXP] THEN
      UNDISCH_TAC `j < 2 EXP (SUC n)` THEN ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "step" (MP_TAC o SPECL [`SUC n`; `x':A`; `y':A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        DISJ_CASES_TAC)))) THENL
     [MAP_EVERY EXISTS_TAC [`x:A`; `y:A`; `j:num`] THEN
      ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[real_pow] THEN
      UNDISCH_TAC
       `&2 pow (SUC n) * (w:A->real)(ring_sub k x' r1) =
        &j * w(ring_sub k r2 r1)` THEN
      UNDISCH_TAC
       `&2 * (w:A->real)(ring_sub k x r1) = w(ring_sub k x' r1)` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REAL_ARITH_TAC;
      MAP_EVERY EXISTS_TAC
       [`x:A`; `y:A`; `2 EXP (SUC(SUC n)) - j`] THEN
      ASM_REWRITE_TAC[ODD_SUB; ODD_EXP; NOT_SUC; ARITH] THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `1 <= j` THEN
        UNDISCH_TAC `j < 2 EXP (SUC(SUC n))` THEN ARITH_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; LT_IMP_LE;
                   GSYM REAL_OF_NUM_POW] THEN
      ONCE_REWRITE_TAC[real_pow] THEN
      UNDISCH_TAC
       `&2 pow (SUC n) * (w:A->real)(ring_sub k x' r1) =
        &j * w(ring_sub k r2 r1)` THEN
      UNDISCH_TAC
       `&2 * (w:A->real)(ring_sub k x r1) =
        &2 * w(ring_sub k r2 r1) - w(ring_sub k x' r1)` THEN
      DISCH_THEN(fun th -> SUBST1_TAC(MATCH_MP (REAL_ARITH
       `&2 * a = &2 * b - c ==> c = &2 * b - &2 * a`) th)) THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n - 1`) THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> SUC(n - 1) = n`]);;

(* ------------------------------------------------------------------------- *)
(* The real valuation of a place (v,m) over a prime q of a field k of        *)
(* characteristic 0 that is Galois over its prime field: additive on         *)
(* products, min (w x) (w y) <= w(x + y), nonnegative exactly on v,          *)
(* positive exactly on m, w(q) = 1 (ALGEBRAIC_VALUATION_SUBRING_RANK_ONE;    *)
(* MRE_VAL is the same statement without the second law).                    *)
(* ------------------------------------------------------------------------- *)

let VALUATION_LIES_OVER_REAL_VALUATION = prove
 (`!(k:A ring) q v m.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime q /\ valuation_lies_over k (v,m) q
        ==> ?w:A->real.
             (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                    ~(x = ring_0 k) /\ ~(y = ring_0 k)
                    ==> w(ring_mul k x y) = w x + w y) /\
             (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                    ~(x = ring_0 k) /\ ~(y = ring_0 k) /\
                    ~(ring_add k x y = ring_0 k)
                    ==> min (w x) (w y) <= w(ring_add k x y)) /\
             (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
                  ==> (x IN v <=> &0 <= w x)) /\
             (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
                  ==> (x IN m <=> &0 < w x)) /\
             w(ring_of_num k q) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [valuation_subring]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    ALGEBRAIC_VALUATION_SUBRING_RANK_ONE) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:A->real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mul") (CONJUNCTS_THEN2
    (LABEL_TAC "ult") (CONJUNCTS_THEN2 (LABEL_TAC "inv")
    (CONJUNCTS_THEN2 (LABEL_TAC "q") (K ALL_TAC))))) THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(w:A->real)(ring_1 k) = &0` ASSUME_TAC THENL
   [USE_THEN "mul" (MP_TAC o SPECL [`ring_1 k:A`; `ring_1 k:A`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL]; ALL_TAC] THEN
    SIMP_TAC[RING_MUL_LID; RING_1] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv k x IN ring_carrier k /\ ~(ring_inv k (x:A) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(w:A->real)(ring_inv k x) = --(w x)` ASSUME_TAC THENL
   [USE_THEN "mul" (MP_TAC o SPECL [`x:A`; `ring_inv k x:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `x:A`] FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The value of an integer prime to p at a place over p is 0 (the value of   *)
(* any nonzero integer is its index: MRE_VAL_INT).                           *)
(* ------------------------------------------------------------------------- *)

let PLACE_VALUATION_INT_UNIT = prove
 (`!(k:A ring) p v m (w:A->real) n.
        prime p /\ valuation_lies_over k (v,m) p /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN v <=> &0 <= w x)) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN m <=> &0 < w x)) /\
        ~(&p divides n)
        ==> ~(ring_of_int k n = ring_0 k) /\ w(ring_of_int k n) = &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "vlaw") (CONJUNCTS_THEN2 (LABEL_TAC "mlaw")
      ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_of_int k n:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `(ring_0 k:A) IN m` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_int k n IN (v:A->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_of_int k n:A = ring_of_int (subring_generated k v) n`
    SUBST1_TAC THENL
     [REWRITE_TAC[RING_OF_INT_SUBRING_GENERATED]; ALL_TAC] THEN
    ASM_MESON_TAC[RING_OF_INT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "vlaw" (MP_TAC o SPEC `ring_of_int k n:A`) THEN
  REMOVE_THEN "mlaw" (MP_TAC o SPEC `ring_of_int k n:A`) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The value of an inverse.                                                  *)
(* ------------------------------------------------------------------------- *)

let REAL_VALUATION_INV = prove
 (`!(k:A ring) (w:A->real).
        field k /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k)
               ==> w(ring_mul k x y) = w x + w y)
        ==> !x. x IN ring_carrier k /\ ~(x = ring_0 k)
                ==> ring_inv k x IN ring_carrier k /\
                    ~(ring_inv k x = ring_0 k) /\
                    w(ring_inv k x) = --(w x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_inv k x IN ring_carrier k /\ ~(ring_inv k (x:A) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPECL [`x:A`; `ring_inv k x:A`] th) THEN
    MP_TAC(SPECL [`ring_1 k:A`; `ring_1 k:A`] th)) THEN
  ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; RING_MUL_LID; FIELD_MUL_RINV] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* An element of the inertia group of a place is a ring homomorphism, maps   *)
(* the field to itself, and lies in the decomposition group and in the       *)
(* Galois group (ZCA_INERTIA_GROUP, ZCA_DECOMPOSITION_V).                    *)
(* ------------------------------------------------------------------------- *)

let QBAR_INERTIA_GROUP_HOMOMORPHISM = prove
 (`!(k:A ring) v m f.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        f IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (subring_generated k v) m)
        ==> ring_homomorphism(k,k) f /\
            (!z. z IN ring_carrier k ==> f z IN ring_carrier k) /\
            f IN group_carrier
                  (decomposition_group(subfield_generated k {},k) I m) /\
            f IN group_carrier(galois_group(subfield_generated k {},k) I)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `f:A->A`]
    ZCA_INERTIA_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `f:A->A`]
    ZCA_DECOMPOSITION_V) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An element fixed by the inertia group of the place has an integral        *)
(* value: an element of v is p^i times a unit of v                           *)
(* (QBAR_INERTIA_GROUP_FIXED_UNIT), a unit has the value 0, and an element   *)
(* outside v is the inverse of a fixed element of v.                         *)
(* ------------------------------------------------------------------------- *)

let QBAR_INERTIA_FIXED_VALUATION = prove
 (`!(k:A ring) p v m (w:A->real) c.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ valuation_lies_over k (v,m) p /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k)
               ==> w(ring_mul k x y) = w x + w y) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k) /\
               ~(ring_add k x y = ring_0 k)
               ==> min (w x) (w y) <= w(ring_add k x y)) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN v <=> &0 <= w x)) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN m <=> &0 < w x)) /\
        w(ring_of_num k p) = &1 /\
        c IN ring_carrier k /\ ~(c = ring_0 k) /\
        (!f. f IN group_carrier
                   (inertia_group(subfield_generated k {},k) I
                      (subring_generated k v) m)
             ==> f c = c)
        ==> ?t:int. w c = real_of_int t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "mul" (el 4 ths) THEN LABEL_TAC "vlaw" (el 6 ths) THEN
    LABEL_TAC "fix" (el 11 ths) THEN
    MAP_EVERY ASSUME_TAC
     [el 0 ths; el 1 ths; el 2 ths; el 3 ths; el 5 ths; el 7 ths;
      el 8 ths; el 9 ths; el 10 ths]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    let th' = GEN_REWRITE_RULE I [valuation_subring] th in
    ASSUME_TAC(CONJUNCT1 th') THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th')) THEN
    LABEL_TAC "vs" (CONJUNCT2(CONJUNCT2 th'))) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`] REAL_VALUATION_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "winv")] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`] REAL_VALUATION_RULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "wpow" o el 2 o CONJUNCTS) THEN
  SUBGOAL_THEN `~(ring_of_num k p:A = ring_0 k)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      REWRITE_TAC[GEN_REWRITE_RULE I [RING_CHAR_EQ_0] th]) THEN
    ASM_SMT_TAC[PRIME_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d IN v /\ ~(d = ring_0 k) /\
        (!f. f IN group_carrier
                   (inertia_group(subfield_generated k {},k) I
                      (subring_generated k v) m)
             ==> f d = d)
        ==> ?t:num. (w:A->real) d = &t`
  (LABEL_TAC "int") THENL
   [X_GEN_TAC `d:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `d:A`]
      QBAR_INERTIA_GROUP_FIXED_UNIT) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
    ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `u:A`
      (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC))) THEN
    ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; FIELD_UNIT] THEN STRIP_TAC THEN
    EXISTS_TAC `i:num` THEN
    SUBGOAL_THEN
     `ring_pow k (ring_of_num k p) i IN ring_carrier k /\
      ~(ring_pow k (ring_of_num k p) i:A = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW; RING_OF_NUM; FIELD_POW_EQ_0]; ALL_TAC] THEN
    REMOVE_THEN "winv" (MP_TAC o SPEC `u:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    REMOVE_THEN "vlaw" (fun th ->
      MP_TAC(SPEC `u:A` th) THEN MP_TAC(SPEC `ring_inv k u:A` th)) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_OF_NUM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "vs" (MP_TAC o SPEC `c:A`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [USE_THEN "int" (MP_TAC o SPEC `c:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:num` SUBST1_TAC) THEN
    EXISTS_TAC `&t:int` THEN REWRITE_TAC[int_of_num_th];
    ALL_TAC] THEN
  REMOVE_THEN "winv" (MP_TAC o SPEC `c:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "int" (MP_TAC o SPEC `ring_inv k c:A`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `f:A->A`]
      QBAR_INERTIA_GROUP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `f:A->A`]
      FIELD_HOMOMORPHISM_INV) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num` MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    EXISTS_TAC `-- &t:int` THEN REWRITE_TAC[int_neg_th; int_of_num_th] THEN
    MP_TAC th) THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* An element c fixed by the inertia elements that fix s, where every        *)
(* inertia element takes s to s or to -s (s a square root of a rational      *)
(* number), has a value in (1/2) Z. If every inertia element fixes s this    *)
(* is the integral case. Otherwise let h be an inertia element with          *)
(* h s = -s: for f in the inertia group either f s = s, and then f c = c     *)
(* and f(h c) = h c (h^-1 f h fixes s), or f s = -s, and then f c = h c      *)
(* (h^-1 f fixes s) and f(h c) = c (f h fixes s); so c h(c) is fixed by      *)
(* the inertia group, and w(h c) = w c (EC_DECOMPOSITION_RATIO_UNIT).        *)
(* ------------------------------------------------------------------------- *)

let QBAR_INERTIA_QUADRATIC_FIXED_VALUATION = prove
 (`!(k:A ring) p v m (w:A->real) s c.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ valuation_lies_over k (v,m) p /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k)
               ==> w(ring_mul k x y) = w x + w y) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k) /\
               ~(ring_add k x y = ring_0 k)
               ==> min (w x) (w y) <= w(ring_add k x y)) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN v <=> &0 <= w x)) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN m <=> &0 < w x)) /\
        w(ring_of_num k p) = &1 /\
        s IN ring_carrier k /\
        (!f. f IN group_carrier
                   (inertia_group(subfield_generated k {},k) I
                      (subring_generated k v) m)
             ==> f s = s \/ f s = ring_neg k s) /\
        c IN ring_carrier k /\ ~(c = ring_0 k) /\
        (!f. f IN group_carrier
                   (inertia_group(subfield_generated k {},k) I
                      (subring_generated k v) m) /\
             f s = s
             ==> f c = c)
        ==> ?t:int. &2 * w c = real_of_int t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "mul" (el 4 ths) THEN LABEL_TAC "vlaw" (el 6 ths) THEN
    LABEL_TAC "mlaw" (el 7 ths) THEN LABEL_TAC "pm" (el 10 ths) THEN
    LABEL_TAC "fixs" (el 13 ths) THEN
    MAP_EVERY ASSUME_TAC
     [el 0 ths; el 1 ths; el 2 ths; el 3 ths; el 5 ths; el 8 ths;
      el 9 ths; el 11 ths; el 12 ths]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [valuation_subring]) THEN
  ASM_CASES_TAC
   `!f. f IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (subring_generated k v) m)
        ==> (f:A->A) s = s`
  THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                   `w:A->real`; `c:A`] QBAR_INERTIA_FIXED_VALUATION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:int` SUBST1_TAC) THEN
    EXISTS_TAC `&2 * t:int` THEN REWRITE_TAC[int_mul_th; int_of_num_th];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:A->A` STRIP_ASSUME_TAC) THEN
  USE_THEN "pm" (MP_TAC o SPEC `h:A->A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `h:A->A`]
    QBAR_INERTIA_GROUP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `h:A->A`; `subfield_generated (k:A ring) {}`;
                 `k:A ring`] GALOIS_GROUP_PERMUTES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES) THEN
  SUBGOAL_THEN
   `(!f1 f2. f1 IN group_carrier
                     (inertia_group(subfield_generated k {},k) I
                        (subring_generated k v) m) /\
             f2 IN group_carrier
                     (inertia_group(subfield_generated k {},k) I
                        (subring_generated k v) m)
             ==> (f1:A->A) o f2 IN
                 group_carrier
                  (inertia_group(subfield_generated k {},k) I
                     (subring_generated k v) m)) /\
    (!f1. f1 IN group_carrier
                  (inertia_group(subfield_generated k {},k) I
                     (subring_generated k v) m)
          ==> inverse (f1:A->A) IN
              group_carrier
               (inertia_group(subfield_generated k {},k) I
                  (subring_generated k v) m))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL
       [`inertia_group(subfield_generated k {},k) (I:A->A)
           (subring_generated k v) m`; `f1:A->A`; `f2:A->A`] GROUP_MUL);
      MP_TAC(ISPECL
       [`inertia_group(subfield_generated k {},k) (I:A->A)
           (subring_generated k v) m`; `f1:A->A`] GROUP_INV)] THEN
    ASM_REWRITE_TAC[CONJUNCT2 INERTIA_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (subring_generated k v) m)
        ==> (f:A->A)(ring_mul k c (h c)) = ring_mul k c (h c)`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `f:A->A`]
      QBAR_INERTIA_GROUP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `f:A->A`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`c:A`; `(h:A->A) c`]) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `f:A->A`]
      RING_HOMOMORPHISM_NEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `s:A`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "pm" (MP_TAC o SPEC `f:A->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN DISJ_CASES_TAC THENL
     [SUBGOAL_THEN `(f:A->A) c = c /\ f((h:A->A) c) = h c`
       (CONJUNCTS_THEN SUBST1_TAC) THENL [ALL_TAC; REFL_TAC] THEN
      CONJ_TAC THENL
       [USE_THEN "fixs" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "fixs" (MP_TAC o SPEC `inverse (h:A->A) o (f:A->A) o h`) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[o_THM] THEN
        UNDISCH_THEN `(h:A->A) s = ring_neg k s` (SUBST1_TAC o SYM) THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[o_THM] THEN DISCH_THEN(MP_TAC o AP_TERM `h:A->A`) THEN
        ASM_REWRITE_TAC[]];
      SUBGOAL_THEN `(f:A->A) c = (h:A->A) c /\ f(h c) = c`
       (CONJUNCTS_THEN SUBST1_TAC) THENL
       [ALL_TAC; MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[]] THEN
      CONJ_TAC THENL
       [USE_THEN "fixs" (MP_TAC o SPEC `inverse (h:A->A) o (f:A->A)`) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[o_THM] THEN
          UNDISCH_THEN `(h:A->A) s = ring_neg k s` (SUBST1_TAC o SYM) THEN
          ASM_REWRITE_TAC[];
          REWRITE_TAC[o_THM] THEN DISCH_THEN(MP_TAC o AP_TERM `h:A->A`) THEN
          ASM_REWRITE_TAC[]];
        USE_THEN "fixs" (MP_TAC o SPEC `(f:A->A) o (h:A->A)`) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[o_THM; RING_NEG_NEG]; REWRITE_TAC[o_THM]]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `h:A->A`;
                 `c:A`] EC_DECOMPOSITION_RATIO_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `u:A = ring_div k ((h:A->A) c) c` THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k /\ ~(u = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "u" THEN ASM_SIMP_TAC[RING_DIV];
      DISCH_THEN SUBST_ALL_TAC THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:A->real) u = &0` ASSUME_TAC THENL
   [REMOVE_THEN "vlaw" (MP_TAC o SPEC `u:A`) THEN
    REMOVE_THEN "mlaw" (MP_TAC o SPEC `u:A`) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((h:A->A) c = ring_0 k) /\ (w:A->real)(h c) = w c`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(h:A->A) c = ring_mul k u c` SUBST1_TAC THENL
     [EXPAND_TAC "u" THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC FIELD_DIV_RMUL THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FIELD_MUL_EQ_0] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `w:A->real`; `ring_mul k c ((h:A->A) c)`]
    QBAR_INERTIA_FIXED_VALUATION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  ASM_SIMP_TAC[] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Inertia moves the tower. At a place over an odd prime p, with r1 fixed    *)
(* by inertia, w(r2 - r1) = n0 a positive integer, w(r3 - r1) = 0, and s as  *)
(* above: if index 2 n0 + 1 < n, some inertia element that fixes s moves     *)
(* x(P_n). Otherwise x(P_n) - r1 would be fixed by these elements, so        *)
(* 2 w(x(P_n) - r1) = t would be an integer, and 2^n w(x(P_n) - r1) = j n0   *)
(* with j odd would give 2^(n-1) t = j n0, so 2^(n-1) would divide n0.       *)
(* ------------------------------------------------------------------------- *)

let EC_HALVING_TOWER_INERTIA = prove
 (`!(k:A ring) p v m (w:A->real) a1 a2 a3 a4 a6 r1 r2 r3 y0 s n0
    (pt:num->(A#A)option) n.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ ~(p = 2) /\ valuation_lies_over k (v,m) p /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k)
               ==> w(ring_mul k x y) = w x + w y) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k) /\
               ~(ring_add k x y = ring_0 k)
               ==> min (w x) (w y) <= w(ring_add k x y)) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN v <=> &0 <= w x)) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN m <=> &0 < w x)) /\
        w(ring_of_num k p) = &1 /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        r1 IN ring_carrier k /\ r2 IN ring_carrier k /\ r3 IN ring_carrier k /\
        ec_b2(k,a1,a2,a3,a4,a6) =
        ring_neg k (ring_mul k (ring_of_num k 4)
                     (ring_add k r1 (ring_add k r2 r3))) /\
        ec_b4(k,a1,a2,a3,a4,a6) =
        ring_mul k (ring_of_num k 2)
          (ring_add k (ring_mul k r1 r2)
            (ring_add k (ring_mul k r1 r3) (ring_mul k r2 r3))) /\
        ec_b6(k,a1,a2,a3,a4,a6) =
        ring_neg k (ring_mul k (ring_of_num k 4)
                     (ring_mul k r1 (ring_mul k r2 r3))) /\
        ~(r2 = r1) /\ w(ring_sub k r2 r1) = &n0 /\ ~(n0 = 0) /\
        ~(r3 = r1) /\ w(ring_sub k r3 r1) = &0 /\
        (!f. f IN group_carrier
                   (inertia_group(subfield_generated k {},k) I
                      (subring_generated k v) m)
             ==> f r1 = r1) /\
        s IN ring_carrier k /\
        (!f. f IN group_carrier
                   (inertia_group(subfield_generated k {},k) I
                      (subring_generated k v) m)
             ==> f s = s \/ f s = ring_neg k s) /\
        pt 0 = SOME(r1,y0) /\
        (!i. ec_curve(k,a1,a2,a3,a4,a6) (pt i)) /\
        (!i. ec_add(k,a1,a2,a3,a4,a6) (pt(SUC i)) (pt(SUC i)) = pt i) /\
        index 2 n0 + 1 < n
        ==> ?f x y. f IN group_carrier
                          (inertia_group(subfield_generated k {},k) I
                             (subring_generated k v) m) /\
                    f s = s /\ pt n = SOME(x,y) /\ ~(f x = x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [valuation_subring]) THEN
  SUBGOAL_THEN
   `~(ring_of_num k 2:A = ring_0 k) /\ (w:A->real)(ring_of_num k 2) = &0`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                   `w:A->real`; `&2:int`] PLACE_VALUATION_INT_UNIT) THEN
    ASM_REWRITE_TAC[RING_OF_INT_OF_NUM; GSYM num_divides] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `r1:A`; `r2:A`; `r3:A`; `y0:A`; `pt:num->(A#A)option`]
   EC_HALVING_TOWER_VALUATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `index 2 n0 + 1 < n` THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A`
    (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC))) THEN
  ASM_CASES_TAC
   `?f:A->A. f IN group_carrier
                   (inertia_group(subfield_generated k {},k) I
                      (subring_generated k v) m) /\
             f s = s /\ ~(f x = x)`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`f:A->A`; `x:A`; `y:A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE
   [NOT_EXISTS_THM; TAUT `~(a /\ b /\ ~c) <=> a /\ b ==> c`]) THEN
  MATCH_MP_TAC(TAUT `F ==> p`) THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [SUBGOAL_THEN `ec_curve(k:A ring,a1,a2,a3,a4,a6) (SOME(x,y))` MP_TAC THENL
     [ASM_SMT_TAC[]; SIMP_TAC[ec_curve]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `w:A->real`; `s:A`; `ring_sub k x r1:A`]
    QBAR_INERTIA_QUADRATIC_FIXED_VALUATION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN
    X_GEN_TAC `f:A->A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `f:A->A`]
      QBAR_INERTIA_GROUP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `f:A->A`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`x:A`; `r1:A`]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `t:int`) THEN
  SUBGOAL_THEN `2 EXP (n - 1) divides j * n0` MP_TAC THENL
   [REWRITE_TAC[num_divides] THEN REWRITE_TAC[int_divides] THEN
    EXISTS_TAC `t:int` THEN
    REWRITE_TAC[int_eq; int_mul_th; int_of_num_th] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    UNDISCH_TAC
     `&2 * (w:A->real)(ring_sub k x r1) = real_of_int t` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC
     `&2 pow n * (w:A->real)(ring_sub k x r1) = &j * &n0` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `&2 pow n = &2 * &2 pow (n - 1)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM(CONJUNCT2 real_pow)] THEN AP_TERM_TAC THEN
      UNDISCH_TAC `index 2 n0 + 1 < n` THEN ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`2 EXP (n - 1)`; `j:num`; `n0:num`] COPRIME_DIVPROD) THEN
  ASM_REWRITE_TAC[COPRIME_LEXP; COPRIME_2] THEN
  REWRITE_TAC[PRIMEPOW_DIVIDES_INDEX] THEN ASM_REWRITE_TAC[ARITH_EQ] THEN
  UNDISCH_TAC `index 2 n0 + 1 < n` THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Frey model over a field k of characteristic 0: its 2-division         *)
(* polynomial is 4 (x - r1)(x - r2)(x - r3) for any r1, r2, r3 with          *)
(* 4 (r1 + r2 + r3) = A - B, 16 (r1 r2 + r1 r3 + r2 r3) = -A B and           *)
(* r1 r2 r3 = 0, where A = a^p and B = b^p in k (the roots are 0, A/4 and    *)
(* -B/4 in any order).                                                       *)
(* ------------------------------------------------------------------------- *)

let FREY_CURVE_INT_ROOTS = prove
 (`!(k:A ring) a b c p A1 A2 A3 A4 A6 r1 r2 r3.
        field k /\ ring_char k = 0 /\
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6) /\
        r1 IN ring_carrier k /\ r2 IN ring_carrier k /\ r3 IN ring_carrier k /\
        ring_mul k (ring_of_num k 4) (ring_add k r1 (ring_add k r2 r3)) =
        ring_sub k (ring_of_int k (a pow p)) (ring_of_int k (b pow p)) /\
        ring_mul k (ring_of_num k 16)
          (ring_add k (ring_mul k r1 r2)
            (ring_add k (ring_mul k r1 r3) (ring_mul k r2 r3))) =
        ring_neg k (ring_mul k (ring_of_int k (a pow p))
                               (ring_of_int k (b pow p))) /\
        ring_mul k r1 (ring_mul k r2 r3) = ring_0 k
        ==> ec_b2(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) =
            ring_neg k (ring_mul k (ring_of_num k 4)
                         (ring_add k r1 (ring_add k r2 r3))) /\
            ec_b4(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) =
            ring_mul k (ring_of_num k 2)
              (ring_add k (ring_mul k r1 r2)
                (ring_add k (ring_mul k r1 r3) (ring_mul k r2 r3))) /\
            ec_b6(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) =
            ring_neg k (ring_mul k (ring_of_num k 4)
                         (ring_mul k r1 (ring_mul k r2 r3)))`,
  let lemma = prove
   (`!k ak bk a2 a4 r1 r2 r3:A.
        integral_domain k /\ ~(ring_of_num k 8 = ring_0 k) /\
        ak IN ring_carrier k /\ bk IN ring_carrier k /\
        a2 IN ring_carrier k /\ a4 IN ring_carrier k /\
        r1 IN ring_carrier k /\ r2 IN ring_carrier k /\ r3 IN ring_carrier k /\
        ring_mul k (ring_of_num k 4) a2 =
        ring_sub k (ring_sub k bk (ring_1 k)) ak /\
        ring_mul k (ring_of_num k 16) a4 = ring_neg k (ring_mul k ak bk) /\
        ring_mul k (ring_of_num k 4) (ring_add k r1 (ring_add k r2 r3)) =
        ring_sub k ak bk /\
        ring_mul k (ring_of_num k 16)
          (ring_add k (ring_mul k r1 r2)
            (ring_add k (ring_mul k r1 r3) (ring_mul k r2 r3))) =
        ring_neg k (ring_mul k ak bk) /\
        ring_mul k r1 (ring_mul k r2 r3) = ring_0 k
        ==> ec_b2(k,ring_1 k,a2,ring_0 k,a4,ring_0 k) =
            ring_neg k (ring_mul k (ring_of_num k 4)
                         (ring_add k r1 (ring_add k r2 r3))) /\
            ec_b4(k,ring_1 k,a2,ring_0 k,a4,ring_0 k) =
            ring_mul k (ring_of_num k 2)
              (ring_add k (ring_mul k r1 r2)
                (ring_add k (ring_mul k r1 r3) (ring_mul k r2 r3))) /\
            ec_b6(k,ring_1 k,a2,ring_0 k,a4,ring_0 k) =
            ring_neg k (ring_mul k (ring_of_num k 4)
                         (ring_mul k r1 (ring_mul k r2 r3)))`,
    REWRITE_TAC[ec_b2; ec_b4; ec_b6] THEN REPEAT STRIP_TAC THENL
     [RING_TAC_ON `:A`;
      MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `ring_of_num k 8:A`] THEN
      ASM_REWRITE_TAC[RING_OF_NUM] THEN REPEAT CONJ_TAC THENL
       [RING_CARRIER_TAC; RING_CARRIER_TAC; RING_TAC_ON `:A`];
      RING_TAC_ON `:A`]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`] FREY_CURVE_INT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o AP_TERM `ring_of_int (k:A ring)`)
    (MP_TAC o AP_TERM `ring_of_int (k:A ring)` o CONJUNCT1)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FPA_FREY_INT_COEFFS) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THEN
  REWRITE_TAC[RING_OF_INT_MUL; RING_OF_INT_SUB; RING_OF_INT_NEG;
              RING_OF_INT_OF_NUM; RING_OF_NUM_1; RING_OF_NUM_0] THEN
  REPEAT DISCH_TAC THEN MATCH_MP_TAC lemma THEN
  MAP_EVERY EXISTS_TAC
   [`ring_of_int k (a pow p):A`; `ring_of_int k (b pow p):A`] THEN
  ASM_SIMP_TAC[RING_OF_INT; FIELD_IMP_INTEGRAL_DOMAIN] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[GEN_REWRITE_RULE I [RING_CHAR_EQ_0] th]) THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Two small facts: if c x = y with w c = 0 and y not 0 then x is not 0 and  *)
(* w x = w y; and index p |x^n| = n index p |x|.                             *)
(* ------------------------------------------------------------------------- *)

let REAL_VALUATION_SCALED = prove
 (`!(k:A ring) (w:A->real) c x y.
        field k /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k)
               ==> w(ring_mul k x y) = w x + w y) /\
        c IN ring_carrier k /\ x IN ring_carrier k /\
        ~(c = ring_0 k) /\ w c = &0 /\
        ring_mul k c x = y /\ ~(y = ring_0 k)
        ==> ~(x = ring_0 k) /\ w x = w y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~(y:A = ring_0 k)` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[RING_MUL_RZERO];
    DISCH_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The Frey curve at a place over p, for any labelling r1, r2, r3 of the     *)
(* three roots of its model with r1 fixed by inertia, 4 (r2 - r1) = z2 an    *)
(* integer divisible by p and 4 (r3 - r1) = z3 an integer prime to p: with   *)
(* P_0 = (r1,y0), s^2 = d an integer and index 2 (index p |z2|) + 1 < n,     *)
(* some inertia element that fixes s moves x(P_n).                           *)
(* ------------------------------------------------------------------------- *)

let FREY_HALVING_TOWER_INERTIA_GEN = prove
 (`!(k:A ring) a b c p A1 A2 A3 A4 A6 v m s d r1 r2 r3 y0 z2 z3
    (pt:num->(A#A)option) n.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6) /\
        valuation_lies_over k (v,m) p /\
        r1 IN ring_carrier k /\ r2 IN ring_carrier k /\ r3 IN ring_carrier k /\
        ring_mul k (ring_of_num k 4) (ring_add k r1 (ring_add k r2 r3)) =
        ring_sub k (ring_of_int k (a pow p)) (ring_of_int k (b pow p)) /\
        ring_mul k (ring_of_num k 16)
          (ring_add k (ring_mul k r1 r2)
            (ring_add k (ring_mul k r1 r3) (ring_mul k r2 r3))) =
        ring_neg k (ring_mul k (ring_of_int k (a pow p))
                               (ring_of_int k (b pow p))) /\
        ring_mul k r1 (ring_mul k r2 r3) = ring_0 k /\
        (!f. f IN group_carrier
                   (inertia_group(subfield_generated k {},k) I
                      (subring_generated k v) m)
             ==> f r1 = r1) /\
        ring_mul k (ring_of_num k 4) (ring_sub k r2 r1) = ring_of_int k z2 /\
        ~(z2 = &0) /\ (&p:int) divides z2 /\
        ring_mul k (ring_of_num k 4) (ring_sub k r3 r1) = ring_of_int k z3 /\
        ~((&p:int) divides z3) /\
        s IN ring_carrier k /\ ring_pow k s 2 = ring_of_int k d /\
        pt 0 = SOME(r1,y0) /\
        (!i. ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) (pt i)) /\
        (!i. ec_add(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int k A6)
                   (pt(SUC i)) (pt(SUC i)) = pt i) /\
        index 2 (index p (num_of_int(abs z2))) + 1 < n
        ==> ?f x y. f IN group_carrier
                          (inertia_group(subfield_generated k {},k) I
                             (subring_generated k v) m) /\
                    f s = s /\ pt n = SOME(x,y) /\ ~(f x = x)`,
  let lemma = prove
   (`!k x y:A.
        integral_domain k /\ x IN ring_carrier k /\ y IN ring_carrier k /\
        ring_pow k x 2 = ring_pow k y 2
        ==> x = y \/ x = ring_neg k y`,
    REPEAT STRIP_TAC THEN INTEGRAL_DOMAIN_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [frey_package]) THEN
  SUBGOAL_THEN `~(p = 2)` ASSUME_TAC THENL
   [UNDISCH_TAC `5 <= p` THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [valuation_subring]) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    VALUATION_LIES_OVER_REAL_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `w:A->real`; `&4:int`] PLACE_VALUATION_INT_UNIT) THEN
  ASM_REWRITE_TAC[RING_OF_INT_OF_NUM; GSYM num_divides] THEN
  ANTS_TAC THENL
   [DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    UNDISCH_TAC `5 <= p` THEN ARITH_TAC;
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`;
                 `w:A->real`; `z2:int`] MRE_VAL_INT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `w:A->real`; `z3:int`] PLACE_VALUATION_INT_UNIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `ring_of_num k 4:A`;
                 `ring_sub k r2 r1:A`; `ring_of_int k z2:A`]
    REAL_VALUATION_SCALED) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_OF_NUM; RING_SUB]; ASM_REWRITE_TAC[]] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `ring_of_num k 4:A`;
                 `ring_sub k r3 r1:A`; `ring_of_int k z3:A`]
    REAL_VALUATION_SCALED) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_OF_NUM; RING_SUB]; ASM_REWRITE_TAC[]] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(r2:A = r1) /\ ~(r3:A = r1)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_SUB_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `&(num_of_int(abs z2)):int = abs z2` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN REWRITE_TAC[INT_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(index p (num_of_int(abs z2)) = 0)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `~(num_of_int(abs z2) = 0) /\ p divides num_of_int(abs z2)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [DISCH_TAC THEN
        UNDISCH_TAC `&(num_of_int(abs z2)):int = abs z2` THEN
        ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
        ASM_REWRITE_TAC[INT_ABS_ZERO];
        REWRITE_TAC[num_divides] THEN ASM_REWRITE_TAC[INT_DIVIDES_RABS]];
      ASM_REWRITE_TAC[INDEX_EQ_0] THEN ASM_SMT_TAC[PRIME_1]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:int`; `b:int`; `c:int`; `p:num`; `A1:int`;
                 `A2:int`; `A3:int`; `A4:int`; `A6:int`; `r1:A`; `r2:A`;
                 `r3:A`] FREY_CURVE_INT_ROOTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (subring_generated k v) m)
        ==> (f:A->A) s = s \/ f s = ring_neg k s`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `f:A->A`]
      QBAR_INERTIA_GROUP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC lemma THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `f:A->A`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`s:A`; `2`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_INT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `w:A->real`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `r1:A`; `r2:A`; `r3:A`;
    `y0:A`; `s:A`; `index p (num_of_int(abs z2))`;
    `pt:num->(A#A)option`; `n:num`] EC_HALVING_TOWER_INERTIA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INT]; REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Frey curve at p dividing a: the roots are labelled (0, a^p/4,         *)
(* -b^p/4), the tower starts at P_0 = (0,0) and N0 = p ord_p a.              *)
(* ------------------------------------------------------------------------- *)

let FHV_COPRIME_NOT_DIVIDES_POW = prove
 (`!p (x:int) y n.
        prime p /\ coprime(x,y) /\ (&p:int) divides x
        ==> ~((&p:int) divides y pow n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `int_prime(&p)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_PRIME]; ALL_TAC] THEN
  SUBGOAL_THEN `(&p:int) divides y` ASSUME_TAC THENL
   [ASM_MESON_TAC[INT_PRIME_DIVPOW]; ALL_TAC] THEN
  SUBGOAL_THEN `(&p:int) divides &1` MP_TAC THENL
   [MATCH_MP_TAC(INTEGER_RULE
     `!x y d:int. coprime(x,y) /\ d divides x /\ d divides y
                  ==> d divides &1`) THEN
    MAP_EVERY EXISTS_TAC [`x:int`; `y:int`] THEN ASM_REWRITE_TAC[];
    SIMP_TAC[INT_DIVIDES_ONE_POS; INT_POS; INT_OF_NUM_EQ] THEN
    ASM_MESON_TAC[PRIME_1]]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag of the caller again.            *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_frey_halving_saved_interface;;
type_invention_error := mg_frey_halving_saved_tie;;
