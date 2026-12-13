(* ========================================================================= *)
(* Places over a prime of an integral model over a valuation subring of the  *)
(* constants, with no new constant. For k algebraically closed, A a          *)
(* valuation subring of k, x transcendental with l finite over k(x), B a     *)
(* subring of l integral over A[x] and q a prime of B over the maximal ideal *)
(* of A containing x - a0, there is a place w of l over k with ord_w(x - a0) *)
(* > 0 such that q is the set of b in B whose value at w lies in the maximal *)
(* ideal of A.                                                               *)
(*                                                                           *)
(* Route: S = A[x] is integrally closed                                      *)
(* (VALUATION_SUBRING_ADJOIN_INTEGRALLY_CLOSED): a monic relation over A[X]  *)
(* for f in k[X] makes X^N - f a monic factor of a monic polynomial over A   *)
(* (Kronecker, VALUATION_SUBRING_POLY_KRONECKER), so its coefficients are    *)
(* integral over A (INTEGRAL_ELEMENT_MONIC_DIVISOR), hence in A;             *)
(* INTEGRALLY_CLOSED_ALT (the homogeneous-relation form) avoids a field of   *)
(* fractions. The prime (x - a0)S (SUBRING_GENERATED_ADJOIN_PRIME) lies in q *)
(* and meets h(A) only in 0. Going down (Algebra/integral.ml's               *)
(* INTEGRAL_EXTENSION_GOING_DOWN) gives a prime q1 of B inside q over it,    *)
(* and Chevalley (VALUATION_SUBRING_DOMINATES) a valuation subring w of l    *)
(* dominating B at q1; w contains h(k) and is proper, so it is a place       *)
(* (CURVE_PLACE_FUNCTION_FIELD; CURVE_PLACE_OVER_INTEGRAL_PRIME_EXISTS,      *)
(* which needs neither the algebraic closure of k nor the image of the       *)
(* maximal ideal of A in q). The elements of w with value in A form a        *)
(* valuation subring of l containing S                                       *)
(* (CURVE_PLACE_COMPOSITE_VALUATION_SUBRING), so every b in B has a value c  *)
(* in A with b - h(c) in q1 (VALUATION_SUBRING_INTEGRAL_ELEMENT), and the    *)
(* theorem follows.                                                          *)
(*                                                                           *)
(* The valuation subring A is a set av with valuation_subring k av, its      *)
(* maximal ideal the a IN av with a = 0 or no inverse in av; the subring B   *)
(* is a set bb with bb subring_of l, an ideal of B a set of elements of bb   *)
(* (prime_ideal (subring_generated l bb) q); a nonunit of a place w is an    *)
(* element of w that is 0 or has no inverse in w. Some hypotheses are kept   *)
(* where the proof does not need them: separable_extension is not used.      *)
(*                                                                           *)
(* A further theorem, again with no new constant. For field extensions k0 -> *)
(* k -> l (h0, h), j in l transcendental over k with l finite separable over *)
(* K = k(j), b_0, ..., b_(n-1) in l independent over k[j] that span l over   *)
(* k[j] up to nonzero denominators, d a nonzero polynomial over k0 and aa a  *)
(* table over k0[X] with b_i b_i' d(j) = sum_i'' aa_ii''i'(j) b_i'', there   *)
(* is a nonzero D over k0 with D(j) x in the k[j]-span of the d(j) b_i for   *)
(* every x in l integral over k[j] (CURVE_PLACE_GRAM_DENOMINATOR_EXISTS):    *)
(* the g_i = d(j) b_i are integral over k[j] (characteristic polynomial of   *)
(* their multiplication table)                                               *)
(* and a free basis of l over K (FIELD_OF_FRACTIONS_SUBFIELD_GENERATED);     *)
(* the discriminant of their trace form is D(j) for D the determinant of     *)
(* the matrix sum_u sum_v aa_ruv aa_svu over k0[X], nonzero by               *)
(* separability, and the traces of g_m x lie in k[j] for x integral over     *)
(* k[j]. The helpers of the proof are local to it.                           *)
(* ========================================================================= *)
(* Pruned for this repository: 17 of the 18 theorems of this file are kept.  *)

needs "FLT/curvezeros.ml";;
needs "FLT/curvebcalgclosed.ml";;
needs "FLT/curvetrace.ml";;
needs "FLT/integralfinite.ml";;
needs "Algebra/integral.ml";;

(* ------------------------------------------------------------------------- *)
(* A[x] is integrally closed (Kronecker)                                     *)
(* ------------------------------------------------------------------------- *)

(* A polynomial vanishing at a transcendental element is 0.                  *)
let TRANSCENDENTAL_POLY_EXTEND_EQ_RING_0 = prove
 (`!k l (h:A->B) x p.
        transcendental_over (k,l) h x /\
        p IN ring_carrier(poly_ring k (:1)) /\
        poly_extend (k,l) h (\v. x) p = ring_0 l
        ==> p = ring_0(poly_ring k (:1))`,
  REWRITE_TAC[transcendental_over; algebraic_over] THEN MESON_TAC[]);;

(* If a - b lies in an ideal, so does the difference of the values at a and  *)
(* b of a monic relation.                                                    *)
let RING_IDEAL_SUB_MONIC_RELATION = prove
 (`!r j (a:A) b c n.
        ring_ideal r j /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        (!i. i < n ==> c i IN ring_carrier r) /\ ring_sub r a b IN j
        ==> ring_sub r
             (ring_add r (ring_pow r a n)
               (ring_sum r {i | i < n}
                 (\i. ring_mul r (c i) (ring_pow r a i))))
             (ring_add r (ring_pow r b n)
               (ring_sum r {i | i < n}
                 (\i. ring_mul r (c i) (ring_pow r b i))))
            IN j`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_ideal]) THEN
  SUBGOAL_THEN
   `!m. ring_sub r (ring_pow r a m) (ring_pow r b m) IN (j:A->bool)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[ring_pow; RING_SUB_REFL; RING_1] THEN
    MATCH_MP_TAC IN_RING_IDEAL_SUB_MUL THEN ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_SUB_ADD THEN
  ASM_SIMP_TAC[RING_POW; RING_SUM] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL; RING_POW] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC IN_RING_IDEAL_SUM THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC IN_RING_IDEAL_SUB_MUL THEN
  ASM_SIMP_TAC[RING_POW; RING_SUB_REFL]);;

(* Ring forms of MONIC_POLY_ADD_LOWER and POLY_DEG_MUL_LE.                   *)
let MONIC_RING_ADD_LOWER = prove
 (`!r p q:(1->num)->A.
        p IN ring_carrier(poly_ring r (:1)) /\
        q IN ring_carrier(poly_ring r (:1)) /\ monic r p /\
        (!d. poly_deg r p <= d ==> coeff d q = ring_0 r)
        ==> monic r (ring_add (poly_ring r (:1)) p q)`,
  REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN REWRITE_TAC[POLY_RING_CLAUSES] THEN
  MESON_TAC[MONIC_POLY_ADD_LOWER]);;

let POLY_DEG_RING_MUL_LE = prove
 (`!r p q:(1->num)->A.
        p IN ring_carrier(poly_ring r (:1)) /\
        q IN ring_carrier(poly_ring r (:1))
        ==> poly_deg r (ring_mul (poly_ring r (:1)) p q) <=
            poly_deg r p + poly_deg r q`,
  REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN REWRITE_TAC[POLY_RING_CLAUSES] THEN
  REWRITE_TAC[POLY_DEG_MUL_LE]);;

(* Kronecker: if f in k[X] satisfies a monic relation over A[X], A a         *)
(* valuation subring of k, then f has its coefficients in A. With N above    *)
(* the degrees, g = X^N - f is monic and divides the monic H = (X^N)^n + sum *)
(* c_i (X^N)^i over A, so the coefficients of g are integral over A.         *)
let VALUATION_SUBRING_POLY_KRONECKER = prove
 (`!k av (f:(1->num)->A) c n.
        valuation_subring k av /\
        f IN ring_carrier(poly_ring k (:1)) /\
        (!i. i < n
             ==> c i IN ring_carrier(poly_ring k (:1)) /\ !m. c i m IN av) /\
        ring_add (poly_ring k (:1)) (ring_pow (poly_ring k (:1)) f n)
         (ring_sum (poly_ring k (:1)) {i | i < n}
           (\i. ring_mul (poly_ring k (:1)) (c i)
                  (ring_pow (poly_ring k (:1)) f i))) =
        ring_0 (poly_ring k (:1))
        ==> !m. f m IN av`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  SUBGOAL_THEN `integral_domain(poly_ring (k:A ring) (:1))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POLY_RING; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `av:A->bool`; `(:1)`]
    SUBRING_POLY_INTO_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `ax = ring_carrier(poly_ring (k:A ring) (:1)) INTER
         {p | !m. p m IN av}` THEN
  SUBGOAL_THEN `~((n:num) = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC
     `ring_add (poly_ring k (:1)) (ring_pow (poly_ring k (:1)) f n)
       (ring_sum (poly_ring k (:1)) {i | i < n}
         (\i. ring_mul (poly_ring k (:1)) (c i)
                (ring_pow (poly_ring k (:1)) f i))) =
      ring_0 (poly_ring (k:A ring) (:1))` THEN
    ASM_REWRITE_TAC[LT; EMPTY_GSPEC; RING_SUM_CLAUSES; RING_POW_0] THEN
    SIMP_TAC[RING_ADD_RZERO; RING_1] THEN
    ASM_SMT_TAC[integral_domain];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?N. poly_deg k (f:(1->num)->A) < N /\
        !i. i < n ==> poly_deg k ((c:num->(1->num)->A) i) < N`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `IMAGE (\i. poly_deg k ((c:num->(1->num)->A) i))
                        {i:num | i < n}` num_FINITE) THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `M:num`) THEN
    EXISTS_TAC `M + poly_deg k (f:(1->num)->A) + 1` THEN
    ASM_SMT_TAC[ARITH_RULE `(x:num) <= M ==> x < M + d + 1`;
                  ARITH_RULE `(d:num) < M + d + 1`];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_var k one IN (ax:((1->num)->A)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "ax" THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM; POLY_VAR; IN_UNIV] THEN
    REWRITE_TAC[poly_var] THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SMT_TAC[subring_of];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. poly_deg k (ring_pow (poly_ring k (:1)) (poly_var k one) m) = m /\
        monic k (ring_pow (poly_ring (k:A ring) (:1)) (poly_var k one) m)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[POLY_RING_CLAUSES; POLY_DEG_VAR_POW] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONIC_POLY_POW THEN
    REWRITE_TAC[RING_POLYNOMIAL_VAR; MONIC_POLY_VAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. poly_deg k (ring_pow (poly_ring k (:1))
          (ring_pow (poly_ring k (:1)) (poly_var k one) N) i) = N * i /\
        monic k (ring_pow (poly_ring k (:1))
          (ring_pow (poly_ring (k:A ring) (:1)) (poly_var k one) N) i)`
  ASSUME_TAC THENL
   [GEN_TAC THEN SIMP_TAC[RING_POW_POW; POLY_VAR; IN_UNIV] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_deg k (ring_pow (poly_ring k (:1)) (poly_var (k:A ring) one) N) = N /\
    monic k (ring_pow (poly_ring k (:1)) (poly_var (k:A ring) one) N)`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ax ==> p IN ring_carrier(poly_ring (k:A ring) (:1)) /\
                    !m. (p:(1->num)->A) m IN av`
  ASSUME_TAC THENL
   [EXPAND_TAC "ax" THEN SIMP_TAC[IN_INTER; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < n ==> (c:num->(1->num)->A) i IN ax` ASSUME_TAC THENL
   [EXPAND_TAC "ax" THEN ASM_SIMP_TAC[IN_INTER; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow (poly_ring k (:1)) (poly_var (k:A ring) one) N IN ax`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `xn = ring_pow (poly_ring k (:1)) (poly_var (k:A ring) one) N` THEN
  SUBGOAL_THEN `(xn:(1->num)->A) IN ring_carrier(poly_ring k (:1))`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (poly_ring k (:1)) xn (f:(1->num)->A) IN
    ring_carrier(poly_ring k (:1)) /\
    monic k (ring_sub (poly_ring k (:1)) xn f)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB] THEN REWRITE_TAC[POLY_RING_CLAUSES; POLY_SUB] THEN
    MP_TAC(ISPECL [`k:A ring`; `xn:(1->num)->A`; `poly_neg k (f:(1->num)->A)`]
      MONIC_POLY_ADD_LOWER) THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL; RING_POLYNOMIAL_NEG; COEFF_POLY_NEG] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `f:(1->num)->A`; `d:num`] COEFF_ABOVE_DEG) THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[RING_NEG_0]];
    ALL_TAC] THEN
  ABBREV_TAC `g = ring_sub (poly_ring k (:1)) xn (f:(1->num)->A)` THEN
  ABBREV_TAC
   `hh = ring_add (poly_ring k (:1)) (ring_pow (poly_ring k (:1)) xn n)
          (ring_sum (poly_ring k (:1)) {i | i < n}
            (\i. ring_mul (poly_ring k (:1)) ((c:num->(1->num)->A) i)
                   (ring_pow (poly_ring k (:1)) xn i)))` THEN
  SUBGOAL_THEN `(hh:(1->num)->A) IN ax` ASSUME_TAC THENL
   [EXPAND_TAC "hh" THEN MATCH_MP_TAC IN_SUBRING_ADD THEN
    ASM_SIMP_TAC[IN_SUBRING_POW] THEN MATCH_MP_TAC IN_SUBRING_SUM THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[IN_SUBRING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `monic k (hh:(1->num)->A)` ASSUME_TAC THENL
   [EXPAND_TAC "hh" THEN MATCH_MP_TAC MONIC_RING_ADD_LOWER THEN
    ASM_SIMP_TAC[RING_SUM; RING_POW] THEN
    X_GEN_TAC `d:num` THEN DISCH_TAC THEN MATCH_MP_TAC COEFF_ABOVE_DEG THEN
    REWRITE_TAC[RING_POLYNOMIAL; RING_SUM] THEN
    MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `(N:num) * n - 1` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      SUBGOAL_THEN `~((N:num) * n = 0)` MP_TAC THENL
       [REWRITE_TAC[MULT_EQ_0] THEN ASM_ARITH_TAC; ASM_ARITH_TAC]] THEN
    MATCH_MP_TAC POLY_DEG_RING_SUM_LE THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c:num->(1->num)->A) i IN ring_carrier(poly_ring k (:1))`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_DEG_RING_MUL_LE o
      lhand o snd) THEN
    ASM_SIMP_TAC[RING_POW] THEN
    MATCH_MP_TAC(ARITH_RULE `(y:num) <= z ==> x <= y ==> x <= z`) THEN
    SUBGOAL_THEN `(N:num) * (i + 1) <= N * n` MP_TAC THENL
     [REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `poly_deg k ((c:num->(1->num)->A) i) < N` MP_TAC THENL
     [ASM_SMT_TAC[]; ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(hh:(1->num)->A) IN ring_carrier(poly_ring k (:1))`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_divides (poly_ring k (:1)) g (hh:(1->num)->A)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`;
                   `ideal_generated (poly_ring (k:A ring) (:1))
                      {g:(1->num)->A}`;
                   `xn:(1->num)->A`; `f:(1->num)->A`;
                   `c:num->(1->num)->A`; `n:num`]
      RING_IDEAL_SUB_MONIC_RELATION) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `g:(1->num)->A`]
      IDEAL_GENERATED_SING) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_SMT_TAC[]; ASM_SIMP_TAC[RING_DIVIDES_REFL]];
      ASM_SIMP_TAC[RING_SUB_RZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. coeff i (g:(1->num)->A) IN av` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated k (av:A->bool)`; `k:A ring`; `I:A->A`;
                   `g:(1->num)->A`; `hh:(1->num)->A`]
      INTEGRAL_ELEMENT_MONIC_DIVISOR) THEN
    ASM_SIMP_TAC[RING_CARRIER_POLY_SUBRING_GENERATED; MONIC_SUBRING_GENERATED;
                 I_O_ID] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION]; ALL_TAC] THEN
    DISCH_TAC THEN X_GEN_TAC `i:num` THEN
    MATCH_MP_TAC VALUATION_SUBRING_INTEGRAL_ELEMENT THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:(1->num)->A) IN ax` ASSUME_TAC THENL
   [EXPAND_TAC "ax" THEN ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `m:1->num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(m:1->num) one`) THEN
    REWRITE_TAC[COEFF] THEN MATCH_MP_TAC EQ_IMP THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[one];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:(1->num)->A) IN ax` MP_TAC THENL
   [SUBGOAL_THEN `(f:(1->num)->A) = ring_sub (poly_ring k (:1)) xn g`
    SUBST1_TAC THENL
     [EXPAND_TAC "g" THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(RING_RULE `ring_sub r x (ring_sub r x y) = (y:A)`) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[]];
    EXPAND_TAC "ax" THEN SIMP_TAC[IN_INTER; IN_ELIM_THM]]);;

(* A homogeneous relation in a generated subring is the same relation in the *)
(* ring.                                                                     *)
let SUBRING_GENERATED_HOMOGENEOUS_RELATION = prove
 (`!r s (a:A) b c n.
        a IN ring_carrier(subring_generated r s) /\
        b IN ring_carrier(subring_generated r s) /\
        (!i. i < n ==> c i IN ring_carrier(subring_generated r s))
        ==> ring_add (subring_generated r s)
             (ring_pow (subring_generated r s) a n)
             (ring_sum (subring_generated r s) {i | i < n}
               (\i. ring_mul (subring_generated r s) (c i)
                      (ring_mul (subring_generated r s)
                        (ring_pow (subring_generated r s) a i)
                        (ring_pow (subring_generated r s) b (n - i))))) =
            ring_add r (ring_pow r a n)
             (ring_sum r {i | i < n}
               (\i. ring_mul r (c i)
                      (ring_mul r (ring_pow r a i) (ring_pow r b (n - i)))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_SUM_SUBRING_GENERATED_GEN] THEN
  REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; RING_POW_SUBRING_GENERATED] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN
  EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC IN_SUBRING_MUL THEN
  ASM_SIMP_TAC[SUBRING_SUBRING_GENERATED] THEN
  MATCH_MP_TAC IN_SUBRING_MUL THEN
  ASM_SIMP_TAC[SUBRING_SUBRING_GENERATED; IN_SUBRING_POW]);;

(* The homogeneous relation at (b f, b) is b^n times the monic relation at   *)
(* f.                                                                        *)
let RING_HOMOGENIZED_MONIC_RELATION = prove
 (`!r (b:A) f c n.
        b IN ring_carrier r /\ f IN ring_carrier r /\
        (!i. i < n ==> c i IN ring_carrier r)
        ==> ring_add r (ring_pow r (ring_mul r b f) n)
             (ring_sum r {i | i < n}
               (\i. ring_mul r (c i)
                      (ring_mul r (ring_pow r (ring_mul r b f) i)
                                  (ring_pow r b (n - i))))) =
            ring_mul r (ring_pow r b n)
             (ring_add r (ring_pow r f n)
               (ring_sum r {i | i < n}
                 (\i. ring_mul r (c i) (ring_pow r f i))))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_POW] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_ADD_LDISTRIB o rand o snd) THEN
  ASM_SIMP_TAC[RING_POW; RING_SUM; RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
  ASM_SIMP_TAC[RING_POW; RING_MUL; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN
   `ring_pow r (b:A) n = ring_mul r (ring_pow r b i) (ring_pow r b (n - i))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(RING_RULE
   `ring_mul r x (ring_mul r (ring_mul r u v) w) =
    ring_mul r (ring_mul r u w) (ring_mul r x (v:A))`) THEN
  ASM_SIMP_TAC[RING_POW]);;

(* A[x] is integrally closed for x transcendental: pull a homogeneous        *)
(* relation back to k[X] (integrally closed, a PID), divide, and apply       *)
(* Kronecker.                                                                *)
let VALUATION_SUBRING_ADJOIN_INTEGRALLY_CLOSED = prove
 (`!k l (h:A->B) av x.
        field_extension (k,l) h /\ valuation_subring k av /\
        transcendental_over (k,l) h x
        ==> integrally_closed (subring_generated l (x INSERT IMAGE h av))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[transcendental_over]; ALL_TAC] THEN
  REWRITE_TAC[INTEGRALLY_CLOSED_ALT] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_SUBRING_GENERATED; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `b:B`; `c:num->B`; `n:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `x INSERT IMAGE (h:A->B) av`; `a:B`; `b:B`;
                 `c:num->B`; `n:num`] SUBRING_GENERATED_HOMOGENEOUS_RELATION)
                     THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
  REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `av:A->bool`; `x:B`]
    SUBRING_GENERATED_ADJOIN_POLY_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `ev = poly_extend (k,l) (h:A->B) (\v:1. x)` THEN
  SUBGOAL_THEN `ring_homomorphism (poly_ring k (:1),l) (ev:((1->num)->A)->B)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ev" THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `(a:B) IN
    ring_carrier (subring_generated l (x INSERT IMAGE (h:A->B) av))` THEN
  ASM_REWRITE_TAC[IN_IMAGE; IN_INTER; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `pa:(1->num)->A`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC
   `(b:B) IN
    ring_carrier (subring_generated l (x INSERT IMAGE (h:A->B) av))` THEN
  ASM_REWRITE_TAC[IN_IMAGE; IN_INTER; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `pb:(1->num)->A`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `?pc. !i. pc i IN ring_carrier(poly_ring k (:1)) /\
             (!m. (pc:num->(1->num)->A) i m IN av) /\
             (i < n ==> (c:num->B) i = ev (pc i))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `i:num` THEN
    ASM_CASES_TAC `(i:num) < n` THEN ASM_REWRITE_TAC[] THENL
     [UNDISCH_TAC
       `!i. i < n ==> (c:num->B) i IN
                      ring_carrier (subring_generated l
                                     (x INSERT IMAGE (h:A->B) av))` THEN
      DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
      ASM_REWRITE_TAC[IN_IMAGE; IN_INTER; IN_ELIM_THM] THEN MESON_TAC[];
      EXISTS_TAC `ring_0(poly_ring (k:A ring) (:1))` THEN
      REWRITE_TAC[RING_0; POLY_RING_CLAUSES; poly_0; poly_const] THEN
      GEN_TAC THEN COND_CASES_TAC THEN ASM_SMT_TAC[subring_of]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add (poly_ring k (:1)) (ring_pow (poly_ring k (:1)) pa n)
     (ring_sum (poly_ring k (:1)) {i | i < n}
       (\i. ring_mul (poly_ring k (:1)) ((pc:num->(1->num)->A) i)
              (ring_mul (poly_ring k (:1)) (ring_pow (poly_ring k (:1)) pa i)
                 (ring_pow (poly_ring k (:1)) pb (n - i))))) =
    ring_0 (poly_ring k (:1))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TRANSCENDENTAL_POLY_EXTEND_EQ_RING_0 THEN
    MAP_EVERY EXISTS_TAC [`l:B ring`; `h:A->B`; `x:B`] THEN
    ASM_SIMP_TAC[RING_ADD; RING_POW; RING_SUM] THEN
    FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
      check (fun th -> is_eq(concl th) &&
                       rhs(concl th) = `ring_0 (l:B ring)`)) THEN
    (let th = ASSUME
      `ring_homomorphism (poly_ring k (:1),l) (ev:((1->num)->A)->B)` in
     ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                  MATCH_MP RING_HOMOMORPHISM_POW th; RING_SUM; RING_POW] THEN
     AP_TERM_TAC THEN
     W(MP_TAC o PART_MATCH (lhand o rand) (MATCH_MP RING_HOMOMORPHISM_SUM th) o
       lhand o snd) THEN
     ANTS_TAC THENL
      [ASM_SIMP_TAC[RING_MUL; RING_POW; FINITE_NUMSEG_LT; IN_ELIM_THM];
       DISCH_THEN SUBST1_TAC] THEN
     MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
     REWRITE_TAC[IN_ELIM_THM; o_THM] THEN DISCH_TAC THEN
     ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                  MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW; RING_MUL]);
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT2 SUBRING_GENERATED]) THEN
  SUBGOAL_THEN `integral_domain (poly_ring (k:A ring) (:1))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POLY_RING; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(pb = ring_0(poly_ring (k:A ring) (:1)))` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
  MP_TAC(ISPEC `poly_ring (k:A ring) (:1)` INTEGRALLY_CLOSED_ALT) THEN
  ASM_SIMP_TAC[PID_IMP_INTEGRALLY_CLOSED; PID_POLY_RING] THEN
  DISCH_THEN(MP_TAC o SPECL [`pa:(1->num)->A`; `pb:(1->num)->A`;
                             `pc:num->(1->num)->A`; `n:num`]) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `fq:(1->num)->A` STRIP_ASSUME_TAC o
             CONJUNCT2 o CONJUNCT2) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
     lhs(concl th) = `pa:(1->num)->A`)) THEN
  SUBGOAL_THEN
   `ring_add (poly_ring k (:1)) (ring_pow (poly_ring k (:1)) fq n)
     (ring_sum (poly_ring k (:1)) {i | i < n}
       (\i. ring_mul (poly_ring k (:1)) ((pc:num->(1->num)->A) i)
              (ring_pow (poly_ring k (:1)) fq i))) =
    ring_0 (poly_ring k (:1))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `pb:(1->num)->A`;
                   `fq:(1->num)->A`; `pc:num->(1->num)->A`; `n:num`]
      RING_HOMOGENIZED_MONIC_RELATION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0; RING_POW;
                 RING_ADD; RING_SUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `av:A->bool`; `fq:(1->num)->A`;
                 `pc:num->(1->num)->A`; `n:num`]
                     VALUATION_SUBRING_POLY_KRONECKER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[ring_divides] THEN
  ASM_REWRITE_TAC[IN_IMAGE; IN_INTER; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `pb:(1->num)->A` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `ring_mul (poly_ring k (:1)) pb (fq:(1->num)->A)` THEN
    ASM_REWRITE_TAC[];
    EXISTS_TAC `(ev:((1->num)->A)->B) fq` THEN CONJ_TAC THENL
     [EXISTS_TAC `fq:(1->num)->A` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[CONJUNCT2 SUBRING_GENERATED;
        MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
         `ring_homomorphism (poly_ring k (:1),l) (ev:((1->num)->A)->B)`)]]]);;

(* ------------------------------------------------------------------------- *)
(* The prime (x - a0)A[x]                                                    *)
(* ------------------------------------------------------------------------- *)

(* Every element of A[x] is h(a) + (x - h(a0)) t with a in A and t in A[x].  *)
let SUBRING_GENERATED_ADJOIN_DECOMPOSE = prove
 (`!k l (h:A->B) av x a0.
        ring_homomorphism(k,l) h /\ av subring_of k /\ x IN ring_carrier l /\
        a0 IN av
        ==> !s. s IN ring_carrier(subring_generated l (x INSERT IMAGE h av))
                ==> ?a t. a IN av /\
                          t IN ring_carrier
                                (subring_generated l (x INSERT IMAGE h av)) /\
                          s = ring_add l (h a)
                                (ring_mul l (ring_sub l x (h a0)) t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `ss = ring_carrier(subring_generated l (x INSERT IMAGE (h:A->B) av))` THEN
  SUBGOAL_THEN `ss subring_of (l:B ring)` ASSUME_TAC THENL
   [EXPAND_TAC "ss" THEN REWRITE_TAC[SUBRING_SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN av ==> a IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN av ==> (h:A->B) a IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN av ==> (h:A->B) a IN ss` ASSUME_TAC THENL
   [EXPAND_TAC "ss" THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[IN_INSERT; FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN ss` ASSUME_TAC THENL
   [EXPAND_TAC "ss" THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    ASM_REWRITE_TAC[IN_INSERT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN ss ==> y IN ring_carrier (l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub l x ((h:A->B) a0) IN ss` ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub l x ((h:A->B) a0) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN av
        ==> ring_neg k a IN av /\ (h:A->B)(ring_neg k a) = ring_neg l (h a)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[IN_SUBRING_NEG] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN av /\ b IN av
          ==> ring_add k a b IN av /\ ring_mul k a b IN av /\
              (h:A->B)(ring_add k a b) = ring_add l (h a) (h b) /\
              h(ring_mul k a b) = ring_mul l (h a) (h b)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL];
    ALL_TAC] THEN
  EXPAND_TAC "ss" THEN MATCH_MP_TAC SUBRING_GENERATED_INDUCT THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN X_GEN_TAC `s:B` THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
      (X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) o
      CONJUNCT2) THENL
     [MAP_EVERY EXISTS_TAC [`a0:A`; `ring_1 l:B`] THEN
      ASM_SIMP_TAC[IN_SUBRING_1] THEN
      MATCH_MP_TAC(RING_RULE
       `(x:B) = ring_add r y (ring_mul r (ring_sub r x y) (ring_1 r))`) THEN
      ASM_SIMP_TAC[];
      MAP_EVERY EXISTS_TAC [`a:A`; `ring_0 l:B`] THEN
      ASM_SIMP_TAC[IN_SUBRING_0] THEN
      MATCH_MP_TAC(RING_RULE
       `(y:B) = ring_add r y (ring_mul r d (ring_0 r))`) THEN
      ASM_SIMP_TAC[]];
    MAP_EVERY EXISTS_TAC [`ring_0 k:A`; `ring_0 l:B`] THEN
    ASM_SIMP_TAC[IN_SUBRING_0] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
    MATCH_MP_TAC(RING_RULE
     `ring_0 r = ring_add r (ring_0 r) (ring_mul r (d:B) (ring_0 r))`) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY EXISTS_TAC [`ring_1 k:A`; `ring_0 l:B`] THEN
    ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    MATCH_MP_TAC(RING_RULE
     `ring_1 r = ring_add r (ring_1 r) (ring_mul r (d:B) (ring_0 r))`) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `s:B` THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `t:B`
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC [`ring_neg k a:A`; `ring_neg l t:B`] THEN
    ASM_SIMP_TAC[IN_SUBRING_NEG] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_neg r (ring_add r (p:B) (ring_mul r d t)) =
      ring_add r (ring_neg r p) (ring_mul r d (ring_neg r t))`) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`s:B`; `y:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `t:B`
       (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))
     (X_CHOOSE_THEN `a':A` (X_CHOOSE_THEN `t':B`
       (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))) THEN
    MAP_EVERY EXISTS_TAC [`ring_add k a a':A`; `ring_add l t t':B`] THEN
    ASM_SIMP_TAC[IN_SUBRING_ADD] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_add r (ring_add r (p:B) (ring_mul r d t))
                 (ring_add r q (ring_mul r d u)) =
      ring_add r (ring_add r p q) (ring_mul r d (ring_add r t u))`) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`s:B`; `y:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `t:B`
       (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))
     (X_CHOOSE_THEN `a':A` (X_CHOOSE_THEN `t':B`
       (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul k a a':A`;
      `ring_add l (ring_add l (ring_mul l ((h:A->B) a) t')
                              (ring_mul l (h a') t))
                  (ring_mul l (ring_mul l (ring_sub l x (h a0)) t) t')`] THEN
    SUBGOAL_THEN
     `ring_mul l ((h:A->B) a) t' IN ss /\ ring_mul l (h a') t IN ss /\
      ring_mul l (ring_mul l (ring_sub l x (h a0)) t) t' IN ss`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[IN_SUBRING_ADD] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul r (ring_add r (p:B) (ring_mul r d t))
                 (ring_add r q (ring_mul r d u)) =
      ring_add r (ring_mul r p q)
       (ring_mul r d (ring_add r (ring_add r (ring_mul r p u)
                                             (ring_mul r q t))
                                 (ring_mul r (ring_mul r d t) u)))`) THEN
    ASM_SIMP_TAC[]]);;

(* Evaluation at a transcendental element is injective.                      *)
let TRANSCENDENTAL_POLY_EXTEND_INJ = prove
 (`!k l (h:A->B) x p q.
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        p IN ring_carrier(poly_ring k (:1)) /\
        q IN ring_carrier(poly_ring k (:1)) /\
        poly_extend (k,l) h (\v. x) p = poly_extend (k,l) h (\v. x) q
        ==> p = q`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[transcendental_over]; ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `p:(1->num)->A`;
                 `q:(1->num)->A`] RING_SUB_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC TRANSCENDENTAL_POLY_EXTEND_EQ_RING_0 THEN
  MAP_EVERY EXISTS_TAC [`l:B ring`; `h:A->B`; `x:B`] THEN
  ASM_SIMP_TAC[RING_SUB] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `(:1)`; `h:A->B`; `\v:1. (x:B)`]
    RING_HOMOMORPHISM_POLY_EXTEND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
  ASM_SIMP_TAC[RING_SUB_REFL; POLY_EXTEND]);;

(* A constant h(a) in (x - h(a0))A[x] is 0 (evaluate at a0).                 *)
let SUBRING_GENERATED_ADJOIN_CONST_MULTIPLE = prove
 (`!k l (h:A->B) av x a0 a t.
        field_extension (k,l) h /\ av subring_of k /\
        transcendental_over (k,l) h x /\ a0 IN av /\ a IN av /\
        t IN ring_carrier(subring_generated l (x INSERT IMAGE h av)) /\
        h a = ring_mul l (ring_sub l x (h a0)) t
        ==> a = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[transcendental_over]; ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN av ==> c IN ring_carrier (k:A ring)` ASSUME_TAC
  THENL [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  UNDISCH_TAC
   `(t:B) IN
    ring_carrier(subring_generated l (x INSERT IMAGE (h:A->B) av))` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `av:A->bool`; `x:B`]
    SUBRING_GENERATED_ADJOIN_POLY_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[IN_IMAGE; IN_INTER; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `pt:(1->num)->A`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `(:1)`; `h:A->B`; `\v:1. (x:B)`]
    RING_HOMOMORPHISM_POLY_EXTEND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `poly_const k (a:A) =
    ring_mul (poly_ring k (:1))
     (ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k a0)) pt`
  MP_TAC THENL
   [MATCH_MP_TAC TRANSCENDENTAL_POLY_EXTEND_INJ THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`] THEN
    ASM_SIMP_TAC[POLY_CONST; RING_MUL; RING_SUB; POLY_VAR; IN_UNIV] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                   MATCH_MP RING_HOMOMORPHISM_SUB th;
                   POLY_CONST; POLY_VAR; IN_UNIV; RING_SUB]) THEN
    ASM_SIMP_TAC[POLY_EXTEND_CONST; POLY_EXTEND_VAR];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `poly_extend (k,k) (I:A->A) (\v:1. a0)`) THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `(:1)`; `I:A->A`; `\v:1. (a0:A)`]
    RING_HOMOMORPHISM_POLY_EXTEND) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_I] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                 MATCH_MP RING_HOMOMORPHISM_SUB th;
                 POLY_CONST; POLY_VAR; IN_UNIV; RING_SUB]) THEN
  ASM_SIMP_TAC[POLY_EXTEND_CONST; POLY_EXTEND_VAR; RING_HOMOMORPHISM_I;
               I_THM; RING_SUB_REFL; RING_MUL_LZERO; POLY_EXTEND]);;

(* (x - h(a0))A[x] is a prime ideal of A[x].                                 *)
let SUBRING_GENERATED_ADJOIN_PRIME = prove
 (`!k l (h:A->B) av x a0.
        field_extension (k,l) h /\ av subring_of k /\
        transcendental_over (k,l) h x /\ a0 IN av
        ==> prime_ideal (subring_generated l (x INSERT IMAGE h av))
             (IMAGE (\t. ring_mul l (ring_sub l x (h a0)) t)
                    (ring_carrier
                      (subring_generated l (x INSERT IMAGE h av))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[transcendental_over]; ALL_TAC] THEN
  ABBREV_TAC
   `ss = ring_carrier(subring_generated l (x INSERT IMAGE (h:A->B) av))` THEN
  SUBGOAL_THEN `ss subring_of (l:B ring)` ASSUME_TAC THENL
   [EXPAND_TAC "ss" THEN REWRITE_TAC[SUBRING_SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN av ==> a IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN av ==> (h:A->B) a IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN av ==> (h:A->B) a IN ss` ASSUME_TAC THENL
   [EXPAND_TAC "ss" THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[IN_INSERT; FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN ss` ASSUME_TAC THENL
   [EXPAND_TAC "ss" THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    ASM_REWRITE_TAC[IN_INSERT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN ss ==> y IN ring_carrier (l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub l x ((h:A->B) a0) IN ss` ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub l x ((h:A->B) a0) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[prime_ideal; proper_ideal; ring_ideal; PSUBSET] THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
  SUBGOAL_THEN
   `IMAGE (\t. ring_mul l (ring_sub l x ((h:A->B) a0)) t) ss SUBSET ss`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[IN_SUBRING_MUL];
    ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[IN_IMAGE; FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `ring_0 l:B` THEN ASM_SIMP_TAC[IN_SUBRING_0; RING_MUL_RZERO];
    X_GEN_TAC `t:B` THEN DISCH_TAC THEN EXISTS_TAC `ring_neg l t:B` THEN
    ASM_SIMP_TAC[IN_SUBRING_NEG; RING_MUL_RNEG];
    X_GEN_TAC `u:B` THEN
    DISCH_THEN(X_CHOOSE_THEN `t:B`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    X_GEN_TAC `v:B` THEN
    DISCH_THEN(X_CHOOSE_THEN `t':B`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    EXISTS_TAC `ring_add l t t':B` THEN
    ASM_SIMP_TAC[IN_SUBRING_ADD; RING_ADD_LDISTRIB];
    X_GEN_TAC `u:B` THEN DISCH_TAC THEN X_GEN_TAC `v:B` THEN
    DISCH_THEN(X_CHOOSE_THEN `t:B`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    EXISTS_TAC `ring_mul l u t:B` THEN ASM_SIMP_TAC[IN_SUBRING_MUL] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul r u (ring_mul r d t) = ring_mul r d (ring_mul r u (t:B))`) THEN
    ASM_SIMP_TAC[];
    DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_1 l IN IMAGE (\t. ring_mul l (ring_sub l x ((h:A->B) a0)) t) ss`
    MP_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_1]; ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_1 k = ring_0 (k:A ring)` MP_TAC THENL
     [MATCH_MP_TAC SUBRING_GENERATED_ADJOIN_CONST_MULTIPLE THEN
      MAP_EVERY EXISTS_TAC [`l:B ring`; `h:A->B`; `av:A->bool`; `x:B`;
                            `a0:A`; `t:B`] THEN
      ASM_SIMP_TAC[IN_SUBRING_1] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[FIELD_NONTRIVIAL]];
    X_GEN_TAC `u:B` THEN DISCH_TAC THEN X_GEN_TAC `v:B` THEN DISCH_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `av:A->bool`; `x:B`;
                   `a0:A`] SUBRING_GENERATED_ADJOIN_DECOMPOSE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `v:B` th) THEN MP_TAC(SPEC `u:B` th)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `t1:B`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))))
    THEN
    DISCH_THEN(X_CHOOSE_THEN `a':A` (X_CHOOSE_THEN `t2:B`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))))
    THEN
    SUBGOAL_THEN
     `ring_mul l ((h:A->B) a) t2 IN ss /\ ring_mul l (h a') t1 IN ss /\
      ring_mul l (ring_mul l (ring_sub l x (h a0)) t1) t2 IN ss`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add l (ring_add l (ring_mul l ((h:A->B) a) t2)
                             (ring_mul l (h a') t1))
                 (ring_mul l (ring_mul l (ring_sub l x (h a0)) t1) t2) IN ss`
    ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_ADD]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul k a (a':A) = ring_0 k` MP_TAC THENL
     [MATCH_MP_TAC SUBRING_GENERATED_ADJOIN_CONST_MULTIPLE THEN
      MAP_EVERY EXISTS_TAC [`l:B ring`; `h:A->B`; `av:A->bool`; `x:B`;
                            `a0:A`] THEN
      EXISTS_TAC
       `ring_sub l t
         (ring_add l (ring_add l (ring_mul l ((h:A->B) a) t2)
                                 (ring_mul l (h a') t1))
                     (ring_mul l (ring_mul l (ring_sub l x (h a0)) t1) t2))`
      THEN ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_SUB] THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
      UNDISCH_TAC
       `ring_mul l (ring_add l ((h:A->B) a)
                     (ring_mul l (ring_sub l x (h a0)) t1))
                   (ring_add l (h a') (ring_mul l (ring_sub l x (h a0)) t2)) =
        ring_mul l (ring_sub l x (h a0)) t` THEN
      MATCH_MP_TAC(RING_RULE
       `ring_mul r (ring_add r p (ring_mul r d t1))
                   (ring_add r q (ring_mul r d t2)) = ring_mul r d (t:B)
        ==> ring_mul r p q =
            ring_mul r d (ring_sub r t
             (ring_add r (ring_add r (ring_mul r p t2) (ring_mul r q t1))
                         (ring_mul r (ring_mul r d t1) t2)))`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
    ASM_SIMP_TAC[RING_ADD_LZERO; RING_MUL] THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Values at a place of degree 1 lie in A                                    *)
(* ------------------------------------------------------------------------- *)

(* A constant in the maximal ideal of a place is 0.                          *)
let CURVE_PLACE_CONST_IN_MAXIMAL_IDEAL = prove
 (`!k l (h:A->B) w c.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        c IN ring_carrier k /\
        h c IN {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}
        ==> c = ring_0 k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  ASM_CASES_TAC `c = ring_0 (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c:A`]
    RING_MONOMORPHISM_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] FIELD_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_INV]);;

(* At a place of degree 1, the elements whose value lies in A form a         *)
(* valuation subring of l (the composite of w and A).                        *)
let CURVE_PLACE_COMPOSITE_VALUATION_SUBRING = prove
 (`!k l (h:A->B) av w.
        field_extension (k,l) h /\ valuation_subring k av /\
        curve_place (k,l) h w /\ curve_place_degree (k,l) h w = 1
        ==> valuation_subring l
             {y | y IN w /\
                  ?c. c IN av /\
                      ring_sub l y (h c) IN
                      {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring] o
    check (fun th -> rand(concl th) = `av:A->bool`)) THEN
  SUBGOAL_THEN `!a. a IN av ==> a IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN av ==> (h:A->B) a IN w` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_PLACE_CONST_IN_MAXIMAL_IDEAL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP (MESON[]
   `(!c. c IN ring_carrier k /\ P c ==> c = ring_0 (k:A ring))
    ==> (!c. c IN ring_carrier k /\ ~(c = ring_0 k) ==> ~P c)`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_EVAL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
   `{z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}:B->bool`]
    CURVE_PLACE_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `m = {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}:B->bool` THEN
  DISCH_THEN(MP_TAC o SPEC `m:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[valuation_subring] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[subring_of; SUBSET; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[SUBSET];
      ASM_REWRITE_TAC[];
      EXISTS_TAC `ring_0 k:A` THEN
      ASM_SIMP_TAC[IN_SUBRING_0] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
      ASM_SIMP_TAC[RING_SUB_REFL; RING_0];
      ASM_REWRITE_TAC[];
      EXISTS_TAC `ring_1 k:A` THEN
      ASM_SIMP_TAC[IN_SUBRING_1] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
      ASM_SIMP_TAC[RING_SUB_REFL; RING_1];
      X_GEN_TAC `y:B` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)) THEN
      ASM_SIMP_TAC[IN_SUBRING_NEG] THEN EXISTS_TAC `ring_neg k c:A` THEN
      ASM_SIMP_TAC[IN_SUBRING_NEG] THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG th]) THEN
      SUBGOAL_THEN `(y:B) IN ring_carrier l /\ (h:A->B) c IN ring_carrier l`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_RULE
       `ring_sub r (ring_neg r y) (ring_neg r p) =
        ring_sub r (ring_0 r) (ring_sub r y (p:B))`];
      MAP_EVERY X_GEN_TAC [`y:B`; `y':B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `c':A` STRIP_ASSUME_TAC)))
      THEN ASM_SIMP_TAC[IN_SUBRING_ADD] THEN
      EXISTS_TAC `ring_add k c c':A` THEN
      ASM_SIMP_TAC[IN_SUBRING_ADD] THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th]) THEN
      SUBGOAL_THEN
       `(y:B) IN ring_carrier l /\ (h:A->B) c IN ring_carrier l /\
        (y':B) IN ring_carrier l /\ (h:A->B) c' IN ring_carrier l`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_RULE
       `ring_sub r (ring_add r y y') (ring_add r p p') =
        ring_add r (ring_sub r y p) (ring_sub r y' (p':B))`];
      MAP_EVERY X_GEN_TAC [`y:B`; `y':B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `c':A` STRIP_ASSUME_TAC)))
      THEN ASM_SIMP_TAC[IN_SUBRING_MUL] THEN
      EXISTS_TAC `ring_mul k c c':A` THEN
      ASM_SIMP_TAC[IN_SUBRING_MUL] THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
      SUBGOAL_THEN
       `(y:B) IN ring_carrier l /\ (h:A->B) c IN ring_carrier l /\
        (y':B) IN ring_carrier l /\ (h:A->B) c' IN ring_carrier l`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_RULE
       `ring_sub r (ring_mul r y y') (ring_mul r p p') =
        ring_add r (ring_mul r (ring_sub r y p) y')
                   (ring_mul r p (ring_sub r y' (p':B)))`] THEN
      SUBGOAL_THEN
       `ring_mul l (ring_sub l y ((h:A->B) c)) y' IN m /\
        ring_mul l (h c) (ring_sub l y' (h c')) IN m`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  X_GEN_TAC `y:B` THEN STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_CASES_TAC `(y:B) IN w` THENL
   [ALL_TAC;
    DISJ2_TAC THEN
    SUBGOAL_THEN `ring_inv l (y:B) IN m` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `ring_0 k:A` THEN ASM_SIMP_TAC[IN_SUBRING_0] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
    ASM_SIMP_TAC[RING_SUB_RZERO; RING_INV]] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:B` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "ring_carrier"))
        (concl th) &&
    is_exists(rand(snd(dest_forall(concl th)))))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier l /\ (h:A->B) c IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  ASM_CASES_TAC `(c:A) IN av` THENL
   [DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `c:A` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_sub l y ((h:A->B) c) = ring_sub l (ring_0 l) (ring_sub l (h c) y)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub r y p = ring_sub r (ring_0 r) (ring_sub r p (y:B))`) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    DISJ2_TAC] THEN
  SUBGOAL_THEN `~(c = ring_0 (k:A ring))` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_SUBRING_0]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k (c:A) IN av` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) (ring_inv k c) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~((y:B) IN m)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(h:A->B) c IN m` MP_TAC THENL
     [SUBGOAL_THEN `(h:A->B) c = ring_add l (ring_sub l (h c) y) y`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE `p = ring_add r (ring_sub r p y) (y:B)`) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv l (y:B) IN w` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `ring_inv k c:A` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_mul l y (ring_inv l y) = ring_1 l /\
    ring_mul l ((h:A->B) c) (h (ring_inv k c)) = ring_1 l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_MUL_RINV] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_1 th)]) THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th);
                                        RING_INV; FIELD_MUL_RINV]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l (ring_inv l y) ((h:A->B) (ring_inv k c)) =
    ring_mul l (ring_mul l (ring_inv l y) (h (ring_inv k c)))
               (ring_sub l (h c) y)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `ring_mul r y u = ring_1 r /\ ring_mul r p q = ring_1 r
      ==> ring_sub r u q =
          ring_mul r (ring_mul r u q) (ring_sub r p (y:B))`)) THEN
    ASM_SIMP_TAC[RING_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul l (ring_inv l y) ((h:A->B) (ring_inv k c)) IN w`
  ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_MUL]; ASM_SIMP_TAC[]]);;

(* If x - h(a0) is in the maximal ideal, every element integral over A[x]    *)
(* has a value in A.                                                         *)
let CURVE_PLACE_INTEGRAL_VALUE_IN_SUBRING = prove
 (`!k l (h:A->B) av x a0 w b.
        field_extension (k,l) h /\ valuation_subring k av /\
        curve_place (k,l) h w /\ curve_place_degree (k,l) h w = 1 /\
        x IN ring_carrier l /\ a0 IN av /\
        ring_sub l x (h a0) IN
        {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} /\
        integral_element (subring_generated l (x INSERT IMAGE h av),l) I b
        ==> ?c. c IN av /\
                ring_sub l b (h c) IN
                {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `av:A->bool`; `w:B->bool`]
    CURVE_PLACE_COMPOSITE_VALUATION_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
   `{z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}:B->bool`]
    CURVE_PLACE_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `m = {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}:B->bool` THEN
  ABBREV_TAC
   `vv = {y | y IN w /\ ?c. c IN av /\ ring_sub l y ((h:A->B) c) IN m}` THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring] o
    check (fun th -> rand(concl th) = `av:A->bool`)) THEN
  SUBGOAL_THEN `!a. a IN av ==> a IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(vv:B->bool) subring_of l` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `x INSERT IMAGE (h:A->B) av SUBSET vv` ASSUME_TAC THENL
   [EXPAND_TAC "vv" THEN
    REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [CONJ_TAC THENL
       [SUBGOAL_THEN `x = ring_add l (ring_sub l x ((h:A->B) a0)) (h a0)`
        SUBST1_TAC THENL
         [MATCH_MP_TAC(RING_RULE `x = ring_add r (ring_sub r x y) (y:B)`) THEN
          ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER] THEN
          ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
          MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_SIMP_TAC[] THEN ASM SET_TAC[]];
        EXISTS_TAC `a0:A` THEN ASM_REWRITE_TAC[]];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      EXISTS_TAC `a:A` THEN ASM_SIMP_TAC[RING_SUB_REFL] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_SUB_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(b:B) IN vv` MP_TAC THENL
   [MATCH_MP_TAC(ISPEC `l:B ring` VALUATION_SUBRING_INTEGRAL_ELEMENT) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL
     [`subring_generated l (x INSERT IMAGE (h:A->B) av)`; `l:B ring`;
      `I:B->B`] INTEGRAL_ELEMENT_OVER_SUBRING) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN CONJ_TAC THENL
     [REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION];
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                   SUBRING_GENERATED_MINIMAL]];
    EXPAND_TAC "vv" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Going down and Chevalley: a place over the prime                          *)
(* ------------------------------------------------------------------------- *)

(* Going down from q to a prime q1 of B over (x - h(a0))A[x], then a         *)
(* valuation subring dominating B at q1: it contains h(k) (q1 meets h(A)     *)
(* only in 0) and is proper, so it is a place.                               *)
let CURVE_PLACE_OVER_INTEGRAL_PRIME_EXISTS = prove
 (`!k l (h:A->B) av x bb q a0.
        field_extension (k,l) h /\ valuation_subring k av /\
        transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        bb subring_of l /\
        (!a. a IN av ==> h a IN bb) /\ x IN bb /\
        (!b. b IN bb
             ==> integral_element
                  (subring_generated l (x INSERT IMAGE h av),l) I b) /\
        prime_ideal (subring_generated l bb) q /\
        a0 IN av /\ ring_sub l x (h a0) IN q
        ==> ?w. curve_place (k,l) h w /\
                ring_sub l x (h a0) IN
                {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} /\
                !b. b IN bb /\
                    b IN {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}
                    ==> b IN q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[transcendental_over]; ALL_TAC] THEN
  SUBGOAL_THEN `(av:A->bool) subring_of k` ASSUME_TAC THENL
   [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated l bb) = (bb:B->bool)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC]
  THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `av:A->bool`; `x:B`]
    VALUATION_SUBRING_ADJOIN_INTEGRALLY_CLOSED) THEN ASM_REWRITE_TAC[] THEN
        DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `av:A->bool`; `x:B`;
                 `a0:A`] SUBRING_GENERATED_ADJOIN_PRIME) THEN ASM_REWRITE_TAC[]
                     THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated l (x INSERT IMAGE (h:A->B) av)) SUBSET bb`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN av ==> a IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN av ==> (h:A->B) a IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l x ((h:A->B) a0) IN
    ring_carrier(subring_generated l (x INSERT IMAGE h av))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_SUB THEN
    REWRITE_TAC[SUBRING_SUBRING_GENERATED] THEN
    CONJ_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[IN_INSERT; FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (subring_generated l (x INSERT IMAGE (h:A->B) av),
                       subring_generated l bb) (I:B->B)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN; IMAGE_I] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated l (x INSERT IMAGE (h:A->B) av)`;
    `subring_generated l (bb:B->bool)`; `I:B->B`; `q:B->bool`;
    `IMAGE (\t. ring_mul l (ring_sub l x ((h:A->B) a0)) t)
       (ring_carrier(subring_generated l (x INSERT IMAGE h av)))`]
   INTEGRAL_EXTENSION_GOING_DOWN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[integral_extension] THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`subring_generated l (x INSERT IMAGE (h:A->B) av)`;
                     `l:B ring`; `I:B->B`; `bb:B->bool`; `y:B`]
        INTEGRAL_ELEMENT_SUBRING_GENERATED) THEN
      ASM_SIMP_TAC[IMAGE_I] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION];
      ASM_REWRITE_TAC[ring_monomorphism; I_THM] THEN MESON_TAC[];
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_SUBRING_GENERATED;
                   FIELD_IMP_INTEGRAL_DOMAIN];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; I_THM] THEN
      X_GEN_TAC `t:B` THEN DISCH_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBRING_MUL THEN
        ASM_REWRITE_TAC[SUBRING_SUBRING_GENERATED];
        MP_TAC(ISPECL [`subring_generated l (bb:B->bool)`; `q:B->bool`;
                       `ring_sub l x ((h:A->B) a0)`; `t:B`]
          IN_RING_IDEAL_RMUL) THEN
        ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; CONJUNCT2 SUBRING_GENERATED] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[]]];
    DISCH_THEN(X_CHOOSE_THEN `q':B->bool` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`l:B ring`; `bb:B->bool`; `q':B->bool`]
    VALUATION_SUBRING_DOMINATES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B->bool` (X_CHOOSE_THEN `m:B->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
  REWRITE_TAC[EXTENSION; IN_INTER] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!y:B. y IN bb /\ y IN m ==> y IN q'` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!y:B. y IN q' ==> y IN m` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_forall(concl th) &&
    is_iff(snd(dest_forall(concl th))))) THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `ring_sub l x ((h:A->B) a0) IN q'` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_sub l x ((h:A->B) a0) IN
      IMAGE (\t. ring_mul l (ring_sub l x (h a0)) t)
       (ring_carrier(subring_generated l (x INSERT IMAGE h av)))`
    MP_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_1 l:B` THEN
      ASM_SIMP_TAC[RING_MUL_RID; RING_SUB; IN_SUBRING_1;
                   SUBRING_SUBRING_GENERATED];
      FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
        is_eq(concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) = "I"))
            (lhs(concl th))))
      THEN REWRITE_TAC[IN_ELIM_THM; I_THM] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub l x ((h:A->B) a0) IN m` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_sub l x ((h:A->B) a0) = ring_0 l)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0] THEN
    MATCH_MP_TAC TRANSCENDENTAL_OVER_NE_IMAGE THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN av /\ ~(a = ring_0 k) ==> ~((h:A->B) a IN q')`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A` THEN STRIP_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(h:A->B) a IN
      IMAGE (\t. ring_mul l (ring_sub l x (h a0)) t)
       (ring_carrier(subring_generated l (x INSERT IMAGE h av)))`
    MP_TAC THENL
     [FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
        is_eq(concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) = "I"))
            (lhs(concl th)))) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; I_THM] THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
      ASM_SIMP_TAC[IN_INSERT; FUN_IN_IMAGE];
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC) THEN
      UNDISCH_TAC `~(a = ring_0 (k:A ring))` THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC SUBRING_GENERATED_ADJOIN_CONST_MULTIPLE THEN
      MAP_EVERY EXISTS_TAC [`l:B ring`; `h:A->B`; `av:A->bool`; `x:B`;
                            `a0:A`; `t:B`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN ring_carrier k ==> (h:A->B) c IN w` ASSUME_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN ASM_CASES_TAC `(c:A) IN av` THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(c = ring_0 (k:A ring))` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_SUBRING_0]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv k (c:A) IN av` ASSUME_TAC THENL
     [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_inv k (c:A) = ring_0 k)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_INV_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->B) (ring_inv k c) IN bb` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~((h:A->B) (ring_inv k c) IN m)` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->B) (ring_inv k c) IN w` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->B) c = ring_inv l (h (ring_inv k c))` SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] FIELD_HOMOMORPHISM_INV)
      THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th; RING_INV]) THEN
      AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_INV_INV THEN ASM_SIMP_TAC[FIELD_UNIT];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(w = ring_carrier (l:B ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `ring_inv l (ring_sub l x ((h:A->B) a0)) IN w` MP_TAC THENL
     [ASM_SIMP_TAC[RING_INV; RING_SUB]; ALL_TAC] THEN
    UNDISCH_TAC `ring_sub l x ((h:A->B) a0) IN m` THEN
    FIRST_X_ASSUM((fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) o
      check (fun th -> is_eq(concl th) && rhs(concl th) = `m:B->bool`)) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
    CURVE_PLACE_FUNCTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  EXISTS_TAC `w:B->bool` THEN
  FIRST_X_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `m:B->bool`)) THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Places over a prime of an integral model                                  *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_OVER_VALUATION_SUBRING_PRIME = prove
 (`!k l (h:A->B) av x bb q a0.
        field_extension (k,l) h /\ algebraically_closed_field k /\
        valuation_subring k av /\
        transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        separable_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        bb subring_of l /\
        (!a. a IN av ==> h a IN bb) /\ x IN bb /\
        (!b. b IN bb
             ==> integral_element
                  (subring_generated l (x INSERT IMAGE h av),l) I b) /\
        prime_ideal (subring_generated l bb) q /\
        (!a. a IN av /\ (a = ring_0 k \/ ~(ring_inv k a IN av))
             ==> h a IN q) /\
        a0 IN av /\ ring_sub l x (h a0) IN q
        ==> ?w. curve_place (k,l) h w /\
                &0 < curve_ord l w (ring_sub l x (h a0)) /\
                !b. b IN bb
                    ==> (b IN q <=>
                         ?a. a IN av /\
                             (a = ring_0 k \/ ~(ring_inv k a IN av)) /\
                             (ring_sub l b (h a) IN w /\
                              (ring_sub l b (h a) = ring_0 l \/
                               ~(ring_inv l (ring_sub l b (h a)) IN w))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `av:A->bool`; `x:B`;
                 `bb:B->bool`; `q:B->bool`; `a0:A`]
    CURVE_PLACE_OVER_INTEGRAL_PRIME_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[transcendental_over]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring] o
    check (fun th -> rand(concl th) = `av:A->bool`)) THEN
  SUBGOAL_THEN `!a. a IN av ==> a IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_place_degree (k,l) (h:A->B) w = 1` ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_RATIONAL_ALGCLOSED THEN EXISTS_TAC `x:B` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
   `{z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}:B->bool`]
    CURVE_PLACE_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `m = {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}:B->bool` THEN
  SUBGOAL_THEN
   `!y. y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w)) <=> (y:B) IN m`
  ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!a. a IN av ==> (h:A->B) a IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub l x ((h:A->B) a0) IN w` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_sub l x ((h:A->B) a0) = ring_0 l)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0] THEN
    MATCH_MP_TAC TRANSCENDENTAL_OVER_NE_IMAGE THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `m:B->bool`; `ring_sub l x ((h:A->B) a0)`]
      CURVE_PLACE_IDEAL_ORD) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated l bb) = (bb:B->bool)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC]
  THEN
  SUBGOAL_THEN `ring_ideal (subring_generated l bb) (q:B->bool)` ASSUME_TAC
  THENL [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 l IN (q:B->bool))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated l (bb:B->bool)`; `q:B->bool`;
                   `ring_1(subring_generated l (bb:B->bool))`]
      RING_UNIT_NOT_IN_PRIME_IDEAL) THEN
    ASM_REWRITE_TAC[RING_UNIT_1; CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `(q:B->bool) SUBSET bb` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN bb ==> (y:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  X_GEN_TAC `b:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `av:A->bool`; `x:B`;
                 `a0:A`; `w:B->bool`; `b:B`]
                     CURVE_PLACE_INTEGRAL_VALUE_IN_SUBRING) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_sub l b ((h:A->B) c) IN q` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[IN_SUBRING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(b:B) IN ring_carrier l /\ (h:A->B) c IN ring_carrier l /\
    (h:A->B) c IN bb`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `c = ring_0 (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(h:A->B) c IN q` ASSUME_TAC THENL
     [SUBGOAL_THEN `(h:A->B) c = ring_sub l b (ring_sub l b (h c))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE `p = ring_sub r b (ring_sub r b (p:B))`) THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`subring_generated l (bb:B->bool)`; `q:B->bool`; `b:B`;
                       `ring_sub l b ((h:A->B) c)`] IN_RING_IDEAL_SUB) THEN
        ASM_REWRITE_TAC[ring_sub; CONJUNCT2 SUBRING_GENERATED]];
      ALL_TAC] THEN
    UNDISCH_TAC `~(ring_1 l IN (q:B->bool))` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_1 l = ring_mul l ((h:A->B) c) (h (ring_inv k c))`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th ->
        REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_1 th)]) THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th); RING_INV;
                     FIELD_MUL_RINV]);
      MP_TAC(ISPECL [`subring_generated l (bb:B->bool)`; `q:B->bool`;
                     `(h:A->B) c`; `(h:A->B) (ring_inv k c)`]
        IN_RING_IDEAL_RMUL) THEN
      ASM_SIMP_TAC[CONJUNCT2 SUBRING_GENERATED]];
    DISCH_THEN(X_CHOOSE_THEN `a:A` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
    SUBGOAL_THEN `a:A = c` SUBST_ALL_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                     `ring_sub k a (c:A)`] CURVE_PLACE_CONST_IN_MAXIMAL_IDEAL)
                         THEN
      ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
      SUBGOAL_THEN
       `ring_sub l ((h:A->B) a) (h c) =
        ring_sub l (ring_sub l b (h c)) (ring_sub l b (h a))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `ring_sub r p q = ring_sub r (ring_sub r b q) (ring_sub r b (p:B))`)
        THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->B) c IN q` ASSUME_TAC THENL
     [MATCH_MP_TAC(ASSUME
       `!a. a IN av /\ (a = ring_0 k \/ ~(ring_inv k a IN av))
            ==> (h:A->B) a IN q`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `b = ring_add l (ring_sub l b ((h:A->B) c)) (h c)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE `b = ring_add r (ring_sub r b p) (p:B)`) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`subring_generated l (bb:B->bool)`; `q:B->bool`;
                     `ring_sub l b ((h:A->B) c)`; `(h:A->B) c`]
        IN_RING_IDEAL_ADD) THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED]]]);;
