(* ========================================================================= *)
(* The places of the rational function field k(x) =                          *)
(* fraction_ring(poly_ring k (:1)), their ord and degree, its principal      *)
(* divisors, and Weil reciprocity.                                           *)
(*                                                                           *)
(* ratfunc_degree k f is deg a - deg b for any representation f = a/b        *)
(* (RATFUNC_DEGREE_FRACTION, RATFUNC_DEGREE_LOCALEQUIV). ratfunc_place k p,  *)
(* for irreducible p, is the place at (p); the place at a point a is         *)
(* ratfunc_place k (x - a), and the height-one primes of k[x] are the (p)    *)
(* for irreducible p (RATFUNC_PRIME_IDEAL). ratfunc_place_infty k, the f of  *)
(* degree at most 0, is the place at infinity. Both are places               *)
(* (CURVE_PLACE_RATFUNC_PLACE, _INFTY), and there are no others              *)
(* (RATFUNC_PLACE_CASES). ord at (p) is the p-adic valuation                 *)
(* (RATFUNC_ORD_PLACE), ord at infinity is -ratfunc_degree                   *)
(* (RATFUNC_ORD_INFTY); the degree of the place at (p) is deg p and that     *)
(* of infinity is 1 (RATFUNC_PLACE_DEGREE, _INFTY). k(x) has principal       *)
(* divisors (RATFUNC_HAS_PRINCIPAL_DIVISORS), and a divisor is principal     *)
(* iff it has degree 0 (RATFUNC_PRINCIPAL_DEGREE, _OF_DEGREE). Over an       *)
(* algebraically closed k, Weil reciprocity holds                            *)
(* (RATFUNC_WEIL_RECIPROCITY). The RATFUNC_POLY_* lemmas are the             *)
(* poly_ring forms of the library's POLY_DEG_* and COEFF_IN_CARRIER.         *)
(* ========================================================================= *)
(* Pruned for this repository: 114 of 124 theorems of this file are kept.    *)

needs "FLT/curvedivisor.ml";;

(* ------------------------------------------------------------------------- *)
(* The constants                                                             *)
(* ------------------------------------------------------------------------- *)

(* The degree on k(x) = fraction_ring(poly_ring k (:1)): the degree of a     *)
(* numerator minus that of a denominator (independent of the representation, *)
(* RATFUNC_DEGREE_FRACTION), &0 at 0.                                        *)
let ratfunc_degree = new_definition
 `ratfunc_degree (k:A ring) (f:((1->num)->A)#((1->num)->A)->bool) =
        if f = ring_0(fraction_ring(poly_ring k (:1))) then &0
        else @n:int. ?a b. a IN ring_carrier(poly_ring k (:1)) /\
                           ring_regular (poly_ring k (:1)) b /\
                           f = ring_localequiv (poly_ring k (:1))
                                 {y | ring_regular (poly_ring k (:1)) y}
                                 (a,b) /\
                           n = &(poly_deg k a) - &(poly_deg k b)`;;

(* The place at infinity: the f of degree at most 0.                         *)
let ratfunc_place_infty = new_definition
 `ratfunc_place_infty (k:A ring) =
        {f | f IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
             ratfunc_degree k f <= &0}`;;

(* For irreducible p, the place of k(x) at the prime (p) of k[x], in the     *)
(* form of CURVE_PLACE_DEDEKIND; the place at a point a is ratfunc_place k   *)
(* (x - a).                                                                  *)
let ratfunc_place = new_definition
 `ratfunc_place (k:A ring) (p:(1->num)->A) =
        {f | f IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
             (f = ring_0(fraction_ring(poly_ring k (:1))) \/
              &0 <= dedekind_valuation
                     (poly_ring k (:1),fraction_ring(poly_ring k (:1)))
                     (ring_fractionate (poly_ring k (:1))
                        {y | ring_regular (poly_ring k (:1)) y})
                     (ideal_generated (poly_ring k (:1)) {p}) f)}`;;

(* ------------------------------------------------------------------------- *)
(* Rational functions, their degree, and the places of k(x)                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Fractions over an integral domain                                         *)
(* ------------------------------------------------------------------------- *)

let FRACTION_RING_LOCALEQUIV_EQ = prove
 (`!(r:A ring) a b a' b'.
        integral_domain r /\
        a IN ring_carrier r /\ b IN ring_carrier r /\ ~(b = ring_0 r) /\
        a' IN ring_carrier r /\ b' IN ring_carrier r /\ ~(b' = ring_0 r)
        ==> (ring_localequiv r {y | ring_regular r y} (a,b) =
             ring_localequiv r {y | ring_regular r y} (a',b') <=>
             ring_mul r a b' = ring_mul r a' b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `{y:A | ring_regular r y}`; `a:A`; `b:A`;
                 `a':A`; `b':A`] RING_LOCALEQUIV_EQUIV) THEN
  ASM_SIMP_TAC[RING_MULTSYS_REGULAR; IN_ELIM_THM; INTEGRAL_DOMAIN_REGULAR] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[ring_localequiv; IN_ELIM_THM; INTEGRAL_DOMAIN_REGULAR] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `u:A`;
      `ring_sub r (ring_mul r a b') (ring_mul r a' b):A`]
      INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_SUB_EQ_0];
    DISCH_TAC THEN EXISTS_TAC `ring_1 r:A` THEN
    ASM_SIMP_TAC[RING_1; RING_SUB_REFL; RING_MUL_LID; RING_MUL; RING_0] THEN
    UNDISCH_TAC `integral_domain(r:A ring)` THEN SIMP_TAC[integral_domain]]);;

let FRACTION_RING_CASES = prove
 (`!(r:A ring) f.
        integral_domain r /\ f IN ring_carrier(fraction_ring r)
        ==> ?a b. f = ring_localequiv r {y | ring_regular r y} (a,b) /\
                  a IN ring_carrier r /\ b IN ring_carrier r /\
                  ~(b = ring_0 r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `(f:A#A->bool) IN ring_carrier(fraction_ring r)` THEN
  SIMP_TAC[fraction_ring; RING_LOCALIZATION_CARRIER; RING_MULTSYS_REGULAR] THEN
  ASM_SIMP_TAC[IN_ELIM_THM; INTEGRAL_DOMAIN_REGULAR] THEN MESON_TAC[]);;

let FRACTION_RING_LOCALEQUIV_CLAUSES = prove
 (`!(r:A ring) a b c d.
        integral_domain r /\
        a IN ring_carrier r /\ b IN ring_carrier r /\ ~(b = ring_0 r) /\
        c IN ring_carrier r /\ d IN ring_carrier r /\ ~(d = ring_0 r)
        ==> ring_localequiv r {y | ring_regular r y} (a,b) IN
            ring_carrier(fraction_ring r) /\
            (ring_localequiv r {y | ring_regular r y} (a,b) =
             ring_0(fraction_ring r) <=> a = ring_0 r) /\
            ring_neg (fraction_ring r)
             (ring_localequiv r {y | ring_regular r y} (a,b)) =
            ring_localequiv r {y | ring_regular r y} (ring_neg r a,b) /\
            ring_add (fraction_ring r)
             (ring_localequiv r {y | ring_regular r y} (a,b))
             (ring_localequiv r {y | ring_regular r y} (c,d)) =
            ring_localequiv r {y | ring_regular r y}
             (ring_add r (ring_mul r a d) (ring_mul r c b),ring_mul r b d) /\
            ring_mul (fraction_ring r)
             (ring_localequiv r {y | ring_regular r y} (a,b))
             (ring_localequiv r {y | ring_regular r y} (c,d)) =
            ring_localequiv r {y | ring_regular r y}
             (ring_mul r a c,ring_mul r b d) /\
            (~(a = ring_0 r)
             ==> ring_inv (fraction_ring r)
                  (ring_localequiv r {y | ring_regular r y} (a,b)) =
                 ring_localequiv r {y | ring_regular r y} (b,a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_regular r (b:A) /\ ring_regular r (d:A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_LOCALEQUIV_EQ_0] THEN
  REWRITE_TAC[fraction_ring] THEN
  ASM_SIMP_TAC[RING_LOCALEQUIV_IN_CARRIER; RING_MULTSYS_REGULAR; IN_ELIM_THM;
               RING_LOCALIZATION_NEG; RING_LOCALIZATION_ADD;
               RING_LOCALIZATION_MUL] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC RING_RINV_UNIQUE THEN
  SUBGOAL_THEN `ring_regular r (a:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_LOCALEQUIV_IN_CARRIER; RING_MULTSYS_REGULAR; IN_ELIM_THM;
               RING_LOCALIZATION_MUL; RING_REGULAR_IN_CARRIER] THEN
  ONCE_REWRITE_TAC[MATCH_MP RING_MUL_SYM (CONJ
    (ASSUME `(a:A) IN ring_carrier r`)
    (ASSUME `(b:A) IN ring_carrier r`))] THEN
  MATCH_MP_TAC RING_LOCALEQUIV_REFL THEN
  ASM_SIMP_TAC[RING_MULTSYS_REGULAR; IN_ELIM_THM; RING_REGULAR_MUL]);;

let FRACTION_RING_LOCALEQUIV_EQ_0 = prove
 (`!(r:A ring) a b.
        integral_domain r /\
        a IN ring_carrier r /\ b IN ring_carrier r /\ ~(b = ring_0 r)
        ==> (ring_localequiv r {y | ring_regular r y} (a,b) =
             ring_0(fraction_ring r) <=> a = ring_0 r)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_LOCALEQUIV_EQ_0 THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR]);;

let FRACTION_RING_LOCALEQUIV_MUL_FRACTIONATE = prove
 (`!(r:A ring) a b.
        integral_domain r /\
        a IN ring_carrier r /\ b IN ring_carrier r /\ ~(b = ring_0 r)
        ==> ring_mul (fraction_ring r)
             (ring_localequiv r {y | ring_regular r y} (a,b))
             (ring_fractionate r {y | ring_regular r y} b) =
            ring_fractionate r {y | ring_regular r y} a`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[fraction_ring] THEN
  MATCH_MP_TAC LOCALEQUIV_MUL_LCANCEL THEN
  ASM_REWRITE_TAC[RING_MULTSYS_REGULAR; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR]);;

(* ------------------------------------------------------------------------- *)
(* k[x] and k(x); the degree of a rational function                          *)
(* ------------------------------------------------------------------------- *)

let RATFUNC_BASICS = prove
 (`!k:A ring.
        field k
        ==> integral_domain(poly_ring k (:1)) /\
            PID(poly_ring k (:1)) /\
            dedekind_domain(poly_ring k (:1)) /\
            field(fraction_ring(poly_ring k (:1))) /\
            field_of_fractions
             (poly_ring k (:1),fraction_ring(poly_ring k (:1)))
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y}) /\
            ring_monomorphism
             (poly_ring k (:1),fraction_ring(poly_ring k (:1)))
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y}) /\
            ring_homomorphism
             (poly_ring k (:1),fraction_ring(poly_ring k (:1)))
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y}) /\
            ring_homomorphism (k,poly_ring k (:1)) (poly_const k) /\
            field_extension
             (k,fraction_ring(poly_ring k (:1)))
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} o poly_const k)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `integral_domain(poly_ring (k:A ring) (:1))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POLY_RING; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism
     (poly_ring k (:1),fraction_ring(poly_ring k (:1)))
     (ring_fractionate (poly_ring (k:A ring) (:1))
        {y | ring_regular (poly_ring k (:1)) y})`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_MONOMORPHISM_FRACTIONATE]; ALL_TAC] THEN
  ASM_SIMP_TAC[PID_POLY_RING; PID_IMP_DEDEKIND; FRACTION_FIELD;
               FIELD_OF_FRACTIONS_FRACTION_RING;
               RING_MONOMORPHISM_IMP_HOMOMORPHISM;
               RING_HOMOMORPHISM_POLY_CONST; field_extension] THEN
  MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
  EXISTS_TAC `poly_ring (k:A ring) (:1)` THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_POLY_CONST]);;

let RATFUNC_POLY_DEG_MUL = prove
 (`!(k:A ring) p q.
        field k /\
        p IN ring_carrier(poly_ring k (:1)) /\
        ~(p = ring_0(poly_ring k (:1))) /\
        q IN ring_carrier(poly_ring k (:1)) /\
        ~(q = ring_0(poly_ring k (:1)))
        ==> poly_deg k (ring_mul (poly_ring k (:1)) p q) =
            poly_deg k p + poly_deg k q`,
  REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN REWRITE_TAC[POLY_RING_CLAUSES] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC POLY_DEG_MUL THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]);;

let RATFUNC_POLY_DEG_0_1 = prove
 (`!k:A ring.
        poly_deg k (ring_0(poly_ring k (:1))) = 0 /\
        poly_deg k (ring_1(poly_ring k (:1))) = 0`,
  REWRITE_TAC[POLY_RING_CLAUSES; poly_0; poly_1; POLY_DEG_CONST]);;

let RATFUNC_DEGREE_LOCALEQUIV = prove
 (`!(k:A ring) a b.
        field k /\ a IN ring_carrier(poly_ring k (:1)) /\
        b IN ring_carrier(poly_ring k (:1)) /\
        ~(b = ring_0(poly_ring k (:1)))
        ==> ratfunc_degree k
             (ring_localequiv (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} (a,b)) =
            if a = ring_0(poly_ring k (:1)) then &0
            else &(poly_deg k a) - &(poly_deg k b)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RATFUNC_BASICS) THEN
  SUBGOAL_THEN `ring_regular (poly_ring k (:1)) (b:(1->num)->A)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR]; ALL_TAC] THEN
  REWRITE_TAC[ratfunc_degree] THEN ASM_SIMP_TAC[RING_LOCALEQUIV_EQ_0] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `n:int` THEN BETA_TAC THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `a':(1->num)->A`
      (X_CHOOSE_THEN `b':(1->num)->A` STRIP_ASSUME_TAC)) THEN
    UNDISCH_TAC `ring_regular (poly_ring k (:1)) (b':(1->num)->A)` THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `a:(1->num)->A`;
      `b:(1->num)->A`; `a':(1->num)->A`; `b':(1->num)->A`]
      FRACTION_RING_LOCALEQUIV_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(a':(1->num)->A = ring_0(poly_ring k (:1)))`
    ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC
       `ring_mul (poly_ring k (:1)) a b' =
        ring_mul (poly_ring k (:1)) a' (b:(1->num)->A)` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; INTEGRAL_DOMAIN_MUL_EQ_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `a:(1->num)->A`; `b':(1->num)->A`]
      RATFUNC_POLY_DEG_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `a':(1->num)->A`; `b:(1->num)->A`]
      RATFUNC_POLY_DEG_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_ADD] THEN
    INT_ARITH_TAC;
    DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`a:(1->num)->A`; `b:(1->num)->A`] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR]]);;

let RATFUNC_DEGREE_0 = prove
 (`!k:A ring. ratfunc_degree k (ring_0(fraction_ring(poly_ring k (:1)))) = &0`,
  REWRITE_TAC[ratfunc_degree]);;

let RATFUNC_REPRESENTATION = prove
 (`!(k:A ring) f.
        field k /\ f IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
        ~(f = ring_0(fraction_ring(poly_ring k (:1))))
        ==> ?a b. f = ring_localequiv (poly_ring k (:1))
                        {y | ring_regular (poly_ring k (:1)) y} (a,b) /\
                  a IN ring_carrier(poly_ring k (:1)) /\
                  ~(a = ring_0(poly_ring k (:1))) /\
                  b IN ring_carrier(poly_ring k (:1)) /\
                  ~(b = ring_0(poly_ring k (:1)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RATFUNC_BASICS) THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`;
                 `f:((1->num)->A)#((1->num)->A)->bool`]
    FRACTION_RING_CASES) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `~(ring_localequiv (poly_ring k (:1))
       {y | ring_regular (poly_ring k (:1)) y} (a,b) =
      ring_0(fraction_ring(poly_ring (k:A ring) (:1))))` THEN
  ASM_SIMP_TAC[RING_LOCALEQUIV_EQ_0; INTEGRAL_DOMAIN_REGULAR]);;

let RATFUNC_POLY_DEG_NEG = prove
 (`!(k:A ring) p.
        p IN ring_carrier(poly_ring k (:1))
        ==> poly_deg k (ring_neg (poly_ring k (:1)) p) = poly_deg k p`,
  REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN REWRITE_TAC[POLY_RING_CLAUSES] THEN
  REWRITE_TAC[POLY_DEG_NEG]);;

let RATFUNC_POLY_DEG_ADD_LE = prove
 (`!(k:A ring) p q.
        p IN ring_carrier(poly_ring k (:1)) /\
        q IN ring_carrier(poly_ring k (:1))
        ==> poly_deg k (ring_add (poly_ring k (:1)) p q) <=
            MAX (poly_deg k p) (poly_deg k q)`,
  REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN REWRITE_TAC[POLY_RING_CLAUSES] THEN
  REWRITE_TAC[POLY_DEG_ADD_LE]);;

(* The degree of a / b *)
let RATFUNC_DEGREE_FRACTION = prove
 (`!(k:A ring) a b.
        field k /\
        a IN ring_carrier(poly_ring k (:1)) /\
        ~(a = ring_0(poly_ring k (:1))) /\
        b IN ring_carrier(poly_ring k (:1)) /\
        ~(b = ring_0(poly_ring k (:1)))
        ==> ratfunc_degree k
             (ring_localequiv (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} (a,b)) =
            &(poly_deg k a) - &(poly_deg k b)`,
  SIMP_TAC[RATFUNC_DEGREE_LOCALEQUIV]);;

let RATFUNC_DEGREE_POLY = prove
 (`!(k:A ring) q.
        field k /\ q IN ring_carrier(poly_ring k (:1))
        ==> ratfunc_degree k
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} q) =
            &(poly_deg k q)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RATFUNC_BASICS) THEN
  REWRITE_TAC[ring_fractionate] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:(1->num)->A`;
                 `ring_1(poly_ring (k:A ring) (:1))`]
    RATFUNC_DEGREE_LOCALEQUIV) THEN
  ASM_REWRITE_TAC[RING_1] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `integral_domain(poly_ring (k:A ring) (:1))` THEN
    SIMP_TAC[integral_domain];
    DISCH_THEN SUBST1_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[RATFUNC_POLY_DEG_0_1; INT_SUB_RZERO]);;

let RATFUNC_DEGREE_MUL = prove
 (`!(k:A ring) f g.
        field k /\
        f IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
        ~(f = ring_0(fraction_ring(poly_ring k (:1)))) /\
        g IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
        ~(g = ring_0(fraction_ring(poly_ring k (:1))))
        ==> ratfunc_degree k (ring_mul (fraction_ring(poly_ring k (:1))) f g) =
            ratfunc_degree k f + ratfunc_degree k g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RATFUNC_BASICS) THEN
  MP_TAC(ISPECL [`k:A ring`; `g:((1->num)->A)#((1->num)->A)->bool`]
    RATFUNC_REPRESENTATION) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:((1->num)->A)#((1->num)->A)->bool`]
    RATFUNC_REPRESENTATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(1->num)->A` (X_CHOOSE_THEN `b:(1->num)->A`
    (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(1->num)->A` (X_CHOOSE_THEN `d:(1->num)->A`
    (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `a:(1->num)->A`;
    `b:(1->num)->A`; `c:(1->num)->A`; `d:(1->num)->A`]
    FRACTION_RING_LOCALEQUIV_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RATFUNC_DEGREE_LOCALEQUIV; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
               RATFUNC_POLY_DEG_MUL] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC);;

let RATFUNC_DEGREE_INV = prove
 (`!(k:A ring) f.
        field k /\ f IN ring_carrier(fraction_ring(poly_ring k (:1)))
        ==> ratfunc_degree k (ring_inv (fraction_ring(poly_ring k (:1))) f) =
            --(ratfunc_degree k f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RATFUNC_BASICS) THEN
  ASM_CASES_TAC `f = ring_0(fraction_ring(poly_ring (k:A ring) (:1)))` THEN
  ASM_REWRITE_TAC[RING_INV_0; RATFUNC_DEGREE_0; INT_NEG_0] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:((1->num)->A)#((1->num)->A)->bool`]
    RATFUNC_REPRESENTATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(1->num)->A` (X_CHOOSE_THEN `b:(1->num)->A`
    (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `a:(1->num)->A`;
    `b:(1->num)->A`; `a:(1->num)->A`; `b:(1->num)->A`]
    FRACTION_RING_LOCALEQUIV_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RATFUNC_DEGREE_LOCALEQUIV] THEN INT_ARITH_TAC);;

let RATFUNC_DEGREE_NEG = prove
 (`!(k:A ring) f.
        field k /\ f IN ring_carrier(fraction_ring(poly_ring k (:1)))
        ==> ratfunc_degree k (ring_neg (fraction_ring(poly_ring k (:1))) f) =
            ratfunc_degree k f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RATFUNC_BASICS) THEN
  ASM_CASES_TAC `f = ring_0(fraction_ring(poly_ring (k:A ring) (:1)))` THEN
  ASM_REWRITE_TAC[RING_NEG_0] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:((1->num)->A)#((1->num)->A)->bool`]
    RATFUNC_REPRESENTATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(1->num)->A` (X_CHOOSE_THEN `b:(1->num)->A`
    (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `a:(1->num)->A`;
    `b:(1->num)->A`; `a:(1->num)->A`; `b:(1->num)->A`]
    FRACTION_RING_LOCALEQUIV_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RATFUNC_DEGREE_LOCALEQUIV; RING_NEG; RING_NEG_EQ_0;
               RATFUNC_POLY_DEG_NEG]);;

let RATFUNC_DEGREE_ADD = prove
 (`!(k:A ring) f g.
        field k /\
        f IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
        g IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
        ~(ring_add (fraction_ring(poly_ring k (:1))) f g =
          ring_0(fraction_ring(poly_ring k (:1))))
        ==> ratfunc_degree k (ring_add (fraction_ring(poly_ring k (:1))) f g)
            <= max (ratfunc_degree k f) (ratfunc_degree k g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RATFUNC_BASICS) THEN
  ASM_CASES_TAC `f = ring_0(fraction_ring(poly_ring (k:A ring) (:1)))` THENL
   [ASM_SIMP_TAC[RING_ADD_LZERO; RATFUNC_DEGREE_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `g = ring_0(fraction_ring(poly_ring (k:A ring) (:1)))` THENL
   [ASM_SIMP_TAC[RING_ADD_RZERO; RATFUNC_DEGREE_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `g:((1->num)->A)#((1->num)->A)->bool`]
    RATFUNC_REPRESENTATION) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:((1->num)->A)#((1->num)->A)->bool`]
    RATFUNC_REPRESENTATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(1->num)->A` (X_CHOOSE_THEN `b:(1->num)->A`
    (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(1->num)->A` (X_CHOOSE_THEN `d:(1->num)->A`
    (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC))) THEN
  UNDISCH_TAC
   `~(ring_add (fraction_ring (poly_ring k (:1)))
       (ring_localequiv (poly_ring k (:1))
         {y | ring_regular (poly_ring k (:1)) y} (a,b))
       (ring_localequiv (poly_ring k (:1))
         {y | ring_regular (poly_ring k (:1)) y} (c,d)) =
      ring_0(fraction_ring(poly_ring (k:A ring) (:1))))` THEN
  ASM_SIMP_TAC[FRACTION_RING_LOCALEQUIV_CLAUSES] THEN
  ASM_SIMP_TAC[FRACTION_RING_LOCALEQUIV_EQ_0; RING_MUL; RING_ADD;
               INTEGRAL_DOMAIN_MUL_EQ_0] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
    `ring_mul (poly_ring (k:A ring) (:1)) a d`;
    `ring_mul (poly_ring (k:A ring) (:1)) c b`] RATFUNC_POLY_DEG_ADD_LE) THEN
  ASM_SIMP_TAC[RATFUNC_DEGREE_LOCALEQUIV; RING_MUL; RING_ADD;
               INTEGRAL_DOMAIN_MUL_EQ_0; RATFUNC_POLY_DEG_MUL] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_MAX;
              GSYM INT_OF_NUM_ADD] THEN
  INT_ARITH_TAC);;

let RATFUNC_DEGREE_X = prove
 (`!k:A ring.
        field k
        ==> ratfunc_degree k
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} (poly_var k one)) =
            &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `poly_var (k:A ring) one`]
    RATFUNC_DEGREE_POLY) THEN
  ASM_REWRITE_TAC[POLY_VAR_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[POLY_DEG_VAR; FIELD_NONTRIVIAL]);;

(* ------------------------------------------------------------------------- *)
(* The finite places and the place at infinity                               *)
(* ------------------------------------------------------------------------- *)

let RATFUNC_IRREDUCIBLE_PRIME_IDEAL = prove
 (`!(k:A ring) p.
        field k /\ ring_irreducible (poly_ring k (:1)) p
        ==> prime_ideal (poly_ring k (:1))
              (ideal_generated (poly_ring k (:1)) {p}) /\
            ~(ideal_generated (poly_ring k (:1)) {p} =
              {ring_0(poly_ring k (:1))})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RATFUNC_BASICS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
  ASM_REWRITE_TAC[PRIME_IDEAL_SING; IDEAL_GENERATED_EQ_0] THEN
  ASM_MESON_TAC[PID_IRREDUCIBLE_EQ_PRIME]);;

(* A place for irreducible p                                                 *)
let CURVE_PLACE_RATFUNC_PLACE = prove
 (`!(k:A ring) p.
        field k /\ ring_irreducible (poly_ring k (:1)) p
        ==> curve_place
             (k,fraction_ring(poly_ring k (:1)))
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
             (ratfunc_place k p)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RATFUNC_BASICS) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`] RATFUNC_IRREDUCIBLE_PRIME_IDEAL)
      THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ratfunc_place] THEN
  MATCH_MP_TAC CURVE_PLACE_DEDEKIND THEN ASM_REWRITE_TAC[]);;

let RATFUNC_X = prove
 (`!k:A ring.
        field k
        ==> ring_fractionate (poly_ring k (:1))
              {y | ring_regular (poly_ring k (:1)) y} (poly_var k one) IN
            ring_carrier(fraction_ring(poly_ring k (:1))) /\
            ~(ring_fractionate (poly_ring k (:1))
               {y | ring_regular (poly_ring k (:1)) y} (poly_var k one) =
              ring_0(fraction_ring(poly_ring k (:1))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RATFUNC_BASICS) THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; POLY_VAR_UNIV];
    MP_TAC(SPEC `k:A ring` RATFUNC_DEGREE_X) THEN
    ASM_REWRITE_TAC[RATFUNC_DEGREE_0] THEN INT_ARITH_TAC]);;

let CURVE_PLACE_RATFUNC_PLACE_INFTY = prove
 (`!k:A ring.
        field k
        ==> curve_place
             (k,fraction_ring(poly_ring k (:1)))
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
             (ratfunc_place_infty k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RATFUNC_BASICS) THEN
  MP_TAC(SPEC `k:A ring` RATFUNC_X) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
    `ring_fractionate (poly_ring k (:1))
      {y | ring_regular (poly_ring k (:1)) y} o poly_const (k:A ring)`;
    `\f. --(ratfunc_degree (k:A ring) f)`] CURVE_PLACE_ORDER_MAP) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RATFUNC_DEGREE_MUL] THEN
      INT_ARITH_TAC;
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `x:((1->num)->A)#((1->num)->A)->bool`;
                     `y:((1->num)->A)#((1->num)->A)->bool`]
        RATFUNC_DEGREE_ADD) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      REPEAT STRIP_TAC THEN REWRITE_TAC[o_THM] THEN
      ASM_SIMP_TAC[RATFUNC_DEGREE_POLY; POLY_CONST; POLY_DEG_CONST] THEN
      INT_ARITH_TAC;
      EXISTS_TAC
       `ring_inv (fraction_ring(poly_ring k (:1)))
         (ring_fractionate (poly_ring k (:1))
           {y | ring_regular (poly_ring k (:1)) y}
           (poly_var (k:A ring) one))` THEN
      ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; RATFUNC_DEGREE_INV;
                   RATFUNC_DEGREE_X] THEN
      INT_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(((1->num)->A)#((1->num)->A)->bool)->bool`
    (X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ratfunc_place_infty (k:A ring) = w`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  REWRITE_TAC[ratfunc_place_infty; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN
  ASM_CASES_TAC
   `(x:((1->num)->A)#((1->num)->A)->bool) IN
    ring_carrier(fraction_ring(poly_ring k (:1)))`
  THENL [ALL_TAC; ASM SET_TAC[]] THEN
  ASM_SIMP_TAC[] THEN
  ASM_CASES_TAC `x = ring_0(fraction_ring(poly_ring (k:A ring) (:1)))` THEN
  ASM_REWRITE_TAC[RATFUNC_DEGREE_0] THEN INT_ARITH_TAC);;

(* The height-one primes of k[x] are the (p), so the place of a height-one   *)
(* prime is ratfunc_place k p                                                *)
let RATFUNC_PRIME_IDEAL = prove
 (`!(k:A ring) P.
        field k /\ prime_ideal (poly_ring k (:1)) P /\
        ~(P = {ring_0(poly_ring k (:1))})
        ==> ?p. ring_irreducible (poly_ring k (:1)) p /\
                P = ideal_generated (poly_ring k (:1)) {p}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RATFUNC_BASICS) THEN
  SUBGOAL_THEN
   `principal_ideal (poly_ring k (:1)) (P:((1->num)->A)->bool)`
  MP_TAC THENL [ASM_MESON_TAC[PID; PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
  REWRITE_TAC[principal_ideal] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `p:(1->num)->A` THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[] THEN
  UNDISCH_TAC
   `prime_ideal (poly_ring k (:1))
      (ideal_generated (poly_ring k (:1)) {p:(1->num)->A})` THEN
  UNDISCH_TAC
   `~(ideal_generated (poly_ring k (:1)) {p:(1->num)->A} =
      {ring_0(poly_ring k (:1))})` THEN
  ASM_REWRITE_TAC[PRIME_IDEAL_SING; IDEAL_GENERATED_EQ_0] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_PRIME_IMP_IRREDUCIBLE]);;

let RATFUNC_POLY_IN_RATFUNC_PLACE = prove
 (`!(k:A ring) p q.
        field k /\ ring_irreducible (poly_ring k (:1)) p /\
        q IN ring_carrier(poly_ring k (:1))
        ==> ring_fractionate (poly_ring k (:1))
              {y | ring_regular (poly_ring k (:1)) y} q IN ratfunc_place k p`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RATFUNC_BASICS) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`] RATFUNC_IRREDUCIBLE_PRIME_IDEAL)
      THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ratfunc_place; IN_ELIM_THM] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_CASES_TAC `q = ring_0(poly_ring (k:A ring) (:1))` THEN
  ASM_SIMP_TAC[RING_FRACTIONATE_EQ_0] THEN
  MP_TAC(ISPECL
   [`poly_ring (k:A ring) (:1)`; `fraction_ring(poly_ring (k:A ring) (:1))`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y}`;
    `ideal_generated (poly_ring (k:A ring) (:1)) {p}`; `q:(1->num)->A`]
   DEDEKIND_VALUATION_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INT_POS]);;

(* ------------------------------------------------------------------------- *)
(* Valuations of polynomials at a place not containing X                     *)
(* ------------------------------------------------------------------------- *)

let INT_LT_MUL_NEG_IMP = prove
 (`!a b c:int. c < &0 /\ a < b ==> b * c < a * c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`b - a:int`; `--c:int`] INT_LT_MUL) THEN
  ASM_INT_ARITH_TAC);;

let INT_LE_0_MUL_NEG = prove
 (`!d c:int. c < &0 ==> (&0 <= d * c <=> d <= &0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`--c:int`; `--d:int`] (CONJUNCT1 INT_LE_MUL_EQ)) THEN
  ASM_INT_ARITH_TAC);;

let RATFUNC_POLY_COEFF_IN_CARRIER = prove
 (`!(k:A ring) q j.
        q IN ring_carrier(poly_ring k (:1)) ==> coeff j q IN ring_carrier k`,
  REWRITE_TAC[GSYM RING_POLYNOMIAL; COEFF_IN_CARRIER_ALT]);;

let RATFUNC_FRACTIONATE_EXPAND = prove
 (`!(k:A ring) q.
        field k /\ q IN ring_carrier(poly_ring k (:1))
        ==> ring_fractionate (poly_ring k (:1))
              {y | ring_regular (poly_ring k (:1)) y} q =
            ring_sum (fraction_ring(poly_ring k (:1))) (0..poly_deg k q)
             (\j. ring_mul (fraction_ring(poly_ring k (:1)))
                   ((ring_fractionate (poly_ring k (:1))
                      {y | ring_regular (poly_ring k (:1)) y} o
                     poly_const k) (coeff j q))
                   (ring_pow (fraction_ring(poly_ring k (:1)))
                     (ring_fractionate (poly_ring k (:1))
                        {y | ring_regular (poly_ring k (:1)) y}
                        (poly_var k one)) j))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RATFUNC_BASICS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  MP_TAC(SPEC `k:A ring` RATFUNC_X) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`; `(:1)`;
    `ring_fractionate (poly_ring k (:1))
      {y | ring_regular (poly_ring k (:1)) y} o poly_const (k:A ring)`;
    `\v:1. ring_fractionate (poly_ring k (:1))
            {y | ring_regular (poly_ring k (:1)) y}
            (poly_var (k:A ring) one)`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
      {y | ring_regular (poly_ring k (:1)) y}`;
    `q:(1->num)->A`] POLY_EXTEND_UNIQUE) THEN
  ASM_REWRITE_TAC[IN_UNIV; o_THM] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `v:1` THEN SUBST1_TAC(ISPEC `v:1` one) THEN REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
    `ring_fractionate (poly_ring k (:1))
      {y | ring_regular (poly_ring k (:1)) y} o poly_const (k:A ring)`;
    `\v:1. ring_fractionate (poly_ring k (:1))
            {y | ring_regular (poly_ring k (:1)) y}
            (poly_var (k:A ring) one)`;
    `q:(1->num)->A`] POLY_EXTEND_UNIVARIATE) THEN
  ASM_REWRITE_TAC[o_THM]);;

let CURVE_ORD_SUM_GT = prove
 (`!k l (h:A->B) w (t:K->B) N s.
        curve_place (k,l) h w /\ FINITE s /\
        (!j. j IN s
             ==> t j IN ring_carrier l /\
                 (t j = ring_0 l \/ N < curve_ord l w (t j)))
        ==> ring_sum l s t = ring_0 l \/ N < curve_ord l w (ring_sum l s t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  UNDISCH_TAC
   `!j:K. j IN s
          ==> (t:K->B) j IN ring_carrier l /\
              (t j = ring_0 l \/ N < curve_ord l w (t j))` THEN
  UNDISCH_TAC `FINITE(s:K->bool)` THEN
  SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[RING_SUM_CLAUSES] THEN
  MAP_EVERY X_GEN_TAC [`a:K`; `s:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sum l s (t:K->B) = ring_0 l \/
    N < curve_ord l w (ring_sum l s t)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (is_imp o concl)) THEN
    X_GEN_TAC `j:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:K`) THEN ASM_REWRITE_TAC[IN_INSERT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:K->B) a IN ring_carrier l /\
    (t a = ring_0 l \/ N < curve_ord l w (t a))`
  (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `a:K`) THEN REWRITE_TAC[IN_INSERT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES] THEN
  ABBREV_TAC `z = ring_sum l s (t:K->B)` THEN
  SUBGOAL_THEN `(z:B) IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  ASM_CASES_TAC `(t:K->B) a = ring_0 l` THENL
   [ASM_SIMP_TAC[RING_ADD_LZERO] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `z:B = ring_0 l` THENL
   [ASM_SIMP_TAC[RING_ADD_RZERO] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `N < curve_ord l w ((t:K->B) a) /\ N < curve_ord l w (z:B)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `ring_add l ((t:K->B) a) z = ring_0 l` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `(t:K->B) a`; `z:B`] CURVE_ORD_ADD) THEN
  ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

let CURVE_ORD_POLY_NEG = prove
 (`!k l (h:A->B) w x q.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        x IN ring_carrier l /\ ~(x = ring_0 l) /\ curve_ord l w x < &0 /\
        q IN ring_carrier(poly_ring k (:1)) /\
        ~(q = ring_0(poly_ring k (:1)))
        ==> curve_ord l w
             (ring_sum l (0..poly_deg k q)
                (\j. ring_mul l (h(coeff j q)) (ring_pow l x j))) =
            &(poly_deg k q) * curve_ord l w x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `~(coeff (poly_deg k q) (q:(1->num)->A) = ring_0 k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `q:(1->num)->A`] POLY_TOP_EQ_0) THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `~(q = ring_0(poly_ring (k:A ring) (:1)))` THEN
    REWRITE_TAC[POLY_RING_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. ring_mul l ((h:A->B) (coeff j q)) (ring_pow l x j) IN
        ring_carrier l /\
        (coeff j (q:(1->num)->A) = ring_0 k
         ==> ring_mul l (h(coeff j q)) (ring_pow l x j) = ring_0 l) /\
        (~(coeff j q = ring_0 k)
         ==> ~(ring_mul l (h(coeff j q)) (ring_pow l x j) = ring_0 l) /\
             curve_ord l w (ring_mul l (h(coeff j q)) (ring_pow l x j)) =
             &j * curve_ord l w x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN
    SUBGOAL_THEN
     `coeff j (q:(1->num)->A) IN ring_carrier k /\
      (h:A->B) (coeff j q) IN ring_carrier l /\
      ring_pow l (x:B) j IN ring_carrier l /\
      ~(ring_pow l x j = ring_0 l)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RATFUNC_POLY_COEFF_IN_CARRIER; RING_POW; FIELD_POW_EQ_0]
         THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
          RATFUNC_POLY_COEFF_IN_CARRIER];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL] THEN CONJ_TAC THENL
     [DISCH_THEN SUBST1_TAC THEN
      FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
      ASM_SIMP_TAC[RING_MUL_LZERO];
      DISCH_TAC] THEN
    SUBGOAL_THEN `~((h:A->B) (coeff j q) = ring_0 l)` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[FIELD_MUL_EQ_0] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `(h:A->B) (coeff j q)`; `ring_pow l (x:B) j`]
      CURVE_ORD_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `coeff j (q:(1->num)->A)`] CURVE_ORD_CONST) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `x:B`; `j:num`] CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `d = poly_deg (k:A ring) (q:(1->num)->A)` THEN
  ASM_CASES_TAC `d = 0` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
    UNDISCH_TAC `~(coeff d (q:(1->num)->A) = ring_0 k)` THEN
    ASM_REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `d:num` num_CASES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC) THEN
  FIRST_ASSUM(MP_TAC o SPEC `SUC n`) THEN
  REWRITE_TAC[ASSUME `~(coeff (SUC n) (q:(1->num)->A) = ring_0 k)`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG; LE_0] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
    `\j. ring_mul l ((h:A->B) (coeff j q)) (ring_pow l (x:B) j)`;
    `&(SUC n) * curve_ord l w (x:B)`; `0..n`] CURVE_ORD_SUM_GT) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN
    ASM_CASES_TAC `coeff j (q:(1->num)->A) = ring_0 k` THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INT_LT_MUL_NEG_IMP THEN
    ASM_REWRITE_TAC[INT_OF_NUM_LT] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `z = ring_sum l (0..n)
          (\j. ring_mul l ((h:A->B) (coeff j q)) (ring_pow l (x:B) j))` THEN
  SUBGOAL_THEN `(z:B) IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  ASM_CASES_TAC `z:B = ring_0 l` THENL
   [ASM_SIMP_TAC[RING_ADD_LZERO]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `z:B`;
    `ring_mul l ((h:A->B) (coeff (SUC n) q)) (ring_pow l (x:B) (SUC n))`]
    RING_ADD_SYM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
    `ring_mul l ((h:A->B) (coeff (SUC n) q)) (ring_pow l (x:B) (SUC n))`;
    `z:B`] CURVE_ORD_ADD_STRICT) THEN
  ASM_REWRITE_TAC[]);;

let RATFUNC_ORD_NEG_X = prove
 (`!(k:A ring) w f.
        field k /\
        curve_place
         (k,fraction_ring(poly_ring k (:1)))
         (ring_fractionate (poly_ring k (:1))
            {y | ring_regular (poly_ring k (:1)) y} o poly_const k) w /\
        curve_ord (fraction_ring(poly_ring k (:1))) w
         (ring_fractionate (poly_ring k (:1))
            {y | ring_regular (poly_ring k (:1)) y} (poly_var k one)) < &0 /\
        f IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
        ~(f = ring_0(fraction_ring(poly_ring k (:1))))
        ==> curve_ord (fraction_ring(poly_ring k (:1))) w f =
            ratfunc_degree k f *
            curve_ord (fraction_ring(poly_ring k (:1))) w
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} (poly_var k one))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RATFUNC_BASICS) THEN
  MP_TAC(SPEC `k:A ring` RATFUNC_X) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!q. q IN ring_carrier(poly_ring k (:1)) /\
        ~(q = ring_0(poly_ring k (:1)))
        ==> ring_fractionate (poly_ring k (:1))
              {y | ring_regular (poly_ring k (:1)) y} q IN
            ring_carrier(fraction_ring(poly_ring k (:1))) /\
            ~(ring_fractionate (poly_ring k (:1))
               {y | ring_regular (poly_ring k (:1)) y} q =
              ring_0(fraction_ring(poly_ring k (:1)))) /\
            curve_ord (fraction_ring(poly_ring k (:1))) w
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} q) =
            &(poly_deg k q) *
            curve_ord (fraction_ring(poly_ring k (:1))) w
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring (k:A ring) (:1)) y}
                (poly_var k one))`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:(1->num)->A` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_FRACTIONATE_EQ_0] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `q:(1->num)->A`] RATFUNC_FRACTIONATE_EXPAND)
        THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
      `ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring k (:1)) y} o poly_const (k:A ring)`;
      `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
      `ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring k (:1)) y} (poly_var (k:A ring) one)`;
      `q:(1->num)->A`] CURVE_ORD_POLY_NEG) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:((1->num)->A)#((1->num)->A)->bool`]
    RATFUNC_REPRESENTATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(1->num)->A` (X_CHOOSE_THEN `b:(1->num)->A`
    (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC))) THEN
  ASM_SIMP_TAC[RATFUNC_DEGREE_FRACTION] THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `a:(1->num)->A`;
                 `b:(1->num)->A`] FRACTION_RING_LOCALEQUIV_MUL_FRACTIONATE)
                     THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
    `ring_fractionate (poly_ring k (:1))
      {y | ring_regular (poly_ring k (:1)) y} o poly_const (k:A ring)`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `ring_localequiv (poly_ring (k:A ring) (:1))
      {y | ring_regular (poly_ring k (:1)) y} (a,b)`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
      {y | ring_regular (poly_ring k (:1)) y} b`] CURVE_ORD_MUL) THEN
  ASM_SIMP_TAC[] THEN
  ABBREV_TAC
   `vx = curve_ord (fraction_ring(poly_ring k (:1))) w
          (ring_fractionate (poly_ring k (:1))
             {y | ring_regular (poly_ring k (:1)) y}
             (poly_var (k:A ring) one))` THEN
  ABBREV_TAC
   `vf = curve_ord (fraction_ring(poly_ring k (:1))) w
          (ring_localequiv (poly_ring (k:A ring) (:1))
             {y | ring_regular (poly_ring k (:1)) y} (a,b))` THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Classification of the places of k(x)                                      *)
(* ------------------------------------------------------------------------- *)

let RATFUNC_PLACE_NOT_X = prove
 (`!(k:A ring) w.
        field k /\
        curve_place
         (k,fraction_ring(poly_ring k (:1)))
         (ring_fractionate (poly_ring k (:1))
            {y | ring_regular (poly_ring k (:1)) y} o poly_const k) w /\
        ~(ring_fractionate (poly_ring k (:1))
            {y | ring_regular (poly_ring k (:1)) y} (poly_var k one) IN w)
        ==> w = ratfunc_place_infty k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RATFUNC_BASICS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  MP_TAC(SPEC `k:A ring` RATFUNC_X) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_ord (fraction_ring(poly_ring k (:1))) w
     (ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring k (:1)) y} (poly_var (k:A ring) one))
    < &0`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
      `ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring k (:1)) y} o poly_const (k:A ring)`;
      `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
      `ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring k (:1)) y} (poly_var (k:A ring) one)`]
      CURVE_PLACE_MEM_ORD) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[INT_NOT_LE];
    ALL_TAC] THEN
  REWRITE_TAC[ratfunc_place_infty; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `f:((1->num)->A)#((1->num)->A)->bool` THEN
  ASM_CASES_TAC
   `(f:((1->num)->A)#((1->num)->A)->bool) IN
    ring_carrier(fraction_ring(poly_ring k (:1)))`
  THENL [ALL_TAC; ASM SET_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `f = ring_0(fraction_ring(poly_ring (k:A ring) (:1)))` THEN
  ASM_REWRITE_TAC[RATFUNC_DEGREE_0; INT_LE_REFL] THEN
  MP_TAC(ISPECL [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
    `ring_fractionate (poly_ring k (:1))
      {y | ring_regular (poly_ring k (:1)) y} o poly_const (k:A ring)`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `f:((1->num)->A)#((1->num)->A)->bool`] CURVE_PLACE_MEM_ORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `f:((1->num)->A)#((1->num)->A)->bool`] RATFUNC_ORD_NEG_X) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[INT_LE_0_MUL_NEG]);;

let RATFUNC_DEDEKIND_PLACE = prove
 (`!(k:A ring) P.
        field k /\ prime_ideal (poly_ring k (:1)) P /\
        ~(P = {ring_0(poly_ring k (:1))})
        ==> ?p. ring_irreducible (poly_ring k (:1)) p /\
                {f | f IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
                     (f = ring_0(fraction_ring(poly_ring k (:1))) \/
                      &0 <= dedekind_valuation
                             (poly_ring k (:1),
                              fraction_ring(poly_ring k (:1)))
                             (ring_fractionate (poly_ring k (:1))
                                {y | ring_regular (poly_ring k (:1)) y})
                             P f)} =
                ratfunc_place k p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:((1->num)->A)->bool`] RATFUNC_PRIME_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:(1->num)->A` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ratfunc_place]);;

let RATFUNC_PLACE_X = prove
 (`!(k:A ring) w.
        field k /\
        curve_place
         (k,fraction_ring(poly_ring k (:1)))
         (ring_fractionate (poly_ring k (:1))
            {y | ring_regular (poly_ring k (:1)) y} o poly_const k) w /\
        ring_fractionate (poly_ring k (:1))
          {y | ring_regular (poly_ring k (:1)) y} (poly_var k one) IN w
        ==> ?p. ring_irreducible (poly_ring k (:1)) p /\
                w = ratfunc_place k p`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RATFUNC_BASICS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN
   `IMAGE (ring_fractionate (poly_ring k (:1))
            {y | ring_regular (poly_ring k (:1)) y})
          (ring_carrier(poly_ring (k:A ring) (:1))) SUBSET w`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `q:(1->num)->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `q:(1->num)->A`] RATFUNC_FRACTIONATE_EXPAND)
        THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN
    ASM_SIMP_TAC[IN_SUBRING_POW; RATFUNC_POLY_COEFF_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `poly_ring (k:A ring) (:1)`;
    `fraction_ring(poly_ring (k:A ring) (:1))`;
    `poly_const (k:A ring):A->(1->num)->A`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
      {y | ring_regular (poly_ring k (:1)) y}`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `{y | y IN w /\
          (y = ring_0(fraction_ring(poly_ring (k:A ring) (:1))) \/
           ~(ring_inv (fraction_ring(poly_ring k (:1))) y IN w))}`]
    CURVE_PLACE_DEDEKIND_CENTRE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
      `ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring k (:1)) y} o poly_const (k:A ring)`;
      `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
      `{y | y IN w /\
            (y = ring_0(fraction_ring(poly_ring (k:A ring) (:1))) \/
             ~(ring_inv (fraction_ring(poly_ring k (:1))) y IN w))}`]
      CURVE_PLACE_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl)) THEN
  MATCH_MP_TAC RATFUNC_DEDEKIND_PLACE THEN ASM_REWRITE_TAC[]);;

let RATFUNC_PLACE_CASES = prove
 (`!(k:A ring) w.
        field k /\
        curve_place
         (k,fraction_ring(poly_ring k (:1)))
         (ring_fractionate (poly_ring k (:1))
            {y | ring_regular (poly_ring k (:1)) y} o poly_const k) w
        ==> w = ratfunc_place_infty k \/
            ?p. ring_irreducible (poly_ring k (:1)) p /\
                w = ratfunc_place k p`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC
   `ring_fractionate (poly_ring k (:1))
      {y | ring_regular (poly_ring k (:1)) y} (poly_var (k:A ring) one) IN
    (w:(((1->num)->A)#((1->num)->A)->bool)->bool)` THENL
   [DISJ2_TAC THEN MATCH_MP_TAC RATFUNC_PLACE_X;
    DISJ1_TAC THEN MATCH_MP_TAC RATFUNC_PLACE_NOT_X] THEN
  ASM_REWRITE_TAC[]);;

let RATFUNC_PLACE_INFTY_NE = prove
 (`!(k:A ring) p.
        field k /\ ring_irreducible (poly_ring k (:1)) p
        ==> ~(ratfunc_place_infty k = ratfunc_place k p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`; `poly_var (k:A ring) one`]
    RATFUNC_POLY_IN_RATFUNC_PLACE) THEN
  ASM_REWRITE_TAC[POLY_VAR_UNIV] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ratfunc_place_infty; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RATFUNC_DEGREE_X] THEN INT_ARITH_TAC);;

let RATFUNC_PLACE_ORD_POS = prove
 (`!(k:A ring) p a.
        field k /\ ring_irreducible (poly_ring k (:1)) p /\
        a IN ring_carrier(poly_ring k (:1)) /\
        ~(a = ring_0(poly_ring k (:1)))
        ==> (a IN ideal_generated (poly_ring k (:1)) {p} <=>
             &0 < curve_ord (fraction_ring(poly_ring k (:1)))
                   (ratfunc_place k p)
                   (ring_fractionate (poly_ring k (:1))
                      {y | ring_regular (poly_ring k (:1)) y} a))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RATFUNC_BASICS) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`] RATFUNC_IRREDUCIBLE_PRIME_IDEAL)
      THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_fractionate (poly_ring k (:1))
      {y | ring_regular (poly_ring k (:1)) y} (a:(1->num)->A) IN
    ring_carrier(fraction_ring(poly_ring k (:1))) /\
    ~(ring_fractionate (poly_ring k (:1))
       {y | ring_regular (poly_ring k (:1)) y} (a:(1->num)->A) =
      ring_0(fraction_ring(poly_ring k (:1))))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_FRACTIONATE_EQ_0] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[ratfunc_place] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `poly_ring (k:A ring) (:1)`;
    `fraction_ring(poly_ring (k:A ring) (:1))`;
    `poly_const (k:A ring):A->(1->num)->A`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
      {y | ring_regular (poly_ring k (:1)) y}`;
    `ideal_generated (poly_ring (k:A ring) (:1)) {p}`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
      {y | ring_regular (poly_ring k (:1)) y} a`] CURVE_ORD_DEDEKIND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC DEDEKIND_VALUATION_PRIME_IDEAL THEN ASM_REWRITE_TAC[]);;

let RATFUNC_PLACE_EQ_DIVIDES = prove
 (`!(k:A ring) p q.
        field k /\ ring_irreducible (poly_ring k (:1)) p /\
        ring_irreducible (poly_ring k (:1)) q /\
        ratfunc_place k p = ratfunc_place k q
        ==> ring_divides (poly_ring k (:1)) q p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(p:(1->num)->A) IN ring_carrier(poly_ring k (:1)) /\
    ~(p = ring_0(poly_ring k (:1))) /\
    (q:(1->num)->A) IN ring_carrier(poly_ring k (:1)) /\
    ~(q = ring_0(poly_ring k (:1)))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ring_irreducible]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM IN_IDEAL_GENERATED_SING_EQ] THEN
  ASM_SIMP_TAC[RATFUNC_PLACE_ORD_POS] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GSYM RATFUNC_PLACE_ORD_POS; IN_IDEAL_GENERATED_SELF]);;

let RATFUNC_PLACE_EQ = prove
 (`!(k:A ring) p q.
        field k /\ ring_irreducible (poly_ring k (:1)) p /\
        ring_irreducible (poly_ring k (:1)) q
        ==> (ratfunc_place k p = ratfunc_place k q <=>
             ring_associates (poly_ring k (:1)) p q)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(p:(1->num)->A) IN ring_carrier(poly_ring k (:1)) /\
    (q:(1->num)->A) IN ring_carrier(poly_ring k (:1))`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ring_irreducible]; ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[ring_associates] THEN CONJ_TAC THEN
    MATCH_MP_TAC RATFUNC_PLACE_EQ_DIVIDES THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN REWRITE_TAC[ratfunc_place] THEN
    MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `p:(1->num)->A`;
                   `q:(1->num)->A`] IDEALS_GENERATED_SING_EQ) THEN
    ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[RING_ASSOCIATES_SYM] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

let RATFUNC_POLY_IN_PLACE = prove
 (`!(k:A ring) w q.
        field k /\
        curve_place
         (k,fraction_ring(poly_ring k (:1)))
         (ring_fractionate (poly_ring k (:1))
            {y | ring_regular (poly_ring k (:1)) y} o poly_const k) w /\
        ~(w = ratfunc_place_infty k) /\ q IN ring_carrier(poly_ring k (:1))
        ==> ring_fractionate (poly_ring k (:1))
              {y | ring_regular (poly_ring k (:1)) y} q IN w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`] RATFUNC_PLACE_CASES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->A`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MATCH_MP_TAC RATFUNC_POLY_IN_RATFUNC_PLACE THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Points of k(x)                                                            *)
(* ------------------------------------------------------------------------- *)

let RATFUNC_PLACE_POINT_EQ = prove
 (`!(k:A ring) a b.
        field k /\ a IN ring_carrier k /\ b IN ring_carrier k
        ==> (ratfunc_place k
              (ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k a)) =
             ratfunc_place k
              (ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k b))
             <=> a = b)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  REWRITE_TAC[POLY_RING_CLAUSES] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `poly_sub (k:A ring) (poly_var k one) (poly_const k a)`;
    `poly_sub (k:A ring) (poly_var k one) (poly_const k b)`]
    RATFUNC_PLACE_EQ) THEN
  ASM_SIMP_TAC[RING_IRREDUCIBLE_X_MINUS_A; RING_ASSOCIATES_X_MINUS_A]);;

let RATFUNC_PLACE_POINT_NE_INFTY = prove
 (`!(k:A ring) a.
        field k /\ a IN ring_carrier k
        ==> ~(ratfunc_place k
               (ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k a)) =
              ratfunc_place_infty k)`,
  REWRITE_TAC[POLY_RING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`k:A ring`;
    `poly_sub (k:A ring) (poly_var k one) (poly_const k a)`]
    RATFUNC_PLACE_INFTY_NE) THEN
  ASM_SIMP_TAC[RING_IRREDUCIBLE_X_MINUS_A]);;

let RATFUNC_PLACE_POINT_CASES = prove
 (`!(k:A ring) w.
        algebraically_closed_field k /\
        curve_place
         (k,fraction_ring(poly_ring k (:1)))
         (ring_fractionate (poly_ring k (:1))
            {y | ring_regular (poly_ring k (:1)) y} o poly_const k) w
        ==> w = ratfunc_place_infty k \/
            ?a. a IN ring_carrier k /\
                w = ratfunc_place k
                     (ring_sub (poly_ring k (:1)) (poly_var k one)
                               (poly_const k a))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`k:A ring`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`] RATFUNC_PLACE_CASES) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(q ==> r) ==> p \/ q ==> p \/ r`) THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->A`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`]
    LINEAR_POLY_ASSOCIATE_X_MINUS_A) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[IRREDUCIBLE_ALGEBRAICALLY_CLOSED_FIELD]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[POLY_RING_CLAUSES] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`;
    `poly_sub (k:A ring) (poly_var k one) (poly_const k c)`]
    RATFUNC_PLACE_EQ) THEN
  ASM_SIMP_TAC[RING_IRREDUCIBLE_X_MINUS_A]);;

(* ------------------------------------------------------------------------- *)
(* Ord, degree and evaluation at the places of k(x)                          *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* k[x], k(x) and the prime ideals (p)                                       *)
(* ------------------------------------------------------------------------- *)

(* the standing facts about k[x] and k(x)                                    *)
(* an irreducible p generates a nonzero maximal ideal of k[x]                *)
let RATFUNC_IRREDUCIBLE_MAXIMAL_IDEAL = prove
 (`!(k:A ring) p.
        field k /\ ring_irreducible (poly_ring k (:1)) p
        ==> p IN ring_carrier(poly_ring k (:1)) /\
            ~(p = ring_0(poly_ring k (:1))) /\
            maximal_ideal (poly_ring k (:1))
              (ideal_generated (poly_ring k (:1)) {p}) /\
            prime_ideal (poly_ring k (:1))
              (ideal_generated (poly_ring k (:1)) {p}) /\
            ~(ideal_generated (poly_ring k (:1)) {p} =
              {ring_0(poly_ring k (:1))})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `p:(1->num)->A`]
    RING_IRREDUCIBLE_EQ_MAXIMAL_IDEAL) THEN
  ASM_SIMP_TAC[PID_POLY_RING] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL; IDEAL_GENERATED_EQ_0]);;

(* polynomials in k(x)                                                       *)
let RATFUNC_FRACTIONATE_POLY = prove
 (`!(k:A ring) q.
        field k /\ q IN ring_carrier(poly_ring k (:1))
        ==> ring_fractionate (poly_ring k (:1))
              {y | ring_regular (poly_ring k (:1)) y} q
            IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
            (ring_fractionate (poly_ring k (:1))
               {y | ring_regular (poly_ring k (:1)) y} q =
             ring_0(fraction_ring(poly_ring k (:1))) <=>
             q = ring_0(poly_ring k (:1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `poly_ring (k:A ring) (:1)` THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`poly_ring (k:A ring) (:1)`; `fraction_ring(poly_ring (k:A ring) (:1))`;
      `ring_fractionate (poly_ring (k:A ring) (:1))
         {y | ring_regular (poly_ring k (:1)) y}`;
      `q:(1->num)->A`] RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* ord at the finite places                                                  *)
(* ------------------------------------------------------------------------- *)

(* The adic valuation at (p)                                                 *)
let RATFUNC_ORD_PLACE = prove
 (`!(k:A ring) p f.
        field k /\ ring_irreducible (poly_ring k (:1)) p /\
        f IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
        ~(f = ring_0(fraction_ring(poly_ring k (:1))))
        ==> curve_ord (fraction_ring(poly_ring k (:1)))
                      (ratfunc_place k p) f =
            dedekind_valuation
             (poly_ring k (:1),fraction_ring(poly_ring k (:1)))
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y})
             (ideal_generated (poly_ring k (:1)) {p}) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`]
      RATFUNC_IRREDUCIBLE_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `poly_ring (k:A ring) (:1)`;
    `fraction_ring(poly_ring (k:A ring) (:1))`;
    `poly_const (k:A ring):A->(1->num)->A`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y}`;
    `ideal_generated (poly_ring (k:A ring) (:1)) {p}`;
    `f:((1->num)->A)#((1->num)->A)->bool`] CURVE_ORD_DEDEKIND) THEN
  ASM_REWRITE_TAC[ratfunc_place]);;

(* ord at (p) of a nonzero polynomial q: the exponent of (p) in (q)          *)
let RATFUNC_ORD_PLACE_POLY = prove
 (`!(k:A ring) p q.
        field k /\ ring_irreducible (poly_ring k (:1)) p /\
        q IN ring_carrier(poly_ring k (:1)) /\
        ~(q = ring_0(poly_ring k (:1)))
        ==> curve_ord (fraction_ring(poly_ring k (:1))) (ratfunc_place k p)
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} q) =
            &(ideal_valuation (poly_ring k (:1))
               (ideal_generated (poly_ring k (:1)) {p})
               (ideal_generated (poly_ring k (:1)) {q}))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`]
      RATFUNC_IRREDUCIBLE_MAXIMAL_IDEAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:(1->num)->A`] RATFUNC_FRACTIONATE_POLY) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `p:(1->num)->A`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} q`] RATFUNC_ORD_PLACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC DEDEKIND_VALUATION_IMAGE THEN ASM_REWRITE_TAC[]);;

let RATFUNC_ORD_PLACE_SELF = prove
 (`!(k:A ring) p.
        field k /\ ring_irreducible (poly_ring k (:1)) p
        ==> curve_ord (fraction_ring(poly_ring k (:1))) (ratfunc_place k p)
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} p) = &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`]
      RATFUNC_IRREDUCIBLE_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`; `p:(1->num)->A`]
    RATFUNC_ORD_PLACE_POLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`poly_ring (k:A ring) (:1)`;
    `ideal_generated (poly_ring (k:A ring) (:1)) {p}`;
    `ideal_generated (poly_ring (k:A ring) (:1)) {p}`]
    IDEAL_VALUATION_PRIME) THEN
  ASM_SIMP_TAC[]);;

(* the exponent of (p) in (q) is the n with p^n dividing q and p^(n+1) not   *)
let RATFUNC_IDEAL_VALUATION_POW = prove
 (`!(k:A ring) p q n.
        field k /\ ring_irreducible (poly_ring k (:1)) p /\
        q IN ring_carrier(poly_ring k (:1)) /\
        ~(q = ring_0(poly_ring k (:1))) /\
        ring_divides (poly_ring k (:1)) (ring_pow (poly_ring k (:1)) p n) q /\
        ~ring_divides (poly_ring k (:1))
           (ring_pow (poly_ring k (:1)) p (n + 1)) q
        ==> ideal_valuation (poly_ring k (:1))
              (ideal_generated (poly_ring k (:1)) {p})
              (ideal_generated (poly_ring k (:1)) {q}) = n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`]
      RATFUNC_IRREDUCIBLE_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`;
                 `ideal_generated (poly_ring (k:A ring) (:1)) {p}`;
                 `q:(1->num)->A`; `n:num`]
    DEDEKIND_IN_IDEAL_POW_VALUATION) THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`;
                 `ideal_generated (poly_ring (k:A ring) (:1)) {p}`;
                 `q:(1->num)->A`; `(n:num) + 1`]
    DEDEKIND_IN_IDEAL_POW_VALUATION) THEN
  ASM_SIMP_TAC[IDEAL_POW_PRINCIPAL; IN_IDEAL_GENERATED_SING_EQ; RING_POW] THEN
  ARITH_TAC);;

(* x - a is irreducible of degree 1                                          *)
let RATFUNC_X_MINUS_A = prove
 (`!(k:A ring) a.
        field k /\ a IN ring_carrier k
        ==> ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k a) IN
            ring_carrier(poly_ring k (:1)) /\
            ring_irreducible (poly_ring k (:1))
             (ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k a)) /\
            poly_deg k
             (ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k a)) =
            1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k a) =
    poly_sub k (poly_var k one) (poly_const (k:A ring) a)`
  SUBST1_TAC THENL [REWRITE_TAC[POLY_RING_CLAUSES]; ALL_TAC] THEN
  ASM_SIMP_TAC[POLY_X_MINUS_A_IN_CARRIER; RING_IRREDUCIBLE_X_MINUS_A;
               FIELD_IMP_INTEGRAL_DOMAIN; POLY_DEG_X_MINUS_A;
               FIELD_IMP_NONTRIVIAL_RING]);;

(* The root multiplicity of a in q is the n with (x - a)^n dividing q and (x *)
(* - a)^(n+1) not                                                            *)
let RATFUNC_ORD_POINT_POLY = prove
 (`!(k:A ring) a q n.
        field k /\ a IN ring_carrier k /\
        q IN ring_carrier(poly_ring k (:1)) /\
        ~(q = ring_0(poly_ring k (:1))) /\
        ring_divides (poly_ring k (:1))
         (ring_pow (poly_ring k (:1))
           (ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k a)) n)
         q /\
        ~(ring_divides (poly_ring k (:1))
           (ring_pow (poly_ring k (:1))
             (ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k a))
             (n + 1))
           q)
        ==> curve_ord (fraction_ring(poly_ring k (:1)))
             (ratfunc_place k
               (ring_sub (poly_ring k (:1)) (poly_var k one)
                         (poly_const k a)))
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} q) = &n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`] RATFUNC_X_MINUS_A) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const (k:A ring) a)`;
    `q:(1->num)->A`] RATFUNC_ORD_PLACE_POLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_OF_NUM_EQ] THEN
  MATCH_MP_TAC RATFUNC_IDEAL_VALUATION_POW THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* ord at the place at infinity                                              *)
(* ------------------------------------------------------------------------- *)

(* ratfunc_degree at 0, from RATFUNC_DEGREE_POLY                             *)
(* x and 1/x in k(x)                                                         *)
let RATFUNC_X_INV = prove
 (`!k:A ring.
        field k
        ==> ring_fractionate (poly_ring k (:1))
              {y | ring_regular (poly_ring k (:1)) y} (poly_var k one) IN
            ring_carrier(fraction_ring(poly_ring k (:1))) /\
            ~(ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} (poly_var k one) =
              ring_0(fraction_ring(poly_ring k (:1)))) /\
            ring_inv (fraction_ring(poly_ring k (:1)))
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} (poly_var k one)) IN
            ring_carrier(fraction_ring(poly_ring k (:1))) /\
            ~(ring_inv (fraction_ring(poly_ring k (:1)))
               (ring_fractionate (poly_ring k (:1))
                  {y | ring_regular (poly_ring k (:1)) y} (poly_var k one)) =
              ring_0(fraction_ring(poly_ring k (:1)))) /\
            ratfunc_degree k
             (ring_inv (fraction_ring(poly_ring k (:1)))
               (ring_fractionate (poly_ring k (:1))
                  {y | ring_regular (poly_ring k (:1)) y} (poly_var k one))) =
            -- &1`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `poly_var (k:A ring) one`]
      RATFUNC_FRACTIONATE_POLY) THEN
  ASM_REWRITE_TAC[POLY_VAR_UNIV] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_DEGREE_X) THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_DEGREE_0) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `~(ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring k (:1)) y} (poly_var (k:A ring) one) =
      ring_0(fraction_ring(poly_ring k (:1))))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC
     `ratfunc_degree k
       (ring_fractionate (poly_ring k (:1))
         {y | ring_regular (poly_ring k (:1)) y}
         (poly_var (k:A ring) one)) = &1` THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; RATFUNC_DEGREE_INV]);;

(* Every f: both sides are 0 at 0 *)
let RATFUNC_ORD_INFTY = prove
 (`!(k:A ring) f.
        field k /\ f IN ring_carrier(fraction_ring(poly_ring k (:1)))
        ==> curve_ord (fraction_ring(poly_ring k (:1)))
                      (ratfunc_place_infty k) f =
            --(ratfunc_degree k f)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `f = ring_0(fraction_ring(poly_ring (k:A ring) (:1)))` THENL
   [ASM_SIMP_TAC[CURVE_ORD_0; RATFUNC_DEGREE_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_X_INV) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
    `ratfunc_place_infty (k:A ring)`;
    `\x:((1->num)->A)#((1->num)->A)->bool. --(ratfunc_degree (k:A ring) x)`]
   CURVE_ORD_UNIQUE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[CURVE_PLACE_RATFUNC_PLACE_INFTY];
      ASM_SIMP_TAC[RATFUNC_DEGREE_MUL] THEN INT_ARITH_TAC;
      EXISTS_TAC
       `ring_inv (fraction_ring(poly_ring k (:1)))
          (ring_fractionate (poly_ring k (:1))
             {y | ring_regular (poly_ring k (:1)) y}
             (poly_var (k:A ring) one))` THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      REWRITE_TAC[ratfunc_place_infty; IN_ELIM_THM] THEN
      SIMP_TAC[] THEN INT_ARITH_TAC];
    DISCH_THEN(MP_TAC o SPEC `f:((1->num)->A)#((1->num)->A)->bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)]);;

let RATFUNC_ORD_INFTY_X = prove
 (`!k:A ring.
        field k
        ==> curve_ord (fraction_ring(poly_ring k (:1)))
             (ratfunc_place_infty k)
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} (poly_var k one)) =
            -- &1`,
  REPEAT STRIP_TAC THEN MP_TAC(ISPEC `k:A ring` RATFUNC_X_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RATFUNC_ORD_INFTY; RATFUNC_DEGREE_X]);;

let RATFUNC_ORD_X_NONNEG = prove
 (`!(k:A ring) w.
        field k /\
        curve_place
         (k,fraction_ring(poly_ring k (:1)))
         (ring_fractionate (poly_ring k (:1))
            {y | ring_regular (poly_ring k (:1)) y} o poly_const k) w /\
        ~(w = ratfunc_place_infty k)
        ==> &0 <= curve_ord (fraction_ring(poly_ring k (:1))) w
                  (ring_fractionate (poly_ring k (:1))
                     {y | ring_regular (poly_ring k (:1)) y}
                     (poly_var k one))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} (poly_var k one)`]
   CURVE_PLACE_ORD_NONNEG) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
                 `poly_var (k:A ring) one`] RATFUNC_POLY_IN_PLACE) THEN
  ASM_REWRITE_TAC[POLY_VAR_UNIV]);;

let RATFUNC_ORD_INFTY_POLY = prove
 (`!(k:A ring) q.
        field k /\ q IN ring_carrier(poly_ring k (:1)) /\
        ~(q = ring_0(poly_ring k (:1)))
        ==> curve_ord (fraction_ring(poly_ring k (:1)))
             (ratfunc_place_infty k)
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} q) =
            --(&(poly_deg k q))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:(1->num)->A`] RATFUNC_FRACTIONATE_POLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[RATFUNC_ORD_INFTY; RATFUNC_DEGREE_POLY]);;

(* ------------------------------------------------------------------------- *)
(* The degree of the place at infinity                                       *)
(* ------------------------------------------------------------------------- *)

(* b a = c with b nonzero gives a = c / b                                    *)
let FIELD_MUL_LCANCEL_INV = prove
 (`!(f:A ring) a b c.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        ~(b = ring_0 f) /\ ring_mul f b a = c
        ==> a = ring_mul f (ring_inv f b) c`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV; RING_MUL_LID]);;

(* k and any z with x in k(z) generate k(x)                                  *)
let RATFUNC_SUBFIELD_GENERATED = prove
 (`!(k:A ring) z.
        field k /\
        ring_fractionate (poly_ring k (:1))
          {y | ring_regular (poly_ring k (:1)) y} (poly_var k one) IN
        ring_carrier
         (subfield_generated (fraction_ring(poly_ring k (:1)))
           (z INSERT
            IMAGE (ring_fractionate (poly_ring k (:1))
                     {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
                  (ring_carrier k)))
        ==> subfield_generated (fraction_ring(poly_ring k (:1)))
             (z INSERT
              IMAGE (ring_fractionate (poly_ring k (:1))
                       {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
                    (ring_carrier k)) =
            fraction_ring(poly_ring k (:1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier(poly_ring k (:1))
        ==> ring_fractionate (poly_ring k (:1))
              {y | ring_regular (poly_ring k (:1)) y} a IN
            ring_carrier
             (subfield_generated (fraction_ring(poly_ring k (:1)))
               (z INSERT
                IMAGE (ring_fractionate (poly_ring k (:1))
                         {y | ring_regular (poly_ring k (:1)) y} o
                       poly_const (k:A ring))
                      (ring_carrier k)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`poly_ring (k:A ring) (:1)`; `fraction_ring(poly_ring (k:A ring) (:1))`;
      `ring_fractionate (poly_ring (k:A ring) (:1))
         {y | ring_regular (poly_ring k (:1)) y}`;
      `poly_var (k:A ring) one INSERT
       IMAGE (poly_const k) (ring_carrier k)`;
      `ring_carrier
        (subfield_generated (fraction_ring(poly_ring k (:1)))
          (z INSERT
           IMAGE (ring_fractionate (poly_ring k (:1))
                    {y | ring_regular (poly_ring k (:1)) y} o
                  poly_const (k:A ring))
                 (ring_carrier k)))`]
     RING_HOMOMORPHISM_SUBRING_GENERATED_SUBSET) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[SUBRING_SUBFIELD_GENERATED; POLY_SUBRING_GENERATED_1] THEN
    REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN
    X_GEN_TAC `a:(1->num)->A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`fraction_ring(poly_ring (k:A ring) (:1))`;
      `z INSERT
       IMAGE (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} o
              poly_const (k:A ring))
             (ring_carrier k)`]
     SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
    REWRITE_TAC[SUBSET; IN_INTER] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `poly_const (k:A ring) x:(1->num)->A`]
        RATFUNC_FRACTIONATE_POLY) THEN
      ASM_SIMP_TAC[POLY_CONST];
      REWRITE_TAC[IN_INSERT; IN_IMAGE; o_THM] THEN DISJ2_TAC THEN
      EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[SUBFIELD_GENERATED_SUPERSET; SUBSET] THEN
  X_GEN_TAC `u:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `u:((1->num)->A)#((1->num)->A)->bool` o
    CONJUNCT2 o CONJUNCT2 o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(1->num)->A`
   (X_CHOOSE_THEN `b:(1->num)->A` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:(1->num)->A`] RATFUNC_FRACTIONATE_POLY) THEN
  MP_TAC(ISPECL [`k:A ring`; `b:(1->num)->A`] RATFUNC_FRACTIONATE_POLY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`fraction_ring(poly_ring (k:A ring) (:1))`;
    `u:((1->num)->A)#((1->num)->A)->bool`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} b`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} a`] FIELD_MUL_LCANCEL_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_MUL_IN_SUBFIELD_GENERATED THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC RING_INV_IN_SUBFIELD_GENERATED THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED]);;

let RATFUNC_PLACE_DEGREE_INFTY = prove
 (`!k:A ring.
        field k
        ==> curve_place_degree
             (k,fraction_ring(poly_ring k (:1)))
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
             (ratfunc_place_infty k) = 1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_X_INV) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(fraction_ring(poly_ring k (:1)))
        ==> z IN ring_carrier
                  (subfield_generated (fraction_ring(poly_ring k (:1)))
                    (z INSERT
                     IMAGE (ring_fractionate (poly_ring k (:1))
                              {y | ring_regular (poly_ring k (:1)) y} o
                            poly_const (k:A ring))
                           (ring_carrier k)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`fraction_ring(poly_ring (k:A ring) (:1))`;
      `z INSERT
       IMAGE (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} o
              poly_const (k:A ring))
             (ring_carrier k)`]
     SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
    REWRITE_TAC[SUBSET; IN_INTER] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IN_INSERT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} (poly_var k one)`]
   RATFUNC_SUBFIELD_GENERATED) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `ring_inv (fraction_ring(poly_ring k (:1)))
      (ring_fractionate (poly_ring (k:A ring) (:1))
         {y | ring_regular (poly_ring k (:1)) y} (poly_var k one))`]
   RATFUNC_SUBFIELD_GENERATED) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [SUBGOAL_THEN
     `ring_inv (fraction_ring(poly_ring k (:1)))
       (ring_inv (fraction_ring(poly_ring k (:1)))
         (ring_fractionate (poly_ring (k:A ring) (:1))
            {y | ring_regular (poly_ring k (:1)) y} (poly_var k one))) IN
      ring_carrier
       (subfield_generated (fraction_ring(poly_ring k (:1)))
         (ring_inv (fraction_ring(poly_ring k (:1)))
           (ring_fractionate (poly_ring (k:A ring) (:1))
              {y | ring_regular (poly_ring k (:1)) y} (poly_var k one))
          INSERT
          IMAGE (ring_fractionate (poly_ring k (:1))
                   {y | ring_regular (poly_ring k (:1)) y} o
                 poly_const k)
                (ring_carrier k)))`
    MP_TAC THENL
     [MATCH_MP_TAC RING_INV_IN_SUBFIELD_GENERATED THEN
      ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED];
      ASM_SIMP_TAC[RING_INV_INV; FIELD_UNIT]];
    REPEAT DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} (poly_var k one)`;
    `ratfunc_place_infty (k:A ring)`;
    `ring_inv (fraction_ring(poly_ring k (:1)))
      (ring_fractionate (poly_ring (k:A ring) (:1))
         {y | ring_regular (poly_ring k (:1)) y} (poly_var k one))`]
   CURVE_PLACE_DEGREE_BOUND) THEN
  ASM_SIMP_TAC[EXTENSION_DEGREE_REFL; FINITE_EXTENSION_ISOMORPHISM;
               RING_ISOMORPHISM_I; CURVE_PLACE_RATFUNC_PLACE_INFTY] THEN
  ANTS_TAC THENL [ALL_TAC; ARITH_TAC] THEN
  MP_TAC(ISPECL
   [`fraction_ring(poly_ring (k:A ring) (:1))`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} (poly_var k one)`]
   RING_INV_INV) THEN
  ASM_SIMP_TAC[FIELD_UNIT] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[ratfunc_place_infty; IN_ELIM_THM; RATFUNC_DEGREE_X] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The degree of a finite place: its residue field is k[x]/(p)               *)
(* ------------------------------------------------------------------------- *)

(* k[x]/(p) has degree poly_deg p over k (through a monic associate of p)    *)
let RATFUNC_KRONECKER_DEGREE = prove
 (`!(k:A ring) p.
        field k /\ ring_irreducible (poly_ring k (:1)) p
        ==> field_extension
             (k,quotient_ring (poly_ring k (:1))
                  (ideal_generated (poly_ring k (:1)) {p}))
             (ring_coset (poly_ring k (:1))
                (ideal_generated (poly_ring k (:1)) {p}) o poly_const k) /\
            extension_degree
             (k,quotient_ring (poly_ring k (:1))
                  (ideal_generated (poly_ring k (:1)) {p}))
             (ring_coset (poly_ring k (:1))
                (ideal_generated (poly_ring k (:1)) {p}) o poly_const k) =
            poly_deg k p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`]
    FIELD_MONIC_IRREDUCIBLE_ASSOCIATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(1->num)->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`]
      RATFUNC_IRREDUCIBLE_MAXIMAL_IDEAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:(1->num)->A`]
      RATFUNC_IRREDUCIBLE_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ideal_generated (poly_ring k (:1)) {p} =
    ideal_generated (poly_ring (k:A ring) (:1)) {q}`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `p:(1->num)->A`;
                   `q:(1->num)->A`] IDEALS_GENERATED_SING_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_MESON_TAC[RING_ASSOCIATES_SYM];
    ALL_TAC] THEN
  UNDISCH_TAC
   `poly_deg k (q:(1->num)->A) = poly_deg (k:A ring) (p:(1->num)->A)` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:(1->num)->A`] KRONECKER_EXTENSION_DEGREE) THEN
  ASM_REWRITE_TAC[poly_quotient; poly_quotient_const]);;

(* the residue field of the valuation ring of a Dedekind domain s at Q is    *)
(* s/Q (the residue part of DEDEKIND_VALUATION_RING_LOCAL_INDICES, here with *)
(* no base ring)                                                             *)
let DEDEKIND_VALUATION_RESIDUE_ISOMORPHISM = prove
 (`!(s:B ring) (l:C ring) i Q n.
        dedekind_domain s /\ field_of_fractions(s,l) i /\
        prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
        maximal_ideal
         (subring_generated l
           {x | x IN ring_carrier l /\
                (x = ring_0 l \/ &0 <= dedekind_valuation (s,l) i Q x)}) n
        ==> ?g. ring_isomorphism
                 (quotient_ring s Q,
                  quotient_ring
                   (subring_generated l
                     {x | x IN ring_carrier l /\
                          (x = ring_0 l \/
                           &0 <= dedekind_valuation (s,l) i Q x)}) n) g /\
                !b. b IN ring_carrier s
                    ==> g(ring_coset s Q b) =
                        ring_coset
                         (subring_generated l
                           {x | x IN ring_carrier l /\
                                (x = ring_0 l \/
                                 &0 <= dedekind_valuation (s,l) i Q x)}) n
                         (i b)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `W = {x | x IN ring_carrier l /\
             (x = ring_0 l \/
              &0 <= dedekind_valuation (s,l) (i:B->C) Q x)}` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> concl th = `ring_monomorphism(s,l) (i:B->C)`)) THEN
  SUBGOAL_THEN `!b:B. b IN ring_carrier s ==> (i:B->C) b IN ring_carrier l`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `valuation_subring l (W:C->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN MATCH_MP_TAC VALUATION_SUBRING_DEDEKIND_VALUATION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring] o
    check (fun th -> concl th = `valuation_subring l (W:C->bool)`)) THEN
  SUBGOAL_THEN `!x:C. x IN W ==> x IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. b IN ring_carrier s ==> (i:B->C) b IN W /\ (i b IN n <=> b IN Q)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "W" THEN
    MATCH_MP_TAC DEDEKIND_VALUATION_RING_CENTRE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism(s,subring_generated l W) (i:B->C)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_INTO_SUBRING THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `{y | y IN ring_carrier s /\ (i:B->C) y IN n} = Q`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `y:B` THEN
    ASM_CASES_TAC `(y:B) IN ring_carrier s` THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[PRIME_IDEAL_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (subring_generated l (W:C->bool)) n`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `field(quotient_ring s (Q:B->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING; PRIME_IMP_RING_IDEAL;
                 DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B ring`; `subring_generated l (W:C->bool)`;
                 `i:B->C`; `n:C->bool`] RESIDUE_DEGREE_QUOTIENT_RING) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  DISCH_THEN(X_CHOOSE_THEN `ph:(B->bool)->(C->bool)`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  EXISTS_TAC `ph:(B->bool)->(C->bool)` THEN ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[RING_ISOMORPHISM_MONOMORPHISM_ALT] THEN
  ASM_SIMP_TAC[CONJUNCT1 QUOTIENT_RING; SUBSET; FORALL_IN_GSPEC;
               CARRIER_SUBRING_GENERATED_SUBRING; PRIME_IMP_RING_IDEAL] THEN
  X_GEN_TAC `x:C` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?a b:B. a IN ring_carrier s /\ b IN ring_carrier s /\ ~(b IN Q) /\
            ring_mul l ((i:B->C) b) x = i a`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:B ring`; `l:C ring`; `i:B->C`; `Q:B->bool`; `x:C`]
      DEDEKIND_VALUATION_POS) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `(x:C) IN W` THEN EXPAND_TAC "W" THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?b':B. b' IN ring_carrier s /\
           ring_sub s (ring_1 s) (ring_mul s b b') IN Q`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `ring_coset s Q (b:B)` o CONJUNCT2 o
      GEN_REWRITE_RULE I [field] o check (fun th ->
        concl th = `field(quotient_ring s (Q:B->bool))`)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[CONJUNCT1 QUOTIENT_RING; QUOTIENT_RING_0;
                   PRIME_IMP_RING_IDEAL; RING_COSET_EQ_IDEAL;
                   IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[CONJUNCT1 QUOTIENT_RING; PRIME_IMP_RING_IDEAL;
                 EXISTS_IN_GSPEC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b':B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `b':B` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) &&
      can (find_term ((=) `ring_1(quotient_ring s (Q:B->bool))`))
          (concl th))) THEN
    ASM_SIMP_TAC[QUOTIENT_RING_MUL; QUOTIENT_RING_1; PRIME_IMP_RING_IDEAL;
                 RING_COSET_EQ; RING_MUL; RING_1] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`;
                   `ring_sub s (ring_mul s b b') (ring_1 s):B`]
      IN_RING_IDEAL_NEG) THEN
    ASM_SIMP_TAC[RING_NEG_SUB; RING_MUL; RING_1; PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `ring_coset s Q (ring_mul s (a:B) b')` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `ring_mul s (a:B) b'` THEN
    ASM_SIMP_TAC[RING_MUL]] THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  MP_TAC(ISPECL [`subring_generated l (W:C->bool)`; `n:C->bool`;
                 `x:C`; `(i:B->C)(ring_mul s a b')`] RING_COSET_EQ) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; RING_MUL] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RING_SUB_SUBRING_GENERATED] THEN
  SUBGOAL_THEN
   `ring_sub l x ((i:B->C)(ring_mul s a b')) =
    ring_mul l x (i(ring_sub s (ring_1 s) (ring_mul s b b')))`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) &&
      lhs(concl th) = `ring_mul l ((i:B->C) b) x`)) THEN
    FIRST_ASSUM(fun th0 ->
      let th = check (fun th -> concl th = `ring_homomorphism(s,l) (i:B->C)`)
                     th0 in
      MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP t th))
       [RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_SUB;
        RING_HOMOMORPHISM_1]) THEN
    ASM_SIMP_TAC[RING_1; RING_MUL] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(RING_RULE
     `!r x p q:C. ring_sub r x (ring_mul r (ring_mul r p x) q) =
                  ring_mul r x (ring_sub r (ring_1 r) (ring_mul r p q))`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated l (W:C->bool)`; `n:C->bool`; `x:C`;
                 `(i:B->C)(ring_sub s (ring_1 s) (ring_mul s b b'))`]
    IN_RING_IDEAL_LMUL) THEN
  REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; RING_SUB; RING_MUL;
               RING_1]);;

(* the residue field at (p) is k[x]/(p)                                      *)
let RATFUNC_RESIDUE_ISOMORPHISM = prove
 (`!(k:A ring) p n.
        field k /\ ring_irreducible (poly_ring k (:1)) p /\
        maximal_ideal
         (subring_generated (fraction_ring(poly_ring k (:1)))
           (ratfunc_place k p)) n
        ==> ?g. ring_isomorphism
                 (quotient_ring (poly_ring k (:1))
                    (ideal_generated (poly_ring k (:1)) {p}),
                  quotient_ring
                   (subring_generated (fraction_ring(poly_ring k (:1)))
                     (ratfunc_place k p)) n) g /\
                !a. a IN ring_carrier(poly_ring k (:1))
                    ==> g(ring_coset (poly_ring k (:1))
                            (ideal_generated (poly_ring k (:1)) {p}) a) =
                        ring_coset
                         (subring_generated (fraction_ring(poly_ring k (:1)))
                           (ratfunc_place k p)) n
                         (ring_fractionate (poly_ring k (:1))
                            {y | ring_regular (poly_ring k (:1)) y} a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ratfunc_place] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`]
      RATFUNC_IRREDUCIBLE_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC DEDEKIND_VALUATION_RESIDUE_ISOMORPHISM THEN ASM_REWRITE_TAC[]);;

let RATFUNC_PLACE_DEGREE = prove
 (`!(k:A ring) p.
        field k /\ ring_irreducible (poly_ring k (:1)) p
        ==> curve_place_degree
             (k,fraction_ring(poly_ring k (:1)))
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
             (ratfunc_place k p) = poly_deg k p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`]
      RATFUNC_IRREDUCIBLE_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`] RATFUNC_KRONECKER_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`] CURVE_PLACE_RATFUNC_PLACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
    `ratfunc_place (k:A ring) p`] CURVE_PLACE_MAXIMAL_IDEAL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC
   `n:(((1->num)->A)#((1->num)->A)->bool)->bool`) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
    `ratfunc_place (k:A ring) p`;
    `n:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   CURVE_PLACE_DEGREE_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `p:(1->num)->A`;
    `n:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   RATFUNC_RESIDUE_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `g:(((1->num)->A)->bool)->
      ((((1->num)->A)#((1->num)->A)->bool)->bool)` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `field(quotient_ring (poly_ring k (:1))
           (ideal_generated (poly_ring (k:A ring) (:1)) {p})) /\
    field(quotient_ring
           (subring_generated (fraction_ring(poly_ring k (:1)))
             (ratfunc_place k p))
           (n:(((1->num)->A)#((1->num)->A)->bool)->bool))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING; MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `extension_degree
     (k,quotient_ring
         (subring_generated (fraction_ring(poly_ring k (:1)))
           (ratfunc_place k p))
         (n:(((1->num)->A)#((1->num)->A)->bool)->bool))
     ((g:(((1->num)->A)->bool)->
         ((((1->num)->A)#((1->num)->A)->bool)->bool)) o
      ring_coset (poly_ring k (:1))
        (ideal_generated (poly_ring k (:1)) {p}) o poly_const k)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EXTENSION_DEGREE_EQ_IMAGE THEN MATCH_MP_TAC IMAGE_EQ THEN
    ASM_SIMP_TAC[o_THM; POLY_CONST];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_coset (poly_ring k (:1))
       (ideal_generated (poly_ring (k:A ring) (:1)) {p}) o poly_const k`;
    `g:(((1->num)->A)->bool)->((((1->num)->A)#((1->num)->A)->bool)->bool)`;
    `k:A ring`;
    `quotient_ring (poly_ring k (:1))
       (ideal_generated (poly_ring (k:A ring) (:1)) {p})`;
    `quotient_ring
       (subring_generated (fraction_ring(poly_ring k (:1)))
         (ratfunc_place k p))
       (n:(((1->num)->A)#((1->num)->A)->bool)->bool)`]
   EXTENSION_DEGREE_TOWER_LAW) THEN
  ASM_SIMP_TAC[FIELD_EXTENSION_ISOMORPHISM; EXTENSION_DEGREE_ISOMORPHISM] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[MULT_CLAUSES]);;

let RATFUNC_PLACE_DEGREE_NONZERO = prove
 (`!(k:A ring) w.
        field k /\
        curve_place
         (k,fraction_ring(poly_ring k (:1)))
         (ring_fractionate (poly_ring k (:1))
            {y | ring_regular (poly_ring k (:1)) y} o poly_const k) w
        ==> ~(curve_place_degree
               (k,fraction_ring(poly_ring k (:1)))
               (ring_fractionate (poly_ring k (:1))
                  {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
               w = 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    RATFUNC_PLACE_CASES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `curve_place_degree
     (k,fraction_ring(poly_ring k (:1)))
     (ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
     (w:(((1->num)->A)#((1->num)->A)->bool)->bool) = 0` THEN
  ASM_SIMP_TAC[RATFUNC_PLACE_DEGREE_INFTY; RATFUNC_PLACE_DEGREE;
               IRREDUCIBLE_IMP_POLY_DEG_NZ; ARITH_EQ]);;

let RATFUNC_PLACE_DEGREE_ALGCLOSED = prove
 (`!(k:A ring) w.
        algebraically_closed_field k /\
        curve_place
         (k,fraction_ring(poly_ring k (:1)))
         (ring_fractionate (poly_ring k (:1))
            {y | ring_regular (poly_ring k (:1)) y} o poly_const k) w
        ==> curve_place_degree
             (k,fraction_ring(poly_ring k (:1)))
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
             w = 1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   CURVE_PLACE_DEGREE_ALGCLOSED) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    RATFUNC_PLACE_DEGREE_NONZERO) THEN
  ASM_REWRITE_TAC[]);;

let RATFUNC_PLACE_POINT_DEGREE = prove
 (`!(k:A ring) a.
        field k /\ a IN ring_carrier k
        ==> curve_place_degree
             (k,fraction_ring(poly_ring k (:1)))
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
             (ratfunc_place k
               (ring_sub (poly_ring k (:1)) (poly_var k one)
                         (poly_const k a))) = 1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`] RATFUNC_X_MINUS_A) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RATFUNC_PLACE_DEGREE]);;

(* ------------------------------------------------------------------------- *)
(* Evaluation at x - a and at infinity                                       *)
(* ------------------------------------------------------------------------- *)

(* polynomials lie in a finite place, whose maximal ideal meets k[x] in (p)  *)
let RATFUNC_PLACE_CENTRE = prove
 (`!(k:A ring) p n b.
        field k /\ ring_irreducible (poly_ring k (:1)) p /\
        maximal_ideal
         (subring_generated (fraction_ring(poly_ring k (:1)))
           (ratfunc_place k p)) n /\
        b IN ring_carrier(poly_ring k (:1))
        ==> ring_fractionate (poly_ring k (:1))
              {y | ring_regular (poly_ring k (:1)) y} b IN
            ratfunc_place k p /\
            (ring_fractionate (poly_ring k (:1))
               {y | ring_regular (poly_ring k (:1)) y} b IN n <=>
             b IN ideal_generated (poly_ring k (:1)) {p})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ratfunc_place] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`]
      RATFUNC_IRREDUCIBLE_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC DEDEKIND_VALUATION_RING_CENTRE THEN ASM_REWRITE_TAC[]);;

let RATFUNC_EVAL_POINT_POLY = prove
 (`!(k:A ring) a q.
        field k /\ a IN ring_carrier k /\ q IN ring_carrier(poly_ring k (:1))
        ==> curve_eval (k,fraction_ring(poly_ring k (:1)))
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
             (ratfunc_place k
               (ring_sub (poly_ring k (:1)) (poly_var k one)
                         (poly_const k a)))
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} q) =
            poly_eval k q a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`] RATFUNC_X_MINUS_A) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const (k:A ring) a)`]
   CURVE_PLACE_RATFUNC_PLACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
    `ratfunc_place (k:A ring)
      (ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k a))`]
   CURVE_PLACE_MAXIMAL_IDEAL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC
   `n:(((1->num)->A)#((1->num)->A)->bool)->bool`) THEN
  MATCH_MP_TAC CURVE_EVAL_UNIQUE THEN
  EXISTS_TAC `n:(((1->num)->A)#((1->num)->A)->bool)->bool` THEN
  ASM_REWRITE_TAC[POLY_EVAL; o_THM] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const (k:A ring) a)`;
    `n:(((1->num)->A)#((1->num)->A)->bool)->bool`; `q:(1->num)->A`]
   RATFUNC_PLACE_CENTRE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`poly_ring (k:A ring) (:1)`; `fraction_ring(poly_ring (k:A ring) (:1))`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y}`] RING_HOMOMORPHISM_SUB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`poly_const k (poly_eval k q (a:A)):(1->num)->A`; `q:(1->num)->A`]) THEN
  ASM_REWRITE_TAC[POLY_CONST; POLY_EVAL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const (k:A ring) a)`;
    `n:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `ring_sub (poly_ring k (:1)) (poly_const k (poly_eval k q (a:A))) q`]
   RATFUNC_PLACE_CENTRE) THEN
  ASM_SIMP_TAC[RING_SUB; POLY_CONST; POLY_EVAL] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
  ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ] THEN
  MP_TAC(ISPECL
   [`poly_ring (k:A ring) (:1)`; `q:(1->num)->A`;
    `poly_const k (poly_eval k q (a:A)):(1->num)->A`] RING_NEG_SUB) THEN
  ASM_REWRITE_TAC[POLY_CONST; POLY_EVAL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_DIVIDES_NEG THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `q:(1->num)->A`]
    POLY_DIVIDES_X_MINUS_A) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[POLY_RING_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* Principal divisors of k(x)                                                *)
(* ------------------------------------------------------------------------- *)

(* the standing facts on k[x] and k(x) for a field k *)
let RATFUNC_BASICS_UFD = prove
 (`!k:A ring.
        field k
        ==> integral_domain k /\ ~(trivial_ring k) /\
            integral_domain(poly_ring k (:1)) /\
            PID(poly_ring k (:1)) /\ UFD(poly_ring k (:1)) /\
            dedekind_domain(poly_ring k (:1)) /\
            field(fraction_ring(poly_ring k (:1))) /\
            field_of_fractions
             (poly_ring k (:1),fraction_ring(poly_ring k (:1)))
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y}) /\
            ring_monomorphism
             (poly_ring k (:1),fraction_ring(poly_ring k (:1)))
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y}) /\
            ring_homomorphism
             (poly_ring k (:1),fraction_ring(poly_ring k (:1)))
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y}) /\
            field_extension
             (k,fraction_ring(poly_ring k (:1)))
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} o poly_const k)`,
  GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; FIELD_IMP_NONTRIVIAL_RING] THEN
  SUBGOAL_THEN `integral_domain(poly_ring (k:A ring) (:1))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POLY_RING; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PID_POLY_RING; PID_IMP_DEDEKIND; PID_IMP_UFD; FRACTION_FIELD;
               FIELD_OF_FRACTIONS_FRACTION_RING;
               RING_MONOMORPHISM_FRACTIONATE;
               RING_MONOMORPHISM_IMP_HOMOMORPHISM; field_extension] THEN
  MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
  EXISTS_TAC `poly_ring (k:A ring) (:1)` THEN
  REWRITE_TAC[RING_MONOMORPHISM_POLY_CONST; RING_MONOMORPHISM_FRACTIONATE]);;

(* polynomials as elements of k(x) *)
(* an irreducible p generates a nonzero prime ideal of k[x] *)
let RATFUNC_IRREDUCIBLE = prove
 (`!(k:A ring) p.
        field k /\ ring_irreducible (poly_ring k (:1)) p
        ==> p IN ring_carrier(poly_ring k (:1)) /\
            ~(p = ring_0(poly_ring k (:1))) /\
            ~(ring_unit (poly_ring k (:1)) p) /\
            prime_ideal (poly_ring k (:1))
             (ideal_generated (poly_ring k (:1)) {p}) /\
            ~(ideal_generated (poly_ring k (:1)) {p} =
              {ring_0(poly_ring k (:1))})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
  ASM_REWRITE_TAC[IDEAL_GENERATED_EQ_0] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RATFUNC_BASICS_UFD) THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `p:(1->num)->A`]
    RING_PRIME_IDEAL) THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `p:(1->num)->A`]
    PID_IRREDUCIBLE_EQ_PRIME) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* ord of an irreducible p: 1 at its place, -deg p at infinity, else 0 *)
let RATFUNC_ORD_IRREDUCIBLE = prove
 (`!(k:A ring) p w.
        field k /\ ring_irreducible (poly_ring k (:1)) p /\
        curve_place
         (k,fraction_ring(poly_ring k (:1)))
         (ring_fractionate (poly_ring k (:1))
            {y | ring_regular (poly_ring k (:1)) y} o poly_const k) w
        ==> curve_ord (fraction_ring(poly_ring k (:1))) w
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} p) =
            (if w = ratfunc_place k p then &1 else &0) -
            (if w = ratfunc_place_infty k then &(poly_deg k p) else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RATFUNC_BASICS_UFD) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`] RATFUNC_IRREDUCIBLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`] RATFUNC_FRACTIONATE_POLY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    RATFUNC_PLACE_CASES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
   (X_CHOOSE_THEN `q:(1->num)->A` (CONJUNCTS_THEN2 ASSUME_TAC
     SUBST_ALL_TAC))) THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`] RATFUNC_PLACE_INFTY_NE) THEN
    MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`] RATFUNC_ORD_INFTY_POLY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:(1->num)->A`] RATFUNC_IRREDUCIBLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:(1->num)->A`] RATFUNC_PLACE_INFTY_NE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `ratfunc_place (k:A ring) q = ratfunc_place k p` THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`] RATFUNC_PLACE_INFTY_NE) THEN
    MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`] RATFUNC_ORD_PLACE_SELF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:(1->num)->A`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} p`] RATFUNC_ORD_PLACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `~((p:(1->num)->A) IN ideal_generated (poly_ring k (:1)) {q})`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(ratfunc_place (k:A ring) q = ratfunc_place k p)` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `q:(1->num)->A`; `p:(1->num)->A`]
      RATFUNC_PLACE_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_NONUNIT_DIVIDES_IRREDUCIBLE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`poly_ring (k:A ring) (:1)`; `fraction_ring(poly_ring (k:A ring) (:1))`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y}`;
    `ideal_generated (poly_ring (k:A ring) (:1)) {q}`; `p:(1->num)->A`]
   DEDEKIND_VALUATION_IMAGE) THEN
  MP_TAC(ISPECL
   [`poly_ring (k:A ring) (:1)`; `fraction_ring(poly_ring (k:A ring) (:1))`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y}`;
    `ideal_generated (poly_ring (k:A ring) (:1)) {q}`; `p:(1->num)->A`]
   DEDEKIND_VALUATION_PRIME_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                       REWRITE_TAC[th]) THEN
  POP_ASSUM MP_TAC THEN INT_ARITH_TAC);;

(* the frag operations stay in a group of divisors *)
let FREE_ABELIAN_GROUP_CLOSURE = prove
 (`!(s:A->bool) d e c.
        frag_0 IN group_carrier(free_abelian_group s) /\
        (d IN group_carrier(free_abelian_group s) /\
         e IN group_carrier(free_abelian_group s)
         ==> frag_add d e IN group_carrier(free_abelian_group s) /\
             frag_sub d e IN group_carrier(free_abelian_group s)) /\
        (d IN group_carrier(free_abelian_group s)
         ==> frag_neg d IN group_carrier(free_abelian_group s) /\
             frag_cmul c d IN group_carrier(free_abelian_group s))`,
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; FRAG_SUPPORT_0; EMPTY_SUBSET;
              FRAG_SUPPORT_NEG] THEN
  MESON_TAC[FRAG_SUPPORT_ADD; FRAG_SUPPORT_SUB; FRAG_SUPPORT_CMUL;
            SUBSET_TRANS; UNION_SUBSET]);;

(* elements with a divisor of degree 0: all ords 0, products, quotients *)
let CURVE_PRINCIPAL_DIVISOR_CONST = prove
 (`!k l (h:A->B) x.
        (!w. curve_place (k,l) h w ==> curve_ord l w x = &0)
        ==> ?d. d IN group_carrier
                  (free_abelian_group {w | curve_place (k,l) h w}) /\
                (!w. curve_place (k,l) h w
                     ==> dest_frag d w = curve_ord l w x) /\
                curve_divisor_degree (k,l) h d = &0`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `frag_0:(B->bool)frag` THEN
  ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; DEST_FRAG_0;
      CURVE_DIVISOR_DEGREE_0]);;

let CURVE_PRINCIPAL_DIVISOR_MUL = prove
 (`!k l (h:A->B) x y.
        x IN ring_carrier l /\ ~(x = ring_0 l) /\
        y IN ring_carrier l /\ ~(y = ring_0 l) /\
        (?d. d IN group_carrier
               (free_abelian_group {w | curve_place (k,l) h w}) /\
             (!w. curve_place (k,l) h w
                  ==> dest_frag d w = curve_ord l w x) /\
             curve_divisor_degree (k,l) h d = &0) /\
        (?d. d IN group_carrier
               (free_abelian_group {w | curve_place (k,l) h w}) /\
             (!w. curve_place (k,l) h w
                  ==> dest_frag d w = curve_ord l w y) /\
             curve_divisor_degree (k,l) h d = &0)
        ==> ?d. d IN group_carrier
                  (free_abelian_group {w | curve_place (k,l) h w}) /\
                (!w. curve_place (k,l) h w
                     ==> dest_frag d w = curve_ord l w (ring_mul l x y)) /\
                curve_divisor_degree (k,l) h d = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  REPEAT DISCH_TAC THEN X_GEN_TAC `d:(B->bool)frag` THEN
  REPEAT DISCH_TAC THEN X_GEN_TAC `e:(B->bool)frag` THEN REPEAT DISCH_TAC THEN
  EXISTS_TAC `frag_add d e:(B->bool)frag` THEN
  ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; DEST_FRAG_ADD;
      CURVE_DIVISOR_DEGREE_ADD;
               INT_ADD_LID] THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`; `y:B`]
    CURVE_ORD_MUL) THEN
  ASM_SIMP_TAC[]);;

let CURVE_PRINCIPAL_DIVISOR_DIV = prove
 (`!k l (h:A->B) x y.
        x IN ring_carrier l /\ ~(x = ring_0 l) /\
        y IN ring_carrier l /\ ~(y = ring_0 l) /\
        (?d. d IN group_carrier
               (free_abelian_group {w | curve_place (k,l) h w}) /\
             (!w. curve_place (k,l) h w
                  ==> dest_frag d w = curve_ord l w x) /\
             curve_divisor_degree (k,l) h d = &0) /\
        (?d. d IN group_carrier
               (free_abelian_group {w | curve_place (k,l) h w}) /\
             (!w. curve_place (k,l) h w
                  ==> dest_frag d w = curve_ord l w (ring_mul l x y)) /\
             curve_divisor_degree (k,l) h d = &0)
        ==> ?d. d IN group_carrier
                  (free_abelian_group {w | curve_place (k,l) h w}) /\
                (!w. curve_place (k,l) h w
                     ==> dest_frag d w = curve_ord l w y) /\
                curve_divisor_degree (k,l) h d = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  REPEAT DISCH_TAC THEN X_GEN_TAC `d:(B->bool)frag` THEN
  REPEAT DISCH_TAC THEN X_GEN_TAC `e:(B->bool)frag` THEN REPEAT DISCH_TAC THEN
  EXISTS_TAC `frag_sub e d:(B->bool)frag` THEN
  ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; DEST_FRAG_SUB;
      CURVE_DIVISOR_DEGREE_SUB;
               INT_SUB_REFL] THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`; `y:B`]
    CURVE_ORD_MUL) THEN
  ASM_SIMP_TAC[] THEN INT_ARITH_TAC);;

(* the divisor of an irreducible p is (p) - deg p (infinity) *)
let RATFUNC_DIVISOR_IRREDUCIBLE = prove
 (`!(k:A ring) p.
        field k /\ ring_irreducible (poly_ring k (:1)) p
        ==> ?d. d IN group_carrier
                  (free_abelian_group
                    {w | curve_place
                          (k,fraction_ring(poly_ring k (:1)))
                          (ring_fractionate (poly_ring k (:1))
                             {y | ring_regular (poly_ring k (:1)) y} o
                           poly_const k) w}) /\
                (!w. curve_place
                      (k,fraction_ring(poly_ring k (:1)))
                      (ring_fractionate (poly_ring k (:1))
                         {y | ring_regular (poly_ring k (:1)) y} o
                       poly_const k) w
                     ==> dest_frag d w =
                         curve_ord (fraction_ring(poly_ring k (:1))) w
                          (ring_fractionate (poly_ring k (:1))
                             {y | ring_regular (poly_ring k (:1)) y} p)) /\
                curve_divisor_degree
                 (k,fraction_ring(poly_ring k (:1)))
                 (ring_fractionate (poly_ring k (:1))
                    {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
                 d = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC
   `frag_sub (frag_of (ratfunc_place (k:A ring) p))
     (frag_cmul (&(poly_deg k p)) (frag_of (ratfunc_place_infty k)))` THEN
  ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; FRAG_OF_IN_FREE_ABELIAN_GROUP;
      IN_ELIM_THM;
               CURVE_PLACE_RATFUNC_PLACE; CURVE_PLACE_RATFUNC_PLACE_INFTY;
               RATFUNC_ORD_IRREDUCIBLE; DEST_FRAG_SUB; DEST_FRAG_CMUL;
               DEST_FRAG_OF; RATFUNC_PLACE_DEGREE; RATFUNC_PLACE_DEGREE_INFTY;
               ISPECL [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`]
                CURVE_DIVISOR_DEGREE_SUB;
               ISPECL [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`]
                CURVE_DIVISOR_DEGREE_SINGLE;
               ISPECL [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`]
                CURVE_DIVISOR_DEGREE_OF] THEN
  CONJ_TAC THENL [ALL_TAC; INT_ARITH_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN
  REPEAT(COND_CASES_TAC THEN REWRITE_TAC[]) THEN INT_ARITH_TAC);;

(* a nonzero polynomial has a divisor of degree 0: induction on the degree,
   splitting off an irreducible factor *)
let RATFUNC_DIVISOR_POLY = prove
 (`!(k:A ring) q.
        field k /\ q IN ring_carrier(poly_ring k (:1)) /\
        ~(q = ring_0(poly_ring k (:1)))
        ==> ?d. d IN group_carrier
                  (free_abelian_group
                    {w | curve_place
                          (k,fraction_ring(poly_ring k (:1)))
                          (ring_fractionate (poly_ring k (:1))
                             {y | ring_regular (poly_ring k (:1)) y} o
                           poly_const k) w}) /\
                (!w. curve_place
                      (k,fraction_ring(poly_ring k (:1)))
                      (ring_fractionate (poly_ring k (:1))
                         {y | ring_regular (poly_ring k (:1)) y} o
                       poly_const k) w
                     ==> dest_frag d w =
                         curve_ord (fraction_ring(poly_ring k (:1))) w
                          (ring_fractionate (poly_ring k (:1))
                             {y | ring_regular (poly_ring k (:1)) y} q)) /\
                curve_divisor_degree
                 (k,fraction_ring(poly_ring k (:1)))
                 (ring_fractionate (poly_ring k (:1))
                    {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
                 d = &0`,
  REPEAT GEN_TAC THEN WF_INDUCT_TAC `poly_deg (k:A ring) (q:(1->num)->A)` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RATFUNC_BASICS_UFD) THEN
  ASM_CASES_TAC `ring_unit (poly_ring (k:A ring) (:1)) q` THENL
   [MP_TAC(ISPECL [`k:A ring`; `(:1)`; `q:(1->num)->A`]
      RING_UNIT_POLY_DOMAIN) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC(ISPECL
     [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`]
     CURVE_PRINCIPAL_DIVISOR_CONST) THEN
    X_GEN_TAC `w:(((1->num)->A)#((1->num)->A)->bool)->bool` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
      `ring_fractionate (poly_ring (k:A ring) (:1))
         {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
      `w:(((1->num)->A)#((1->num)->A)->bool)->bool`; `c:A`]
     CURVE_ORD_CONST) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; o_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `q:(1->num)->A`]
    NOETHERIAN_DOMAIN_IRREDUCIBLE_FACTOR_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->A` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `ring_divides (poly_ring (k:A ring) (:1)) p q` THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:(1->num)->A` STRIP_ASSUME_TAC o CONJUNCT2 o
    CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`] RATFUNC_IRREDUCIBLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(r = ring_0(poly_ring (k:A ring) (:1)))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(q = ring_0(poly_ring (k:A ring) (:1)))` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_deg (k:A ring) (q:(1->num)->A) =
    poly_deg k (p:(1->num)->A) + poly_deg k (r:(1->num)->A)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[POLY_RING_CLAUSES] THEN
    MATCH_MP_TAC POLY_DEG_MUL THEN
    RULE_ASSUM_TAC(REWRITE_RULE[POLY_RING_CLAUSES; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:A ring`; `r:(1->num)->A`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`]
      IRREDUCIBLE_IMP_POLY_DEG_NZ) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`] RATFUNC_DIVISOR_IRREDUCIBLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`] RATFUNC_FRACTIONATE_POLY) THEN
  MP_TAC(ISPECL [`k:A ring`; `r:(1->num)->A`] RATFUNC_FRACTIONATE_POLY) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} p`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} r`] CURVE_PRINCIPAL_DIVISOR_MUL)
           THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`poly_ring (k:A ring) (:1)`; `fraction_ring(poly_ring (k:A ring) (:1))`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y}`]
   RING_HOMOMORPHISM_MUL) THEN
  ASM_SIMP_TAC[]);;

(* every f in k(x) has a divisor of degree 0 (f = a / b; at 0 the zero
   divisor) *)
let RATFUNC_DIVISOR_EXISTS = prove
 (`!(k:A ring) f.
        field k /\ f IN ring_carrier(fraction_ring(poly_ring k (:1)))
        ==> ?d. d IN group_carrier
                  (free_abelian_group
                    {w | curve_place
                          (k,fraction_ring(poly_ring k (:1)))
                          (ring_fractionate (poly_ring k (:1))
                             {y | ring_regular (poly_ring k (:1)) y} o
                           poly_const k) w}) /\
                (!w. curve_place
                      (k,fraction_ring(poly_ring k (:1)))
                      (ring_fractionate (poly_ring k (:1))
                         {y | ring_regular (poly_ring k (:1)) y} o
                       poly_const k) w
                     ==> dest_frag d w =
                         curve_ord (fraction_ring(poly_ring k (:1))) w f) /\
                curve_divisor_degree
                 (k,fraction_ring(poly_ring k (:1)))
                 (ring_fractionate (poly_ring k (:1))
                    {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
                 d = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RATFUNC_BASICS_UFD) THEN
  ASM_CASES_TAC `f = ring_0(fraction_ring(poly_ring (k:A ring) (:1)))` THENL
   [MATCH_MP_TAC(ISPECL
     [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`]
     CURVE_PRINCIPAL_DIVISOR_CONST) THEN
    ASM_REWRITE_TAC[CURVE_ORD_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`poly_ring (k:A ring) (:1)`; `fraction_ring(poly_ring (k:A ring) (:1))`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y}`;
    `f:((1->num)->A)#((1->num)->A)->bool`] FIELD_FRACTION_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(1->num)->A` (X_CHOOSE_THEN `b:(1->num)->A`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:(1->num)->A`] RATFUNC_FRACTIONATE_POLY) THEN
  MP_TAC(ISPECL [`k:A ring`; `b:(1->num)->A`] RATFUNC_FRACTIONATE_POLY) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} b`;
    `f:((1->num)->A)#((1->num)->A)->bool`] CURVE_PRINCIPAL_DIVISOR_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RATFUNC_DIVISOR_POLY]);;

(* ord x is nonzero only on the support of a divisor of x *)
let CURVE_PRINCIPAL_DIVISOR_FINITE = prove
 (`!k l (h:A->B) x.
        (?d. d IN group_carrier
               (free_abelian_group {w | curve_place (k,l) h w}) /\
             (!w. curve_place (k,l) h w
                  ==> dest_frag d w = curve_ord l w x) /\
             curve_divisor_degree (k,l) h d = &0)
        ==> FINITE {w | curve_place (k,l) h w /\ ~(curve_ord l w x = &0)}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `frag_support (d:(B->bool)frag)` THEN
  REWRITE_TAC[FINITE_FRAG_SUPPORT; SUBSET; IN_ELIM_THM; frag_support] THEN
  ASM_MESON_TAC[]);;

(* a divisor of x is unique, so it has degree 0 if one has *)
let CURVE_PRINCIPAL_DIVISOR_UNIQUE = prove
 (`!k l (h:A->B) x d.
        (?e. e IN group_carrier
               (free_abelian_group {w | curve_place (k,l) h w}) /\
             (!w. curve_place (k,l) h w
                  ==> dest_frag e w = curve_ord l w x) /\
             curve_divisor_degree (k,l) h e = &0) /\
        d IN group_carrier
              (free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w ==> dest_frag d w = curve_ord l w x)
        ==> curve_divisor_degree (k,l) h d = &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `e:(B->bool)frag` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `d:(B->bool)frag = e` (fun th -> ASM_REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`;
                 `e:(B->bool)frag`] CURVE_DIVISOR_EQ) THEN
  ASM_SIMP_TAC[]);;

(* Every f: the set is empty at 0                                            *)
let RATFUNC_ORD_FINITE = prove
 (`!(k:A ring) f.
        field k /\ f IN ring_carrier(fraction_ring(poly_ring k (:1)))
        ==> FINITE
             {w | curve_place
                   (k,fraction_ring(poly_ring k (:1)))
                   (ring_fractionate (poly_ring k (:1))
                      {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
                   w /\
                  ~(curve_ord (fraction_ring(poly_ring k (:1))) w f = &0)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PRINCIPAL_DIVISOR_FINITE THEN
  ASM_SIMP_TAC[RATFUNC_DIVISOR_EXISTS]);;

let RATFUNC_DIVISOR_DEGREE_ORD = prove
 (`!(k:A ring) f d.
        field k /\ f IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
        d IN group_carrier
              (free_abelian_group
                {w | curve_place
                      (k,fraction_ring(poly_ring k (:1)))
                      (ring_fractionate (poly_ring k (:1))
                         {y | ring_regular (poly_ring k (:1)) y} o
                       poly_const k) w}) /\
        (!w. curve_place
              (k,fraction_ring(poly_ring k (:1)))
              (ring_fractionate (poly_ring k (:1))
                 {y | ring_regular (poly_ring k (:1)) y} o poly_const k) w
             ==> dest_frag d w =
                 curve_ord (fraction_ring(poly_ring k (:1))) w f)
        ==> curve_divisor_degree
             (k,fraction_ring(poly_ring k (:1)))
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
             d = &0`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
    `f:((1->num)->A)#((1->num)->A)->bool`] CURVE_PRINCIPAL_DIVISOR_UNIQUE) THEN
  ASM_SIMP_TAC[RATFUNC_DIVISOR_EXISTS]);;

let RATFUNC_HAS_PRINCIPAL_DIVISORS = prove
 (`!k:A ring.
        field k
        ==> curve_has_principal_divisors
             (k,fraction_ring(poly_ring k (:1)))
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} o poly_const k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[curve_has_principal_divisors] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RATFUNC_DIVISOR_EXISTS THEN
  ASM_REWRITE_TAC[]);;

(* if each frag_of w - deg w (w0) is principal, so is each D - deg D (w0) *)
let CURVE_PRINCIPAL_INDUCT = prove
 (`!k l (h:A->B) w0.
        field l /\
        (!w. curve_place (k,l) h w
             ==> ?f. f IN ring_carrier l /\ ~(f = ring_0 l) /\
                     !w'. curve_place (k,l) h w'
                          ==> curve_ord l w' f =
                              dest_frag (frag_of w) w' -
                              (if w' = w0
                               then &(curve_place_degree (k,l) h w)
                               else &0))
        ==> !d. d IN group_carrier
                      (free_abelian_group {w | curve_place (k,l) h w})
                ==> ?f. f IN ring_carrier l /\ ~(f = ring_0 l) /\
                        !w. curve_place (k,l) h w
                            ==> curve_ord l w f =
                                dest_frag d w -
                                (if w = w0
                                 then curve_divisor_degree (k,l) h d
                                 else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC FREE_ABELIAN_GROUP_INDUCT THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `ring_1 l:B` THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; DEST_FRAG_0;
                 CURVE_DIVISOR_DEGREE_0; COND_ID; INT_SUB_RZERO] THEN
    MESON_TAC[CURVE_ORD_1];
    MAP_EVERY X_GEN_TAC [`d:(B->bool)frag`; `e:(B->bool)frag`] THEN
    REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN REPEAT DISCH_TAC THEN
    X_GEN_TAC `f:B` THEN REPEAT DISCH_TAC THEN
    X_GEN_TAC `g:B` THEN REPEAT DISCH_TAC THEN
    EXISTS_TAC `ring_div l f g:B` THEN
    ASM_SIMP_TAC[RING_DIV; FIELD_DIV_EQ_0] THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `f:B`; `g:B`] CURVE_ORD_DIV) THEN
    ASM_SIMP_TAC[DEST_FRAG_SUB; CURVE_DIVISOR_DEGREE_SUB] THEN
    DISCH_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC;
    X_GEN_TAC `w:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`) THEN
    ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_OF]]);;

let RATFUNC_PRINCIPAL_OF_DEGREE = prove
 (`!(k:A ring) d.
        field k /\
        d IN group_carrier
              (free_abelian_group
                {w | curve_place
                      (k,fraction_ring(poly_ring k (:1)))
                      (ring_fractionate (poly_ring k (:1))
                         {y | ring_regular (poly_ring k (:1)) y} o
                       poly_const k) w}) /\
        curve_divisor_degree
         (k,fraction_ring(poly_ring k (:1)))
         (ring_fractionate (poly_ring k (:1))
            {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
         d = &0
        ==> d IN curve_principal_divisors
                  (k,fraction_ring(poly_ring k (:1)))
                  (ring_fractionate (poly_ring k (:1))
                     {y | ring_regular (poly_ring k (:1)) y} o poly_const k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RATFUNC_BASICS_UFD) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
    `ratfunc_place_infty (k:A ring)`] CURVE_PRINCIPAL_INDUCT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `w:(((1->num)->A)#((1->num)->A)->bool)->bool` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
                   `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
      RATFUNC_PLACE_CASES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
     (X_CHOOSE_THEN `p:(1->num)->A` (CONJUNCTS_THEN2 ASSUME_TAC
       SUBST_ALL_TAC))) THENL
     [EXISTS_TAC `ring_1(fraction_ring(poly_ring (k:A ring) (:1)))` THEN
      ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; RATFUNC_PLACE_DEGREE_INFTY;
                   DEST_FRAG_OF] THEN
      X_GEN_TAC `v:(((1->num)->A)#((1->num)->A)->bool)->bool` THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
        `ring_fractionate (poly_ring (k:A ring) (:1))
           {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
        `v:(((1->num)->A)#((1->num)->A)->bool)->bool`] CURVE_ORD_1) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REPEAT(COND_CASES_TAC THEN REWRITE_TAC[]) THEN INT_ARITH_TAC;
      EXISTS_TAC
       `ring_fractionate (poly_ring (k:A ring) (:1))
          {y | ring_regular (poly_ring k (:1)) y} p` THEN
      MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`] RATFUNC_IRREDUCIBLE) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RATFUNC_FRACTIONATE_POLY; RATFUNC_ORD_IRREDUCIBLE;
          DEST_FRAG_OF;
                   RATFUNC_PLACE_DEGREE] THEN
      GEN_TAC THEN DISCH_TAC THEN
      REPEAT(COND_CASES_TAC THEN REWRITE_TAC[]) THEN INT_ARITH_TAC];
    DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    ASM_REWRITE_TAC[COND_ID; INT_SUB_RZERO] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:((1->num)->A)#((1->num)->A)->bool`
      STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[ISPECL
     [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`]
     IN_CURVE_PRINCIPAL_DIVISORS] THEN
    ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `f:((1->num)->A)#((1->num)->A)->bool` THEN
    ASM_SIMP_TAC[]]);;

let RATFUNC_ORD_EQ_0_CONST = prove
 (`!(k:A ring) g.
        field k /\ g IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
        ~(g = ring_0(fraction_ring(poly_ring k (:1)))) /\
        (!w. curve_place
              (k,fraction_ring(poly_ring k (:1)))
              (ring_fractionate (poly_ring k (:1))
                 {y | ring_regular (poly_ring k (:1)) y} o poly_const k) w
             ==> curve_ord (fraction_ring(poly_ring k (:1))) w g = &0)
        ==> ?c. c IN ring_carrier k /\ ~(c = ring_0 k) /\
                g = ring_fractionate (poly_ring k (:1))
                      {y | ring_regular (poly_ring k (:1)) y}
                      (poly_const k c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RATFUNC_BASICS_UFD) THEN
  MP_TAC(ISPECL
   [`poly_ring (k:A ring) (:1)`; `fraction_ring(poly_ring (k:A ring) (:1))`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y}`;
    `g:((1->num)->A)#((1->num)->A)->bool`] DEDEKIND_VALUATION_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `P:((1->num)->A)->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:((1->num)->A)->bool`]
      RATFUNC_PRIME_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->A`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`;
                   `g:((1->num)->A)#((1->num)->A)->bool`]
      RATFUNC_ORD_PLACE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[CURVE_PLACE_RATFUNC_PLACE];
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:(1->num)->A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `(:1)`; `u:(1->num)->A`]
      RING_UNIT_POLY_DOMAIN) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `c:A` THEN ASM_SMT_TAC[FIELD_UNIT]]);;

let RATFUNC_ORD_X_SUB_C = prove
 (`!(k:A ring) b w.
        field k /\ b IN ring_carrier k /\
        curve_place
         (k,fraction_ring(poly_ring k (:1)))
         (ring_fractionate (poly_ring k (:1))
            {y | ring_regular (poly_ring k (:1)) y} o poly_const k) w
        ==> curve_ord (fraction_ring(poly_ring k (:1))) w
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y}
                (ring_sub (poly_ring k (:1)) (poly_var k one)
                          (poly_const k b))) =
            dest_frag
             (frag_sub
               (frag_of
                 (ratfunc_place k
                   (ring_sub (poly_ring k (:1)) (poly_var k one)
                             (poly_const k b))))
               (frag_of (ratfunc_place_infty k))) w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_irreducible (poly_ring (k:A ring) (:1))
     (ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k b)) /\
    poly_deg k
     (ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k b)) = 1`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[POLY_RING_CLAUSES] THEN
    ASM_SIMP_TAC[RING_IRREDUCIBLE_X_MINUS_A; POLY_DEG_X_MINUS_A;
                 FIELD_IMP_INTEGRAL_DOMAIN; FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RATFUNC_ORD_IRREDUCIBLE; DEST_FRAG_SUB; DEST_FRAG_OF]);;

(* ------------------------------------------------------------------------- *)
(* Weil reciprocity for k(x)                                                 *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* For k algebraically closed and f, g nonzero in k(x) with disjoint         *)
(* divisors, f(div g) = g(div f): curve_divisor_eval x d is the product over *)
(* the support of d of the values of x at the places to the multiplicities.  *)
(*                                                                           *)
(* Plan:                                                                     *)
(* 1. Any (k,l) h whose places have degree 1. Divisors of products and of    *)
(*    integer powers (CURVE_DIVISOR_OF_MUL, CURVE_DIVISOR_OF_ZPOW); a        *)
(*    constant c on a divisor d gives c to the degree of d                   *)
(*    (CURVE_DIVISOR_EVAL_CONST, by induction over the free abelian group).  *)
(*    The relation E x dy = E y dx is multiplicative in y for y disjoint     *)
(*    from x (CURVE_WEIL_REC_MUL, CURVE_WEIL_REC_ZPOW), packaged as the      *)
(*    peeling step CURVE_WEIL_REC_PEEL: the relation for (x,u) and for       *)
(*    (x, y u^-m) gives it for (x,y). If y has ord 0 at every place, it is a *)
(*    constant and both sides are 1 (CURVE_WEIL_REC_ORD0).                   *)
(* 2. An abstract k(x): a place winf, an element z and a map pa from k to    *)
(*    places with div(z - h a) = pa a - winf, every place winf or some pa a, *)
(*    pa injective. Then z - h a has value b - a at pa b                     *)
(*    (CURVE_WEIL_EVAL_LINEAR), a ratio of two such factors has value 1 at   *)
(*    winf (CURVE_WEIL_EVAL_RATIO_INFTY), and the relation holds for the     *)
(*    cross ratio (z - a)/(z - a0) against z - b (CURVE_WEIL_REC_CROSS, a    *)
(*    field identity).                                                       *)
(* 3. Induction on the support of div f: the relation for f against z - b    *)
(*    when f has ord 0 at pa b and at winf (CURVE_WEIL_REC_LINEAR). div f    *)
(*    has degree 0, so some pa a has ord m > 0 and some pa a0 ord < 0;       *)
(*    peeling off the m-th power of (z - a)/(z - a0) removes pa a from the   *)
(*    support.                                                               *)
(* 4. Induction on the support of div g off winf: the relation for f, g when *)
(*    f has ord 0 at winf (CURVE_WEIL_REC_INFTY0, peeling off a power of     *)
(*    z - b). Disjointness at winf gives the general case                    *)
(*    (CURVE_WEIL_RECIPROCITY_LINEAR).                                       *)
(* 5. k(x) meets the hypotheses with z = X, winf = ratfunc_place_infty k and *)
(*    pa a = ratfunc_place k (x - a), by the theorems above                  *)
(*    (RATFUNC_FIELD_EXTENSION, RATFUNC_LINEAR).                             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* General function fields with places of degree 1                           *)
(* ------------------------------------------------------------------------- *)

(* the support of a divisor of x *)
let CURVE_DIVISOR_OF_SUPPORT = prove
 (`!k l (h:A->B) x d.
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w ==> dest_frag d w = curve_ord l w x)
        ==> frag_support d =
            {w | curve_place (k,l) h w /\ ~(curve_ord l w x = &0)}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
  STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `w:B->bool` THEN
  ASM_CASES_TAC `curve_place (k,l) (h:A->B) w` THENL
   [ASM_SIMP_TAC[frag_support; IN_ELIM_THM]; ASM_MESON_TAC[]]);;

let CURVE_ORD_ZPOW = prove
 (`!k l (h:A->B) w x n.
        curve_place (k,l) h w /\ x IN ring_carrier l /\ ~(x = ring_0 l)
        ==> curve_ord l w (group_zpow (unit_group l) x n) =
            n * curve_ord l w x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[group_zpow; UNIT_GROUP_POW; UNIT_GROUP] THEN
  COND_CASES_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`;
                   `num_of_int n`] CURVE_ORD_POW) THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `ring_pow l (x:B) (num_of_int(--n))`] CURVE_ORD_INV) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`;
                   `num_of_int(--n)`] CURVE_ORD_POW) THEN
    ASM_SIMP_TAC[RING_POW; INT_OF_NUM_OF_INT;
                 INT_ARITH `~(&0 <= n) ==> &0 <= --n:int`] THEN
    DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC]);;

let UNIT_GROUP_ZPOW_FIELD = prove
 (`!l (x:B) n.
        field l /\ x IN ring_carrier l /\ ~(x = ring_0 l)
        ==> group_zpow (unit_group l) x n IN ring_carrier l /\
            ~(group_zpow (unit_group l) x n = ring_0 l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`unit_group (l:B ring)`; `x:B`; `n:int`] GROUP_ZPOW) THEN
  ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT]);;

let CURVE_DIVISOR_OF_MUL = prove
 (`!k l (h:A->B) x y dx dy.
        x IN ring_carrier l /\ ~(x = ring_0 l) /\
        y IN ring_carrier l /\ ~(y = ring_0 l) /\
        dx IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        dy IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w ==> dest_frag dx w = curve_ord l w x) /\
        (!w. curve_place (k,l) h w ==> dest_frag dy w = curve_ord l w y)
        ==> frag_add dx dy IN
            group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
            !w. curve_place (k,l) h w
                ==> dest_frag (frag_add dx dy) w =
                    curve_ord l w (ring_mul l x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE] THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`; `y:B`]
    CURVE_ORD_MUL) THEN
  ASM_SIMP_TAC[DEST_FRAG_ADD]);;

let CURVE_DIVISOR_OF_ZPOW = prove
 (`!k l (h:A->B) x dx n.
        x IN ring_carrier l /\ ~(x = ring_0 l) /\
        dx IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w ==> dest_frag dx w = curve_ord l w x)
        ==> frag_cmul n dx IN
            group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
            !w. curve_place (k,l) h w
                ==> dest_frag (frag_cmul n dx) w =
                    curve_ord l w (group_zpow (unit_group l) x n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE] THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`;
                 `n:int`] CURVE_ORD_ZPOW) THEN
  ASM_SIMP_TAC[DEST_FRAG_CMUL]);;

let CURVE_DIVISOR_DEGREE_RATIONAL = prove
 (`!k l (h:A->B) d.
        (!w. curve_place (k,l) h w ==> curve_place_degree (k,l) h w = 1) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
        ==> curve_divisor_degree (k,l) h d =
            isum (frag_support d) (dest_frag d)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`;
                 `frag_support (d:(B->bool)frag)`]
    CURVE_DIVISOR_DEGREE_SUBSET) THEN
  REWRITE_TAC[FINITE_FRAG_SUPPORT; SUBSET_REFL] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) w` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET]) THEN
    ASM_MESON_TAC[];
    ASM_SIMP_TAC[INT_MUL_RID]]);;

(* a constant on a divisor: c to the degree *)
let CURVE_DIVISOR_EVAL_CONST = prove
 (`!k l (h:A->B) c d.
        field_extension (k,l) h /\
        (!w. curve_place (k,l) h w ==> curve_place_degree (k,l) h w = 1) /\
        c IN ring_carrier k /\ ~(c = ring_0 k) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
        ==> curve_divisor_eval (k,l) h (h c) d =
            group_zpow (unit_group k) c (curve_divisor_degree (k,l) h d)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d /\ e ==> f <=>
                    a /\ b /\ c /\ d ==> e ==> f`] THEN
  STRIP_TAC THEN SPEC_TAC(`d:(B->bool)frag`,`d:(B->bool)frag`) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `(c:A) IN group_carrier(unit_group k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w
        ==> ~(curve_eval (k,l) h w (h c) = ring_0 k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[CURVE_EVAL_CONST]; ALL_TAC] THEN
  MATCH_MP_TAC FREE_ABELIAN_GROUP_INDUCT THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[CURVE_DIVISOR_EVAL_0; CURVE_DIVISOR_DEGREE_0; GROUP_ZPOW_0;
                UNIT_GROUP];
    MAP_EVERY X_GEN_TAC [`x:(B->bool)frag`; `y:(B->bool)frag`] THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN STRIP_TAC THEN
    REWRITE_TAC[FRAG_MODULE
     `!x y:(B->bool)frag.
        frag_sub x y = frag_add x (frag_cmul (-- &1) y)`] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `(h:A->B) c`;
                   `x:(B->bool)frag`; `frag_cmul (-- &1) (y:(B->bool)frag)`]
      CURVE_DIVISOR_EVAL_ADD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[FRAG_SUPPORT_CMUL; SUBSET];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[CURVE_DIVISOR_EVAL_CMUL; CURVE_DIVISOR_DEGREE_ADD;
                 CURVE_DIVISOR_DEGREE_CMUL] THEN
    ASM_SIMP_TAC[GSYM GROUP_ZPOW_MUL; GROUP_ZPOW_ADD; UNIT_GROUP] THEN
    REWRITE_TAC[INT_MUL_SYM];
    X_GEN_TAC `w:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[FRAG_MODULE
     `!w:B->bool. frag_of w = frag_cmul (&1) (frag_of w)`] THEN
    ASM_SIMP_TAC[CURVE_DIVISOR_EVAL_SINGLE; CURVE_DIVISOR_DEGREE_SINGLE;
                 CURVE_EVAL_CONST; INT_MUL_LID]]);;

let CURVE_DIVISOR_SUPPORT_DISJOINT = prove
 (`!k l (h:A->B) x y dx dy.
        dx IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        dy IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w ==> dest_frag dx w = curve_ord l w x) /\
        (!w. curve_place (k,l) h w ==> dest_frag dy w = curve_ord l w y) /\
        (!w. curve_place (k,l) h w
             ==> curve_ord l w x = &0 \/ curve_ord l w y = &0)
        ==> (!w. w IN frag_support dx
                 ==> curve_place (k,l) h w /\ curve_ord l w y = &0) /\
            (!w. w IN frag_support dy
                 ==> curve_place (k,l) h w /\ curve_ord l w x = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `dx:(B->bool)frag`]
    CURVE_DIVISOR_OF_SUPPORT) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `y:B`; `dy:(B->bool)frag`]
    CURVE_DIVISOR_OF_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[]);;

let CURVE_WEIL_REC_MUL = prove
 (`!k l (h:A->B) x y1 y2 dx dy1 dy2.
        field_extension (k,l) h /\
        (!w. curve_place (k,l) h w ==> curve_place_degree (k,l) h w = 1) /\
        x IN ring_carrier l /\ ~(x = ring_0 l) /\
        y1 IN ring_carrier l /\ ~(y1 = ring_0 l) /\
        y2 IN ring_carrier l /\ ~(y2 = ring_0 l) /\
        dx IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        dy1 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        dy2 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w ==> dest_frag dx w = curve_ord l w x) /\
        (!w. curve_place (k,l) h w ==> dest_frag dy1 w = curve_ord l w y1) /\
        (!w. curve_place (k,l) h w ==> dest_frag dy2 w = curve_ord l w y2) /\
        (!w. curve_place (k,l) h w
             ==> curve_ord l w x = &0 \/ curve_ord l w y1 = &0) /\
        (!w. curve_place (k,l) h w
             ==> curve_ord l w x = &0 \/ curve_ord l w y2 = &0) /\
        curve_divisor_eval (k,l) h x dy1 = curve_divisor_eval (k,l) h y1 dx /\
        curve_divisor_eval (k,l) h x dy2 = curve_divisor_eval (k,l) h y2 dx
        ==> curve_divisor_eval (k,l) h x (frag_add dy1 dy2) =
            curve_divisor_eval (k,l) h (ring_mul l y1 y2) dx`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `y1:B`;
                 `dx:(B->bool)frag`; `dy1:(B->bool)frag`]
    CURVE_DIVISOR_SUPPORT_DISJOINT) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `y2:B`;
                 `dx:(B->bool)frag`; `dy2:(B->bool)frag`]
    CURVE_DIVISOR_SUPPORT_DISJOINT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`;
                 `dy1:(B->bool)frag`; `dy2:(B->bool)frag`]
    CURVE_DIVISOR_EVAL_ADD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `w:B->bool` THEN
    DISCH_TAC THEN MATCH_MP_TAC CURVE_EVAL_NONZERO THEN ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CURVE_DIVISOR_EVAL_MUL THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN X_GEN_TAC `w:B->bool` THEN
  DISCH_TAC THENL
   [ASM_SMT_TAC[];
    MATCH_MP_TAC CURVE_PLACE_MEM_OF_ORD_NONNEG THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
    ASM_SMT_TAC[INT_LE_REFL];
    MATCH_MP_TAC CURVE_PLACE_MEM_OF_ORD_NONNEG THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
    ASM_SMT_TAC[INT_LE_REFL]]);;

let CURVE_WEIL_REC_ZPOW = prove
 (`!k l (h:A->B) x y dx dy n.
        field_extension (k,l) h /\
        (!w. curve_place (k,l) h w ==> curve_place_degree (k,l) h w = 1) /\
        x IN ring_carrier l /\ ~(x = ring_0 l) /\
        y IN ring_carrier l /\ ~(y = ring_0 l) /\
        dx IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        dy IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w ==> dest_frag dx w = curve_ord l w x) /\
        (!w. curve_place (k,l) h w ==> dest_frag dy w = curve_ord l w y) /\
        (!w. curve_place (k,l) h w
             ==> curve_ord l w x = &0 \/ curve_ord l w y = &0) /\
        curve_divisor_eval (k,l) h x dy = curve_divisor_eval (k,l) h y dx
        ==> curve_divisor_eval (k,l) h x (frag_cmul n dy) =
            curve_divisor_eval (k,l) h (group_zpow (unit_group l) y n) dx`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `y:B`;
                 `dx:(B->bool)frag`; `dy:(B->bool)frag`]
                     CURVE_DIVISOR_SUPPORT_DISJOINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  ASM_SIMP_TAC[CURVE_DIVISOR_EVAL_CMUL] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CURVE_DIVISOR_EVAL_ZPOW THEN
  ASM_SMT_TAC[]);;

(* the peeling step *)
let CURVE_WEIL_REC_PEEL = prove
 (`!k l (h:A->B) x u y dx du dy m.
        field_extension (k,l) h /\
        (!w. curve_place (k,l) h w ==> curve_place_degree (k,l) h w = 1) /\
        x IN ring_carrier l /\ ~(x = ring_0 l) /\
        u IN ring_carrier l /\ ~(u = ring_0 l) /\
        y IN ring_carrier l /\ ~(y = ring_0 l) /\
        dx IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        du IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        dy IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w ==> dest_frag dx w = curve_ord l w x) /\
        (!w. curve_place (k,l) h w ==> dest_frag du w = curve_ord l w u) /\
        (!w. curve_place (k,l) h w ==> dest_frag dy w = curve_ord l w y) /\
        (!w. curve_place (k,l) h w
             ==> dest_frag dx w = &0 \/ dest_frag du w = &0) /\
        (!w. curve_place (k,l) h w
             ==> dest_frag dx w = &0 \/
                 dest_frag (frag_add dy (frag_cmul (--m) du)) w = &0) /\
        curve_divisor_eval (k,l) h x du = curve_divisor_eval (k,l) h u dx /\
        curve_divisor_eval (k,l) h x (frag_add dy (frag_cmul (--m) du)) =
        curve_divisor_eval (k,l) h
         (ring_mul l y (group_zpow (unit_group l) u (--m))) dx
        ==> curve_divisor_eval (k,l) h x dy = curve_divisor_eval (k,l) h y dx`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w
        ==> curve_ord l w x = &0 \/ curve_ord l w u = &0`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `u:B`; `--m:int`] UNIT_GROUP_ZPOW_FIELD) THEN
  MP_TAC(ISPECL [`l:B ring`; `u:B`; `m:int`] UNIT_GROUP_ZPOW_FIELD) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `u:B`; `du:(B->bool)frag`;
                 `--m:int`] CURVE_DIVISOR_OF_ZPOW) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `u:B`; `du:(B->bool)frag`;
                 `m:int`] CURVE_DIVISOR_OF_ZPOW) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul l y (group_zpow (unit_group l) u (--m)) IN ring_carrier l /\
    ~(ring_mul l y (group_zpow (unit_group l) (u:B) (--m)) = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `y:B`;
                 `group_zpow (unit_group l) (u:B) (--m)`; `dy:(B->bool)frag`;
                 `frag_cmul (--m) (du:(B->bool)frag)`] CURVE_DIVISOR_OF_MUL)
                     THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `u:B`;
                 `dx:(B->bool)frag`; `du:(B->bool)frag`; `m:int`]
    CURVE_WEIL_REC_ZPOW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`;
                 `group_zpow (unit_group l) (u:B) m`;
                 `ring_mul l y (group_zpow (unit_group l) (u:B) (--m))`;
                 `dx:(B->bool)frag`; `frag_cmul m (du:(B->bool)frag)`;
                 `frag_add dy (frag_cmul (--m) (du:(B->bool)frag))`]
    CURVE_WEIL_REC_MUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `w:B->bool` THEN
    DISCH_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `u:B`;
                     `m:int`] CURVE_ORD_ZPOW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SMT_TAC[INT_MUL_RZERO];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[FRAG_MODULE
   `!d e:(B->bool)frag.
      frag_add (frag_cmul m d) (frag_add e (frag_cmul (--m) d)) = e`] THEN
  DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `ring_mul l (group_zpow (unit_group l) u m)
               (group_zpow (unit_group l) (u:B) (--m)) = ring_1 l`
  MP_TAC THENL
   [MP_TAC(ISPECL [`unit_group (l:B ring)`; `u:B`; `m:int`; `--m:int`]
      GROUP_ZPOW_ADD) THEN
    ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT] THEN
    REWRITE_TAC[INT_ARITH `m + --m:int = &0`; GROUP_ZPOW_0; UNIT_GROUP] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `group_zpow (unit_group l) (u:B) m`; `y:B`;
                 `group_zpow (unit_group l) (u:B) (--m)`]
   (RING_RULE `!r a y b:B. ring_mul r a b = ring_1 r
                 ==> ring_mul r a (ring_mul r y b) = y`)) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* the relation when g has ord 0 at every place (g is then a constant) *)
let CURVE_WEIL_REC_ORD0 = prove
 (`!k l (h:A->B) x g dx dg.
        field_extension (k,l) h /\
        (!w. curve_place (k,l) h w ==> curve_place_degree (k,l) h w = 1) /\
        (!y e. y IN ring_carrier l /\ ~(y = ring_0 l) /\
               e IN group_carrier
                     (free_abelian_group {w | curve_place (k,l) h w}) /\
               (!w. curve_place (k,l) h w
                    ==> dest_frag e w = curve_ord l w y)
               ==> curve_divisor_degree (k,l) h e = &0) /\
        (!y. y IN ring_carrier l /\ ~(y = ring_0 l) /\
             (!w. curve_place (k,l) h w ==> curve_ord l w y = &0)
             ==> ?c. c IN ring_carrier k /\ ~(c = ring_0 k) /\ y = h c) /\
        x IN ring_carrier l /\ ~(x = ring_0 l) /\
        g IN ring_carrier l /\ ~(g = ring_0 l) /\
        dx IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        dg IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w ==> dest_frag dx w = curve_ord l w x) /\
        (!w. curve_place (k,l) h w ==> dest_frag dg w = curve_ord l w g) /\
        (!w. curve_place (k,l) h w ==> curve_ord l w g = &0)
        ==> curve_divisor_eval (k,l) h x dg = curve_divisor_eval (k,l) h g dx`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "deg0") (CONJUNCTS_THEN2 (LABEL_TAC "const")
     STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `dg = frag_0:(B->bool)frag` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM FRAG_SUPPORT_EQ_EMPTY] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:B`;
                   `dg:(B->bool)frag`] CURVE_DIVISOR_OF_SUPPORT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "const" (MP_TAC o SPEC `g:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c:A`; `dx:(B->bool)frag`]
    CURVE_DIVISOR_EVAL_CONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "deg0" (MP_TAC o SPECL [`x:B`; `dx:(B->bool)frag`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[CURVE_DIVISOR_EVAL_0; GROUP_ZPOW_0; UNIT_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* An abstract k(x): linear factors, their values, the cross ratio           *)
(* ------------------------------------------------------------------------- *)

let FIELD_CROSS_RATIO = prove
 (`!f a b c:A.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        c IN ring_carrier f /\ ~(b = a) /\ ~(b = c)
        ==> ring_div f (ring_mul f (ring_sub f b a)
                                   (ring_inv f (ring_sub f b c)))
                       (ring_1 f) =
            ring_div f (ring_sub f a b) (ring_sub f c b)`,
  FIELD_TAC);;

let FIELD_RATIO_SUB = prove
 (`!f x y:A.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        ~(y = ring_0 f)
        ==> ring_sub f (ring_div f x y) (ring_1 f) =
            ring_div f (ring_sub f x y) y`,
  FIELD_TAC);;

let CURVE_WEIL_LINEAR_DIVISOR = prove
 (`!k l (h:A->B) z winf (pa:A->B->bool) a.
        field_extension (k,l) h /\ z IN ring_carrier l /\
        curve_place (k,l) h winf /\
        (!c. c IN ring_carrier k
             ==> curve_place (k,l) h (pa c) /\ ~(pa c = winf) /\
                 !w. curve_place (k,l) h w
                     ==> dest_frag (frag_sub (frag_of (pa c)) (frag_of winf))
                                   w =
                         curve_ord l w (ring_sub l z (h c))) /\
        a IN ring_carrier k
        ==> ring_sub l z (h a) IN ring_carrier l /\
            ~(ring_sub l z (h a) = ring_0 l) /\
            frag_sub (frag_of (pa a)) (frag_of winf) IN
            group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
            (!w. curve_place (k,l) h w
                 ==> dest_frag (frag_sub (frag_of (pa a)) (frag_of winf)) w =
                     curve_ord l w (ring_sub l z (h a)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:A`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                  FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB; FREE_ABELIAN_GROUP_CLOSURE;
               FRAG_OF_IN_FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(pa:A->B->bool) a`) THEN
  ASM_REWRITE_TAC[CURVE_ORD_0; DEST_FRAG_SUB; DEST_FRAG_OF] THEN
  CONV_TAC INT_REDUCE_CONV);;

let CURVE_WEIL_RATIO_DIVISOR = prove
 (`!k l (h:A->B) z winf (pa:A->B->bool) a a0.
        field_extension (k,l) h /\ z IN ring_carrier l /\
        curve_place (k,l) h winf /\
        (!c. c IN ring_carrier k
             ==> curve_place (k,l) h (pa c) /\ ~(pa c = winf) /\
                 !w. curve_place (k,l) h w
                     ==> dest_frag (frag_sub (frag_of (pa c)) (frag_of winf))
                                   w =
                         curve_ord l w (ring_sub l z (h c))) /\
        a IN ring_carrier k /\ a0 IN ring_carrier k
        ==> ring_div l (ring_sub l z (h a)) (ring_sub l z (h a0)) IN
            ring_carrier l /\
            ~(ring_div l (ring_sub l z (h a)) (ring_sub l z (h a0)) =
              ring_0 l) /\
            frag_sub (frag_of (pa a)) (frag_of (pa a0)) IN
            group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
            (!w. curve_place (k,l) h w
                 ==> dest_frag (frag_sub (frag_of (pa a)) (frag_of (pa a0)))
                               w =
                     curve_ord l w
                      (ring_div l (ring_sub l z (h a))
                                  (ring_sub l z (h a0))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `z:B`; `winf:B->bool`;
                 `pa:A->B->bool`; `a:A`] CURVE_WEIL_LINEAR_DIVISOR) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `z:B`; `winf:B->bool`;
                 `pa:A->B->bool`; `a0:A`] CURVE_WEIL_LINEAR_DIVISOR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  ASM_SIMP_TAC[RING_DIV; FIELD_DIV_EQ_0] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE;
                 FRAG_OF_IN_FREE_ABELIAN_GROUP; IN_ELIM_THM];
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_sub l z ((h:A->B) a)`; `ring_sub l z ((h:A->B) a0)`]
    CURVE_ORD_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o check
    (fun th -> is_forall(concl th) &&
               fst(dest_var(fst(dest_forall(concl th)))) = "w"))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_OF] THEN INT_ARITH_TAC);;

let CURVE_WEIL_EVAL_LINEAR = prove
 (`!k l (h:A->B) z winf (pa:A->B->bool) a b.
        field_extension (k,l) h /\
        (!w. curve_place (k,l) h w ==> curve_place_degree (k,l) h w = 1) /\
        z IN ring_carrier l /\ curve_place (k,l) h winf /\
        (!c. c IN ring_carrier k
             ==> curve_place (k,l) h (pa c) /\ ~(pa c = winf) /\
                 !w. curve_place (k,l) h w
                     ==> dest_frag (frag_sub (frag_of (pa c)) (frag_of winf))
                                   w =
                         curve_ord l w (ring_sub l z (h c))) /\
        a IN ring_carrier k /\ b IN ring_carrier k
        ==> ring_sub l z (h a) IN pa b /\
            curve_eval (k,l) h (pa b) (ring_sub l z (h a)) = ring_sub k b a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier l /\ (h:A->B) b IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  FIRST_X_ASSUM((fun th -> MP_TAC(SPEC `a:A` th) THEN MP_TAC(SPEC `b:A` th)) o
    check (fun th -> is_forall(concl th) &&
                     type_of(fst(dest_forall(concl th))) = `:A`)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `(pa:A->B->bool) b` o check
   (fun th -> is_forall(concl th) &&
              can (find_term ((=) `dest_frag:(B->bool)frag->(B->bool)->int`))
                  (concl th)))) THEN
  ASM_REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_OF] THEN
  REPEAT(DISCH_THEN(ASSUME_TAC o SYM)) THEN
  SUBGOAL_THEN `~(ring_sub l z ((h:A->B) b) = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `curve_ord l (pa b) (ring_sub l z ((h:A->B) b)) = &1 - &0` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l z ((h:A->B) a) IN pa b /\ ring_sub l z ((h:A->B) b) IN pa b`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CURVE_PLACE_MEM_OF_ORD_NONNEG THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
    ASM_SIMP_TAC[RING_SUB] THEN TRY COND_CASES_TAC THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `curve_eval (k,l) (h:A->B) (pa b) (ring_sub l z (h b)) = ring_0 k`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `(pa:A->B->bool) b`;
                   `ring_sub l z ((h:A->B) b)`] CURVE_EVAL_EQ_0) THEN
    ASM_SIMP_TAC[RING_SUB] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l z ((h:A->B) a) =
    ring_add l (ring_sub l z (h b)) (h(ring_sub k b a))`
  SUBST1_TAC THENL
   [FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
    MP_TAC(ISPECL [`l:B ring`; `z:B`; `(h:A->B) a`; `(h:A->B) b`] (RING_RULE
     `!r z a b:B. ring_sub r z a =
                  ring_add r (ring_sub r z b) (ring_sub r b a)`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B)(ring_sub k b a) IN pa b` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `(pa:A->B->bool) b`]
      CURVE_PLACE_IMP) THEN
    ASM_SIMP_TAC[RING_SUB];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `(pa:A->B->bool) b`;
                 `ring_sub l z ((h:A->B) b)`; `(h:A->B)(ring_sub k b a)`]
    CURVE_EVAL_ADD) THEN
  ASM_SIMP_TAC[CURVE_EVAL_CONST; RING_SUB; RING_ADD_LZERO]);;

let CURVE_WEIL_EVAL_RATIO_INFTY = prove
 (`!k l (h:A->B) z winf (pa:A->B->bool) a a0.
        field_extension (k,l) h /\
        (!w. curve_place (k,l) h w ==> curve_place_degree (k,l) h w = 1) /\
        z IN ring_carrier l /\ curve_place (k,l) h winf /\
        (!c. c IN ring_carrier k
             ==> curve_place (k,l) h (pa c) /\ ~(pa c = winf) /\
                 !w. curve_place (k,l) h w
                     ==> dest_frag (frag_sub (frag_of (pa c)) (frag_of winf))
                                   w =
                         curve_ord l w (ring_sub l z (h c))) /\
        a IN ring_carrier k /\ a0 IN ring_carrier k
        ==> curve_eval (k,l) h winf
             (ring_div l (ring_sub l z (h a)) (ring_sub l z (h a0))) =
            ring_1 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `~(winf = (pa:A->B->bool) a0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `z:B`; `winf:B->bool`;
                 `pa:A->B->bool`; `a:A`] CURVE_WEIL_LINEAR_DIVISOR) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `z:B`; `winf:B->bool`;
                 `pa:A->B->bool`; `a0:A`] CURVE_WEIL_LINEAR_DIVISOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPEC `winf:B->bool` o CONJUNCT2))) THEN
  ASM_REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_OF] THEN
  CONV_TAC INT_REDUCE_CONV THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  ASM_CASES_TAC `a:A = a0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_SIMP_TAC[ring_div; FIELD_MUL_RINV] THEN
    MATCH_MP_TAC CURVE_EVAL_1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k a0 a IN ring_carrier k /\ ~(ring_sub k a0 (a:A) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B)(ring_sub k a0 a) IN ring_carrier l /\
    ~((h:A->B)(ring_sub k a0 a) = ring_0 l) /\
    (h:A->B) a IN ring_carrier l /\ (h:A->B) a0 IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l (ring_div l (ring_sub l z ((h:A->B) a)) (ring_sub l z (h a0)))
             (ring_1 l) =
    ring_div l (h(ring_sub k a0 a)) (ring_sub l z (h a0))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `ring_sub l z ((h:A->B) a)`;
                   `ring_sub l z ((h:A->B) a0)`] FIELD_RATIO_SUB) THEN
    ASM_SIMP_TAC[RING_SUB] THEN DISCH_THEN SUBST1_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
    MP_TAC(ISPECL [`l:B ring`; `z:B`; `(h:A->B) a`; `(h:A->B) a0`] (RING_RULE
     `!r z a b:B. ring_sub r (ring_sub r z a) (ring_sub r z b) =
                  ring_sub r b a`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_div l (ring_sub l z ((h:A->B) a)) (ring_sub l z (h a0)) =
      ring_1 l)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC
     `ring_sub l (ring_div l (ring_sub l z ((h:A->B) a))
                             (ring_sub l z (h a0))) (ring_1 l) =
      ring_div l (h(ring_sub k a0 a)) (ring_sub l z (h a0))` THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_1] THEN
    DISCH_THEN(MP_TAC o SYM) THEN ASM_SIMP_TAC[FIELD_DIV_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_ord l winf
     (ring_div l ((h:A->B)(ring_sub k a0 a)) (ring_sub l z (h a0))) = &1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `winf:B->bool`;
                   `(h:A->B)(ring_sub k a0 a)`; `ring_sub l z ((h:A->B) a0)`]
      CURVE_ORD_DIV) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `winf:B->bool`;
                   `ring_sub k a0 (a:A)`] CURVE_ORD_CONST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `winf:B->bool`;
                 `ring_div l (ring_sub l z ((h:A->B) a))
                             (ring_sub l z (h a0))`;
                 `ring_1 k:A`] CURVE_EVAL_EQ_CONST) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
  ASM_SIMP_TAC[RING_1; RING_DIV; RING_SUB] THEN
  CONV_TAC INT_REDUCE_CONV THEN SIMP_TAC[]);;

(* the relation for a cross ratio against a linear factor *)
let CURVE_WEIL_REC_CROSS = prove
 (`!k l (h:A->B) z winf (pa:A->B->bool) a a0 b.
        field_extension (k,l) h /\
        (!w. curve_place (k,l) h w ==> curve_place_degree (k,l) h w = 1) /\
        z IN ring_carrier l /\ curve_place (k,l) h winf /\
        (!c. c IN ring_carrier k
             ==> curve_place (k,l) h (pa c) /\ ~(pa c = winf) /\
                 !w. curve_place (k,l) h w
                     ==> dest_frag (frag_sub (frag_of (pa c)) (frag_of winf))
                                   w =
                         curve_ord l w (ring_sub l z (h c))) /\
        (!c c'. c IN ring_carrier k /\ c' IN ring_carrier k /\ ~(c = c')
                ==> ~(pa c = pa c')) /\
        a IN ring_carrier k /\ a0 IN ring_carrier k /\ b IN ring_carrier k /\
        ~(b = a) /\ ~(b = a0)
        ==> curve_divisor_eval (k,l) h
             (ring_div l (ring_sub l z (h a)) (ring_sub l z (h a0)))
             (frag_sub (frag_of (pa b)) (frag_of winf)) =
            curve_divisor_eval (k,l) h (ring_sub l z (h b))
             (frag_sub (frag_of (pa a)) (frag_of (pa a0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `~((pa:A->B->bool) b = pa a) /\ ~(pa b = pa a0)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `z:B`; `winf:B->bool`;
                 `pa:A->B->bool`; `a:A`; `b:A`] CURVE_WEIL_EVAL_LINEAR) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `z:B`; `winf:B->bool`;
                 `pa:A->B->bool`; `a0:A`; `b:A`] CURVE_WEIL_EVAL_LINEAR) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `z:B`; `winf:B->bool`;
                 `pa:A->B->bool`; `b:A`; `a:A`] CURVE_WEIL_EVAL_LINEAR) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `z:B`; `winf:B->bool`;
                 `pa:A->B->bool`; `b:A`; `a0:A`] CURVE_WEIL_EVAL_LINEAR) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `z:B`; `winf:B->bool`;
                 `pa:A->B->bool`; `a:A`; `a0:A`] CURVE_WEIL_EVAL_RATIO_INFTY)
                     THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `z:B`; `winf:B->bool`;
                 `pa:A->B->bool`; `a:A`] CURVE_WEIL_LINEAR_DIVISOR) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `z:B`; `winf:B->bool`;
                 `pa:A->B->bool`; `a0:A`] CURVE_WEIL_LINEAR_DIVISOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPEC `(pa:A->B->bool) b` o CONJUNCT2))) THEN
  SUBGOAL_THEN
   `curve_place (k,l) (h:A->B) ((pa:A->B->bool) b) /\ ~(pa b = winf)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_OF] THEN
  CONV_TAC INT_REDUCE_CONV THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_sub k b a IN ring_carrier k /\ ~(ring_sub k b a = ring_0 k) /\
    ring_sub k b a0 IN ring_carrier k /\ ~(ring_sub k b a0 = ring_0 k) /\
    ~(ring_sub k a b = ring_0 k) /\ ~(ring_sub k a0 b = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_eval (k,l) (h:A->B) (pa b)
     (ring_div l (ring_sub l z (h a)) (ring_sub l z (h a0))) =
    ring_mul k (ring_sub k b a) (ring_inv k (ring_sub k b a0))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `(pa:A->B->bool) b`;
                   `ring_sub l z ((h:A->B) a0)`] CURVE_PLACE_UNIT_ORD) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `(pa:A->B->bool) b`;
                   `ring_sub l z ((h:A->B) a0)`] CURVE_EVAL_INV) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[ring_div] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `(pa:A->B->bool) b`;
                   `ring_sub l z ((h:A->B) a)`;
                   `ring_inv l (ring_sub l z ((h:A->B) a0))`]
      CURVE_EVAL_MUL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `ring_div l (ring_sub l z ((h:A->B) a))
                             (ring_sub l z (h a0))`;
                 `(pa:A->B->bool) b`; `winf:B->bool`]
    CURVE_DIVISOR_EVAL_SUB_OF) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `ring_sub l z ((h:A->B) b)`;
                 `(pa:A->B->bool) a`; `(pa:A->B->bool) a0`]
    CURVE_DIVISOR_EVAL_SUB_OF) THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL; FIELD_MUL_EQ_0; FIELD_INV_EQ_0; RING_INV] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MATCH_MP_TAC FIELD_CROSS_RATIO THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The two inductions and the abstract reciprocity                           *)
(* ------------------------------------------------------------------------- *)

(* the relation against z - h b, f of ord 0 at pa b and winf *)
let CURVE_WEIL_REC_LINEAR = prove
 (`!k l (h:A->B) z winf (pa:A->B->bool) b.
        field_extension (k,l) h /\
        (!w. curve_place (k,l) h w ==> curve_place_degree (k,l) h w = 1) /\
        (!y e. y IN ring_carrier l /\ ~(y = ring_0 l) /\
               e IN group_carrier
                     (free_abelian_group {w | curve_place (k,l) h w}) /\
               (!w. curve_place (k,l) h w
                    ==> dest_frag e w = curve_ord l w y)
               ==> curve_divisor_degree (k,l) h e = &0) /\
        (!y. y IN ring_carrier l /\ ~(y = ring_0 l) /\
             (!w. curve_place (k,l) h w ==> curve_ord l w y = &0)
             ==> ?c. c IN ring_carrier k /\ ~(c = ring_0 k) /\ y = h c) /\
        z IN ring_carrier l /\ curve_place (k,l) h winf /\
        (!c. c IN ring_carrier k
             ==> curve_place (k,l) h (pa c) /\ ~(pa c = winf) /\
                 !w. curve_place (k,l) h w
                     ==> dest_frag (frag_sub (frag_of (pa c)) (frag_of winf))
                                   w =
                         curve_ord l w (ring_sub l z (h c))) /\
        (!w. curve_place (k,l) h w
             ==> w = winf \/ ?c. c IN ring_carrier k /\ w = pa c) /\
        (!c c'. c IN ring_carrier k /\ c' IN ring_carrier k /\ ~(c = c')
                ==> ~(pa c = pa c')) /\
        b IN ring_carrier k
        ==> !f df.
              f IN ring_carrier l /\ ~(f = ring_0 l) /\
              df IN group_carrier
                     (free_abelian_group {w | curve_place (k,l) h w}) /\
              (!w. curve_place (k,l) h w
                   ==> dest_frag df w = curve_ord l w f) /\
              curve_ord l winf f = &0 /\ curve_ord l (pa b) f = &0
              ==> curve_divisor_eval (k,l) h f
                   (frag_sub (frag_of (pa b)) (frag_of winf)) =
                  curve_divisor_eval (k,l) h (ring_sub l z (h b)) df`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n f df.
      CARD(frag_support df) = n /\
      f IN ring_carrier l /\ ~(f = ring_0 l) /\
      df IN group_carrier
             (free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
      (!w. curve_place (k,l) h w ==> dest_frag df w = curve_ord l w f) /\
      curve_ord l winf f = &0 /\ curve_ord l ((pa:A->B->bool) b) f = &0
      ==> curve_divisor_eval (k,l) h f
           (frag_sub (frag_of (pa b)) (frag_of winf)) =
          curve_divisor_eval (k,l) h (ring_sub l z (h b)) df`
  (fun th -> SMT_TAC[th]) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(LABEL_TAC "ih") THEN
  MAP_EVERY X_GEN_TAC [`f:B`; `df:(B->bool)frag`] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `z:B`; `winf:B->bool`;
                 `pa:A->B->bool`; `b:A`] CURVE_WEIL_LINEAR_DIVISOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) ((pa:A->B->bool) b) /\
                ~(pa b = winf)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN frag_support df
        ==> curve_place (k,l) (h:A->B) w /\ ~(curve_ord l w f = &0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `f:B`;
                   `df:(B->bool)frag`] CURVE_DIVISOR_OF_SUPPORT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_CASES_TAC `frag_support (df:(B->bool)frag) = {}` THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `ring_sub l z ((h:A->B) b)`; `f:B`;
                   `frag_sub (frag_of ((pa:A->B->bool) b)) (frag_of winf)`;
                   `df:(B->bool)frag`] CURVE_WEIL_REC_ORD0) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `frag_support (df:(B->bool)frag) = {}` THEN
      REWRITE_TAC[FRAG_SUPPORT_EQ_EMPTY] THEN DISCH_THEN SUBST_ALL_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[DEST_FRAG_0]) THEN ASM_SMT_TAC[];
      DISCH_THEN(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  SUBGOAL_THEN `isum (frag_support df) (dest_frag (df:(B->bool)frag)) = &0`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `df:(B->bool)frag`]
      CURVE_DIVISOR_DEGREE_RATIONAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `f:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`dest_frag (df:(B->bool)frag)`;
                 `frag_support (df:(B->bool)frag)`] ISUM_ZERO_EXISTS) THEN
  ASM_REWRITE_TAC[FINITE_FRAG_SUPPORT] THEN
  MATCH_MP_TAC(TAUT `~p /\ (q ==> r) ==> (p \/ q ==> r)`) THEN CONJ_TAC THENL
   [UNDISCH_TAC `~(frag_support (df:(B->bool)frag) = {})` THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; frag_support; IN_ELIM_THM] THEN
    MESON_TAC[];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM; INT_GT] THEN
    MAP_EVERY X_GEN_TAC [`wn:B->bool`; `wpt:B->bool`] THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `curve_place (k,l) (h:A->B) wpt /\ ~(curve_ord l wpt f = &0) /\
    curve_place (k,l) h wn /\ ~(curve_ord l wn f = &0)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(wpt:B->bool = winf) /\ ~(wn:B->bool = winf)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(curve_ord l winf (f:B) = &0)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM((fun th -> MP_TAC(SPEC `wpt:B->bool` th) THEN
                         MP_TAC(SPEC `wn:B->bool` th)) o
    check (fun th -> is_forall(concl th) &&
                     is_disj(rand(snd(dest_forall(concl th)))))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:A`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `~(a:A = b) /\ ~(a0:A = b)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(curve_ord l ((pa:A->B->bool) b) (f:B) = &0)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((pa:A->B->bool) a = pa a0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `&0 < dest_frag (df:(B->bool)frag) ((pa:A->B->bool) a)` THEN
    UNDISCH_TAC `dest_frag (df:(B->bool)frag) ((pa:A->B->bool) a0) < &0` THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`a:A`; `b:A`] o
    check (fun th -> is_forall(concl th) &&
                     is_forall(snd(dest_forall(concl th))) &&
                     type_of(fst(dest_forall(concl th))) = `:A`)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`a0:A`; `b:A`] o
    check (fun th -> is_forall(concl th) &&
                     is_forall(snd(dest_forall(concl th))) &&
                     type_of(fst(dest_forall(concl th))) = `:A`)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `~((pa:A->B->bool) a0 = pa a) /\ ~(winf = pa a) /\ ~(winf = pa a0) /\
    ~(pa b = pa a) /\ ~(pa b = pa a0) /\ ~(winf = pa b)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN GEN_REWRITE_TAC RAND_CONV [EQ_SYM_EQ] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `z:B`; `winf:B->bool`;
                 `pa:A->B->bool`; `a:A`; `a0:A`] CURVE_WEIL_RATIO_DIVISOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `z:B`; `winf:B->bool`;
                 `pa:A->B->bool`; `a:A`; `a0:A`; `b:A`] CURVE_WEIL_REC_CROSS)
                     THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `dest_frag (df:(B->bool)frag) ((pa:A->B->bool) b) = &0 /\
    dest_frag df winf = &0`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w
        ==> dest_frag (frag_sub (frag_of ((pa:A->B->bool) b))
                                (frag_of winf)) w = &0 \/
            dest_frag (frag_sub (frag_of (pa a)) (frag_of (pa a0))) w = &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_OF] THEN
    ASM_CASES_TAC `w = (pa:A->B->bool) a` THEN
    ASM_CASES_TAC `w = (pa:A->B->bool) a0` THEN
    ASM_REWRITE_TAC[INT_SUB_REFL; INT_SUB_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w
        ==> dest_frag (frag_sub (frag_of ((pa:A->B->bool) b))
                                (frag_of winf)) w = &0 \/
            dest_frag (frag_add df
                        (frag_cmul (--(dest_frag df (pa a)))
                          (frag_sub (frag_of (pa a)) (frag_of (pa a0))))) w =
            &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[DEST_FRAG_ADD; DEST_FRAG_CMUL; DEST_FRAG_SUB;
                DEST_FRAG_OF] THEN
    ASM_CASES_TAC `w = (pa:A->B->bool) b` THENL
     [ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ASM_CASES_TAC `w:B->bool = winf` THEN ASM_REWRITE_TAC[] THEN
      INT_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`;
                 `ring_div l (ring_sub l z ((h:A->B) a))
                             (ring_sub l z (h a0))`;
                 `--(dest_frag (df:(B->bool)frag) ((pa:A->B->bool) a))`]
    UNIT_GROUP_ZPOW_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `ring_div l (ring_sub l z ((h:A->B) a))
                             (ring_sub l z (h a0))`;
                 `frag_sub (frag_of ((pa:A->B->bool) a)) (frag_of (pa a0))`;
                 `--(dest_frag (df:(B->bool)frag) ((pa:A->B->bool) a))`]
    CURVE_DIVISOR_OF_ZPOW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul l f
     (group_zpow (unit_group l)
       (ring_div l (ring_sub l z ((h:A->B) a)) (ring_sub l z (h a0)))
       (--(dest_frag (df:(B->bool)frag) ((pa:A->B->bool) a)))) IN
    ring_carrier l /\
    ~(ring_mul l f
       (group_zpow (unit_group l)
         (ring_div l (ring_sub l z ((h:A->B) a)) (ring_sub l z (h a0)))
         (--(dest_frag (df:(B->bool)frag) ((pa:A->B->bool) a)))) =
      ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `f:B`;
                 `group_zpow (unit_group l)
                   (ring_div l (ring_sub l z ((h:A->B) a))
                               (ring_sub l z (h a0)))
                   (--(dest_frag (df:(B->bool)frag) ((pa:A->B->bool) a)))`;
                 `df:(B->bool)frag`;
                 `frag_cmul (--(dest_frag (df:(B->bool)frag)
                                          ((pa:A->B->bool) a)))
                   (frag_sub (frag_of (pa a)) (frag_of (pa a0)))`]
    CURVE_DIVISOR_OF_MUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_divisor_eval (k,l) (h:A->B)
     (ring_mul l f
       (group_zpow (unit_group l)
         (ring_div l (ring_sub l z (h a)) (ring_sub l z (h a0)))
         (--(dest_frag (df:(B->bool)frag) ((pa:A->B->bool) a)))))
     (frag_sub (frag_of (pa b)) (frag_of winf)) =
    curve_divisor_eval (k,l) h (ring_sub l z (h b))
     (frag_add df (frag_cmul (--(dest_frag df (pa a)))
                    (frag_sub (frag_of (pa a)) (frag_of (pa a0)))))`
  ASSUME_TAC THENL
   [REMOVE_THEN "ih" (MP_TAC o SPEC
     `CARD(frag_support(frag_add (df:(B->bool)frag)
        (frag_cmul (--(dest_frag df ((pa:A->B->bool) a)))
                   (frag_sub (frag_of (pa a)) (frag_of (pa a0))))))`) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `CARD(frag_support (df:(B->bool)frag)) = n` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC CARD_PSUBSET THEN
      REWRITE_TAC[FINITE_FRAG_SUPPORT; PSUBSET_ALT] THEN
      REWRITE_TAC[SUBSET; frag_support; IN_ELIM_THM; DEST_FRAG_ADD;
                  DEST_FRAG_CMUL; DEST_FRAG_SUB; DEST_FRAG_OF] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `w:B->bool` THEN
        ASM_CASES_TAC `w = (pa:A->B->bool) a` THEN
        ASM_CASES_TAC `w = (pa:A->B->bool) a0` THEN
        ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
        EXISTS_TAC `(pa:A->B->bool) a` THEN ASM_REWRITE_TAC[] THEN
        ASM_INT_ARITH_TAC];
      ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `winf:B->bool`);
      FIRST_ASSUM(MP_TAC o SPEC `(pa:A->B->bool) b`)] THEN
    ANTS_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[DEST_FRAG_ADD; DEST_FRAG_CMUL; DEST_FRAG_SUB;
                DEST_FRAG_OF] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `ring_sub l z ((h:A->B) b)`;
                 `ring_div l (ring_sub l z ((h:A->B) a))
                             (ring_sub l z (h a0))`;
                 `f:B`;
                 `frag_sub (frag_of ((pa:A->B->bool) b)) (frag_of winf)`;
                 `frag_sub (frag_of ((pa:A->B->bool) a)) (frag_of (pa a0))`;
                 `df:(B->bool)frag`;
                 `dest_frag (df:(B->bool)frag) ((pa:A->B->bool) a)`]
    CURVE_WEIL_REC_PEEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

(* the relation when f has ord 0 at winf *)
let CURVE_WEIL_REC_INFTY0 = prove
 (`!k l (h:A->B) z winf (pa:A->B->bool).
        field_extension (k,l) h /\
        (!w. curve_place (k,l) h w ==> curve_place_degree (k,l) h w = 1) /\
        (!y e. y IN ring_carrier l /\ ~(y = ring_0 l) /\
               e IN group_carrier
                     (free_abelian_group {w | curve_place (k,l) h w}) /\
               (!w. curve_place (k,l) h w
                    ==> dest_frag e w = curve_ord l w y)
               ==> curve_divisor_degree (k,l) h e = &0) /\
        (!y. y IN ring_carrier l /\ ~(y = ring_0 l) /\
             (!w. curve_place (k,l) h w ==> curve_ord l w y = &0)
             ==> ?c. c IN ring_carrier k /\ ~(c = ring_0 k) /\ y = h c) /\
        z IN ring_carrier l /\ curve_place (k,l) h winf /\
        (!c. c IN ring_carrier k
             ==> curve_place (k,l) h (pa c) /\ ~(pa c = winf) /\
                 !w. curve_place (k,l) h w
                     ==> dest_frag (frag_sub (frag_of (pa c)) (frag_of winf))
                                   w =
                         curve_ord l w (ring_sub l z (h c))) /\
        (!w. curve_place (k,l) h w
             ==> w = winf \/ ?c. c IN ring_carrier k /\ w = pa c) /\
        (!c c'. c IN ring_carrier k /\ c' IN ring_carrier k /\ ~(c = c')
                ==> ~(pa c = pa c'))
        ==> !f g df dg.
              f IN ring_carrier l /\ ~(f = ring_0 l) /\
              g IN ring_carrier l /\ ~(g = ring_0 l) /\
              df IN group_carrier
                     (free_abelian_group {w | curve_place (k,l) h w}) /\
              dg IN group_carrier
                     (free_abelian_group {w | curve_place (k,l) h w}) /\
              (!w. curve_place (k,l) h w
                   ==> dest_frag df w = curve_ord l w f) /\
              (!w. curve_place (k,l) h w
                   ==> dest_frag dg w = curve_ord l w g) /\
              (!w. curve_place (k,l) h w
                   ==> curve_ord l w f = &0 \/ curve_ord l w g = &0) /\
              curve_ord l winf f = &0
              ==> curve_divisor_eval (k,l) h f dg =
                  curve_divisor_eval (k,l) h g df`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n f g df dg.
      CARD(frag_support dg DELETE winf) = n /\
      f IN ring_carrier l /\ ~(f = ring_0 l) /\
      g IN ring_carrier l /\ ~(g = ring_0 l) /\
      df IN group_carrier
             (free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
      dg IN group_carrier
             (free_abelian_group {w | curve_place (k,l) h w}) /\
      (!w. curve_place (k,l) h w ==> dest_frag df w = curve_ord l w f) /\
      (!w. curve_place (k,l) h w ==> dest_frag dg w = curve_ord l w g) /\
      (!w. curve_place (k,l) h w
           ==> curve_ord l w f = &0 \/ curve_ord l w g = &0) /\
      curve_ord l winf f = &0
      ==> curve_divisor_eval (k,l) h f dg = curve_divisor_eval (k,l) h g df`
  (fun th -> REPEAT STRIP_TAC THEN MATCH_MP_TAC th THEN
             EXISTS_TAC
              `CARD(frag_support (dg:(B->bool)frag) DELETE winf)` THEN
             ASM_REWRITE_TAC[]) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(LABEL_TAC "ih") THEN
  MAP_EVERY X_GEN_TAC
   [`f:B`; `g:B`; `df:(B->bool)frag`; `dg:(B->bool)frag`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN
   `!w. w IN frag_support dg
        ==> curve_place (k,l) (h:A->B) w /\ ~(curve_ord l w g = &0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:B`;
                   `dg:(B->bool)frag`] CURVE_DIVISOR_OF_SUPPORT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `dest_frag (df:(B->bool)frag) winf = &0` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `frag_support (dg:(B->bool)frag) DELETE winf = {}` THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `f:B`; `g:B`;
                   `df:(B->bool)frag`; `dg:(B->bool)frag`] CURVE_WEIL_REC_ORD0)
                       THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `frag_support (dg:(B->bool)frag) SUBSET {winf}`
      ASSUME_TAC THENL
       [UNDISCH_TAC `frag_support (dg:(B->bool)frag) DELETE winf = {}` THEN
        SET_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `curve_divisor_degree (k,l) (h:A->B) dg = &0` ASSUME_TAC
      THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `g:B` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
      ASM_CASES_TAC `w:B->bool = winf` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN
        MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
        SUBGOAL_THEN `frag_support (dg:(B->bool)frag) = {winf}` ASSUME_TAC
        THENL
         [MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[SING_SUBSET] THEN
          ASM_SIMP_TAC[frag_support; IN_ELIM_THM];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `dg:(B->bool)frag`]
          CURVE_DIVISOR_DEGREE_RATIONAL) THEN
        ASM_REWRITE_TAC[ISUM_SING] THEN DISCH_THEN(MP_TAC o SYM) THEN
        ASM_SIMP_TAC[];
        UNDISCH_TAC `frag_support (dg:(B->bool)frag) SUBSET {winf}` THEN
        REWRITE_TAC[SUBSET; IN_SING] THEN
        DISCH_THEN(MP_TAC o SPEC `w:B->bool`) THEN
        ASM_REWRITE_TAC[frag_support; IN_ELIM_THM] THEN ASM_SIMP_TAC[]];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  REWRITE_TAC[IN_DELETE] THEN
  DISCH_THEN(X_CHOOSE_THEN `wb:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) wb /\ ~(curve_ord l wb g = &0)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `wb:B->bool` o
    check (fun th -> is_forall(concl th) &&
                     is_disj(rand(snd(dest_forall(concl th)))) &&
                     is_exists(rand(rand(snd(dest_forall(concl th))))))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `z:B`; `winf:B->bool`;
                 `pa:A->B->bool`; `b:A`] CURVE_WEIL_LINEAR_DIVISOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `b:A` o
    check (fun th -> is_forall(concl th) &&
                     type_of(fst(dest_forall(concl th))) = `:A` &&
                     is_imp(snd(dest_forall(concl th))))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN `~(winf = (pa:A->B->bool) b)` ASSUME_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [EQ_SYM_EQ] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_ord l ((pa:A->B->bool) b) (f:B) = &0` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `(pa:A->B->bool) b` o check (fun th ->
      concl th = `!w. curve_place (k,l) (h:A->B) w
                      ==> curve_ord l w f = &0 \/ curve_ord l w g = &0`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `dest_frag (df:(B->bool)frag) ((pa:A->B->bool) b) = &0 /\
    ~(dest_frag (dg:(B->bool)frag) (pa b) = &0)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `z:B`; `winf:B->bool`;
                 `pa:A->B->bool`; `b:A`] CURVE_WEIL_REC_LINEAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`f:B`; `df:(B->bool)frag`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w
        ==> dest_frag (df:(B->bool)frag) w = &0 \/
            dest_frag (frag_sub (frag_of ((pa:A->B->bool) b))
                                (frag_of winf)) w = &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_OF] THEN
    ASM_CASES_TAC `w = (pa:A->B->bool) b` THEN
    ASM_CASES_TAC `w:B->bool = winf` THEN
    ASM_REWRITE_TAC[INT_SUB_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w
        ==> dest_frag (df:(B->bool)frag) w = &0 \/
            dest_frag (frag_add dg
              (frag_cmul (--(dest_frag dg ((pa:A->B->bool) b)))
                (frag_sub (frag_of (pa b)) (frag_of winf)))) w = &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC `dest_frag (df:(B->bool)frag) w = &0` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(w = (pa:A->B->bool) b) /\ ~(w:B->bool = winf)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `dest_frag (dg:(B->bool)frag) w = &0` ASSUME_TAC THENL
     [SUBGOAL_THEN `~(curve_ord l w (f:B) = &0)` ASSUME_TAC THENL
       [UNDISCH_TAC `~(dest_frag (df:(B->bool)frag) w = &0)` THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o SPEC `w:B->bool` o check (fun th ->
        concl th = `!w. curve_place (k,l) (h:A->B) w
                        ==> curve_ord l w f = &0 \/
                            curve_ord l w g = &0`)) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[DEST_FRAG_ADD; DEST_FRAG_CMUL; DEST_FRAG_SUB;
                    DEST_FRAG_OF] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `ring_sub l z ((h:A->B) b)`;
                 `--(dest_frag (dg:(B->bool)frag) ((pa:A->B->bool) b))`]
    UNIT_GROUP_ZPOW_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `ring_sub l z ((h:A->B) b)`;
                 `frag_sub (frag_of ((pa:A->B->bool) b)) (frag_of winf)`;
                 `--(dest_frag (dg:(B->bool)frag) ((pa:A->B->bool) b))`]
    CURVE_DIVISOR_OF_ZPOW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul l g
     (group_zpow (unit_group l) (ring_sub l z ((h:A->B) b))
       (--(dest_frag (dg:(B->bool)frag) ((pa:A->B->bool) b)))) IN
    ring_carrier l /\
    ~(ring_mul l g
       (group_zpow (unit_group l) (ring_sub l z ((h:A->B) b))
         (--(dest_frag (dg:(B->bool)frag) ((pa:A->B->bool) b)))) =
      ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:B`;
                 `group_zpow (unit_group l) (ring_sub l z ((h:A->B) b))
                   (--(dest_frag (dg:(B->bool)frag) ((pa:A->B->bool) b)))`;
                 `dg:(B->bool)frag`;
                 `frag_cmul (--(dest_frag (dg:(B->bool)frag)
                                          ((pa:A->B->bool) b)))
                   (frag_sub (frag_of (pa b)) (frag_of winf))`]
    CURVE_DIVISOR_OF_MUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_divisor_eval (k,l) (h:A->B) f
     (frag_add dg (frag_cmul (--(dest_frag dg ((pa:A->B->bool) b)))
                    (frag_sub (frag_of (pa b)) (frag_of winf)))) =
    curve_divisor_eval (k,l) h
     (ring_mul l g
       (group_zpow (unit_group l) (ring_sub l z (h b))
         (--(dest_frag (dg:(B->bool)frag) (pa b))))) df`
  ASSUME_TAC THENL
   [REMOVE_THEN "ih" (MP_TAC o SPEC
     `CARD(frag_support(frag_add (dg:(B->bool)frag)
        (frag_cmul (--(dest_frag dg ((pa:A->B->bool) b)))
                   (frag_sub (frag_of (pa b)) (frag_of winf)))) DELETE
           winf)`) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `CARD(frag_support (dg:(B->bool)frag) DELETE winf) = n` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC CARD_PSUBSET THEN
      REWRITE_TAC[FINITE_DELETE; FINITE_FRAG_SUPPORT; PSUBSET_ALT] THEN
      REWRITE_TAC[SUBSET; IN_DELETE; frag_support; IN_ELIM_THM; DEST_FRAG_ADD;
                  DEST_FRAG_CMUL; DEST_FRAG_SUB; DEST_FRAG_OF] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `w:B->bool` THEN
        ASM_CASES_TAC `w = (pa:A->B->bool) b` THEN
        ASM_CASES_TAC `w:B->bool = winf` THEN
        ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
        EXISTS_TAC `(pa:A->B->bool) b` THEN ASM_REWRITE_TAC[] THEN
        INT_ARITH_TAC];
      ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `w:B->bool` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "frag_add"))
          (concl th) &&
      not(can (find_term (fun t -> is_const t &&
                                   fst(dest_const t) = "curve_ord"))
              (concl th)))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      MATCH_MP_TAC(TAUT `(a <=> c) /\ (b <=> d) ==> (a \/ b ==> c \/ d)`) THEN
      CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `f:B`;
                 `ring_sub l z ((h:A->B) b)`; `g:B`; `df:(B->bool)frag`;
                 `frag_sub (frag_of ((pa:A->B->bool) b)) (frag_of winf)`;
                 `dg:(B->bool)frag`;
                 `dest_frag (dg:(B->bool)frag) ((pa:A->B->bool) b)`]
    CURVE_WEIL_REC_PEEL) THEN
  ASM_REWRITE_TAC[]);;

(* Weil reciprocity for an abstract k(x) *)
let CURVE_WEIL_RECIPROCITY_LINEAR = prove
 (`!k l (h:A->B) z winf (pa:A->B->bool) f g df dg.
        field_extension (k,l) h /\
        (!w. curve_place (k,l) h w ==> curve_place_degree (k,l) h w = 1) /\
        (!y e. y IN ring_carrier l /\ ~(y = ring_0 l) /\
               e IN group_carrier
                     (free_abelian_group {w | curve_place (k,l) h w}) /\
               (!w. curve_place (k,l) h w
                    ==> dest_frag e w = curve_ord l w y)
               ==> curve_divisor_degree (k,l) h e = &0) /\
        (!y. y IN ring_carrier l /\ ~(y = ring_0 l) /\
             (!w. curve_place (k,l) h w ==> curve_ord l w y = &0)
             ==> ?c. c IN ring_carrier k /\ ~(c = ring_0 k) /\ y = h c) /\
        z IN ring_carrier l /\ curve_place (k,l) h winf /\
        (!c. c IN ring_carrier k
             ==> curve_place (k,l) h (pa c) /\ ~(pa c = winf) /\
                 !w. curve_place (k,l) h w
                     ==> dest_frag (frag_sub (frag_of (pa c)) (frag_of winf))
                                   w =
                         curve_ord l w (ring_sub l z (h c))) /\
        (!w. curve_place (k,l) h w
             ==> w = winf \/ ?c. c IN ring_carrier k /\ w = pa c) /\
        (!c c'. c IN ring_carrier k /\ c' IN ring_carrier k /\ ~(c = c')
                ==> ~(pa c = pa c')) /\
        f IN ring_carrier l /\ ~(f = ring_0 l) /\
        g IN ring_carrier l /\ ~(g = ring_0 l) /\
        df IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        dg IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w ==> dest_frag df w = curve_ord l w f) /\
        (!w. curve_place (k,l) h w ==> dest_frag dg w = curve_ord l w g) /\
        (!w. curve_place (k,l) h w
             ==> curve_ord l w f = &0 \/ curve_ord l w g = &0)
        ==> curve_divisor_eval (k,l) h f dg = curve_divisor_eval (k,l) h g df`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `z:B`; `winf:B->bool`;
                 `pa:A->B->bool`] CURVE_WEIL_REC_INFTY0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `winf:B->bool` o check (fun th ->
    concl th = `!w. curve_place (k,l) (h:A->B) w
                    ==> curve_ord l w f = &0 \/ curve_ord l w g = &0`)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[DISJ_SYM] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* k(x)                                                                      *)
(* ------------------------------------------------------------------------- *)

let RATFUNC_FIELD_EXTENSION = prove
 (`!k:A ring.
        field k
        ==> field_extension (k,fraction_ring(poly_ring k (:1)))
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} o poly_const k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[field_extension] THEN
  ASM_SIMP_TAC[FRACTION_FIELD; INTEGRAL_DOMAIN_POLY_RING;
               FIELD_IMP_INTEGRAL_DOMAIN] THEN
  MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
  EXISTS_TAC `poly_ring (k:A ring) (:1)` THEN
  REWRITE_TAC[RING_MONOMORPHISM_POLY_CONST; RING_MONOMORPHISM_FRACTIONATE]);;

let RATFUNC_LINEAR = prove
 (`!(k:A ring) c.
        field k /\ c IN ring_carrier k
        ==> curve_place
             (k,fraction_ring(poly_ring k (:1)))
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
             (ratfunc_place k
               (ring_sub (poly_ring k (:1)) (poly_var k one)
                         (poly_const k c))) /\
            ~(ratfunc_place k
               (ring_sub (poly_ring k (:1)) (poly_var k one)
                         (poly_const k c)) =
              ratfunc_place_infty k) /\
            !w. curve_place
                 (k,fraction_ring(poly_ring k (:1)))
                 (ring_fractionate (poly_ring k (:1))
                    {y | ring_regular (poly_ring k (:1)) y} o poly_const k) w
                ==> dest_frag
                     (frag_sub
                       (frag_of
                         (ratfunc_place k
                           (ring_sub (poly_ring k (:1)) (poly_var k one)
                                     (poly_const k c))))
                       (frag_of (ratfunc_place_infty k))) w =
                    curve_ord (fraction_ring(poly_ring k (:1))) w
                     (ring_sub (fraction_ring(poly_ring k (:1)))
                       (ring_fractionate (poly_ring k (:1))
                          {y | ring_regular (poly_ring k (:1)) y}
                          (poly_var k one))
                       ((ring_fractionate (poly_ring k (:1))
                          {y | ring_regular (poly_ring k (:1)) y} o
                         poly_const k) c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_irreducible (poly_ring k (:1))
     (ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k (c:A)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k (c:A)) =
      poly_sub k (poly_var k one) (poly_const k c)`
    SUBST1_TAC THENL [REWRITE_TAC[POLY_RING_CLAUSES]; ALL_TAC] THEN
    MATCH_MP_TAC POLY_DEG_1_IMP_IRREDUCIBLE THEN
    ASM_SIMP_TAC[POLY_X_MINUS_A_IN_CARRIER; POLY_DEG_X_MINUS_A;
                 TRIVIAL_RING_10; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CURVE_PLACE_RATFUNC_PLACE] THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN ASM_SIMP_TAC[RATFUNC_PLACE_INFTY_NE];
    ALL_TAC] THEN
  REWRITE_TAC[o_THM] THEN
  MP_TAC(MATCH_MP RING_HOMOMORPHISM_SUB (MATCH_MP
    RING_MONOMORPHISM_IMP_HOMOMORPHISM
    (ISPEC `poly_ring (k:A ring) (:1)` RING_MONOMORPHISM_FRACTIONATE))) THEN
  DISCH_THEN(MP_TAC o SPECL [`poly_var (k:A ring) one`;
                             `poly_const (k:A ring) c:(1->num)->A`]) THEN
  ASM_REWRITE_TAC[POLY_VAR_UNIV; POLY_CONST] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  X_GEN_TAC `w:(((1->num)->A)#((1->num)->A)->bool)->bool` THEN DISCH_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RATFUNC_ORD_X_SUB_C THEN
  ASM_REWRITE_TAC[]);;

(* Weil reciprocity, stated out                                              *)
let RATFUNC_WEIL_RECIPROCITY = prove
 (`!(k:A ring) f g df dg.
        algebraically_closed_field k /\
        f IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
        ~(f = ring_0(fraction_ring(poly_ring k (:1)))) /\
        g IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
        ~(g = ring_0(fraction_ring(poly_ring k (:1)))) /\
        df IN group_carrier
               (free_abelian_group
                 {w | curve_place
                       (k,fraction_ring(poly_ring k (:1)))
                       (ring_fractionate (poly_ring k (:1))
                          {y | ring_regular (poly_ring k (:1)) y} o
                        poly_const k) w}) /\
        dg IN group_carrier
               (free_abelian_group
                 {w | curve_place
                       (k,fraction_ring(poly_ring k (:1)))
                       (ring_fractionate (poly_ring k (:1))
                          {y | ring_regular (poly_ring k (:1)) y} o
                        poly_const k) w}) /\
        (!w. curve_place
              (k,fraction_ring(poly_ring k (:1)))
              (ring_fractionate (poly_ring k (:1))
                 {y | ring_regular (poly_ring k (:1)) y} o poly_const k) w
             ==> dest_frag df w =
                 curve_ord (fraction_ring(poly_ring k (:1))) w f) /\
        (!w. curve_place
              (k,fraction_ring(poly_ring k (:1)))
              (ring_fractionate (poly_ring k (:1))
                 {y | ring_regular (poly_ring k (:1)) y} o poly_const k) w
             ==> dest_frag dg w =
                 curve_ord (fraction_ring(poly_ring k (:1))) w g) /\
        (!w. curve_place
              (k,fraction_ring(poly_ring k (:1)))
              (ring_fractionate (poly_ring k (:1))
                 {y | ring_regular (poly_ring k (:1)) y} o poly_const k) w
             ==> curve_ord (fraction_ring(poly_ring k (:1))) w f = &0 \/
                 curve_ord (fraction_ring(poly_ring k (:1))) w g = &0) /\
        (!w. w IN frag_support df
             ==> curve_place_degree
                  (k,fraction_ring(poly_ring k (:1)))
                  (ring_fractionate (poly_ring k (:1))
                     {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
                  w = 1) /\
        (!w. w IN frag_support dg
             ==> curve_place_degree
                  (k,fraction_ring(poly_ring k (:1)))
                  (ring_fractionate (poly_ring k (:1))
                     {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
                  w = 1)
        ==> curve_divisor_eval
             (k,fraction_ring(poly_ring k (:1)))
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
             f dg =
            curve_divisor_eval
             (k,fraction_ring(poly_ring k (:1)))
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
             g df`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
    `ring_fractionate (poly_ring k (:1))
       {y | ring_regular (poly_ring (k:A ring) (:1)) y} o poly_const k`;
    `ring_fractionate (poly_ring k (:1))
       {y | ring_regular (poly_ring (k:A ring) (:1)) y} (poly_var k one)`;
    `ratfunc_place_infty (k:A ring)`;
    `\c:A. ratfunc_place k
            (ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k c))`;
    `f:((1->num)->A)#((1->num)->A)->bool`;
    `g:((1->num)->A)#((1->num)->A)->bool`;
    `df:((((1->num)->A)#((1->num)->A)->bool)->bool)frag`;
    `dg:((((1->num)->A)#((1->num)->A)->bool)->bool)frag`]
   CURVE_WEIL_RECIPROCITY_LINEAR) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RATFUNC_FIELD_EXTENSION;
               CURVE_PLACE_RATFUNC_PLACE_INFTY] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `w:(((1->num)->A)#((1->num)->A)->bool)->bool` THEN
    DISCH_TAC THEN MATCH_MP_TAC RATFUNC_PLACE_DEGREE_ALGCLOSED THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC
     [`y:((1->num)->A)#((1->num)->A)->bool`;
      `e:((((1->num)->A)#((1->num)->A)->bool)->bool)frag`] THEN
    STRIP_TAC THEN MATCH_MP_TAC RATFUNC_DIVISOR_DEGREE_ORD THEN
    EXISTS_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN STRIP_TAC THEN
    REWRITE_TAC[o_THM] THEN MATCH_MP_TAC RATFUNC_ORD_EQ_0_CONST THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `poly_ring (k:A ring) (:1)` THEN
    SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
             RING_MONOMORPHISM_FRACTIONATE; POLY_VAR_UNIV];
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC RATFUNC_LINEAR THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `w:(((1->num)->A)#((1->num)->A)->bool)->bool` THEN
    DISCH_TAC THEN MATCH_MP_TAC RATFUNC_PLACE_POINT_CASES THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`c:A`; `c':A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RATFUNC_PLACE_POINT_EQ]]);;
