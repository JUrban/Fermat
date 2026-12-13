(* ========================================================================= *)
(* The Mordell-Weil theorem over Q: E(Q) is finitely generated for every     *)
(* elliptic curve E over Q (MORDELL_WEIL). The 2-descent map of descent2.ml  *)
(* takes its values in K(S,2), for K the cubic number field Q[t]/(f) and S   *)
(* the primes dividing the discriminant, and K(S,2) is finite                *)
(* (NUMBER_FIELD_KSM_FINITE of the ANT library).                             *)
(*                                                                           *)
(* For y^2 = f(x) = x^3 + a x^2 + b x + c with integer coefficients and no   *)
(* rational point of order 2, the cubic algebra K = Q[t]/(f) (cubic_ring of  *)
(* descent2.ml) is a field (CUBIC_RING_FIELD) and a number field             *)
(* (CUBIC_NUMBER_FIELD), and its ring of integers contains the triples of    *)
(* integers (CUBIC_INTEGRAL). If (m/e^2, n/e^3) is on the curve, with m and  *)
(* e coprime, then alpha = m - e^2 theta times                               *)
(* G = (m^2 + a e^2 m + b e^4) + e^2 (m + a e^2) theta + e^4 theta^2 is n^2  *)
(* (CUBIC_DESCENT_FACTOR); a prime of O_K containing alpha and G contains    *)
(* e^4 f'(theta), hence e (and then m) or the discriminant                   *)
(* (CUBIC_DESCENT_COFACTOR, CUBIC_DESCENT_DISC). So the valuation of alpha   *)
(* is even at every prime not containing the discriminant                    *)
(* (EC_DESCENT2_EVEN_VALUATION), and every value of the 2-descent map is     *)
(* alpha w^2 with such an alpha (EC_DESCENT2_INTEGRAL_REP).                  *)
(*                                                                           *)
(* Hence the values of the 2-descent map lie in finitely many square         *)
(* classes, and MORDELL_WEIL follows by the canonical height argument        *)
(* (MORDELL_WEIL_DESCENT2), after a general Weierstrass equation is brought  *)
(* to the form y^2 = f(x) with integer coefficients                          *)
(* (EC_RATIONAL_SQUARE_FORM); curves with a                                  *)
(* rational point of order 2 are covered by MORDELL_WEIL_TWO_TORSION.        *)
(*                                                                           *)
(* Uses the ANT library (ANT/: number fields, rings of integers as Dedekind  *)
(* domains, valuations, S-units and the finiteness of K(S,m)) on the updated *)
(* Library/ringtheory.ml and fieldtheory.ml; its unit theorem needs          *)
(* Multivariate/cauchy.ml.                                                   *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/descent2.ml";;
needs "Elliptic/ectorsion.ml";;
needs "ANT/sunits.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_mordellweil_iface = !the_interface;;
let ellport_mordellweil_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The base ring embeds in the cubic algebra.                                *)
(* ------------------------------------------------------------------------- *)

let CUBIC_RING_EMBEDDING = prove
 (`!r a b c:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_monomorphism (r,cubic_ring r (a,b,c))
                              (\u. (u,ring_0 r,ring_0 r))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
               FORALL_IN_IMAGE; CUBIC_RING_CLAUSES; RING_0; PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN RING_TAC);;

let CUBIC_RING_CHAR = prove
 (`!r a b c:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_char(cubic_ring r (a,b,c)) = ring_char r`,
  MESON_TAC[CUBIC_RING_EMBEDDING; RING_CHAR_MONOMORPHIC_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* If t^3 + a t^2 + b t + c has no root in the field k then K is a field.    *)
(* ------------------------------------------------------------------------- *)

(* A nonzero linear element u = u0 + u1 theta is a unit: u times             *)
(* u0^2 - a u0 u1 + b u1^2 + (a u1^2 - u0 u1) theta + u1^2 theta^2 is        *)
(* N = u0^3 - a u0^2 u1 + b u0 u1^2 - c u1^3, which is u0^3 if u1 = 0 and    *)
(* -u1^3 f(-u0/u1) otherwise.                                                *)

let CUBIC_RING_LINEAR_UNIT = prove
 (`!f a b c u0 u1:A.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        (!x. x IN ring_carrier f
             ==> ~(ring_add f (ring_pow f x 3)
                    (ring_add f (ring_mul f a (ring_pow f x 2))
                                (ring_add f (ring_mul f b x) c)) =
                   ring_0 f)) /\
        u0 IN ring_carrier f /\ u1 IN ring_carrier f /\
        ~(u0 = ring_0 f /\ u1 = ring_0 f)
        ==> ring_unit (cubic_ring f (a,b,c)) (u0,u1,ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `n = ring_sub f
         (ring_add f
           (ring_sub f (ring_pow f u0 3)
                       (ring_mul f a (ring_mul f (ring_pow f u0 2) u1)))
           (ring_mul f b (ring_mul f u0 (ring_pow f u1 2))))
         (ring_mul f c (ring_pow f u1 3)):A` THEN
  SUBGOAL_THEN `(n:A) IN ring_carrier f` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(n:A = ring_0 f)` ASSUME_TAC THENL
   [ASM_CASES_TAC `u1:A = ring_0 f` THENL
     [SUBGOAL_THEN `n = ring_pow f u0 3:A` SUBST1_TAC THENL
       [RING_TAC;
        ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                     ARITH_EQ] THEN
        ASM_MESON_TAC[]];
      ALL_TAC] THEN
    ABBREV_TAC `v = ring_inv f u1:A` THEN
    SUBGOAL_THEN `(v:A) IN ring_carrier f /\ ring_mul f u1 v = ring_1 f`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "v" THEN ASM_SIMP_TAC[RING_INV; FIELD_UNIT; FIELD_MUL_RINV];
      FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
        concl th = `ring_inv f u1 = v:A`))] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_neg f (ring_mul f u0 v):A`) THEN
    ASM_SIMP_TAC[RING_NEG; RING_MUL] THEN RING_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `d = ring_inv f n:A` THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier f /\ ring_mul f n d = ring_1 f`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_SIMP_TAC[RING_INV; FIELD_UNIT; FIELD_MUL_RINV];
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      concl th = `ring_inv f n = d:A`))] THEN
  ASM_SIMP_TAC[ring_unit; CUBIC_RING_CLAUSES; RING_0] THEN
  EXISTS_TAC
   `(ring_mul f d (ring_add f (ring_sub f (ring_pow f u0 2)
                                          (ring_mul f a (ring_mul f u0 u1)))
                              (ring_mul f b (ring_pow f u1 2))),
     ring_mul f d (ring_sub f (ring_mul f a (ring_pow f u1 2))
                              (ring_mul f u0 u1)),
     ring_mul f d (ring_pow f u1 2)):A#A#A` THEN
  ASM_SIMP_TAC[CUBIC_RING_CLAUSES; RING_ADD; RING_SUB; RING_MUL; RING_POW;
               PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN RING_TAC);;

(* If u2 <> 0 then u = u0 + u1 theta + u2 theta^2 times                      *)
(* (a u2 - u1) + u2 theta is the linear element m0 + m1 theta, where         *)
(* u2^3 f((u1 - a u2)/u2) = -(m1 (u1 - a u2) + m0 u2), so m0 + m1 theta is   *)
(* nonzero, hence a unit, and so is u.                                       *)

let CUBIC_RING_FIELD = prove
 (`!f a b c:A.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        (!x. x IN ring_carrier f
             ==> ~(ring_add f (ring_pow f x 3)
                    (ring_add f (ring_mul f a (ring_pow f x 2))
                                (ring_add f (ring_mul f b x) c)) = ring_0 f))
        ==> field(cubic_ring f (a,b,c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[FIELD_EQ_ALL_UNITS] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[CUBIC_RING_CLAUSES; PAIR_EQ] THEN ASM_MESON_TAC[field];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`u0:A`; `u1:A`; `u2:A`] THEN
  ASM_SIMP_TAC[CUBIC_RING_CLAUSES; PAIR_EQ] THEN STRIP_TAC THEN
  ASM_CASES_TAC `u2:A = ring_0 f` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MATCH_MP_TAC CUBIC_RING_LINEAR_UNIT THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `m0 = ring_sub f (ring_sub f (ring_mul f a (ring_mul f u0 u2))
                                (ring_mul f u0 u1))
                    (ring_mul f c (ring_pow f u2 2)):A` THEN
  ABBREV_TAC
   `m1 = ring_sub f
          (ring_sub f (ring_add f (ring_mul f u0 u2)
                                  (ring_mul f a (ring_mul f u1 u2)))
                      (ring_pow f u1 2))
          (ring_mul f b (ring_pow f u2 2)):A` THEN
  SUBGOAL_THEN `(m0:A) IN ring_carrier f /\ (m1:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m0"; "m1"] THEN CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(m0:A = ring_0 f /\ m1 = ring_0 f)` ASSUME_TAC THENL
   [STRIP_TAC THEN
    ABBREV_TAC `v = ring_inv f u2:A` THEN
    SUBGOAL_THEN `(v:A) IN ring_carrier f /\ ring_mul f u2 v = ring_1 f`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "v" THEN ASM_SIMP_TAC[RING_INV; FIELD_UNIT; FIELD_MUL_RINV];
      FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
        concl th = `ring_inv f u2 = v:A`))] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `ring_mul f (ring_sub f u1 (ring_mul f a u2)) v:A`) THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL] THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (cubic_ring f (a,b,c)) (u0,u1,u2)
      (ring_sub f (ring_mul f a u2) u1,u2,ring_0 f) =
    (m0,m1,ring_0 f):A#A#A`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CUBIC_RING_CLAUSES; PAIR_EQ] THEN
    REPEAT CONJ_TAC THEN RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`cubic_ring f (a,b,c):(A#A#A)ring`; `(u0,u1,u2):A#A#A`;
                 `(ring_sub f (ring_mul f a u2) u1,u2,ring_0 f):A#A#A`]
         RING_UNIT_MUL_EQ) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[CUBIC_RING_CLAUSES; RING_SUB; RING_MUL; RING_0];
    MATCH_MP_TAC(TAUT `p ==> (p <=> q /\ r) ==> q`) THEN
    MATCH_MP_TAC CUBIC_RING_LINEAR_UNIT THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Small helpers: the characteristic of Q, sums over {0,1,2}.                *)
(* ------------------------------------------------------------------------- *)

let RING_CHAR_RATIONAL_FIELD = prove
 (`ring_char rational_field = 0`,
  REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
              REAL_OF_NUM_EQ]);;

let FORALL_LT_3 = prove
 (`!P. (!i. i < 3 ==> P i) <=> P 0 /\ P 1 /\ P 2`,
  GEN_TAC THEN REWRITE_TAC[ARITH_RULE `i < 3 <=> i = 0 \/ i = 1 \/ i = 2`] THEN
  MESON_TAC[]);;

let RING_SUM_LT_3 = prove
 (`!r f:num->A.
        f 0 IN ring_carrier r /\ f 1 IN ring_carrier r /\
        f 2 IN ring_carrier r
        ==> ring_sum r {i | i < 3} f =
            ring_add r (f 0) (ring_add r (f 1) (f 2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{i:num | i < 3} = {0,1,2}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
    ARITH_TAC;
    SIMP_TAC[RING_SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
    ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ARITH_EQ] THEN
    ASM_SIMP_TAC[RING_ADD_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The integers of the cubic algebra, its prime subfield and a basis.        *)
(* ------------------------------------------------------------------------- *)

let CUBIC_RING_OF_INT = prove
 (`!r a b c:A n.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_of_int (cubic_ring r (a,b,c)) n =
            (ring_of_int r n,ring_0 r,ring_0 r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`; `b:A`; `c:A`] CUBIC_RING_EMBEDDING) THEN
  ASM_REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(MP_TAC o SPEC `n:int` o
    MATCH_MP RING_HOMOMORPHISM_RING_OF_INT o CONJUNCT1) THEN
  REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

(* The prime subfield consists of the quotients of integers                  *)
(* (PRIME_SUBFIELD_CHAR_0), i.e. of the (q,0,0) with q rational.             *)

let CUBIC_RING_PRIME_SUBFIELD = prove
 (`!a b c x.
        rational a /\ rational b /\ rational c /\
        field(cubic_ring rational_field (a,b,c))
        ==> (x IN ring_carrier(subfield_generated
                    (cubic_ring rational_field (a,b,c)) {}) <=>
             ?q. rational q /\ x = (q,&0,&0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `a IN ring_carrier rational_field /\ b IN ring_carrier rational_field /\
    c IN ring_carrier rational_field`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_RATIONAL_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPEC `cubic_ring rational_field (a,b,c)` PRIME_SUBFIELD_CHAR_0) THEN
  ASM_SIMP_TAC[CUBIC_RING_CHAR; RING_CHAR_RATIONAL_FIELD] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!m n. ring_div (cubic_ring rational_field (a,b,c))
            (ring_of_int (cubic_ring rational_field (a,b,c)) m)
            (ring_of_int (cubic_ring rational_field (a,b,c)) n) =
          (real_of_int m / real_of_int n,&0,&0)`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`rational_field`; `a:real`; `b:real`; `c:real`]
      CUBIC_RING_EMBEDDING) THEN
    ASM_REWRITE_TAC[ring_monomorphism] THEN
    DISCH_THEN(MP_TAC o SPECL [`real_of_int m`; `real_of_int n`] o
      MATCH_MP FIELD_HOMOMORPHISM_DIV o CONJ FIELD_RATIONAL_FIELD o
      CONJUNCT1) THEN
    ASM_SIMP_TAC[CUBIC_RING_OF_INT; RATIONAL_FIELD_OF_INT; IN_RATIONAL_FIELD;
                 RATIONAL_REAL_OF_INT; RATIONAL_FIELD_OPS] THEN
    REWRITE_TAC[RATIONAL_FIELD_CLAUSES] THEN MESON_TAC[];
    REWRITE_TAC[IN_ELIM_THM; RATIONAL_INT_FRAC] THEN MESON_TAC[]]);;

let CUBIC_RING_FREE_BASIS = prove
 (`!a b c g.
        rational a /\ rational b /\ rational c /\
        field(cubic_ring rational_field (a,b,c)) /\
        g 0 = (&1,&0,&0) /\ g 1 = (&0,&1,&0) /\ g 2 = (&0,&0,&1)
        ==> free_basis (subfield_generated (cubic_ring rational_field (a,b,c))
                          {},
                        cubic_ring rational_field (a,b,c)) I 3 g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `a IN ring_carrier rational_field /\ b IN ring_carrier rational_field /\
    c IN ring_carrier rational_field`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_RATIONAL_FIELD]; ALL_TAC] THEN
  ASM_SIMP_TAC[free_basis; CUBIC_RING_PRIME_SUBFIELD; FORALL_LT_3; I_THM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[CUBIC_RING_CLAUSES; IN_RATIONAL_FIELD; RATIONAL_NUM];
    ASM_SIMP_TAC[CUBIC_RING_CLAUSES; IN_RATIONAL_FIELD; RATIONAL_NUM];
    ASM_SIMP_TAC[CUBIC_RING_CLAUSES; IN_RATIONAL_FIELD; RATIONAL_NUM];
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`u0:real`; `u1:real`; `u2:real`] THEN
    ASM_SIMP_TAC[CUBIC_RING_CLAUSES; IN_RATIONAL_FIELD] THEN STRIP_TAC THEN
    EXISTS_TAC `\i. (if i = 0 then u0:real else if i = 1 then u1 else u2),
                    &0,&0` THEN
    REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_LT_3 o rand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_MUL; CUBIC_RING_CLAUSES; IN_RATIONAL_FIELD;
                   RATIONAL_NUM];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[CUBIC_RING_CLAUSES] THEN
    REWRITE_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS; PAIR_EQ] THEN
    REPEAT CONJ_TAC THEN REAL_ARITH_TAC;
    X_GEN_TAC `d:num->real#real#real` THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_LT_3 o lhand o lhand o
      snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_MUL; CUBIC_RING_CLAUSES; IN_RATIONAL_FIELD;
                   RATIONAL_NUM];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[SUBFIELD_GENERATED] THEN
    ASM_SIMP_TAC[CUBIC_RING_CLAUSES] THEN
    REWRITE_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS; PAIR_EQ] THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* K is a number field when the cubic has no rational root.                  *)
(* ------------------------------------------------------------------------- *)

let CUBIC_NUMBER_FIELD = prove
 (`!a b c.
        rational a /\ rational b /\ rational c /\
        (!x. ~ec_curve(rational_field,&0,a,&0,b,c) (SOME(x,&0)))
        ==> number_field(cubic_ring rational_field (a,b,c))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `a IN ring_carrier rational_field /\ b IN ring_carrier rational_field /\
    c IN ring_carrier rational_field`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_RATIONAL_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `field(cubic_ring rational_field (a,b,c))` ASSUME_TAC THENL
   [MATCH_MP_TAC CUBIC_RING_FIELD THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
    X_GEN_TAC `x:real` THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN
    REWRITE_TAC[ec_curve; IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES;
                RATIONAL_FIELD_OPS; RATIONAL_NUM] THEN
    DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[NUMBER_FIELD_ALT; CUBIC_RING_CHAR;
               RING_CHAR_RATIONAL_FIELD] THEN
  MAP_EVERY EXISTS_TAC
   [`3:num`;
    `\i:num. (if i = 0 then &1 else &0):real,
             (if i = 1 then &1 else &0):real,
             (if i = 2 then &1 else &0):real`] THEN
  MATCH_MP_TAC CUBIC_RING_FREE_BASIS THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Triples of integers are algebraic integers.                               *)
(* ------------------------------------------------------------------------- *)

let CUBIC_RING_THETA_INTEGRAL = prove
 (`!a b c.
        integer a /\ integer b /\ integer c
        ==> (&0,&1,&0) IN
            ring_carrier(ring_of_integers(cubic_ring rational_field (a,b,c)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `a IN ring_carrier rational_field /\ b IN ring_carrier rational_field /\
    c IN ring_carrier rational_field`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_RATIONAL_FIELD; RATIONAL_INTEGER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(&0,&1,&0) IN ring_carrier(cubic_ring rational_field (a,b,c))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CUBIC_RING_CLAUSES; IN_RATIONAL_FIELD; RATIONAL_NUM];
    ALL_TAC] THEN
  REWRITE_TAC[RING_OF_INTEGERS_CARRIER; IN_ELIM_THM] THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_FROM_RELATION THEN
  MAP_EVERY EXISTS_TAC
   [`3:num`;
    `\i:num. if i = 0 then int_of_real c
             else if i = 1 then int_of_real b else int_of_real a`] THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; INTEGER_RING;
                  IN_UNIV] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_LT_3 o rand o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL; RING_OF_INT; RING_POW];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[RING_POW_0; RING_POW_1; RING_POW_2;
               RING_RULE `!r x:A. x IN ring_carrier r
                                  ==> ring_pow r x 3 =
                                      ring_mul r x (ring_mul r x x)`] THEN
  ASM_SIMP_TAC[CUBIC_RING_OF_INT; RATIONAL_FIELD_OF_INT; REAL_OF_INT_OF_REAL;
               CUBIC_RING_CLAUSES] THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN REAL_ARITH_TAC);;

(* (u0,u1,u2) = u0 + (u1 + u2 theta) theta, built from integers and theta    *)
(* in the subring O_K.                                                       *)

let CUBIC_INTEGRAL = prove
 (`!a b c u0 u1 u2.
        integer a /\ integer b /\ integer c /\
        integer u0 /\ integer u1 /\ integer u2
        ==> (u0,u1,u2) IN
            ring_carrier(ring_of_integers(cubic_ring rational_field (a,b,c)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `a IN ring_carrier rational_field /\ b IN ring_carrier rational_field /\
    c IN ring_carrier rational_field`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_RATIONAL_FIELD; RATIONAL_INTEGER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(u0,u1,u2) =
    ring_add (cubic_ring rational_field (a,b,c))
     (ring_of_int (cubic_ring rational_field (a,b,c)) (int_of_real u0))
     (ring_mul (cubic_ring rational_field (a,b,c))
       (ring_add (cubic_ring rational_field (a,b,c))
         (ring_of_int (cubic_ring rational_field (a,b,c)) (int_of_real u1))
         (ring_mul (cubic_ring rational_field (a,b,c))
           (ring_of_int (cubic_ring rational_field (a,b,c)) (int_of_real u2))
           (&0,&1,&0)))
       (&0,&1,&0))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[CUBIC_RING_OF_INT; RATIONAL_FIELD_OF_INT;
                 REAL_OF_INT_OF_REAL; CUBIC_RING_CLAUSES] THEN
    REWRITE_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS; PAIR_EQ] THEN
    REPEAT CONJ_TAC THEN REAL_ARITH_TAC;
    MP_TAC(SPECL [`a:real`; `b:real`; `c:real`] CUBIC_RING_THETA_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `cubic_ring rational_field (a,b,c)`
      (CONJUNCT1 RING_OF_INTEGERS_SUBRING)) THEN
    MESON_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL;
              RING_OF_INT_IN_RING_OF_INTEGERS]]);;

(* ------------------------------------------------------------------------- *)
(* Identities for the descent value m - e^2 theta, over any ring.            *)
(* ------------------------------------------------------------------------- *)

(* With alpha = (m,-e^2,0) and G = (m^2 + a e^2 m + b e^4, e^2 (m + a e^2),  *)
(* e^4): if n^2 = m^3 + a m^2 e^2 + b m e^4 + c e^6 then alpha G = n^2       *)
(* (CUBIC_DESCENT_FACTOR); G = e^4 f'(theta) + alpha H with                  *)
(* f'(theta) = (b,2a,3) and H = (m + a e^2, 2 e^2, 0)                        *)
(* (CUBIC_DESCENT_COFACTOR); and f'(theta) times an explicit element is the  *)
(* discriminant (CUBIC_DESCENT_DISC).                                        *)

let CUBIC_DESCENT_FACTOR = prove
 (`!r a b c m e n:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
        m IN ring_carrier r /\ e IN ring_carrier r /\ n IN ring_carrier r /\
        ring_pow r n 2 =
        ring_add r (ring_pow r m 3)
         (ring_add r (ring_mul r a (ring_mul r (ring_pow r m 2)
                                                (ring_pow r e 2)))
           (ring_add r (ring_mul r b (ring_mul r m (ring_pow r e 4)))
                       (ring_mul r c (ring_pow r e 6))))
        ==> ring_mul (cubic_ring r (a,b,c))
             (m,ring_neg r (ring_pow r e 2),ring_0 r)
             (ring_add r (ring_pow r m 2)
               (ring_add r (ring_mul r a (ring_mul r (ring_pow r e 2) m))
                           (ring_mul r b (ring_pow r e 4))),
              ring_mul r (ring_pow r e 2)
                         (ring_add r m (ring_mul r a (ring_pow r e 2))),
              ring_pow r e 4) =
            (ring_pow r n 2,ring_0 r,ring_0 r)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CUBIC_RING_CLAUSES; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC);;

let CUBIC_DESCENT_COFACTOR = prove
 (`!r a b c m e:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
        m IN ring_carrier r /\ e IN ring_carrier r
        ==> (ring_add r (ring_pow r m 2)
              (ring_add r (ring_mul r a (ring_mul r (ring_pow r e 2) m))
                          (ring_mul r b (ring_pow r e 4))),
             ring_mul r (ring_pow r e 2)
                        (ring_add r m (ring_mul r a (ring_pow r e 2))),
             ring_pow r e 4) =
            ring_add (cubic_ring r (a,b,c))
             (ring_mul (cubic_ring r (a,b,c))
               (ring_pow r e 4,ring_0 r,ring_0 r)
               (b,ring_mul r (ring_of_num r 2) a,ring_of_num r 3))
             (ring_mul (cubic_ring r (a,b,c))
               (m,ring_neg r (ring_pow r e 2),ring_0 r)
               (ring_add r m (ring_mul r a (ring_pow r e 2)),
                ring_mul r (ring_of_num r 2) (ring_pow r e 2),ring_0 r))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CUBIC_RING_CLAUSES; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let CUBIC_DESCENT_DISC = prove
 (`!r a b c:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_mul (cubic_ring r (a,b,c))
             (b,ring_mul r (ring_of_num r 2) a,ring_of_num r 3)
             (ring_mul r (ring_of_num r 16)
               (ring_sub r (ring_add r (ring_mul r (ring_pow r a 2) b)
                                       (ring_mul r (ring_of_num r 3)
                                                   (ring_mul r a c)))
                           (ring_mul r (ring_of_num r 4) (ring_pow r b 2))),
              ring_mul r (ring_of_num r 16)
               (ring_sub r (ring_add r (ring_mul r (ring_of_num r 2)
                                                   (ring_pow r a 3))
                                       (ring_mul r (ring_of_num r 9) c))
                           (ring_mul r (ring_of_num r 7) (ring_mul r a b))),
              ring_mul r (ring_of_num r 16)
               (ring_sub r (ring_mul r (ring_of_num r 2) (ring_pow r a 2))
                           (ring_mul r (ring_of_num r 6) b))) =
            (ec_disc(r,ring_0 r,a,ring_0 r,b,c),ring_0 r,ring_0 r)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CUBIC_RING_CLAUSES; PAIR_EQ; ec_disc; ec_b2; ec_b4; ec_b6;
               ec_b8] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Generic facts about ideals and valuations.                                *)
(* ------------------------------------------------------------------------- *)

let IN_RING_IDEAL_ADD_CANCEL = prove
 (`!r j x y:A.
        ring_ideal r j /\ x IN ring_carrier r /\ y IN j
        ==> (ring_add r x y IN j <=> x IN j)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  EQ_TAC THEN ASM_SIMP_TAC[IN_RING_IDEAL_ADD] THEN DISCH_TAC THEN
  SUBGOAL_THEN `x = ring_sub r (ring_add r x y) (y:A)` SUBST1_TAC THENL
   [RING_TAC; ASM_SIMP_TAC[IN_RING_IDEAL_SUB]]);;

let PRIME_IDEAL_RING_OF_INT_COPRIME = prove
 (`!r p m n.
        prime_ideal r p /\ coprime(m,n)
        ==> ~(ring_of_int r m IN p /\ ring_of_int (r:A ring) n IN p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_coprime] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `x:int` (X_CHOOSE_TAC `y:int`))) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_1_NOT_IN_PRIME_IDEAL) THEN
  REWRITE_TAC[GSYM RING_OF_INT_1] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[RING_OF_INT_ADD; RING_OF_INT_MUL] THEN
  MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; IN_RING_IDEAL_RMUL; RING_OF_INT]);;

(* If x y = z^2 with x, y nonzero and not both in p, then v_p(x) is even:    *)
(* v_p(x) + v_p(y) = 2 v_p(z) and one of v_p(x), v_p(y) is 0.                *)

let DEDEKIND_PRINCIPAL_EVEN_VALUATION = prove
 (`!r p x y z:A.
        dedekind_domain r /\ prime_ideal r p /\ ~(p = {ring_0 r}) /\
        x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r /\
        ~(x = ring_0 r) /\ ~(y = ring_0 r) /\
        ring_mul r x y = ring_pow r z 2 /\ ~(x IN p /\ y IN p)
        ==> EVEN(ideal_valuation r p (ideal_generated r {x}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `~(z:A = ring_0 r)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `ring_mul r x y = ring_pow r z 2:A` THEN
    ASM_SIMP_TAC[RING_POW_ZERO; ARITH_EQ; INTEGRAL_DOMAIN_MUL_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:A. w IN ring_carrier r /\ ~(w = ring_0 r)
          ==> (ideal_valuation r p (ideal_generated r {w}) = 0 <=>
               ~(w IN p))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `p:A->bool`; `ideal_generated r {w:A}`]
      IDEAL_VALUATION_EQ_0) THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_GENERATED_EQ_0;
                 IDEAL_GENERATED_MINIMAL_EQ; PRIME_IMP_RING_IDEAL] THEN
    DISCH_THEN(K ALL_TAC) THEN
    ASM_REWRITE_TAC[SET_RULE
     `(s:A->bool) INTER {x} SUBSET t <=> x IN s ==> x IN t`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A->bool`; `ideal_generated r {x:A}`;
                 `ideal_generated r {y:A}`] IDEAL_VALUATION_IDEAL_PROD) THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A->bool`; `ideal_generated r {z:A}`; `2`]
    IDEAL_VALUATION_IDEAL_POW) THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_GENERATED_EQ_0;
               IDEAL_PROD_PRINCIPAL; IDEAL_POW_PRINCIPAL] THEN
  DISCH_THEN(K ALL_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `x:A` th) THEN MP_TAC(SPEC `y:A` th)) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(x:A) IN p` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `~((y:A) IN p)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[EVEN_DOUBLE];
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[EVEN]]);;

(* ------------------------------------------------------------------------- *)
(* The cubic algebra over Q on explicit triples of reals.                    *)
(* ------------------------------------------------------------------------- *)

let CUBIC_RATIONAL_CLAUSES = prove
 (`!a b c.
        rational a /\ rational b /\ rational c
        ==> (!u0 u1 u2.
               (u0,u1,u2) IN ring_carrier(cubic_ring rational_field (a,b,c))
               <=> rational u0 /\ rational u1 /\ rational u2) /\
            ring_0(cubic_ring rational_field (a,b,c)) = (&0,&0,&0) /\
            ring_1(cubic_ring rational_field (a,b,c)) = (&1,&0,&0) /\
            (!u0 u1 u2.
               ring_neg(cubic_ring rational_field (a,b,c)) (u0,u1,u2) =
               (--u0,--u1,--u2)) /\
            (!u0 u1 u2 v0 v1 v2.
               ring_add(cubic_ring rational_field (a,b,c)) (u0,u1,u2)
                       (v0,v1,v2) =
               (u0 + v0,u1 + v1,u2 + v2)) /\
            (!u0 u1 u2 v0 v1 v2.
               ring_mul(cubic_ring rational_field (a,b,c)) (u0,u1,u2)
                       (v0,v1,v2) =
               (u0 * v0 - c * (u1 * v2 + u2 * v1) + (a * c) * u2 * v2,
                (u0 * v1 + u1 * v0) - b * (u1 * v2 + u2 * v1) +
                (a * b - c) * u2 * v2,
                ((u0 * v2 + u1 * v1) + u2 * v0) - a * (u1 * v2 + u2 * v1) +
                (a pow 2 - b) * u2 * v2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `a:real`; `b:real`; `c:real`]
    CUBIC_RING_CLAUSES) THEN
  ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS;
                  IN_RATIONAL_FIELD]);;

let CUBIC_RATIONAL_OF_INT = prove
 (`!a b c k.
        rational a /\ rational b /\ rational c
        ==> ring_of_int(cubic_ring rational_field (a,b,c)) k =
            (real_of_int k,&0,&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `a:real`; `b:real`; `c:real`; `k:int`]
    CUBIC_RING_OF_INT) THEN
  ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_RATIONAL_FIELD;
                  RATIONAL_FIELD_OF_INT]);;

(* ------------------------------------------------------------------------- *)
(* The valuations of m - e^2 theta.                                          *)
(* ------------------------------------------------------------------------- *)

(* With alpha = (m,-e^2,0) = m - e^2 theta, N = ring_of_int K n and          *)
(* G = (m^2 + a e^2 m + b e^4, e^2 (m + a e^2), e^4): alpha G = N^2          *)
(* (CUBIC_DESCENT_FACTOR) and G = e^4 f'(theta) + alpha H                    *)
(* (CUBIC_DESCENT_COFACTOR). If alpha and G were in p then so would be       *)
(* e^4 f'(theta). If f'(theta) is in p, so is Delta (CUBIC_DESCENT_DISC); if *)
(* e^4 is, then e and m = alpha + e^2 theta are, contradicting coprime(m,e). *)

let EC_DESCENT2_EVEN_VALUATION = prove
 (`!a b c d m e n p.
        integer a /\ integer b /\ integer c /\
        ~(ec_disc(rational_field,&0,a,&0,b,c) = &0) /\
        real_of_int d = ec_disc(rational_field,&0,a,&0,b,c) /\
        (!x. ~ec_curve(rational_field,&0,a,&0,b,c) (SOME(x,&0))) /\
        ~(e = &0) /\ coprime(m,e) /\
        ec_curve(rational_field,&0,a,&0,b,c)
          (SOME(real_of_int m / real_of_int e pow 2,
                real_of_int n / real_of_int e pow 3)) /\
        prime_ideal (ring_of_integers(cubic_ring rational_field (a,b,c))) p /\
        ~(p = {ring_0(cubic_ring rational_field (a,b,c))}) /\
        ~(ring_of_int (cubic_ring rational_field (a,b,c)) d IN p)
        ==> EVEN(ideal_valuation
                  (ring_of_integers(cubic_ring rational_field (a,b,c))) p
                  (ideal_generated
                    (ring_of_integers(cubic_ring rational_field (a,b,c)))
                    {(real_of_int m,--(real_of_int e pow 2),&0)}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rational a /\ rational b /\ rational c` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_INTEGER]; ALL_TAC] THEN
  MAP_EVERY (fun t -> ASSUME_TAC(ISPEC t INTEGER_REAL_OF_INT))
   [`m:int`; `e:int`; `n:int`] THEN
  SUBGOAL_THEN `~(real_of_int e = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_INT_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (cubic_ring rational_field (a,b,c))
      (real_of_int m,--(real_of_int e pow 2),&0)
      (real_of_int m pow 2 + a * real_of_int e pow 2 * real_of_int m +
       b * real_of_int e pow 4,
       real_of_int e pow 2 * (real_of_int m + a * real_of_int e pow 2),
       real_of_int e pow 4) =
    ring_pow (cubic_ring rational_field (a,b,c))
      (ring_of_int (cubic_ring rational_field (a,b,c)) n) 2`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_INT_POW] THEN
    ASM_SIMP_TAC[CUBIC_RATIONAL_OF_INT; int_pow_th] THEN
    MP_TAC(ISPECL [`rational_field`; `a:real`; `b:real`; `c:real`;
                   `real_of_int m`; `real_of_int e`; `real_of_int n`]
      CUBIC_DESCENT_FACTOR) THEN
    REWRITE_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS;
                IN_RATIONAL_FIELD] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[RATIONAL_INTEGER] THEN
    UNDISCH_TAC
     `ec_curve(rational_field,&0,a,&0,b,c)
       (SOME(real_of_int m / real_of_int e pow 2,
             real_of_int n / real_of_int e pow 3))` THEN
    REWRITE_TAC[ec_curve; IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES;
                RATIONAL_FIELD_OPS] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    UNDISCH_TAC `~(real_of_int e = &0)` THEN
    SPEC_TAC(`real_of_int m`,`u:real`) THEN
    SPEC_TAC(`real_of_int n`,`v:real`) THEN
    SPEC_TAC(`real_of_int e`,`w:real`) THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:real`; `b:real`; `c:real`] CUBIC_NUMBER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  SUBGOAL_THEN
   `ring_ideal (ring_of_integers(cubic_ring rational_field (a,b,c))) p`
  ASSUME_TAC THENL [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u0 u1 u2. integer u0 /\ integer u1 /\ integer u2
               ==> (u0,u1,u2) IN ring_carrier
                     (ring_of_integers(cubic_ring rational_field (a,b,c)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CUBIC_INTEGRAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(real_of_int m,--(real_of_int e pow 2),&0) IN ring_carrier
      (ring_of_integers(cubic_ring rational_field (a,b,c))) /\
    (real_of_int m pow 2 + a * real_of_int e pow 2 * real_of_int m +
     b * real_of_int e pow 4,
     real_of_int e pow 2 * (real_of_int m + a * real_of_int e pow 2),
     real_of_int e pow 4) IN ring_carrier
      (ring_of_integers(cubic_ring rational_field (a,b,c))) /\
    (real_of_int e pow 4,&0,&0) IN ring_carrier
      (ring_of_integers(cubic_ring rational_field (a,b,c))) /\
    (b,&2 * a,&3) IN ring_carrier
      (ring_of_integers(cubic_ring rational_field (a,b,c))) /\
    (real_of_int m + a * real_of_int e pow 2,&2 * real_of_int e pow 2,&0) IN
      ring_carrier (ring_of_integers(cubic_ring rational_field (a,b,c))) /\
    (&16 * ((a pow 2 * b + &3 * a * c) - &4 * b pow 2),
     &16 * ((&2 * a pow 3 + &9 * c) - &7 * a * b),
     &16 * (&2 * a pow 2 - &6 * b)) IN ring_carrier
      (ring_of_integers(cubic_ring rational_field (a,b,c))) /\
    (&0,&1,&0) IN ring_carrier
      (ring_of_integers(cubic_ring rational_field (a,b,c)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN INTEGER_CLOSED_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((real_of_int m,--(real_of_int e pow 2),&0) IN p /\
      (real_of_int m pow 2 + a * real_of_int e pow 2 * real_of_int m +
       b * real_of_int e pow 4,
       real_of_int e pow 2 * (real_of_int m + a * real_of_int e pow 2),
       real_of_int e pow 4) IN p)`
  ASSUME_TAC THENL
   [STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul (cubic_ring rational_field (a,b,c))
        (real_of_int e pow 4,&0,&0) (b,&2 * a,&3) IN p`
    MP_TAC THENL
     [MP_TAC(ISPECL
       [`ring_of_integers(cubic_ring rational_field (a,b,c))`;
        `p:real#real#real->bool`;
        `ring_mul (cubic_ring rational_field (a,b,c))
           (real_of_int e pow 4,&0,&0) (b,&2 * a,&3)`;
        `ring_mul (cubic_ring rational_field (a,b,c))
           (real_of_int m,--(real_of_int e pow 2),&0)
           (real_of_int m + a * real_of_int e pow 2,
            &2 * real_of_int e pow 2,&0)`] IN_RING_IDEAL_ADD_CANCEL) THEN
      REWRITE_TAC[RING_OF_INTEGERS] THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MP_TAC(ISPECL
           [`ring_of_integers(cubic_ring rational_field (a,b,c))`;
            `(real_of_int e pow 4,&0,&0)`; `(b:real,&2 * a,&3)`]
           RING_MUL) THEN
          ASM_REWRITE_TAC[RING_OF_INTEGERS];
          MP_TAC(ISPECL
           [`ring_of_integers(cubic_ring rational_field (a,b,c))`;
            `p:real#real#real->bool`;
            `(real_of_int m,--(real_of_int e pow 2),&0)`;
            `(real_of_int m + a * real_of_int e pow 2,
              &2 * real_of_int e pow 2,&0)`] IN_RING_IDEAL_RMUL) THEN
          ASM_REWRITE_TAC[RING_OF_INTEGERS]];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MP_TAC(ISPECL [`rational_field`; `a:real`; `b:real`; `c:real`;
                     `real_of_int m`; `real_of_int e`]
        CUBIC_DESCENT_COFACTOR) THEN
      REWRITE_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS;
                  IN_RATIONAL_FIELD] THEN
      ASM_SIMP_TAC[RATIONAL_INTEGER] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`ring_of_integers(cubic_ring rational_field (a,b,c))`;
      `p:real#real#real->bool`;
      `(real_of_int e pow 4,&0,&0)`; `(b:real,&2 * a,&3)`]
     RING_MUL_IN_PRIME_IDEAL) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL
     [SUBGOAL_THEN `ring_of_int (cubic_ring rational_field (a,b,c)) e IN p`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL
         [`ring_of_integers(cubic_ring rational_field (a,b,c))`;
          `p:real#real#real->bool`;
          `ring_of_int (cubic_ring rational_field (a,b,c)) e`; `4`]
         RING_POW_IN_PRIME_IDEAL) THEN
        ASM_REWRITE_TAC[RING_OF_INTEGERS; RING_OF_INT_IN_RING_OF_INTEGERS;
                        ARITH_EQ] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        REWRITE_TAC[GSYM RING_OF_INT_POW] THEN
        ASM_SIMP_TAC[CUBIC_RATIONAL_OF_INT; int_pow_th];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_of_int (cubic_ring rational_field (a,b,c)) m IN p`
      ASSUME_TAC THENL
       [SUBGOAL_THEN
         `ring_of_int (cubic_ring rational_field (a,b,c)) m =
          ring_add (cubic_ring rational_field (a,b,c))
           (real_of_int m,--(real_of_int e pow 2),&0)
           (ring_mul (cubic_ring rational_field (a,b,c))
             (ring_pow (cubic_ring rational_field (a,b,c))
               (ring_of_int (cubic_ring rational_field (a,b,c)) e) 2)
             (&0,&1,&0))`
        SUBST1_TAC THENL
         [REWRITE_TAC[GSYM RING_OF_INT_POW] THEN
          ASM_SIMP_TAC[CUBIC_RATIONAL_OF_INT; CUBIC_RATIONAL_CLAUSES;
                       int_pow_th; PAIR_EQ] THEN
          REAL_ARITH_TAC;
          ALL_TAC] THEN
        MP_TAC(ISPECL
         [`ring_of_integers(cubic_ring rational_field (a,b,c))`;
          `p:real#real#real->bool`;
          `(real_of_int m,--(real_of_int e pow 2),&0)`;
          `ring_mul (cubic_ring rational_field (a,b,c))
             (ring_pow (cubic_ring rational_field (a,b,c))
               (ring_of_int (cubic_ring rational_field (a,b,c)) e) 2)
             (&0,&1,&0)`] IN_RING_IDEAL_ADD) THEN
        REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL
         [`ring_of_integers(cubic_ring rational_field (a,b,c))`;
          `p:real#real#real->bool`;
          `ring_pow (cubic_ring rational_field (a,b,c))
             (ring_of_int (cubic_ring rational_field (a,b,c)) e) 2`;
          `(&0,&1,&0):real#real#real`] IN_RING_IDEAL_RMUL) THEN
        REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL
         [`ring_of_integers(cubic_ring rational_field (a,b,c))`;
          `p:real#real#real->bool`;
          `ring_of_int (cubic_ring rational_field (a,b,c)) e`; `2`]
         RING_POW_IN_IDEAL) THEN
        ASM_REWRITE_TAC[RING_OF_INTEGERS; ARITH_EQ];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`ring_of_integers(cubic_ring rational_field (a,b,c))`;
        `p:real#real#real->bool`; `m:int`; `e:int`]
       PRIME_IDEAL_RING_OF_INT_COPRIME) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS];
      MP_TAC(ISPECL
       [`ring_of_integers(cubic_ring rational_field (a,b,c))`;
        `p:real#real#real->bool`; `(b:real,&2 * a,&3)`;
        `(&16 * ((a pow 2 * b + &3 * a * c) - &4 * b pow 2),
          &16 * ((&2 * a pow 3 + &9 * c) - &7 * a * b),
          &16 * (&2 * a pow 2 - &6 * b))`] IN_RING_IDEAL_RMUL) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
      MP_TAC(ISPECL [`rational_field`; `a:real`; `b:real`; `c:real`]
        CUBIC_DESCENT_DISC) THEN
      REWRITE_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS;
                  IN_RATIONAL_FIELD] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      UNDISCH_TAC
       `~(ring_of_int (cubic_ring rational_field (a,b,c)) d IN p)` THEN
      ASM_SIMP_TAC[CUBIC_RATIONAL_OF_INT]];
    ALL_TAC] THEN
  MATCH_MP_TAC DEDEKIND_PRINCIPAL_EVEN_VALUATION THEN
  MAP_EVERY EXISTS_TAC
   [`(real_of_int m pow 2 + a * real_of_int e pow 2 * real_of_int m +
      b * real_of_int e pow 4,
      real_of_int e pow 2 * (real_of_int m + a * real_of_int e pow 2),
      real_of_int e pow 4)`;
    `ring_of_int (cubic_ring rational_field (a,b,c)) n`] THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS; RING_OF_INT_IN_RING_OF_INTEGERS] THEN
  ASM_SIMP_TAC[CUBIC_RATIONAL_CLAUSES; PAIR_EQ; REAL_NEG_EQ_0;
               REAL_POW_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Reduction to y^2 = x^3 + a x^2 + b x + c with integer coefficients.       *)
(* ------------------------------------------------------------------------- *)

(* Completing the square: the change of variables y |-> y - (a1 x + a3)/2.   *)

let EC_RATIONAL_SQUARE_FORM = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6
        ==> ?a b c. rational a /\ rational b /\ rational c /\
                    ec_cov(rational_field,a1,a2,a3,a4,a6)
                          (&1,&0,--(a1 / &2),--(a3 / &2)) =
                    (rational_field,&0,a,&0,b,c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`; `--(a1 / &2)`; `--(a3 / &2)`]
    EC_COV_SHEAR) THEN
  ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD; RATIONAL_CLOSED;
               RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  DISCH_THEN SUBST1_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`a2 - --(a1 / &2) * a1 - --(a1 / &2) pow 2`;
    `a4 - --(a1 / &2) * a3 - --(a3 / &2) * a1 -
     &2 * --(a1 / &2) * --(a3 / &2)`;
    `a6 - --(a3 / &2) * a3 - --(a3 / &2) pow 2`] THEN
  REWRITE_TAC[PAIR_EQ] THEN REPEAT CONJ_TAC THEN
  TRY RATIONAL_TAC THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Every descent value is alpha w^2 with alpha integral, nonzero and of even *)
(* valuation at every prime not containing the discriminant.                 *)
(* ------------------------------------------------------------------------- *)

let EC_DESCENT2_INTEGRAL_REP = prove
 (`!a b c d P.
        integer a /\ integer b /\ integer c /\
        ~(ec_disc(rational_field,&0,a,&0,b,c) = &0) /\
        real_of_int d = ec_disc(rational_field,&0,a,&0,b,c) /\
        (!x. ~ec_curve(rational_field,&0,a,&0,b,c) (SOME(x,&0))) /\
        ec_curve(rational_field,&0,a,&0,b,c) P
        ==> ?alpha w.
              alpha IN ring_carrier(ring_of_integers
                                     (cubic_ring rational_field (a,b,c))) /\
              ~(alpha = ring_0(cubic_ring rational_field (a,b,c))) /\
              w IN ring_carrier(cubic_ring rational_field (a,b,c)) /\
              ec_descent2 (rational_field,a,b,c) P =
              ring_mul (cubic_ring rational_field (a,b,c)) alpha
               (ring_mul (cubic_ring rational_field (a,b,c)) w w) /\
              (!p. prime_ideal
                     (ring_of_integers(cubic_ring rational_field (a,b,c))) p /\
                   ~(p = {ring_0(cubic_ring rational_field (a,b,c))}) /\
                   ~(ring_of_int (cubic_ring rational_field (a,b,c)) d IN p)
                   ==> EVEN(ideal_valuation
                             (ring_of_integers
                               (cubic_ring rational_field (a,b,c))) p
                             (ideal_generated
                               (ring_of_integers
                                 (cubic_ring rational_field (a,b,c)))
                               {alpha})))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `a IN ring_carrier rational_field /\
                b IN ring_carrier rational_field /\
                c IN ring_carrier rational_field` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_RATIONAL_FIELD; RATIONAL_INTEGER]; ALL_TAC] THEN
  SUBGOAL_THEN `field(cubic_ring rational_field (a,b,c)) /\
                dedekind_domain
                  (ring_of_integers(cubic_ring rational_field (a,b,c)))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`a:real`; `b:real`; `c:real`] CUBIC_NUMBER_FIELD) THEN
    ASM_SIMP_TAC[RATIONAL_INTEGER; NUMBER_FIELD_IMP_FIELD;
                 DEDEKIND_RING_OF_INTEGERS];
    ALL_TAC] THEN
  UNDISCH_TAC `ec_curve(rational_field,&0,a,&0,b,c) P` THEN
  SPEC_TAC(`P:(real#real)option`,`P:(real#real)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`ring_1(cubic_ring rational_field (a,b,c))`;
                          `ring_1(cubic_ring rational_field (a,b,c))`] THEN
    SUBGOAL_THEN `ec_descent2 (rational_field,a,b,c) NONE =
                  ring_1(cubic_ring rational_field (a,b,c))` SUBST1_TAC THENL
     [REWRITE_TAC[ec_descent2] THEN
      MP_TAC(ISPECL [`rational_field`; `a:real`; `b:real`; `c:real`]
        CUBIC_RING_CLAUSES) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SIMP_TAC[RING_MUL_LID; RING_1] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GSYM(ISPEC `cubic_ring rational_field (a,b,c)`
        (CONJUNCT1(CONJUNCT2 RING_OF_INTEGERS))); RING_1];
      MATCH_MP_TAC FIELD_NONTRIVIAL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `p:real#real#real->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ideal_valuation (ring_of_integers(cubic_ring rational_field (a,b,c))) p
        (ideal_generated (ring_of_integers(cubic_ring rational_field (a,b,c)))
           {ring_1(cubic_ring rational_field (a,b,c))}) = 0`
     (fun th -> REWRITE_TAC[th; EVEN]) THEN
    UNDISCH_TAC `~(p = {ring_0(cubic_ring rational_field (a,b,c))})` THEN
    REWRITE_TAC[GSYM(ISPEC `cubic_ring rational_field (a,b,c)`
                  (CONJUNCT1 RING_OF_INTEGERS));
                GSYM(ISPEC `cubic_ring rational_field (a,b,c)`
                  (CONJUNCT1(CONJUNCT2 RING_OF_INTEGERS)))] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`ring_of_integers(cubic_ring rational_field (a,b,c))`;
      `p:real#real#real->bool`;
      `ideal_generated (ring_of_integers(cubic_ring rational_field (a,b,c)))
         {ring_1(ring_of_integers(cubic_ring rational_field (a,b,c)))}`]
      IDEAL_VALUATION_EQ_0) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    SUBGOAL_THEN
     `ring_1(ring_of_integers(cubic_ring rational_field (a,b,c))) IN
      ideal_generated (ring_of_integers(cubic_ring rational_field (a,b,c)))
        {ring_1(ring_of_integers(cubic_ring rational_field (a,b,c)))} /\
      ~(ring_1(ring_of_integers(cubic_ring rational_field (a,b,c))) IN p) /\
      ~(ring_1(ring_of_integers(cubic_ring rational_field (a,b,c))) =
        ring_0(ring_of_integers(cubic_ring rational_field (a,b,c))))`
    MP_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN
        REWRITE_TAC[IN_SING; RING_1];
        FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_PROPER_IDEAL) THEN
        SIMP_TAC[PROPER_IDEAL];
        REWRITE_TAC[RING_OF_INTEGERS] THEN
        MATCH_MP_TAC FIELD_NONTRIVIAL THEN ASM_REWRITE_TAC[]];
      SET_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `c:real`; `x:real`; `y:real`]
    EC_DENOM) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `E = ec_denom(SOME(x:real,y:real))` THEN
  DISCH_THEN(X_CHOOSE_THEN `m:int` (X_CHOOSE_THEN `n:int`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(E = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `&0:int < &E` THEN REWRITE_TAC[INT_OF_NUM_LT] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&E:real = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_EQ]; ALL_TAC] THEN
  UNDISCH_TAC `ec_curve(rational_field,&0,a,&0,b,c) (SOME(x,y))` THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`(real_of_int m,--(&E pow 2),&0):real#real#real`;
    `(inv(&E),&0,&0):real#real#real`] THEN
  ASM_REWRITE_TAC[ec_descent2] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CUBIC_INTEGRAL THEN
    ASM_SIMP_TAC[INTEGER_REAL_OF_INT; INTEGER_CLOSED];
    MP_TAC(ISPECL [`rational_field`; `a:real`; `b:real`; `c:real`]
      CUBIC_RING_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES; PAIR_EQ; REAL_NEG_EQ_0;
                    REAL_POW_EQ_0];
    MP_TAC(ISPECL [`rational_field`; `a:real`; `b:real`; `c:real`]
      CUBIC_RING_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[IN_RATIONAL_FIELD] THEN SIMP_TAC[RATIONAL_CLOSED];
    MP_TAC(ISPECL [`rational_field`; `a:real`; `b:real`; `c:real`]
      CUBIC_RING_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS; PAIR_EQ] THEN
    UNDISCH_TAC `~(&E:real = &0)` THEN CONV_TAC REAL_FIELD;
    X_GEN_TAC `p:real#real#real->bool` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`a:real`; `b:real`; `c:real`; `d:int`; `m:int`; `&E:int`;
                  `n:int`; `p:real#real#real->bool`]
      EC_DESCENT2_EVEN_VALUATION) THEN
    ASM_REWRITE_TAC[int_of_num_th; INT_OF_NUM_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* The Mordell-Weil theorem over Q. First: the descent values of every       *)
(* integral model without a rational point of order 2 lie in finitely many   *)
(* square classes, from the finiteness of K(S,2) (NUMBER_FIELD_KSM_FINITE of *)
(* ANT/sunits.ml) with S the primes of O_K containing the discriminant.      *)
(* Then E(Q) is finitely generated for every E over Q: curves with a         *)
(* rational point of order 2 are covered by MORDELL_WEIL_TWO_TORSION, the    *)
(* others by MORDELL_WEIL_DESCENT2, after completing the square and scaling  *)
(* to an integral model (EC_INTEGRAL_MODEL).                                 *)
(* ------------------------------------------------------------------------- *)

let MORDELL_WEIL = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> finitely_generated_group
              (ec_group(rational_field,a1,a2,a3,a4,a6))`,
  SUBGOAL_THEN
   `!a b c. integer a /\ integer b /\ integer c /\
            ~(ec_disc(rational_field,&0,a,&0,b,c) = &0) /\
            (!x. ~ec_curve(rational_field,&0,a,&0,b,c) (SOME(x,&0)))
            ==> ?D. FINITE D /\
                    D SUBSET ring_carrier(cubic_ring rational_field (a,b,c)) /\
                    !P. ec_curve(rational_field,&0,a,&0,b,c) P
                        ==> ?d z. d IN D /\
                                  z IN ring_carrier
                                        (cubic_ring rational_field (a,b,c)) /\
                                  ec_descent2 (rational_field,a,b,c) P =
                                  ring_mul (cubic_ring rational_field (a,b,c))
                                   d (ring_mul
                                       (cubic_ring rational_field (a,b,c))
                                       z z)`
  MP_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:real`; `b:real`; `c:real`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `?d:int. real_of_int d = ec_disc(rational_field,&0,a,&0,b,c)`
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `int_of_real(ec_disc(rational_field,&0,a,&0,b,c))` THEN
      REWRITE_TAC[GSYM(CONJUNCT2 int_tybij)] THEN
      REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8; RATIONAL_FIELD_CLAUSES;
                  RATIONAL_FIELD_OPS] THEN
      INTEGER_CLOSED_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `rational a /\ rational b /\ rational c` STRIP_ASSUME_TAC
    THENL [ASM_SIMP_TAC[RATIONAL_INTEGER]; ALL_TAC] THEN
    SUBGOAL_THEN `number_field(cubic_ring rational_field (a,b,c))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CUBIC_NUMBER_FIELD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ring_of_int (cubic_ring rational_field (a,b,c)) d =
        ring_0(cubic_ring rational_field (a,b,c)))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[CUBIC_RATIONAL_OF_INT; CUBIC_RATIONAL_CLAUSES; PAIR_EQ];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`cubic_ring rational_field (a,b,c)`;
      `{p | prime_ideal
              (ring_of_integers(cubic_ring rational_field (a,b,c))) p /\
            ~(p = {ring_0(cubic_ring rational_field (a,b,c))}) /\
            ring_of_int (cubic_ring rational_field (a,b,c)) d IN p}`;
      `2`] NUMBER_FIELD_KSM_FINITE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ARITH_EQ] THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{p | prime_ideal
               (ring_of_integers(cubic_ring rational_field (a,b,c))) p /\
             ~(p = {ring_0(cubic_ring rational_field (a,b,c))}) /\
             ~(dedekind_valuation
                (ring_of_integers(cubic_ring rational_field (a,b,c)),
                 cubic_ring rational_field (a,b,c)) I p
                (ring_of_int (cubic_ring rational_field (a,b,c)) d) = &0)}`
      THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NUMBER_FIELD_VALUATION_FINITE THEN
        ASM_REWRITE_TAC[RING_OF_INT];
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        X_GEN_TAC `p:real#real#real->bool` THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`cubic_ring rational_field (a,b,c)`;
                       `p:real#real#real->bool`;
                       `ring_of_int (cubic_ring rational_field (a,b,c)) d`]
          NUMBER_FIELD_VALUATION_PRIME_IDEAL) THEN
        ASM_REWRITE_TAC[RING_OF_INT_IN_RING_OF_INTEGERS] THEN INT_ARITH_TAC];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `D:real#real#real->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "c") (LABEL_TAC "x")))) THEN
    SUBGOAL_THEN `D SUBSET ring_carrier(cubic_ring rational_field (a,b,c))`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `u:real#real#real` THEN
      DISCH_TAC THEN REMOVE_THEN "c" (MP_TAC o SPEC `u:real#real#real`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `D:real#real#real->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `P:(real#real)option` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`a:real`; `b:real`; `c:real`; `d:int`; `P:(real#real)option`]
      EC_DESCENT2_INTEGRAL_REP) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`alpha:real#real#real`; `w:real#real#real`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `alpha IN ring_carrier(cubic_ring rational_field (a,b,c))` ASSUME_TAC
    THENL [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
    REMOVE_THEN "x" (MP_TAC o SPEC `alpha:real#real#real`) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `p:real#real#real->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN
      STRIP_TAC THEN
      UNDISCH_TAC
       `~(prime_ideal
            (ring_of_integers(cubic_ring rational_field (a,b,c))) p /\
          ~(p = {ring_0(cubic_ring rational_field (a,b,c))}) /\
          ring_of_int (cubic_ring rational_field (a,b,c)) d IN p)` THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_RING_OF_INTEGERS] THEN
      REWRITE_TAC[GSYM num_divides; DIVIDES_2] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real#real#real`
     (X_CHOOSE_THEN `z:real#real#real` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC
     [`e:real#real#real`;
      `ring_mul (cubic_ring rational_field (a,b,c)) z w`] THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    MATCH_MP_TAC(RING_RULE
     `!r d z w:A.
         d IN ring_carrier r /\ z IN ring_carrier r /\ w IN ring_carrier r
         ==> ring_mul r (ring_mul r d (ring_pow r z 2)) (ring_mul r w w) =
             ring_mul r d (ring_mul r (ring_mul r z w) (ring_mul r z w))`) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `D SUBSET ring_carrier(cubic_ring rational_field (a,b,c))` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!a b c. integer a /\ integer b /\ integer c /\
            ~(ec_disc(rational_field,&0,a,&0,b,c) = &0)
            ==> finitely_generated_group(ec_group(rational_field,&0,a,&0,b,c))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `?x. ec_curve(rational_field,&0,a,&0,b,c) (SOME(x,&0))` THENL
     [FIRST_X_ASSUM(X_CHOOSE_TAC `x0:real`) THEN
      MATCH_MP_TAC MORDELL_WEIL_TWO_TORSION THEN
      MAP_EVERY EXISTS_TAC [`x0:real`; `&0`] THEN
      ASM_SIMP_TAC[RATIONAL_INTEGER; RATIONAL_NUM; ec_neg;
                   RATIONAL_FIELD_CLAUSES] THEN
      REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_LID; REAL_NEG_0];
      MATCH_MP_TAC MORDELL_WEIL_DESCENT2 THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`a:real`; `b:real`; `c:real`] o
        check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `D:real#real#real->bool` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `D:real#real#real->bool` THEN
      ASM_SIMP_TAC[RATIONAL_INTEGER] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_RATIONAL_SQUARE_FORM) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:real`; `b:real`; `c:real`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&0`; `a:real`; `&0`; `b:real`; `c:real`]
    EC_INTEGRAL_MODEL) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:real`; `b1:int`; `b2:int`; `b3:int`; `b4:int`;
                       `b6:int`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`; `&1`; `&0`; `--(a1 / &2)`;
                 `--(a3 / &2)`] EC_COV_ISOMORPHIC_GROUP) THEN
  MP_TAC(ISPECL [`rational_field`; `&0`; `a:real`; `&0`; `b:real`;
                 `c:real`; `u:real`; `&0`; `&0`; `&0`]
    EC_COV_ISOMORPHIC_GROUP) THEN
  MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`; `&0`; `--(a1 / &2)`;
                 `--(a3 / &2)`] EC_COV_DISC_1) THEN
  MP_TAC(ISPECL [`rational_field`; `&0`; `a:real`; `&0`; `b:real`;
                 `c:real`; `u:real`; `&0`; `&0`; `&0`] EC_COV_INVARIANTS) THEN
  ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD; RATIONAL_CLOSED;
               RATIONAL_FIELD_CLAUSES] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `real_of_int b1 = &0 /\ real_of_int b3 = &0` STRIP_ASSUME_TAC
  THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term ((=) `real_of_int b6`)) (concl th) &&
      is_eq(concl th))) THEN
    REWRITE_TAC[ec_cov; PAIR_EQ; RATIONAL_FIELD_CLAUSES;
                RATIONAL_FIELD_OPS] THEN
    ASM_SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_CLOSED] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
     can (find_term ((=) `a1:real`)) (concl th))) THEN
  REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `real_of_int b1 = &0`;
                              ASSUME `real_of_int b3 = &0`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`real_of_int b2`; `real_of_int b4`;
                                `real_of_int b6`] o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=)
      `finitely_generated_group:((real#real)option)group->bool`))
        (concl th))) THEN
  REWRITE_TAC[INTEGER_REAL_OF_INT] THEN ANTS_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term ((=) `ring_pow rational_field u 12`)) (concl th))) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2 th)]) THEN
    ASM_SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_POW] THEN
    ASM_REWRITE_TAC[REAL_DIV_EQ_0; REAL_POW_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  ASM_SMT_TAC[ISOMORPHIC_GROUP_FINITE_GENERATION]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_mordellweil_iface;;
type_invention_error := ellport_mordellweil_tie;;
