(* ========================================================================= *)
(* Sylvester's theorem: if p is a prime, p <> 2 and p = 2 or 5 (mod 9),      *)
(* then p^k is not a sum of two rational cubes for any k not divisible       *)
(* by 3 (SYLVESTER_POW; SYLVESTER and SYLVESTER_SQUARE for p and p^2,        *)
(* SYLVESTER_INT in integers). With A = p^k and the point                    *)
(* (12A/(x+y), 36A(x-y)/(x+y)), this says that the curve                     *)
(*   E'': y^2 = x^3 - 432 A^2                                                *)
(* has only the point O. The proof is a complete descent through the         *)
(* 3-isogeny phi: E -> E'' of flt3.ml, with E: y^2 = x^3 + 16 A^2 and        *)
(* T = (0,4A).                                                               *)
(* * Torsion: E''(Q) has no torsion besides O (SYLV_TORSION), by             *)
(*   reduction at primes l = 2 (mod 3), where #E(F_l) = l + 1.               *)
(* * Q side: every point of E is t + phihat(Q) with t in {O, T, -T}          *)
(*   (SYLV_DUAL_DECOMPOSE): the Kummer value y - 4A is p^j times a cube.     *)
(* * Q(sqrt -3) side: at a point (m/e^2,n/e^3) of E'' the Kummer value       *)
(*   y - 12A sqrt(-3) is e^-3 (n - 12 A e^3 sqrt(-3)). This is a unit        *)
(*   times a cube in ZZ[omega] (EISENSTEIN_CURVE_CUBE_P, p is inert), and    *)
(*   a cube since A = 2, 4, 5 or 7 (mod 9) (EISENSTEIN_CURVE_UNIT_P). So     *)
(*   every point of E'' is phi(R), and phi(t + phihat(Q)) = 3Q               *)
(*   (SYLV_TRIPLE).                                                          *)
(* * By the canonical height every point of E'' is torsion, hence O          *)
(*   (SYLV_CURVE_POINTS); E(Q) = {O, T, -T} (SYLV_DUAL_CURVE_POINTS); both   *)
(*   curves have rank 0 (SYLV_RANK).                                         *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/mordell3.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_sylvester_iface = !the_interface;;
let ellport_sylvester_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The curve y^2 = x^3 - 432 p^(2k) has trivial rational torsion for every   *)
(* odd prime p and every k not divisible by 3. Over F_l with l = 2 (mod 3)   *)
(* cubing is a bijection, so y^2 = x^3 + c has l + 1 points; reduction at 5  *)
(* (at 11 and 17 if p = 5) shows that the torsion has order dividing 6.      *)
(* There is no point of order 2, since 432 p^(2k) = 6^3 (2 p^(2k)) is not a  *)
(* cube, and none of order 3: x(2P) = x(P) forces x = 0 or                   *)
(* x^3 = 12^3 p^(2k), and p^(2k) is not a cube.                              *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Non-cubes. For a prime p, p^2 is not a rational cube, nor is p (if        *)
(* z^3 = p then (p/z)^3 = p^2), hence nor is p^e when 3 does not divide e.   *)
(* For odd p, 2 p^e is not a rational cube (look at the power of 2).         *)
(* ------------------------------------------------------------------------- *)

let SYLVTORS_INT_CUBE_P2 = prove
 (`!p a b:int. prime p /\ coprime(a,b) /\ a pow 3 = &p pow 2 * b pow 3
               ==> F`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(&p:int) divides a` MP_TAC THENL
   [MATCH_MP_TAC INT_PRIME_DIVPOW THEN EXISTS_TAC `3` THEN
    ASM_REWRITE_TAC[INT_PRIME] THEN CONV_TAC INTEGER_RULE;
    REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:int` SUBST_ALL_TAC)] THEN
  SUBGOAL_THEN `(&p:int) divides b` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_PRIME_DIVPOW THEN EXISTS_TAC `3` THEN
    ASM_REWRITE_TAC[INT_PRIME] THEN
    SUBGOAL_THEN `(b:int) pow 3 = &p * c pow 3` SUBST1_TAC THENL
     [SUBGOAL_THEN `~((&p:int) pow 2 = &0)` MP_TAC THENL
       [REWRITE_TAC[INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH_EQ] THEN
        ASM_MESON_TAC[PRIME_0];
        UNDISCH_TAC `(&p * c:int) pow 3 = &p pow 2 * b pow 3` THEN
        CONV_TAC INT_RING];
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&p:int) divides &1` MP_TAC THENL
   [UNDISCH_TAC `(&p:int) divides b` THEN
    UNDISCH_TAC `coprime(&p * c:int,b)` THEN CONV_TAC INTEGER_RULE;
    REWRITE_TAC[GSYM num_divides; DIVIDES_ONE] THEN ASM_MESON_TAC[PRIME_1]]);;

let SYLVTORS_RAT_CUBE_P2 = prove
 (`!p z. prime p /\ rational z ==> ~(z pow 3 = &p pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP RAT_HEIGHT_LOWEST_TERMS) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC SYLVTORS_INT_CUBE_P2 THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `a:int`; `b:int`] THEN
  ASM_REWRITE_TAC[int_eq; int_pow_th; int_mul_th; int_of_num_th] THEN
  UNDISCH_TAC `(real_of_int a / real_of_int b) pow 3 = &p pow 2` THEN
  UNDISCH_TAC `&0:int < b` THEN REWRITE_TAC[int_lt; int_of_num_th] THEN
  CONV_TAC REAL_FIELD);;

let SYLVTORS_RAT_CUBE_P = prove
 (`!p z. prime p /\ rational z ==> ~(z pow 3 = &p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `&p / z`] SYLVTORS_RAT_CUBE_P2) THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED] THEN
  SUBGOAL_THEN `~(&p = &0)` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_EQ; PRIME_IMP_NZ]; ALL_TAC] THEN
  UNDISCH_TAC `z pow 3 = &p` THEN CONV_TAC REAL_FIELD);;

let SYLVTORS_RAT_CUBE_PE = prove
 (`!p e z. prime p /\ ~(3 divides e) /\ rational z
           ==> ~(z pow 3 = &p pow e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`e:num`; `3`] DIVISION) THEN REWRITE_TAC[ARITH_EQ] THEN
  ABBREV_TAC `j = e DIV 3` THEN ABBREV_TAC `r = e MOD 3` THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `r = 1 \/ r = 2` ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `~(r = 0) /\ r < 3 ==> r = 1 \/ r = 2`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(3 divides j * 3 + 0)` THEN
    REWRITE_TAC[ADD_CLAUSES; divides] THEN MESON_TAC[MULT_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&p pow j = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ] THEN
    ASM_MESON_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_ADD; GSYM REAL_POW_POW] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(z / &p pow j) pow 3 = &p pow r` MP_TAC THENL
   [UNDISCH_TAC `z pow 3 = (&p pow j) pow 3 * &p pow r` THEN
    UNDISCH_TAC `~(&p pow j = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (is_disj o concl)) THEN
  REWRITE_TAC[REAL_POW_1] THENL
   [MP_TAC(SPECL [`p:num`; `z / &p pow j`] SYLVTORS_RAT_CUBE_P);
    MP_TAC(SPECL [`p:num`; `z / &p pow j`] SYLVTORS_RAT_CUBE_P2)] THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED]);;

let SYLVTORS_INT_CUBE_2Q = prove
 (`!q a b:int. ~(&2 divides q) /\ coprime(a,b) /\ a pow 3 = &2 * q * b pow 3
               ==> F`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(&2:int) divides a` MP_TAC THENL
   [MATCH_MP_TAC INT_PRIME_DIVPOW THEN EXISTS_TAC `3` THEN
    ASM_REWRITE_TAC[INT_PRIME_2] THEN CONV_TAC INTEGER_RULE;
    REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:int` SUBST_ALL_TAC)] THEN
  SUBGOAL_THEN `(&2:int) divides b` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_PRIME_DIVPOW THEN EXISTS_TAC `3` THEN
    REWRITE_TAC[INT_PRIME_2] THEN
    SUBGOAL_THEN `(&2:int) divides q * b pow 3` MP_TAC THENL
     [REWRITE_TAC[int_divides] THEN EXISTS_TAC `&2 * (c:int) pow 3` THEN
      UNDISCH_TAC `(&2 * c:int) pow 3 = &2 * q * b pow 3` THEN
      CONV_TAC INT_RING;
      ASM_SIMP_TAC[INT_PRIME_DIVPROD_EQ; INT_PRIME_2]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&2:int`; `c:int`; `b:int`] (INTEGER_RULE
   `!d x y:int. coprime(d * x,y) /\ d divides y ==> d divides &1`)) THEN
  ASM_REWRITE_TAC[GSYM num_divides; DIVIDES_ONE; ARITH_EQ]);;

let SYLVTORS_RAT_CUBE_2PE = prove
 (`!p e z. prime p /\ ~(p = 2) /\ rational z
           ==> ~(z pow 3 = &2 * &p pow e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP RAT_HEIGHT_LOWEST_TERMS) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC SYLVTORS_INT_CUBE_2Q THEN
  MAP_EVERY EXISTS_TAC [`(&p pow e):int`; `a:int`; `b:int`] THEN
  ASM_REWRITE_TAC[int_eq; int_pow_th; int_mul_th; int_of_num_th] THEN
  CONJ_TAC THENL
   [DISCH_THEN(MP_TAC o MATCH_MP INT_PRIME_DIVPOW o CONJ INT_PRIME_2) THEN
    REWRITE_TAC[GSYM num_divides] THEN
    ASM_MESON_TAC[DIVIDES_PRIME_PRIME; PRIME_2];
    UNDISCH_TAC `(real_of_int a / real_of_int b) pow 3 = &2 * &p pow e` THEN
    UNDISCH_TAC `&0:int < b` THEN REWRITE_TAC[int_lt; int_of_num_th] THEN
    CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Over a finite field with q = 2 (mod 3) elements, cubing is a bijection    *)
(* (inverse x |-> x^k with 3 k + 1 = 2 q), so y^2 = x^3 + c has exactly      *)
(* q + 1 points, one for each y plus the point at infinity.                  *)
(* ------------------------------------------------------------------------- *)

let SYLVTORS_CUBE_ROOT = prove
 (`!(f:A ring) k x.
        field f /\ FINITE(ring_carrier f) /\
        3 * k + 1 = 2 * CARD(ring_carrier f) /\ x IN ring_carrier f
        ==> ring_pow f (ring_pow f x 3) k = x /\
            ring_pow f (ring_pow f x k) 3 = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_POW_POW; ARITH_RULE `(k:num) * 3 = 3 * k`] THEN
  MP_TAC(ISPECL [`f:A ring`; `x:A`] FINITE_FIELD_POW_CARD) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?m. CARD(ring_carrier(f:A ring)) = SUC m`
   (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `CARD(ring_carrier(f:A ring)) - 1` THEN
    UNDISCH_TAC `3 * k + 1 = 2 * CARD(ring_carrier(f:A ring))` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `3 * k = m + SUC m` SUBST1_TAC THENL
   [UNDISCH_TAC `3 * k + 1 = 2 * SUC m` THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_ADD] THEN
  TRANS_TAC EQ_TRANS `ring_mul f x (ring_pow f x m):A` THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_POW];
    ASM_REWRITE_TAC[GSYM(CONJUNCT2 ring_pow)]]);;

let SYLVTORS_CARD = prove
 (`!(f:A ring) c.
        field f /\ FINITE(ring_carrier f) /\
        CARD(ring_carrier f) MOD 3 = 2 /\ c IN ring_carrier f
        ==> CARD(ec_curve(f,ring_0 f,ring_0 f,ring_0 f,ring_0 f,c)) =
            CARD(ring_carrier f) + 1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?k. 3 * k + 1 = 2 * CARD(ring_carrier(f:A ring))`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `2 * CARD(ring_carrier(f:A ring)) DIV 3 + 1` THEN
    MP_TAC(SPECL [`CARD(ring_carrier(f:A ring))`; `3`] DIVISION) THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(f,ring_0 f,ring_0 f,ring_0 f,ring_0 f,c) =
    NONE INSERT
    IMAGE (\y. SOME(ring_pow f (ring_sub f (ring_pow f y 2) c) k,y))
          (ring_carrier f:A->bool)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_OPTION_THM; FORALL_PAIR_THM; IN_INSERT;
                IN_IMAGE; option_INJ; option_DISTINCT; PAIR_EQ] THEN
    REWRITE_TAC[ISPEC `ec_curve(f:A ring,a1,a2,a3,a4,a6)` IN; ec_curve] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
    SUBGOAL_THEN
     `(?z. (x = ring_pow (f:A ring) (ring_sub f (ring_pow f z 2) c) k /\
            y = z) /\
           z IN ring_carrier f) <=>
      y IN ring_carrier f /\
      x = ring_pow f (ring_sub f (ring_pow f y 2) c) k`
    SUBST1_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `(y:A) IN ring_carrier f` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(x:A) IN ring_carrier f` THEN ASM_REWRITE_TAC[] THENL
     [ALL_TAC;
      DISCH_THEN SUBST_ALL_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      ASM_SIMP_TAC[RING_POW; RING_SUB]] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL; RING_POW; RING_ADD_LZERO;
                 RING_ADD_RZERO; RING_0] THEN
    ASM_SIMP_TAC[GSYM RING_EQ_SUB_RADD; RING_POW] THEN
    SUBGOAL_THEN `ring_sub (f:A ring) (ring_pow f y 2) c IN ring_carrier f`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_POW]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `k:num`; `x:A`] SYLVTORS_CUBE_ROOT) THEN
    MP_TAC(ISPECL [`f:A ring`; `k:num`;
                   `ring_sub (f:A ring) (ring_pow f y 2) c`]
      SYLVTORS_CUBE_ROOT) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ASM_SIMP_TAC[CARD_CLAUSES; FINITE_IMAGE; IN_IMAGE; option_DISTINCT] THEN
    REWRITE_TAC[ADD1] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN
    ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN MESON_TAC[]]);;

let SYLVTORS_CARD_MOD = prove
 (`!l c. prime l /\ l MOD 3 = 2 /\ c IN ring_carrier(integer_mod_ring l)
         ==> CARD(ec_curve(integer_mod_ring l,&0,&0,&0,&0,c)) = l + 1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_mod_ring l`; `c:int`] SYLVTORS_CARD) THEN
  ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
               CARD_INTEGER_MOD_RING; PRIME_IMP_NZ; INTEGER_MOD_RING_ZERO]);;

(* ------------------------------------------------------------------------- *)
(* Good reduction at primes l other than 2, 3 and p, and the resulting       *)
(* divisibility: the torsion has order dividing l + 1 when l = 2 (mod 3).    *)
(* ------------------------------------------------------------------------- *)

let SYLVTORS_GOOD = prove
 (`!p k l. prime p /\ prime l /\ ~(l = 2) /\ ~(l = 3) /\ ~(p = l)
           ==> rat_pint l (&0) /\
               rat_pint l (--(&27 * (&4 * &p pow k) pow 2)) /\
               ~rat_pmult l 1 (ec_disc(rational_field,&0,&0,&0,&0,
                                       --(&27 * (&4 * &p pow k) pow 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  REWRITE_TAC[EC_DISC_J0] THEN
  SUBGOAL_THEN
   `--(&27 * (&4 * &p pow k) pow 2) =
    real_of_int(--(&27 * (&4 * &p pow k) pow 2)) /\
    --(&432) * (--(&27 * (&4 * &p pow k) pow 2)) pow 2 =
    real_of_int(--(&432) * (--(&27 * (&4 * &p pow k) pow 2)) pow 2)`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[int_neg_th; int_mul_th; int_pow_th; int_of_num_th];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RAT_PINT_INT; RAT_PINT_NUM; RAT_PMULT_INT] THEN
  SUBGOAL_THEN
   `--(&432) * (--(&27 * (&4 * &p pow k) pow 2)) pow 2 =
    --(&(2 EXP 12 * 3 EXP 9 * (p EXP k) EXP 4)):int`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[INT_DIVIDES_RNEG; GSYM num_divides] THEN
  ASM_SIMP_TAC[PRIME_DIVPROD_EQ; PRIME_DIVEXP_EQ; ARITH_EQ;
               DIVIDES_PRIME_PRIME; PRIME_2; PRIME_3] THEN
  ASM_MESON_TAC[]);;

let SYLVTORS_TORSION_DIVIDES = prove
 (`!p k l.
        prime p /\ prime l /\ ~(l = 2) /\ ~(p = l) /\ l MOD 3 = 2
        ==> FINITE {P | ec_curve(rational_field,&0,&0,&0,&0,
                                 --(&27 * (&4 * &p pow k) pow 2)) P /\
                        ?n. ~(n = 0) /\
                            group_pow (ec_group(rational_field,&0,&0,&0,&0,
                                        --(&27 * (&4 * &p pow k) pow 2)))
                                      P n = NONE} /\
            CARD {P | ec_curve(rational_field,&0,&0,&0,&0,
                               --(&27 * (&4 * &p pow k) pow 2)) P /\
                      ?n. ~(n = 0) /\
                          group_pow (ec_group(rational_field,&0,&0,&0,&0,
                                      --(&27 * (&4 * &p pow k) pow 2)))
                                    P n = NONE}
            divides (l + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 3)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `l MOD 3 = 2` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `k:num`; `l:num`] SYLVTORS_GOOD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:num`; `&0`; `&0`; `--(&27 * (&4 * &p pow k) pow 2)`]
    EC_TORSION_REDUCTION_DIVIDES) THEN
  MP_TAC(SPECL [`l:num`; `&0`; `&0`; `--(&27 * (&4 * &p pow k) pow 2)`]
    EC_REDUCE_CURVE_GOOD) THEN
  ASM_SIMP_TAC[RAT_REDUCE_0] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[EC_GROUP_NONSINGULAR; ec_nonsingular; SYLVTORS_CARD_MOD]);;

let SYLVTORS_DIVIDES_6 = prove
 (`!d. d divides 18 /\ d divides 12 ==> d divides 6`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_SUB) THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Group facts: when the torsion is finite of order dividing N, every        *)
(* torsion element x has x^N = 1; with no elements of order 2 and x^3 <> 1   *)
(* for x <> 1, x^6 = 1 forces x = 1.                                         *)
(* ------------------------------------------------------------------------- *)

let SYLVTORS_GROUP_POW = prove
 (`!G (x:A) N.
        abelian_group G /\
        FINITE {y | y IN group_carrier G /\
                    ?n. ~(n = 0) /\ group_pow G y n = group_id G} /\
        CARD {y | y IN group_carrier G /\
                  ?n. ~(n = 0) /\ group_pow G y n = group_id G} divides N /\
        x IN group_carrier G /\ (?n. ~(n = 0) /\ group_pow G x n = group_id G)
        ==> group_pow G x N = group_id G`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `t = {y | y IN group_carrier G /\
                       ?n. ~(n = 0) /\ group_pow G (y:A) n = group_id G}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN t` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:A->bool) subgroup_of G` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `t = {y | y IN group_carrier G /\ ~(group_element_order G (y:A) = 0)}`
    SUBST1_TAC THENL
     [EXPAND_TAC "t" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      SMT_TAC[GROUP_ELEMENT_ORDER_NONZERO];
      ASM_SIMP_TAC[SUBGROUP_OF_TORSION]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_POW_EQ_ID] THEN
  MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `CARD(t:A->bool)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_element_order G (x:A) =
    group_element_order (subgroup_generated G t) x`
  SUBST1_TAC THENL
   [REWRITE_TAC[GROUP_ELEMENT_ORDER_SUBGROUP_GENERATED]; ALL_TAC] THEN
  MP_TAC(ISPECL [`subgroup_generated G (t:A->bool)`; `x:A`]
    GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]);;

let SYLVTORS_GROUP_6 = prove
 (`!G x:A. x IN group_carrier G /\ group_pow G x 6 = group_id G /\
           (!y. y IN group_carrier G /\ group_mul G y y = group_id G
                ==> y = group_id G) /\
           (group_mul G x (group_mul G x x) = group_id G ==> x = group_id G)
           ==> x = group_id G`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "2") MATCH_MP_TAC))) THEN
  ASM_SIMP_TAC[GSYM GROUP_POW_3] THEN
  REMOVE_THEN "2" (MP_TAC o SPEC `group_pow G (x:A) 3`) THEN
  ASM_SIMP_TAC[GROUP_POW; GSYM GROUP_POW_2; GSYM GROUP_POW_MUL] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* No rational points of order 2 or 3 on y^2 = x^3 - 432 q^2, given that     *)
(* 2 q^2 (resp. q^2, with q <> 0) is not a rational cube.                    *)
(* ------------------------------------------------------------------------- *)

let SYLVTORS_NO_2TORSION = prove
 (`!q P. (!z. rational z ==> ~(z pow 3 = &2 * q pow 2)) /\
         ec_curve(rational_field,&0,&0,&0,&0,--(&27 * (&4 * q) pow 2)) P /\
         ec_add(rational_field,&0,&0,&0,&0,--(&27 * (&4 * q) pow 2)) P P =
         NONE
         ==> P = NONE`,
  GEN_TAC THEN REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[option_DISTINCT; EC_CURVE_J0; EC_ADD_EQ_NONE] THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES; REAL_MUL_LZERO; REAL_ADD_RID] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x / &6`) THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED] THEN
  SUBGOAL_THEN `y = &0` SUBST_ALL_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `&0 pow 2 = x pow 3 + --(&27 * (&4 * q) pow 2)` THEN
  CONV_TAC REAL_FIELD);;

let SYLVTORS_NO_3TORSION = prove
 (`!q P. ~(q = &0) /\ (!z. rational z ==> ~(z pow 3 = q pow 2)) /\
         ec_curve(rational_field,&0,&0,&0,&0,--(&27 * (&4 * q) pow 2)) P /\
         ec_add(rational_field,&0,&0,&0,&0,--(&27 * (&4 * q) pow 2)) P
          (ec_add(rational_field,&0,&0,&0,&0,--(&27 * (&4 * q) pow 2)) P P) =
         NONE
         ==> P = NONE`,
  GEN_TAC THEN REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[option_DISTINCT; EC_CURVE_J0] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `NONE:(real#real)option`)) THEN
  ASM_CASES_TAC `y = &0` THENL
   [ASM_SIMP_TAC[EC_ADD_J0; RATIONAL_NUM] THEN
    REWRITE_TAC[REAL_ADD_RID; ec_add; option_DISTINCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(y + y = &0)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[EC_ADD_J0] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[EC_ADD_EQ_NONE; RATIONAL_FIELD_CLAUSES] THEN
  ABBREV_TAC `l = (&3 * x pow 2) / (&2 * y)` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `l * (&2 * y) = &3 * x pow 2` ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN UNDISCH_TAC `~(y = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `x = &0 \/ x pow 3 = &1728 * q pow 2` MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`y pow 2 = x pow 3 + --(&27 * (&4 * q) pow 2)`;
      `l * (&2 * y) = &3 * x pow 2`; `x = l pow 2 - (x + x)`] THEN
    CONV_TAC REAL_RING;
    STRIP_TAC] THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = `x = &0`)) THEN
    SUBGOAL_THEN `&0 < (&4 * q) pow 2` MP_TAC THENL
     [ASM_REWRITE_TAC[REAL_LT_POW_2; REAL_ENTIRE] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPEC `y:real` REAL_LE_POW_2) THEN
    UNDISCH_TAC `y pow 2 = &0 pow 3 + --(&27 * (&4 * q) pow 2)` THEN
    REAL_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `x / &12`) THEN
    ASM_SIMP_TAC[RATIONAL_CLOSED] THEN
    UNDISCH_TAC `x pow 3 = &1728 * q pow 2` THEN CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The main theorem.                                                         *)
(* ------------------------------------------------------------------------- *)

let SYLV_TORSION = prove
 (`!p k P. prime p /\ ~(p = 2) /\ ~(3 divides k) /\
           ec_curve(rational_field,&0,&0,&0,&0,
                    --(&27 * (&4 * &p pow k) pow 2)) P /\
           (?n. ~(n = 0) /\
                group_pow (ec_group(rational_field,&0,&0,&0,&0,
                                    --(&27 * (&4 * &p pow k) pow 2))) P n =
                NONE)
           ==> P = NONE`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `prime 5 /\ prime 11 /\ prime 17` STRIP_ASSUME_TAC THENL
   [CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {P | ec_curve(rational_field,&0,&0,&0,&0,
                         --(&27 * (&4 * &p pow k) pow 2)) P /\
                ?n. ~(n = 0) /\
                    group_pow (ec_group(rational_field,&0,&0,&0,&0,
                                --(&27 * (&4 * &p pow k) pow 2))) P n =
                    NONE} /\
    CARD {P | ec_curve(rational_field,&0,&0,&0,&0,
                       --(&27 * (&4 * &p pow k) pow 2)) P /\
              ?n. ~(n = 0) /\
                  group_pow (ec_group(rational_field,&0,&0,&0,&0,
                              --(&27 * (&4 * &p pow k) pow 2))) P n =
                  NONE}
    divides 6`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `p = 5` THENL
     [MP_TAC(SPECL [`p:num`; `k:num`; `11`] SYLVTORS_TORSION_DIVIDES) THEN
      MP_TAC(SPECL [`p:num`; `k:num`; `17`] SYLVTORS_TORSION_DIVIDES) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
      MATCH_MP_TAC(TAUT
       `(b /\ c ==> d) ==> (a /\ b) ==> (a /\ c) ==> a /\ d`) THEN
      MATCH_ACCEPT_TAC SYLVTORS_DIVIDES_6;
      MP_TAC(SPECL [`p:num`; `k:num`; `5`] SYLVTORS_TORSION_DIVIDES) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  MP_TAC(SPEC `--(&27 * (&4 * &p pow k) pow 2)` EC_GROUP_J0) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [RATIONAL_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_NEG_EQ_0; REAL_ENTIRE; REAL_POW_EQ_0; REAL_OF_NUM_EQ;
                ARITH_EQ] THEN
    ASM_MESON_TAC[PRIME_IMP_NZ];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`ec_group(rational_field,&0,&0,&0,&0,
                           --(&27 * (&4 * &p pow k) pow 2))`;
                 `P:(real#real)option`; `6`] SYLVTORS_GROUP_POW) THEN
  ASM_REWRITE_TAC[IN] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ec_group(rational_field,&0,&0,&0,&0,
                           --(&27 * (&4 * &p pow k) pow 2))`;
                 `P:(real#real)option`] SYLVTORS_GROUP_6) THEN
  ASM_REWRITE_TAC[IN] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SYLVTORS_NO_2TORSION THEN
    EXISTS_TAC `&p pow k` THEN ASM_REWRITE_TAC[REAL_POW_POW] THEN
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SYLVTORS_RAT_CUBE_2PE THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN MATCH_MP_TAC SYLVTORS_NO_3TORSION THEN
    EXISTS_TAC `&p pow k` THEN ASM_REWRITE_TAC[REAL_POW_POW] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ] THEN
      ASM_SMT_TAC[PRIME_IMP_NZ];
      GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SYLVTORS_RAT_CUBE_PE THEN
      ASM_SIMP_TAC[PRIME_DIVPROD_EQ; PRIME_3] THEN
      CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* For an odd prime p and 3 not dividing k, with A = p^k, every point of     *)
(* E: y^2 = x^3 + 16 A^2 is t + phihat(Q) with t in {O, T, -T}, T = (0,4A),  *)
(* and Q on E'': y^2 = x^3 - 432 A^2. The Kummer value y - 4A is p^j times a *)
(* cube: its 2-adic part is a cube, since a X^3 + 2 b Y^3 + 4 c Z^3 = 0 with *)
(* a, b, c odd is trivial; and the classes p, p^2 are those of A, A^2.       *)
(* ------------------------------------------------------------------------- *)

let SYLVDUAL_HALF = prove
 (`!a x t:int. ~(&2 divides a) /\ a * x pow 3 = &2 * t ==> ?b. x = &2 * b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM int_divides] THEN
  MATCH_MP_TAC INT_PRIME_DIVPOW THEN EXISTS_TAC `3` THEN
  REWRITE_TAC[INT_PRIME_2] THEN
  MP_TAC(SPECL [`&2:int`; `a:int`; `(x:int) pow 3`] INT_PRIME_DIVPROD_EQ) THEN
  ASM_REWRITE_TAC[INT_PRIME_2] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[int_divides] THEN ASM_MESON_TAC[]);;

let SYLVDUAL_INT_CUBE_124 = prove
 (`!a b c x y z:int.
        ~(&2 divides a) /\ ~(&2 divides b) /\ ~(&2 divides c) /\
        a * x pow 3 + &2 * b * y pow 3 + &4 * c * z pow 3 = &0
        ==> x = &0 /\ y = &0 /\ z = &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  SPEC_TAC(`z:int`,`z:int`) THEN SPEC_TAC(`y:int`,`y:int`) THEN
  SPEC_TAC(`x:int`,`x:int`) THEN
  SUBGOAL_THEN
   `!n x y z:int. a * x pow 3 + &2 * b * y pow 3 + &4 * c * z pow 3 = &0
                  ==> &2 pow n divides x /\ &2 pow n divides y /\
                      &2 pow n divides z`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[INT_POW; INT_DIVIDES_1] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `?u:int. x = &2 * u` STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC SYLVDUAL_HALF THEN
      MAP_EVERY EXISTS_TAC
       [`a:int`; `--(b * (y:int) pow 3) - &2 * c * (z:int) pow 3`] THEN
      ASM_REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
      FIRST_X_ASSUM SUBST_ALL_TAC] THEN
    SUBGOAL_THEN `?v:int. y = &2 * v` STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC SYLVDUAL_HALF THEN
      MAP_EVERY EXISTS_TAC
       [`b:int`; `--(&2 * a * (u:int) pow 3) - c * (z:int) pow 3`] THEN
      ASM_REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
      FIRST_X_ASSUM SUBST_ALL_TAC] THEN
    SUBGOAL_THEN `?w:int. z = &2 * w` STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC SYLVDUAL_HALF THEN
      MAP_EVERY EXISTS_TAC
       [`c:int`; `--(a * (u:int) pow 3) - &2 * b * (v:int) pow 3`] THEN
      ASM_REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
      FIRST_X_ASSUM SUBST_ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`u:int`; `v:int`; `w:int`]) THEN
    ANTS_TAC THENL [POP_ASSUM MP_TAC THEN INT_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[INT_DIVIDES_MUL_L];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:int. (!n. &2 pow n divides x) ==> x = &0`
   (fun th -> ASM_MESON_TAC[th]) THEN
  X_GEN_TAC `x:int` THEN
  SUBGOAL_THEN `&0:int <= abs x` MP_TAC THENL
   [INT_ARITH_TAC; REWRITE_TAC[GSYM INT_OF_NUM_EXISTS]] THEN
  DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN
  DISCH_THEN(MP_TAC o MATCH_MP INT_DIVIDES_LE o SPEC `k:num`) THEN
  ASM_REWRITE_TAC[INT_ABS_POW; INT_ABS_NUM; INT_OF_NUM_POW; INT_OF_NUM_LE;
                  GSYM NOT_LT; LT_POW2_REFL]);;

let SYLVDUAL_RATIONAL_CUBE_124 = prove
 (`!a b c:int x y z.
        ~(&2 divides a) /\ ~(&2 divides b) /\ ~(&2 divides c) /\
        rational x /\ rational y /\ rational z /\
        real_of_int a * x pow 3 + &2 * real_of_int b * y pow 3 +
        &4 * real_of_int c * z pow 3 = &0
        ==> x = &0 /\ y = &0 /\ z = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RATIONAL_INT_FRAC; IMP_CONJ] THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p1:int`; `q1:int`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`p2:int`; `q2:int`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`p3:int`; `q3:int`] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `(p1:int) * q2 * q3`;
                `(p2:int) * q1 * q3`; `(p3:int) * q1 * q2`]
         SYLVDUAL_INT_CUBE_124) THEN
  ASM_REWRITE_TAC[INT_ENTIRE] THEN ANTS_TAC THENL
   [POP_ASSUM MP_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`~(q1:int = &0)`; `~(q2:int = &0)`; `~(q3:int = &0)`] THEN
    REWRITE_TAC[int_eq; int_pow_th; int_mul_th; int_add_th;
                int_of_num_th] THEN
    CONV_TAC REAL_FIELD;
    STRIP_TAC THEN
    ASM_REWRITE_TAC[int_of_num_th; real_div; REAL_MUL_LZERO]]);;

let SYLVDUAL_TWIST = prove
 (`!p c x y w.
        ~(&2 divides p) /\ ~(&2 divides c) /\
        rational x /\ rational y /\ rational w /\
        y pow 2 = x pow 3 + (&4 * real_of_int p) pow 2 /\ ~(w = &0)
        ==> ~(y - &4 * real_of_int p = &2 * real_of_int c * w pow 3) /\
            ~(y - &4 * real_of_int p = &4 * real_of_int c * w pow 3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(&2 divides (&1:int)) /\ ~(&2 divides p * c) /\
    ~(&2 divides (c:int) pow 2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_PRIME_DIVPROD_EQ; INT_PRIME_2; INT_POW_2;
                 INT_DIVIDES_ONE] THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [MP_TAC(SPECL [`&1:int`; `p * c:int`; `(c:int) pow 2`;
                  `--(x / w)`; `&2`; `w:real`] SYLVDUAL_RATIONAL_CUBE_124);
    MP_TAC(SPECL [`&1:int`; `(c:int) pow 2`; `p * c:int`;
                  `--(x / w)`; `&2 * w`; `&2`]
                 SYLVDUAL_RATIONAL_CUBE_124)] THEN
  MATCH_MP_TAC(TAUT `a /\ ~b ==> (a ==> b) ==> F`) THEN
  (CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC]) THEN
  ASM_REWRITE_TAC[int_of_num_th; int_mul_th; int_pow_th] THEN
  REPEAT CONJ_TAC THEN TRY RATIONAL_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  UNDISCH_TAC `~(w = &0)` THEN CONV_TAC REAL_FIELD);;

let SYLVDUAL_DIVISOR = prove
 (`!p d:int a b.
        prime p /\ d divides &2 pow a * &p pow b
        ==> ?i s u. (u = &1 \/ u = -- &1) /\ d = &2 pow i * &p pow s * u`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(d:int = &0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [INT_DIVIDES_ZERO]) THEN
    REWRITE_TAC[INT_ENTIRE; INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH_EQ] THEN
    ASM_MESON_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  MP_TAC(SPECL [`2`; `d:int`] INT_PPOW_EXTRACT) THEN
  ASM_REWRITE_TAC[PRIME_2; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `d1:int`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `d1:int`] INT_PPOW_EXTRACT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(d:int = &0)` THEN ASM_REWRITE_TAC[INT_MUL_RZERO];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM]] THEN
  MAP_EVERY X_GEN_TAC [`s:num`; `u:int`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`i:num`; `s:num`; `u:int`] THEN
  ASM_REWRITE_TAC[GSYM INT_DIVIDES_ONE] THEN
  SUBGOAL_THEN `coprime(u:int,&2) /\ coprime(u:int,&p)` STRIP_ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[INT_COPRIME_SYM] THEN
    ASM_SIMP_TAC[INT_PRIME_COPRIME_EQ; INT_PRIME_2; INT_PRIME] THEN
    UNDISCH_TAC `~(&2 divides (d1:int))` THEN
    ASM_REWRITE_TAC[CONTRAPOS_THM] THEN MESON_TAC[INT_DIVIDES_LMUL];
    ALL_TAC] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!u n:int. u divides n /\ coprime(u,n) ==> u divides &1`) THEN
  EXISTS_TAC `(&2 pow a * &p pow b):int` THEN
  ASM_REWRITE_TAC[INT_COPRIME_RMUL; INT_COPRIME_RPOW] THEN
  UNDISCH_TAC `(d:int) divides &2 pow a * &p pow b` THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE);;

let SYLVDUAL_CLASS_RAW = prove
 (`!p k x y.
        prime p /\ rational x /\ rational y /\
        y pow 2 = x pow 3 + (&4 * &p pow k) pow 2 /\ ~(y = &4 * &p pow k)
        ==> ?t s w. t < 3 /\ s < 3 /\ rational w /\ ~(w = &0) /\
                    y - &4 * &p pow k = &2 pow t * &p pow s * w pow 3`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`(&4 * &p pow k) pow 2`; `x:real`; `y:real`]
    RATIONAL_POINT_E2E3) THEN
  ASM_SIMP_TAC[INTEGER_CLOSED] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:int` (X_CHOOSE_THEN `n:int`
   (X_CHOOSE_THEN `e:int` STRIP_ASSUME_TAC))) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  SUBGOAL_THEN `~(real_of_int e = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
  SUBGOAL_THEN `(n:int) pow 2 = m pow 3 + (&4 * &p pow k) pow 2 * e pow 6`
  ASSUME_TAC THENL
   [REWRITE_TAC[int_eq; int_pow_th; int_add_th; int_mul_th; int_of_num_th] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    UNDISCH_TAC `~(real_of_int e = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPECL [`(&4 * &p pow k):int`; `m:int`; `n:int`; `e:int`]
    INT_CURVE_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN `g:int`
   STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`p:num`; `d:int`; `6`; `k * 2`] SYLVDUAL_DIVISOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(d:int) divides &4 * (&4 * &p pow k) pow 2` THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM INT_POW_POW] THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `u:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `(u:int) pow 3 = u` ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (is_disj o concl)) THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(SPECL [`i:num`; `3`] DIVISION) THEN REWRITE_TAC[ARITH_EQ] THEN
  SPEC_TAC(`i MOD 3`,`t:num`) THEN SPEC_TAC(`i DIV 3`,`q:num`) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  MP_TAC(SPECL [`j:num`; `3`] DIVISION) THEN REWRITE_TAC[ARITH_EQ] THEN
  SPEC_TAC(`j MOD 3`,`s:num`) THEN SPEC_TAC(`j DIV 3`,`r:num`) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN
   `rational(&2 pow q * &p pow r * real_of_int u * real_of_int g /
             real_of_int e) /\
    real_of_int n / real_of_int e pow 3 - &4 * &p pow k =
    &2 pow t * &p pow s *
    (&2 pow q * &p pow r * real_of_int u * real_of_int g /
     real_of_int e) pow 3`
  MP_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPEC `u:int` RATIONAL_REAL_OF_INT) THEN
      MP_TAC(SPEC `g:int` RATIONAL_REAL_OF_INT) THEN
      MP_TAC(SPEC `e:int` RATIONAL_REAL_OF_INT) THEN REPEAT DISCH_TAC THEN
      RATIONAL_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC
     `n - (&4 * &p pow k) * e pow 3 =
      (&2 pow (q * 3 + t) * &p pow (r * 3 + s) * u) * (g:int) pow 3` THEN
    UNDISCH_TAC `(u:int) pow 3 = u` THEN
    REWRITE_TAC[int_eq; int_sub_th; int_mul_th; int_pow_th;
                int_of_num_th] THEN
    REWRITE_TAC[REAL_POW_ADD; GSYM REAL_POW_POW] THEN
    UNDISCH_TAC `~(real_of_int e = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SPEC_TAC(`&2 pow q * &p pow r * real_of_int u * real_of_int g /
            real_of_int e`,`w:real`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`t:num`; `s:num`; `w:real`] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `~(real_of_int n / real_of_int e pow 3 = &4 * &p pow k)` THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  REWRITE_TAC[REAL_POW_ZERO; ARITH_EQ; REAL_MUL_RZERO] THEN
  REAL_ARITH_TAC);;

let SYLVDUAL_KUMMER_CLASS = prove
 (`!p k R. prime p /\ ~(p = 2) /\ ~(3 divides k) /\
           ec_curve(rational_field,&0,&0,&0,&0,(&4 * &p pow k) pow 2) R
           ==> ?w. rational w /\
                   (ec_kummer3 (&4 * &p pow k) R = w pow 3 \/
                    ec_kummer3 (&4 * &p pow k) R = &p pow k * w pow 3 \/
                    ec_kummer3 (&4 * &p pow k) R =
                    (&p pow k) pow 2 * w pow 3)`,
  let fin w d =
    EXISTS_TAC w THEN CONJ_TAC THENL
     [RATIONAL_TAC;
      d THEN MAP_EVERY UNDISCH_TAC [`~(&p = &0)`; `~(&p pow q = &0)`] THEN
      CONV_TAC REAL_FIELD] in
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; EC_CURVE_J0;
              ec_kummer3] THEN
  CONJ_TAC THENL
   [STRIP_TAC THEN EXISTS_TAC `&1` THEN REWRITE_TAC[RATIONAL_NUM] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
  COND_CASES_TAC THENL
   [EXISTS_TAC `&4` THEN REWRITE_TAC[RATIONAL_NUM] THEN
    DISJ2_TAC THEN DISJ2_TAC THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `k:num`; `x:real`; `y:real`]
    SYLVDUAL_CLASS_RAW) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`t:num`; `s:num`; `w:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(&2 divides (&p:int)) /\ ~(&2 divides (&p pow s):int) /\
    ~(&2 divides (&p pow k):int)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b /\ c) ==> a /\ b /\ c`) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM num_divides; DIVIDES_2; NOT_EVEN] THEN
      ASM_MESON_TAC[PRIME_ODD];
      MESON_TAC[INT_PRIME_DIVPOW; INT_PRIME_2]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`(&p pow k):int`; `(&p pow s):int`; `x:real`; `y:real`;
                `w:real`] SYLVDUAL_TWIST) THEN
  ASM_REWRITE_TAC[int_of_num_th; int_pow_th] THEN
  SUBGOAL_THEN `(t:num) = 0 \/ t = 1 \/ t = 2` MP_TAC THENL
   [UNDISCH_TAC `(t:num) < 3` THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_POW_CONV) THEN
  REWRITE_TAC[REAL_MUL_LID] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?q r. k = q * 3 + r /\ (r = 1 \/ r = 2)`
  (X_CHOOSE_THEN `q:num` (X_CHOOSE_THEN `r:num`
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THENL
   [MAP_EVERY EXISTS_TAC [`k DIV 3`; `k MOD 3`] THEN
    MP_TAC(SPECL [`k:num`; `3`] DIVISION) THEN
    UNDISCH_TAC `~(3 divides k)` THEN REWRITE_TAC[DIVIDES_MOD] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&p pow k = (&p pow q) pow 3 * &p pow r` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[REAL_POW_ADD; REAL_POW_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `~(&p = &0) /\ ~(&p pow q = &0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ] THEN
    ASM_MESON_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:num) = 0 \/ s = 1 \/ s = 2` MP_TAC THENL
   [UNDISCH_TAC `(s:num) < 3` THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THENL
   [fin `w:real` DISJ1_TAC;
    fin `w:real` DISJ1_TAC;
    fin `w / &p pow q` (DISJ2_TAC THEN DISJ1_TAC);
    fin `w / ((&p pow q) pow 2 * &p)` (DISJ2_TAC THEN DISJ2_TAC);
    fin `w / (&p pow q) pow 2` (DISJ2_TAC THEN DISJ2_TAC);
    fin `w / &p pow q` (DISJ2_TAC THEN DISJ1_TAC)]);;

let SYLVDUAL_GROUP_SHIFT = prove
 (`!G x y:A. abelian_group G /\ x IN group_carrier G /\
             y IN group_carrier G
             ==> group_mul G y (group_mul G x (group_inv G y)) = x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `group_mul G x (group_inv G y) = group_mul G (group_inv G y) x:A`
  SUBST1_TAC THENL [ASM_MESON_TAC[abelian_group; GROUP_INV]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID]);;

let SYLVDUAL_SHIFT = prove
 (`!k t R w.
        rational k /\ ~(k = &0) /\
        ec_curve(rational_field,&0,&0,&0,&0,k pow 2) t /\
        ec_curve(rational_field,&0,&0,&0,&0,k pow 2) R /\ rational w /\
        ec_kummer3 k R *
        ec_kummer3 k (ec_neg(rational_field,&0,&0,&0,&0,k pow 2) t) =
        w pow 3
        ==> ?Q. ec_curve(rational_field,&0,&0,&0,&0,--(&27 * k pow 2)) Q /\
                R = ec_add(rational_field,&0,&0,&0,&0,k pow 2) t
                      (ec_isog3_dual (k pow 2) Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rational(k pow 2) /\ ~(k pow 2 = &0)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_CLOSED; REAL_POW_EQ_0]; ALL_TAC] THEN
  MP_TAC(SPEC `k pow 2` EC_GROUP_J0) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_curve(rational_field,&0,&0,&0,&0,k pow 2)
     (ec_neg(rational_field,&0,&0,&0,&0,k pow 2) t)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_group(rational_field,&0,&0,&0,&0,k pow 2)`;
                   `t:(real#real)option`] GROUP_INV) THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(rational_field,&0,&0,&0,&0,k pow 2)
     (ec_add(rational_field,&0,&0,&0,&0,k pow 2) R
       (ec_neg(rational_field,&0,&0,&0,&0,k pow 2) t))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_group(rational_field,&0,&0,&0,&0,k pow 2)`;
                   `R:(real#real)option`;
                   `ec_neg(rational_field,&0,&0,&0,&0,k pow 2) t`]
       GROUP_MUL) THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:real`; `R:(real#real)option`;
                `ec_neg(rational_field,&0,&0,&0,&0,k pow 2) t`]
    EC_KUMMER3_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`k:real`;
                `ec_add(rational_field,&0,&0,&0,&0,k pow 2) R
                   (ec_neg(rational_field,&0,&0,&0,&0,k pow 2) t)`;
                `w * v:real`] EC_KUMMER3_CUBE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [RATIONAL_TAC; ALL_TAC] THEN
    UNDISCH_TAC
     `ec_kummer3 k R *
      ec_kummer3 k (ec_neg(rational_field,&0,&0,&0,&0,k pow 2) t) =
      w pow 3` THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:(real#real)option` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `Q:(real#real)option` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ec_group(rational_field,&0,&0,&0,&0,k pow 2)`;
                 `R:(real#real)option`; `t:(real#real)option`]
    SYLVDUAL_GROUP_SHIFT) THEN
  ASM_REWRITE_TAC[IN] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

let SYLV_DUAL_DECOMPOSE = prove
 (`!p k R. prime p /\ ~(p = 2) /\ ~(3 divides k) /\
           ec_curve(rational_field,&0,&0,&0,&0,(&4 * &p pow k) pow 2) R
           ==> ?t Q. t IN {NONE, SOME(&0,&4 * &p pow k),
                           SOME(&0,--(&4 * &p pow k))} /\
                     ec_curve(rational_field,&0,&0,&0,&0,
                              --(&27 * (&4 * &p pow k) pow 2)) Q /\
                     R = ec_add(rational_field,&0,&0,&0,&0,
                                (&4 * &p pow k) pow 2) t
                           (ec_isog3_dual ((&4 * &p pow k) pow 2) Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(&4 * &p pow k = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ENTIRE; REAL_POW_EQ_0; REAL_OF_NUM_EQ; ARITH_EQ] THEN
    ASM_MESON_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rational(&4 * &p pow k) /\ ~(--(&4 * &p pow k) = &4 * &p pow k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [SIMP_TAC[RATIONAL_CLOSED]; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `k:num`; `R:(real#real)option`]
    SYLVDUAL_KUMMER_CLASS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:real` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN STRIP_TAC THENL
   [MP_TAC(SPECL [`&4 * &p pow k`; `NONE:(real#real)option`;
                  `R:(real#real)option`; `w:real`] SYLVDUAL_SHIFT) THEN
    ASM_REWRITE_TAC[EC_CURVE_J0; ec_neg; ec_kummer3; REAL_MUL_RID] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:(real#real)option` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`NONE:(real#real)option`; `Q:(real#real)option`] THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`&4 * &p pow k`; `SOME(&0,--(&4 * &p pow k))`;
                  `R:(real#real)option`; `&4 * &p pow k * w`]
      SYLVDUAL_SHIFT) THEN
    ASM_REWRITE_TAC[EC_CURVE_J0; EC_NEG_J0; REAL_NEG_NEG; ec_kummer3] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY RATIONAL_TAC THEN CONV_TAC REAL_RING;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:(real#real)option` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`SOME(&0,--(&4 * &p pow k))`; `Q:(real#real)option`] THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`&4 * &p pow k`; `SOME(&0,&4 * &p pow k)`;
                  `R:(real#real)option`; `--(&2 * &p pow k * w)`]
      SYLVDUAL_SHIFT) THEN
    ASM_REWRITE_TAC[EC_CURVE_J0; EC_NEG_J0; ec_kummer3] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY RATIONAL_TAC THEN CONV_TAC REAL_RING;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:(real#real)option` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`SOME(&0,&4 * &p pow k)`; `Q:(real#real)option`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Generalization of EISENSTEIN_CURVE_CUBE (flt3.ml) to the curves           *)
(* y^2 = x^3 - 432 p^(2k) for a prime p == 2 (mod 3): if coprime(n,e) and    *)
(* n^2 + 432 p^(2k) e^6 = m^3, then n - 12 p^k e^3 sqrt(-3) is a unit times  *)
(* a cube in ZZ[omega]. Here p is inert, so (p,0) is a prime of ZZ[omega].   *)
(* ------------------------------------------------------------------------- *)

let SYLVEIS_NORM_INT = prove
 (`!q:int. eis_norm(q,&0) = q pow 2`,
  REWRITE_TAC[eis_norm] THEN INT_ARITH_TAC);;

let SYLVEIS_NORM_NE_P = prove
 (`!p z. p MOD 3 = 2 ==> ~(eis_norm z = &p)`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `3`] DIVISION) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(MP_TAC o AP_TERM `int_of_num` o CONJUNCT1) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`] EIS_NORM_4) THEN
  MP_TAC(SPEC `&2 * a - b:int` CONG3_INT_SQUARE_NE_2) THEN
  REWRITE_TAC[int_congruent; NOT_EXISTS_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `&4 * &(p DIV 3) + &2 - (b:int) pow 2`) THEN
  ASM_INT_ARITH_TAC);;

let SYLVEIS_INT_MUL_EQ_PSQ = prove
 (`!p x y:int. prime p /\ &0 <= x /\ &0 <= y /\ x * y = &p pow 2 /\
               ~(x = &1) /\ ~(y = &1) ==> x = &p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `x:int` (GSYM INT_OF_NUM_EXISTS)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` SUBST_ALL_TAC) THEN
  MP_TAC(SPEC `y:int` (GSYM INT_OF_NUM_EXISTS)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num` SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_MUL; INT_OF_NUM_POW;
                              INT_OF_NUM_EQ]) THEN
  REWRITE_TAC[INT_OF_NUM_EQ] THEN
  MP_TAC(INST [`2`,`k:num`] (SPEC `p:num` DIVIDES_PRIMEPOW)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `a:num`) THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[divides] THEN EXISTS_TAC `b:num` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM]] THEN
  X_GEN_TAC `i:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC SUBST_ALL_TAC) THEN
  REWRITE_TAC[ARITH_RULE `(i:num) <= 2 <=> i = 0 \/ i = 1 \/ i = 2`] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[EXP; EXP_1]) THEN REWRITE_TAC[EXP_1] THEN
  TRY(FIRST_ASSUM CONTR_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  ONCE_REWRITE_TAC[ARITH_RULE `(x:num) * y = x <=> x * y = x * 1`] THEN
  ASM_REWRITE_TAC[EQ_MULT_LCANCEL; EXP_EQ_0; ARITH_EQ] THEN
  ASM_MESON_TAC[PRIME_IMP_NZ]);;

let SYLVEIS_IRREDUCIBLE_P = prove
 (`!p. prime p /\ p MOD 3 = 2 ==> ring_irreducible eisenstein_ring (&p,&0)`,
  GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ring_irreducible; EISENSTEIN_RING_CLAUSES; IN_UNIV;
              EISENSTEIN_UNIT; SYLVEIS_NORM_INT; PAIR_EQ] THEN
  REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_EQ; EXP_EQ_1; ARITH_EQ] THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:int#int`; `y:int#int`] THEN
  DISCH_THEN(MP_TAC o AP_TERM `eis_norm`) THEN
  REWRITE_TAC[EIS_NORM_MUL; SYLVEIS_NORM_INT] THEN
  MP_TAC(SPECL [`p:num`; `eis_norm x`; `eis_norm y`]
    SYLVEIS_INT_MUL_EQ_PSQ) THEN
  MP_TAC(SPECL [`p:num`; `x:int#int`] SYLVEIS_NORM_NE_P) THEN
  ASM_REWRITE_TAC[EIS_NORM_POS] THEN MESON_TAC[]);;

let SYLVEIS_PRIME_P = prove
 (`!p. prime p /\ p MOD 3 = 2 ==> ring_prime eisenstein_ring (&p,&0)`,
  MESON_TAC[PID_IRREDUCIBLE_EQ_PRIME; PID_EISENSTEIN_RING;
            SYLVEIS_IRREDUCIBLE_P]);;

let SYLVEIS_NORM_NDIVIDES = prove
 (`!q:int w. ring_prime eisenstein_ring (q,&0) /\
             ~ring_divides eisenstein_ring (q,&0) w
             ==> ~(q divides eis_norm w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM EISENSTEIN_INT_DIVIDES; GSYM EIS_MUL_CONJ] THEN
  ASM_SIMP_TAC[RING_PRIME_DIVIDES_MUL; EISENSTEIN_CARRIER] THEN
  ONCE_REWRITE_TAC[GSYM EIS_CONJ_DIVIDES] THEN
  REWRITE_TAC[EIS_CONJ_CONJ] THEN
  REWRITE_TAC[eis_conj; INT_SUB_RZERO; INT_NEG_0] THEN
  ASM_REWRITE_TAC[]);;

let SYLVEIS_EXTRACT_ONE = prove
 (`!q z. &1 < eis_norm q /\ ~(z = (&0,&0))
         ==> ?C w. z = ring_mul eisenstein_ring
                         (ring_pow eisenstein_ring q C) w /\
                   ~ring_divides eisenstein_ring q w`,
  GEN_TAC THEN ASM_CASES_TAC `&1 < eis_norm q` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[WF_IND]
   (ISPEC `\z:int#int. num_of_int(eis_norm z)` WF_MEASURE)) THEN
  REWRITE_TAC[MEASURE; GSYM INT_OF_NUM_LT] THEN
  SIMP_TAC[INT_OF_NUM_OF_INT; EIS_NORM_POS] THEN
  X_GEN_TAC `z:int#int` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM EIS_NORM_EQ_0] THEN DISCH_TAC THEN
  ASM_CASES_TAC `ring_divides eisenstein_ring q z` THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_divides]) THEN
    REWRITE_TAC[EISENSTEIN_CARRIER] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:int#int` SUBST_ALL_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:int#int`) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[EIS_NORM_MUL]) THEN
    REWRITE_TAC[EIS_NORM_MUL; GSYM EIS_NORM_EQ_0] THEN
    REWRITE_TAC[IMP_IMP] THEN ANTS_TAC THENL
     [SUBGOAL_THEN `&0 < eis_norm y` ASSUME_TAC THENL
       [UNDISCH_TAC `~(eis_norm q * eis_norm y = &0)` THEN
        ASM_CASES_TAC `eis_norm y = &0` THEN
        ASM_REWRITE_TAC[INT_MUL_RZERO] THEN
        MP_TAC(SPEC `y:int#int` EIS_NORM_POS) THEN ASM_INT_ARITH_TAC;
        ALL_TAC] THEN
      CONJ_TAC THENL [ALL_TAC; ASM_INT_ARITH_TAC] THEN
      MP_TAC(SPECL [`&1:int`; `eis_norm q`; `eis_norm y`] INT_LT_RMUL_EQ) THEN
      ASM_REWRITE_TAC[INT_MUL_LID];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `C:num` (X_CHOOSE_THEN `w:int#int`
      (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC [`SUC C`; `w:int#int`] THEN
    ASM_REWRITE_TAC[ring_pow] THEN
    SIMP_TAC[RING_MUL_ASSOC; EISENSTEIN_CARRIER];
    MAP_EVERY EXISTS_TAC [`0:num`; `z:int#int`] THEN
    ASM_SIMP_TAC[ring_pow; RING_MUL_LID; EISENSTEIN_CARRIER]]);;

let SYLVEIS_EXTRACT = prove
 (`!q z. &1 < eis_norm q /\ ~(z = (&0,&0))
         ==> ?A B C w. z = ring_mul eisenstein_ring
                           (ring_pow eisenstein_ring (&2,&0) A)
                           (ring_mul eisenstein_ring
                              (ring_pow eisenstein_ring (&1,&2) B)
                              (ring_mul eisenstein_ring
                                 (ring_pow eisenstein_ring q C) w)) /\
                     ~ring_divides eisenstein_ring (&2,&0) w /\
                     ~ring_divides eisenstein_ring (&1,&2) w /\
                     ~ring_divides eisenstein_ring q w`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP EISENSTEIN_EXTRACT_2_SQRT3) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`A:num`; `B:num`; `w0:int#int`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`q:int#int`; `w0:int#int`] SYLVEIS_EXTRACT_ONE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(z:int#int = (&0,&0))` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 EISENSTEIN_RING_CLAUSES))] THEN
    SIMP_TAC[RING_MUL_RZERO; RING_POW; EISENSTEIN_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`C:num`; `w:int#int`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`A:num`; `B:num`; `C:num`; `w:int#int`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [UNDISCH_TAC `~ring_divides eisenstein_ring (&2,&0) w0`;
    UNDISCH_TAC `~ring_divides eisenstein_ring (&1,&2) w0`] THEN
  ASM_SIMP_TAC[RING_DIVIDES_LMUL; EISENSTEIN_CARRIER]);;

let SYLVEIS_INT_PPOW_CUBE = prove
 (`!p k N m:int. prime p /\ ~(&p divides N) /\ &p pow k * N = m pow 3
                 ==> 3 divides k /\ ?m'. N = m' pow 3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(m:int = &0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `&p pow k * N = (&0:int) pow 3` THEN
    REWRITE_TAC[INT_POW_ZERO; ARITH_EQ; INT_ENTIRE; INT_POW_EQ_0;
                INT_OF_NUM_EQ] THEN
    ASM_MESON_TAC[INT_DIVIDES_0; PRIME_IMP_NZ];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `m:int`] INT_PPOW_EXTRACT) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `m1:int`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(SPECL [`p:num`; `k:num`; `(j:num) * 3`; `N:int`;
                `(m1:int) pow 3`] INT_PPOW_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_REWRITE_TAC[INT_POW_MUL; INT_POW_POW];
      ASM_MESON_TAC[INT_PRIME_DIVPOW; INT_PRIME]];
    STRIP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[divides] THEN EXISTS_TAC `j:num` THEN
      ASM_REWRITE_TAC[MULT_SYM];
      EXISTS_TAC `m1:int` THEN ASM_REWRITE_TAC[]]]);;

let SYLVEIS_INT_CUBE = prove
 (`!p A B C N m:int.
        prime p /\ ~(p = 3) /\ ~(&2 divides N) /\ ~(&3 divides N) /\
        ~(&p divides N) /\
        &4 pow A * &3 pow B * &p pow (2 * C) * N = m pow 3
        ==> 3 divides B /\ (?k:int. &2 pow A * &p pow C = k pow 3) /\
            ?m'. N = m' pow 3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC FLT3_INT_NDIVIDES_23 THEN STRIP_TAC THEN
  SUBGOAL_THEN `(&4:int) pow A = &2 pow (2 * A)` SUBST_ALL_TAC THENL
   [REWRITE_TAC[GSYM INT_POW_POW] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_CASES_TAC `p = 2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`2`; `2 * A + 2 * C`; `&3 pow B * N:int`; `m:int`]
      SYLVEIS_INT_PPOW_CUBE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[PRIME_2] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[INT_PRIME_DIVPROD_EQ; INT_PRIME_2] THEN
        ASM_MESON_TAC[INT_PRIME_DIVPOW; INT_PRIME_2];
        FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
        REWRITE_TAC[INT_POW_ADD] THEN CONV_TAC INT_RING];
      ALL_TAC] THEN
    REWRITE_TAC[divides] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `t:num`)
      (X_CHOOSE_TAC `m1:int`)) THEN
    MP_TAC(SPECL [`3`; `B:num`; `N:int`; `m1:int`] SYLVEIS_INT_PPOW_CUBE) THEN
    ASM_REWRITE_TAC[PRIME_3; divides] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `b:num`)
      (X_CHOOSE_TAC `m2:int`)) THEN
    REPEAT CONJ_TAC THENL
     [EXISTS_TAC `b:num` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `(&2:int) pow ((A + C) - t)` THEN
      REWRITE_TAC[GSYM INT_POW_ADD; INT_POW_POW] THEN AP_TERM_TAC THEN
      MATCH_MP_TAC(ARITH_RULE `2 * (s:num) = 3 * t ==> s = (s - t) * 3`) THEN
      ASM_REWRITE_TAC[LEFT_ADD_DISTRIB];
      EXISTS_TAC `m2:int` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&2:int divides &p) /\ ~(&3:int divides &p)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM num_divides] THEN
    ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2; PRIME_3] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`2`; `2 * A`; `&3 pow B * &p pow (2 * C) * N:int`; `m:int`]
    SYLVEIS_INT_PPOW_CUBE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[PRIME_2] THEN
    ASM_SIMP_TAC[INT_PRIME_DIVPROD_EQ; INT_PRIME_2] THEN
    ASM_MESON_TAC[INT_PRIME_DIVPOW; INT_PRIME_2];
    REWRITE_TAC[divides] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `s:num`)
      (X_CHOOSE_TAC `m1:int`))] THEN
  MP_TAC(SPECL [`3`; `B:num`; `&p pow (2 * C) * N:int`; `m1:int`]
    SYLVEIS_INT_PPOW_CUBE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[PRIME_3] THEN
    ASM_SIMP_TAC[INT_PRIME_DIVPROD_EQ; FLT3_INT_PRIME_3] THEN
    ASM_MESON_TAC[INT_PRIME_DIVPOW; FLT3_INT_PRIME_3];
    REWRITE_TAC[divides] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `b:num`)
      (X_CHOOSE_TAC `m2:int`))] THEN
  MP_TAC(SPECL [`p:num`; `2 * C`; `N:int`; `m2:int`]
    SYLVEIS_INT_PPOW_CUBE) THEN
  ASM_REWRITE_TAC[divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `c:num`)
    (X_CHOOSE_TAC `m3:int`)) THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `b:num` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `(&2:int) pow (A - s) * &p pow (C - c)` THEN
    REWRITE_TAC[INT_POW_MUL; INT_POW_POW] THEN BINOP_TAC THEN
    AP_TERM_TAC THEN
    MATCH_MP_TAC(ARITH_RULE `2 * (s:num) = 3 * t ==> s = (s - t) * 3`) THEN
    ASM_REWRITE_TAC[];
    EXISTS_TAC `m3:int` THEN ASM_REWRITE_TAC[]]);;

let SYLVEIS_COMMON_PRIME = prove
 (`!p k n e:int q.
        coprime(n,e) /\ ring_prime eisenstein_ring q /\
        ring_divides eisenstein_ring q
          (n - &12 * &p pow k * e pow 3,--(&24) * &p pow k * e pow 3) /\
        ring_divides eisenstein_ring q
          (n + &12 * &p pow k * e pow 3,&24 * &p pow k * e pow 3)
        ==> ring_divides eisenstein_ring q (&2,&0) \/
            ring_divides eisenstein_ring q (&1,&2) \/
            ring_divides eisenstein_ring q (&p,&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`eisenstein_ring`;
                 `(n - &12 * &p pow k * (e:int) pow 3,
                   --(&24) * &p pow k * e pow 3)`;
                 `(n + &12 * &p pow k * (e:int) pow 3,
                   &24 * &p pow k * e pow 3)`;
                 `q:int#int`]
         RING_DIVIDES_ADD) THEN
  MP_TAC(ISPECL [`eisenstein_ring`;
                 `(n + &12 * &p pow k * (e:int) pow 3,
                   &24 * &p pow k * e pow 3)`;
                 `(n - &12 * &p pow k * (e:int) pow 3,
                   --(&24) * &p pow k * e pow 3)`;
                 `q:int#int`]
         RING_DIVIDES_SUB) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_add eisenstein_ring
      (n - &12 * &p pow k * e pow 3,--(&24) * &p pow k * e pow 3)
      (n + &12 * &p pow k * e pow 3,&24 * &p pow k * e pow 3) =
    ring_mul eisenstein_ring (&2,&0) (n,&0) /\
    ring_sub eisenstein_ring
      (n + &12 * &p pow k * e pow 3,&24 * &p pow k * e pow 3)
      (n - &12 * &p pow k * e pow 3,--(&24) * &p pow k * e pow 3) =
    ring_mul eisenstein_ring (&1,&2)
     (ring_mul eisenstein_ring (ring_pow eisenstein_ring (&2,&0) 3)
       (ring_mul eisenstein_ring (&3,&0)
         (ring_mul eisenstein_ring (ring_pow eisenstein_ring (&p,&0) k)
           (ring_pow eisenstein_ring (e,&0) 3))))`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[EISENSTEIN_RING_POW_INT; EISENSTEIN_RING_CLAUSES; PAIR_EQ] THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRIME_DIVIDES_MUL; EISENSTEIN_CARRIER] THEN
  SUBGOAL_THEN
   `ring_divides eisenstein_ring q (ring_pow eisenstein_ring (&2,&0) 3)
    ==> ring_divides eisenstein_ring q (&2,&0)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_PRIME_DIVIDES_POW; EISENSTEIN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_divides eisenstein_ring q (ring_pow eisenstein_ring (&p,&0) k)
    ==> ring_divides eisenstein_ring q (&p,&0)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_PRIME_DIVIDES_POW; EISENSTEIN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_divides eisenstein_ring q (ring_pow eisenstein_ring (e,&0) 3)
    ==> ring_divides eisenstein_ring q (e,&0)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_PRIME_DIVIDES_POW; EISENSTEIN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_divides eisenstein_ring q (&3,&0)
    ==> ring_divides eisenstein_ring q (&1,&2)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`eisenstein_ring`; `q:int#int`; `(&1:int,&2:int)`;
                   `(--(&1):int,--(&2):int)`] RING_PRIME_DIVIDES_MUL) THEN
    ASM_REWRITE_TAC[EISENSTEIN_CARRIER] THEN
    SUBGOAL_THEN
     `ring_mul eisenstein_ring (&1,&2) (--(&1),--(&2)) = (&3:int,&0:int)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EISENSTEIN_RING_CLAUSES; PAIR_EQ] THEN
      CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(&1:int,&2:int) =
      ring_mul eisenstein_ring (--(&1),--(&2)) (--(&1),&0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EISENSTEIN_RING_CLAUSES; PAIR_EQ] THEN
      CONV_TAC INT_REDUCE_CONV;
      ASM_SIMP_TAC[RING_DIVIDES_RMUL; EISENSTEIN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_divides eisenstein_ring q (n,&0) /\
      ring_divides eisenstein_ring q (e,&0))`
  MP_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(SPECL [`n:int`; `e:int`] EISENSTEIN_INT_COPRIME) THEN
    ASM_REWRITE_TAC[ring_coprime] THEN
    DISCH_THEN(MP_TAC o SPEC `q:int#int` o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[ring_prime];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let SYLVEIS_RING_REARRANGE = prove
 (`!r a c X Y u d:A.
        a IN ring_carrier r /\ c IN ring_carrier r /\
        X IN ring_carrier r /\ Y IN ring_carrier r /\
        u IN ring_carrier r /\ d IN ring_carrier r /\
        ring_mul r a c = ring_pow r X 3
        ==> ring_mul r a
             (ring_mul r (ring_pow r Y 3)
               (ring_mul r c (ring_mul r u (ring_pow r d 3)))) =
            ring_mul r u (ring_pow r (ring_mul r X (ring_mul r Y d)) 3)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_mul r (ring_mul r a c)
     (ring_mul r (ring_pow r Y 3) (ring_mul r u (ring_pow r d 3))):A` THEN
  CONJ_TAC THENL [RING_TAC; ASM_REWRITE_TAC[] THEN RING_TAC]);;

let EISENSTEIN_CURVE_CUBE_P = prove
 (`!p k m n e:int.
        prime p /\ p MOD 3 = 2 /\ coprime(n,e) /\
        n pow 2 + &432 * (&p pow k) pow 2 * e pow 6 = m pow 3
        ==> ?u d. ring_unit eisenstein_ring u /\
                  (n - &12 * &p pow k * e pow 3,
                   --(&24) * &p pow k * e pow 3) =
                  ring_mul eisenstein_ring u (ring_pow eisenstein_ring d 3)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `eis_norm(n - &12 * &p pow k * e pow 3,--(&24) * &p pow k * e pow 3) =
    (m:int) pow 3 /\
    eis_conj(n - &12 * &p pow k * e pow 3,--(&24) * &p pow k * e pow 3) =
    (n + &12 * &p pow k * e pow 3,&24 * &p pow k * e pow 3)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[eis_norm; eis_conj; PAIR_EQ] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((n - &12 * &p pow k * e pow 3,--(&24) * &p pow k * e pow 3) =
      (&0:int,&0:int))`
  ASSUME_TAC THENL
   [REWRITE_TAC[PAIR_EQ; INT_ARITH `--(&24) * x = &0 <=> x:int = &0`] THEN
    REWRITE_TAC[INT_ENTIRE; INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH_EQ] THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
    STRIP_TAC THEN UNDISCH_TAC `coprime(n:int,e)` THEN
    UNDISCH_TAC `n - &12 * &p pow k * (e:int) pow 3 = &0` THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INT_POW_ZERO; ARITH_EQ; INT_MUL_RZERO; INT_SUB_RZERO] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_COPRIME_0; INT_DIVIDES_ZERO] THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(SPECL [`(&p:int,&0:int)`;
                `(n - &12 * &p pow k * e pow 3,
                  --(&24) * &p pow k * e pow 3):int#int`]
    SYLVEIS_EXTRACT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SYLVEIS_NORM_INT; INT_OF_NUM_POW; INT_OF_NUM_LT] THEN
    MP_TAC(SPEC `p:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `p:num` LE_SQUARE_REFL) THEN REWRITE_TAC[EXP_2] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`A:num`; `B:num`; `C:num`; `w:int#int`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `&4 pow A * &3 pow B * &p pow (2 * C) * eis_norm w = (m:int) pow 3`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `eis_norm(n - &12 * &p pow k * (e:int) pow 3,
               --(&24) * &p pow k * e pow 3) = m pow 3` THEN
    FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) &&
      lhs(concl th) =
      `(n - &12 * &p pow k * (e:int) pow 3,
        --(&24) * &p pow k * e pow 3)`)) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[EIS_NORM_MUL; EIS_NORM_POW; EIS_NORM_2; EIS_NORM_SQRT3] THEN
    REWRITE_TAC[SYLVEIS_NORM_INT; INT_POW_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_prime eisenstein_ring (&p,&0) /\
                ring_irreducible eisenstein_ring (&p,&0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SYLVEIS_PRIME_P; SYLVEIS_IRREDUCIBLE_P]; ALL_TAC] THEN
  MP_TAC(SPEC `w:int#int` EISENSTEIN_NORM_COPRIME_6) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INT_ARITH `&6:int = &2 * &3`; INT_COPRIME_RMUL] THEN
  ONCE_REWRITE_TAC[INT_COPRIME_SYM] THEN
  SIMP_TAC[INT_PRIME_COPRIME_EQ; INT_PRIME_2; FLT3_INT_PRIME_3] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`&p:int`; `w:int#int`] SYLVEIS_NORM_NDIVIDES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `A:num`; `B:num`; `C:num`; `eis_norm w`; `m:int`]
    SYLVEIS_INT_CUBE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `p MOD 3 = 2` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:num` SUBST_ALL_TAC)
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `x:int`) (X_CHOOSE_TAC `m':int`))) THEN
  SUBGOAL_THEN `ring_coprime eisenstein_ring (w,eis_conj w)` ASSUME_TAC THENL
   [SIMP_TAC[UFD_COPRIME; UFD_EISENSTEIN_RING; EISENSTEIN_CARRIER] THEN
    CONJ_TAC THENL
     [DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC
       `~((n - &12 * &p pow k * (e:int) pow 3,
           --(&24) * &p pow k * e pow 3) = (&0,&0))` THEN
      ASM_REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 EISENSTEIN_RING_CLAUSES))] THEN
      SIMP_TAC[RING_MUL_RZERO; RING_POW; EISENSTEIN_CARRIER];
      ALL_TAC] THEN
    X_GEN_TAC `q:int#int` THEN DISCH_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`p:num`; `k:num`; `n:int`; `e:int`; `q:int#int`]
      SYLVEIS_COMMON_PRIME) THEN
    ASM_REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(SUBST1_TAC o check (fun th ->
          is_eq(concl th) &&
          lhs(concl th) =
          `(n - &12 * &p pow k * (e:int) pow 3,
            --(&24) * &p pow k * e pow 3)`)) THEN
        ASM_SIMP_TAC[RING_DIVIDES_LMUL; EISENSTEIN_CARRIER];
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) &&
          rhs(concl th) =
          `(n + &12 * &p pow k * (e:int) pow 3,
            &24 * &p pow k * e pow 3)`)) THEN
        FIRST_ASSUM(SUBST1_TAC o check (fun th ->
          is_eq(concl th) &&
          lhs(concl th) =
          `(n - &12 * &p pow k * (e:int) pow 3,
            --(&24) * &p pow k * e pow 3)`)) THEN
        REWRITE_TAC[EIS_CONJ_MUL; EIS_CONJ_POW] THEN
        ASM_SIMP_TAC[RING_DIVIDES_LMUL; EISENSTEIN_CARRIER]];
      ALL_TAC] THEN
    REWRITE_TAC[DE_MORGAN_THM] THEN REPEAT CONJ_TAC THEN DISCH_TAC THENL
     [MP_TAC(ISPECL [`eisenstein_ring`; `q:int#int`; `(&2:int,&0:int)`]
        RING_NONUNIT_DIVIDES_IRREDUCIBLE) THEN
      ANTS_TAC THENL
       [ASM_MESON_TAC[ring_prime; EISENSTEIN_IRREDUCIBLE_2]; ALL_TAC] THEN
      REWRITE_TAC[ring_associates] THEN STRIP_TAC THEN
      UNDISCH_TAC `~ring_divides eisenstein_ring (&2,&0) w` THEN
      ASM_MESON_TAC[RING_DIVIDES_TRANS];
      MP_TAC(ISPECL [`eisenstein_ring`; `q:int#int`; `(&1:int,&2:int)`]
        RING_NONUNIT_DIVIDES_IRREDUCIBLE) THEN
      ANTS_TAC THENL
       [ASM_MESON_TAC[ring_prime; EISENSTEIN_IRREDUCIBLE_SQRT3]; ALL_TAC] THEN
      REWRITE_TAC[ring_associates] THEN STRIP_TAC THEN
      UNDISCH_TAC `~ring_divides eisenstein_ring (&1,&2) w` THEN
      ASM_MESON_TAC[RING_DIVIDES_TRANS];
      MP_TAC(ISPECL [`eisenstein_ring`; `q:int#int`; `(&p:int,&0:int)`]
        RING_NONUNIT_DIVIDES_IRREDUCIBLE) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[ring_prime]; ALL_TAC] THEN
      REWRITE_TAC[ring_associates] THEN STRIP_TAC THEN
      UNDISCH_TAC `~ring_divides eisenstein_ring (&p,&0) w` THEN
      ASM_MESON_TAC[RING_DIVIDES_TRANS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul eisenstein_ring w (eis_conj w) =
    ring_pow eisenstein_ring (m',&0) 3`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[EIS_MUL_CONJ; EISENSTEIN_RING_POW_INT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`eisenstein_ring`; `w:int#int`; `eis_conj w`;
                 `(m':int,&0:int)`; `3`] UFD_COPRIME_MUL_POW) THEN
  ASM_REWRITE_TAC[UFD_EISENSTEIN_RING; EISENSTEIN_CARRIER] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:int#int`; `dd:int#int`] THEN STRIP_TAC THEN
  EXISTS_TAC `u:int#int` THEN
  EXISTS_TAC `ring_mul eisenstein_ring (x,&0)
               (ring_mul eisenstein_ring (ring_pow eisenstein_ring (&1,&2) b)
                         dd)` THEN
  ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN
  SIMP_TAC[RING_POW_MUL; EISENSTEIN_CARRIER] THEN
  MATCH_MP_TAC SYLVEIS_RING_REARRANGE THEN
  REWRITE_TAC[EISENSTEIN_CARRIER] THEN
  REWRITE_TAC[EISENSTEIN_RING_POW_INT; EISENSTEIN_RING_CLAUSES; PAIR_EQ] THEN
  ASM_REWRITE_TAC[INT_MUL_LZERO; INT_MUL_RZERO; INT_SUB_RZERO;
                  INT_ADD_RID]);;

(* ------------------------------------------------------------------------- *)
(* If n - 12 q e^3 sqrt(-3) is a unit times a cube in ZZ[omega], where q is  *)
(* 2, 4, 5 or 7 mod 9 and n, e are coprime, then it is a cube.               *)
(* ------------------------------------------------------------------------- *)

let SYLVUNIT_CUBE = prove
 (`!s t:int. ring_pow eisenstein_ring (s,t) 3 =
             (s pow 3 - &3 * s * t pow 2 + t pow 3,
              &3 * s pow 2 * t - &3 * s * t pow 2)`,
  REPEAT GEN_TAC THEN
  CONV_TAC(LAND_CONV(RAND_CONV(TOP_DEPTH_CONV num_CONV))) THEN
  REWRITE_TAC[ring_pow; EISENSTEIN_RING_CLAUSES; PAIR_EQ] THEN
  INT_ARITH_TAC);;

let SYLVUNIT_CUBE_REM9 = prove
 (`!x:int. (x pow 3) rem &9 = &0 /\ &3 divides x \/
           (x pow 3) rem &9 = &1 \/ (x pow 3) rem &9 = &8`,
  GEN_TAC THEN REWRITE_TAC[GSYM INT_REM_EQ_0] THEN
  SUBGOAL_THEN `(x pow 3) rem &9 = ((x rem &3) pow 3) rem &9`
  SUBST1_TAC THENL
   [REWRITE_TAC[INT_REM_EQ] THEN
    MP_TAC(SPECL [`x:int`; `&3:int`] INT_DIVISION_SIMP) THEN
    SPEC_TAC(`x div &3`,`q:int`) THEN SPEC_TAC(`x rem &3`,`r:int`) THEN
    REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[int_congruent] THEN
    EXISTS_TAC `&3 * (q:int) pow 3 + &3 * q pow 2 * r + q * r pow 2` THEN
    INT_ARITH_TAC;
    REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC
     (SPEC `x:int` CONG3_INT_REM_CASES) THEN
    CONV_TAC INT_REDUCE_CONV]);;

let SYLVUNIT_MOD3 = prove
 (`!s t:int. &3 divides (s pow 3 + t pow 3) ==> &3 divides (s + t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM INT_REM_EQ_0] THEN
  ONCE_REWRITE_TAC[GSYM INT_ADD_REM] THEN
  ONCE_REWRITE_TAC[GSYM INT_POW_REM] THEN
  REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC (SPEC `s:int` CONG3_INT_REM_CASES) THEN
  REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC (SPEC `t:int` CONG3_INT_REM_CASES) THEN
  CONV_TAC INT_REDUCE_CONV);;

let SYLVUNIT_REM_POLY = prove
 (`!x y z n:int.
        (x + &8 * y * z) rem n = (x rem n + &8 * (y rem n) * (z rem n)) rem n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INT_REM_EQ] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!x y z x' y' z' n:int.
        (x' == x) (mod n) /\ (y' == y) (mod n) /\ (z' == z) (mod n)
        ==> (x + &8 * y * z == x' + &8 * y' * z') (mod n)`) THEN
  REWRITE_TAC[INT_REM_MOD_SELF]);;

let SYLVUNIT_MOD9 = prove
 (`!p t e:int.
        (p rem &9 = &2 \/ p rem &9 = &4 \/ p rem &9 = &5 \/ p rem &9 = &7) /\
        &9 divides (t pow 3 + &8 * p * e pow 3)
        ==> &3 divides e`,
  REPEAT GEN_TAC THEN
  STRIP_ASSUME_TAC(SPEC `e:int` SYLVUNIT_CUBE_REM9) THEN ASM_REWRITE_TAC[] THEN
  STRIP_ASSUME_TAC(SPEC `t:int` SYLVUNIT_CUBE_REM9) THEN
  REWRITE_TAC[GSYM INT_REM_EQ_0] THEN ONCE_REWRITE_TAC[SYLVUNIT_REM_POLY] THEN
  ASM_REWRITE_TAC[IMP_CONJ] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  CONV_TAC INT_REDUCE_CONV);;

let SYLVUNIT_CORE = prove
 (`!p n e s t:int.
        (p rem &9 = &2 \/ p rem &9 = &4 \/ p rem &9 = &5 \/ p rem &9 = &7) /\
        coprime(n,e) /\ &3 divides n /\
        s pow 3 - &3 * s pow 2 * t + t pow 3 = &24 * p * e pow 3
        ==> F`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `&3 divides (s + t:int)` MP_TAC THENL
   [MATCH_MP_TAC SYLVUNIT_MOD3 THEN REWRITE_TAC[int_divides] THEN
    EXISTS_TAC `&8 * p * e pow 3 + (s:int) pow 2 * t` THEN ASM_INT_ARITH_TAC;
    REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_TAC `k:int`)] THEN
  SUBGOAL_THEN `&3 divides (e:int)` ASSUME_TAC THENL
   [MATCH_MP_TAC SYLVUNIT_MOD9 THEN
    MAP_EVERY EXISTS_TAC [`p:int`; `t:int`] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[int_divides] THEN
    EXISTS_TAC `(k:int) * t pow 2 - &2 * k pow 2 * t + k pow 3` THEN
    SUBGOAL_THEN `s:int = &3 * k - t` SUBST_ALL_TAC THENL
     [ASM_INT_ARITH_TAC; ASM_INT_ARITH_TAC];
    MP_TAC(ISPECL [`n:int`; `e:int`; `&3:int`] (INTEGER_RULE
     `!n e d:int. coprime(n,e) /\ d divides n /\ d divides e
                  ==> d divides &1`)) THEN
    ASM_REWRITE_TAC[INT_DIVIDES_ONE] THEN INT_ARITH_TAC]);;

let EISENSTEIN_CURVE_UNIT_P = prove
 (`!p n e:int u d.
        (p MOD 9 = 2 \/ p MOD 9 = 4 \/ p MOD 9 = 5 \/ p MOD 9 = 7) /\
        coprime(n,e) /\ ring_unit eisenstein_ring u /\
        (n - &12 * &p * e pow 3,--(&24) * &p * e pow 3) =
        ring_mul eisenstein_ring u (ring_pow eisenstein_ring d 3)
        ==> ?d'. (n - &12 * &p * e pow 3,--(&24) * &p * e pow 3) =
                 ring_pow eisenstein_ring d' 3`,
  REPEAT GEN_TAC THEN
  SPEC_TAC(`d:int#int`,`d:int#int`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`s:int`; `t:int`] THEN
  REWRITE_TAC[EISENSTEIN_UNITS; SYLVUNIT_CUBE; IMP_CONJ] THEN
  DISCH_THEN(ASSUME_TAC o
    REWRITE_RULE[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_REM]) THEN
  DISCH_TAC THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[EISENSTEIN_RING_CLAUSES; PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THENL
   [EXISTS_TAC `(s:int,t:int)` THEN
    REWRITE_TAC[SYLVUNIT_CUBE; PAIR_EQ] THEN ASM_INT_ARITH_TAC;
    EXISTS_TAC `(--s:int,--t:int)` THEN
    REWRITE_TAC[SYLVUNIT_CUBE; PAIR_EQ] THEN ASM_INT_ARITH_TAC;
    MATCH_MP_TAC(TAUT `F ==> p`) THEN MATCH_MP_TAC SYLVUNIT_CORE THEN
    MAP_EVERY EXISTS_TAC [`&p:int`; `n:int`; `--e:int`; `s:int`; `t:int`] THEN
    ASM_REWRITE_TAC[INT_COPRIME_RNEG] THEN CONJ_TAC THENL
     [REWRITE_TAC[int_divides] THEN
      EXISTS_TAC `&4 * &p * (e:int) pow 3 - s pow 2 * t + s * t pow 2`;
      ALL_TAC] THEN
    ASM_INT_ARITH_TAC;
    MATCH_MP_TAC(TAUT `F ==> p`) THEN MATCH_MP_TAC SYLVUNIT_CORE THEN
    MAP_EVERY EXISTS_TAC [`&p:int`; `n:int`; `e:int`; `s:int`; `t:int`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[int_divides] THEN
      EXISTS_TAC `&4 * &p * (e:int) pow 3 + s pow 2 * t - s * t pow 2`;
      ALL_TAC] THEN
    ASM_INT_ARITH_TAC;
    MATCH_MP_TAC(TAUT `F ==> p`) THEN MATCH_MP_TAC SYLVUNIT_CORE THEN
    MAP_EVERY EXISTS_TAC [`&p:int`; `n:int`; `--e:int`; `t:int`; `s:int`] THEN
    ASM_REWRITE_TAC[INT_COPRIME_RNEG] THEN CONJ_TAC THENL
     [REWRITE_TAC[int_divides] THEN
      EXISTS_TAC `--(&4) * &p * (e:int) pow 3 - s pow 2 * t + s * t pow 2`;
      ALL_TAC] THEN
    ASM_INT_ARITH_TAC;
    MATCH_MP_TAC(TAUT `F ==> p`) THEN MATCH_MP_TAC SYLVUNIT_CORE THEN
    MAP_EVERY EXISTS_TAC [`&p:int`; `n:int`; `e:int`; `t:int`; `s:int`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[int_divides] THEN
      EXISTS_TAC `(s:int) pow 2 * t - s * t pow 2 - &4 * &p * e pow 3`;
      ALL_TAC] THEN
    ASM_INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* p^k mod 9 for p = 2, 5 (mod 9) and k not divisible by 3.                  *)
(* ------------------------------------------------------------------------- *)

let SYLV_POW_MOD9 = prove
 (`!p k. (p MOD 9 = 2 \/ p MOD 9 = 5) /\ ~(3 divides k)
         ==> (p EXP k) MOD 9 = 2 \/ (p EXP k) MOD 9 = 4 \/
             (p EXP k) MOD 9 = 5 \/ (p EXP k) MOD 9 = 7`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MP_TAC(SPECL [`k:num`; `6`] DIVISION) THEN REWRITE_TAC[ARITH_EQ] THEN
  SPEC_TAC(`k MOD 6`,`r:num`) THEN SPEC_TAC(`k DIV 6`,`q:num`) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `(p EXP 6) MOD 9 = 1` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM MOD_EXP_MOD] THEN
    FIRST_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `p EXP (q * 6 + r) = (p EXP 6) EXP q * p EXP r` SUBST1_TAC
  THENL [REWRITE_TAC[EXP_ADD; GSYM EXP_MULT; MULT_SYM]; ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM MOD_MULT_MOD2] THEN
  ONCE_REWRITE_TAC[GSYM MOD_EXP_MOD] THEN ASM_REWRITE_TAC[EXP_ONE] THEN
  REWRITE_TAC[MULT_CLAUSES; MOD_MOD_REFL] THEN
  REWRITE_TAC[ARITH_RULE `q * 6 + r = (2 * q) * 3 + r`] THEN
  REWRITE_TAC[DIVIDES_MOD; MOD_MULT_ADD] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (ARITH_RULE
   `r < 6 ==> r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5`)) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Assembly. The Kummer value y - 12 A sqrt(-3), A = p^k, of a point         *)
(* (m/e^2,n/e^3) on E'' is e^-3 times eisk_of(n - 12 A e^3,-24 A e^3), which *)
(* is a cube in ZZ[omega], so every point of E'' comes from E.               *)
(* ------------------------------------------------------------------------- *)

let SYLV_EKUMMER_CUBE = prove
 (`!p k P. prime p /\ ~(p = 2) /\ (p MOD 9 = 2 \/ p MOD 9 = 5) /\
           ~(3 divides k) /\
           ec_curve(rational_field,&0,&0,&0,&0,
                    --(&27 * (&4 * &p pow k) pow 2)) P
           ==> ?w. w IN ring_carrier eisk_field /\
                   ec_ekummer3 (&4 * &p pow k) P = ring_pow eisk_field w 3`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `p MOD 3 = 2` ASSUME_TAC THENL
   [SUBGOAL_THEN `p MOD 3 = (p MOD 9) MOD 3` SUBST1_TAC THENL
     [REWRITE_TAC[ARITH_RULE `9 = 3 * 3`; MOD_MOD];
      FIRST_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (is_disj o concl)) THEN
      CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  UNDISCH_TAC
   `ec_curve(rational_field,&0,&0,&0,&0,
             --(&27 * (&4 * &p pow k) pow 2)) P` THEN
  SPEC_TAC(`P:(real#real)option`,`P:(real#real)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_ekummer3; EC_CURVE_J0;
              EISK_FIELD; EXISTS_PAIR_THM] THEN
  CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`&1`; `&0`] THEN
    REWRITE_TAC[RATIONAL_NUM; eisk_cube; PAIR_EQ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`--(&27 * (&4 * &p pow k) pow 2)`; `x:real`; `y:real`]
    RATIONAL_POINT_E2E3) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[INTEGER_NEG; REAL_OF_NUM_MUL; REAL_OF_NUM_POW; INTEGER_CLOSED];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`m:int`; `n:int`; `e:int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(real_of_int e = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
  SUBGOAL_THEN
   `n pow 2 + &432 * (&p pow k) pow 2 * e pow 6 = (m:int) pow 3`
  ASSUME_TAC THENL
   [REWRITE_TAC[int_eq; int_add_th; int_mul_th; int_pow_th; int_of_num_th] THEN
    UNDISCH_TAC `y pow 2 = x pow 3 + --(&27 * (&4 * &p pow k) pow 2)` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(real_of_int e = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `k:num`; `m:int`; `n:int`; `e:int`]
    EISENSTEIN_CURVE_CUBE_P) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:int#int`; `d:int#int`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p EXP k`; `n:int`; `e:int`; `u:int#int`; `d:int#int`]
    EISENSTEIN_CURVE_UNIT_P) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_POW] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC SYLV_POW_MOD9; ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`d1:int`; `d2:int`] THEN
  DISCH_THEN(MP_TAC o AP_TERM `eisk_of`) THEN REWRITE_TAC[EISK_OF_CUBE] THEN
  DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`(real_of_int d1 - real_of_int d2 / &2) / real_of_int e`;
    `(real_of_int d2 / &2) / real_of_int e`] THEN
  CONJ_TAC THENL
   [SIMP_TAC[RATIONAL_CLOSED; RATIONAL_REAL_OF_INT]; ALL_TAC] THEN
  UNDISCH_TAC
   `eisk_of(n - &12 * &p pow k * e pow 3,--(&24) * &p pow k * e pow 3) =
    eisk_cube(eisk_of(d1,d2))` THEN
  REWRITE_TAC[ASSUME `y = real_of_int n / real_of_int e pow 3`] THEN
  REWRITE_TAC[eisk_of; eisk_cube; PAIR_EQ; int_sub_th;
              int_mul_th; int_pow_th; int_neg_th; int_of_num_th] THEN
  UNDISCH_TAC `~(real_of_int e = &0)` THEN CONV_TAC REAL_FIELD);;

let SYLV_TRIPLE = prove
 (`!p k P. prime p /\ ~(p = 2) /\ (p MOD 9 = 2 \/ p MOD 9 = 5) /\
           ~(3 divides k) /\
           ec_curve(rational_field,&0,&0,&0,&0,
                    --(&27 * (&4 * &p pow k) pow 2)) P
           ==> ?Q. ec_curve(rational_field,&0,&0,&0,&0,
                            --(&27 * (&4 * &p pow k) pow 2)) Q /\
                   P = group_pow (ec_group(rational_field,&0,&0,&0,&0,
                                          --(&27 * (&4 * &p pow k) pow 2)))
                                 Q 3`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SYLV_EKUMMER_CUBE) THEN
  FIRST_X_ASSUM(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `w:real#real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `rational(&4 * &p pow k) /\ ~(&4 * &p pow k = &0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_MUL; RATIONAL_NUM;
                REAL_OF_NUM_EQ; MULT_EQ_0; EXP_EQ_0; ARITH_EQ] THEN
    ASM_MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&4 * &p pow k`; `P:(real#real)option`; `w:real#real`]
    EC_EKUMMER3_CUBE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:(real#real)option` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`p:num`; `k:num`; `R:(real#real)option`]
    SYLV_DUAL_DECOMPOSE) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`t:(real#real)option`; `Q:(real#real)option`] THEN
  STRIP_TAC THEN EXISTS_TAC `Q:(real#real)option` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `rational((&4 * &p pow k) pow 2) /\ ~((&4 * &p pow k) pow 2 = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_CLOSED; REAL_POW_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(rational_field,&0,&0,&0,&0,(&4 * &p pow k) pow 2) t`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `t IN {NONE, SOME(&0,&4 * &p pow k), SOME(&0,--(&4 * &p pow k))}` THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[EC_CURVE_J0] THEN
    ASM_SIMP_TAC[RATIONAL_CLOSED] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `P:(real#real)option`)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `R:(real#real)option`)) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) EC_ISOG3_ADD o lhs o snd) THEN
  ASM_SIMP_TAC[EC_ISOG3_DUAL_CURVE] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `ec_isog3 ((&4 * &p pow k) pow 2) t = NONE` SUBST1_TAC THENL
   [UNDISCH_TAC
     `t IN {NONE, SOME(&0,&4 * &p pow k), SOME(&0,--(&4 * &p pow k))}` THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[ec_isog3];
    ASM_SIMP_TAC[CONJUNCT1 ec_add; EC_ISOG3_TRIPLE]]);;

let SYLV_CURVE_TRIVIAL = prove
 (`!p k P. prime p /\ ~(p = 2) /\ (p MOD 9 = 2 \/ p MOD 9 = 5) /\
           ~(3 divides k) /\
           ec_curve(rational_field,&0,&0,&0,&0,
                    --(&27 * (&4 * &p pow k) pow 2)) P
           ==> P = NONE`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SYLV_TORSION THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `k:num`] THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `rational(--(&27 * (&4 * &p pow k) pow 2)) /\
                ~(--(&27 * (&4 * &p pow k) pow 2) = &0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_NEG_EQ_0; REAL_ENTIRE; REAL_POW_EQ_0; REAL_OF_NUM_EQ;
                DE_MORGAN_THM] THEN
    CONJ_TAC THENL [RATIONAL_TAC; ALL_TAC] THEN
    ASM_MESON_TAC[PRIME_0; ARITH_RULE `~(27 = 0) /\ ~(4 = 0)`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&0`; `&0`; `&0`; `&0`; `--(&27 * (&4 * &p pow k) pow 2)`;
                 `3`] EC_CANHEIGHT_DESCENT) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM; EC_DISC_J0; ARITH] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[REAL_ENTIRE; REAL_POW_EQ_0] THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV;
      ALL_TAC] THEN
    X_GEN_TAC `R:(real#real)option` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `k:num`; `R:(real#real)option`] SYLV_TRIPLE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:(real#real)option` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `Q:(real#real)option`] THEN
    ASM_REWRITE_TAC[CONJUNCT1 ec_add; EC_CURVE_J0] THEN
    EXISTS_TAC `1` THEN REWRITE_TAC[ARITH] THEN
    MP_TAC(SPEC `--(&27 * (&4 * &p pow k) pow 2)` EC_GROUP_J0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun gth ->
      REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 gth)))]) THEN
    REWRITE_TAC[GROUP_POW_ID];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Sylvester's theorem and its corollaries.                                  *)
(* ------------------------------------------------------------------------- *)

let SYLVESTER_POW = prove
 (`!p k. prime p /\ ~(p = 2) /\ (p MOD 9 = 2 \/ p MOD 9 = 5) /\
         ~(3 divides k)
         ==> ~(?x y. rational x /\ rational y /\
                     x pow 3 + y pow 3 = &p pow k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(x + y = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `&p pow k = &0` MP_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rhs(concl th) = `&p pow k`)) THEN
      SUBGOAL_THEN `y = --x` SUBST1_TAC THENL
       [ASM_REAL_ARITH_TAC; CONV_TAC REAL_RING];
      REWRITE_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ] THEN
      ASM_MESON_TAC[PRIME_0]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `k:num`;
                `SOME(&12 * &p pow k / (x + y),
                      &36 * &p pow k * (x - y) / (x + y))`]
    SYLV_CURVE_TRIVIAL) THEN
  ASM_REWRITE_TAC[option_DISTINCT; EC_CURVE_J0] THEN
  REPEAT CONJ_TAC THENL [RATIONAL_TAC; RATIONAL_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `&p pow k`)) THEN
  UNDISCH_TAC `~(x + y = &0)` THEN CONV_TAC REAL_FIELD);;

let SYLVESTER = prove
 (`!p. prime p /\ ~(p = 2) /\ (p MOD 9 = 2 \/ p MOD 9 = 5)
       ==> ~(?x y. rational x /\ rational y /\ x pow 3 + y pow 3 = &p)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `1`] SYLVESTER_POW) THEN
  ASM_REWRITE_TAC[REAL_POW_1] THEN
  CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

let SYLVESTER_SQUARE = prove
 (`!p. prime p /\ ~(p = 2) /\ (p MOD 9 = 2 \/ p MOD 9 = 5)
       ==> ~(?x y. rational x /\ rational y /\
                   x pow 3 + y pow 3 = &p pow 2)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `2`] SYLVESTER_POW) THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

let SYLVESTER_INT = prove
 (`!p k x y z:int.
        prime p /\ ~(p = 2) /\ (p MOD 9 = 2 \/ p MOD 9 = 5) /\
        ~(3 divides k) /\ x pow 3 + y pow 3 = &p pow k * z pow 3
        ==> z = &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `k:num`] SYLVESTER_POW) THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`real_of_int x / real_of_int z`;
                        `real_of_int y / real_of_int z`] THEN
  SIMP_TAC[RATIONAL_CLOSED; RATIONAL_REAL_OF_INT] THEN
  SUBGOAL_THEN `~(real_of_int z = &0)` MP_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
  SUBGOAL_THEN
   `real_of_int x pow 3 + real_of_int y pow 3 =
    &p pow k * real_of_int z pow 3`
  MP_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_pow_th; GSYM int_add_th; GSYM int_mul_th;
                    GSYM int_of_num_th; GSYM int_eq];
    CONV_TAC REAL_FIELD]);;

let SYLVESTER_EXAMPLES = prove
 (`!c. c IN {5, 11, 23, 25, 29, 41, 47, 121}
       ==> ~(?x y. rational x /\ rational y /\ x pow 3 + y pow 3 = &c)`,
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  TRY(SUBST1_TAC(SYM(REAL_RAT_REDUCE_CONV `&5 pow 2`))) THEN
  TRY(SUBST1_TAC(SYM(REAL_RAT_REDUCE_CONV `&11 pow 2`))) THEN
  (MATCH_MP_TAC SYLVESTER ORELSE MATCH_MP_TAC SYLVESTER_SQUARE) THEN
  CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[]);;

let SYLV_CURVE_FORMS = prove
 (`!A. &27 * (&4 * A) pow 2 = &432 * A pow 2 /\
       (&4 * A) pow 2 = &16 * A pow 2`,
  REAL_ARITH_TAC);;

let SYLV_CURVE_POINTS = prove
 (`!p k. prime p /\ ~(p = 2) /\ (p MOD 9 = 2 \/ p MOD 9 = 5) /\
         ~(3 divides k)
         ==> ec_curve(rational_field,&0,&0,&0,&0,
                      --(&432 * (&p pow k) pow 2)) = {NONE}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM SYLV_CURVE_FORMS] THEN
  REWRITE_TAC[EXTENSION; IN_SING] THEN
  REWRITE_TAC[IN] THEN X_GEN_TAC `P:(real#real)option` THEN EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC SYLV_CURVE_TRIVIAL THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `k:num`] THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[EC_CURVE_J0]]);;

let SYLV_DUAL_CURVE_POINTS = prove
 (`!p k. prime p /\ ~(p = 2) /\ (p MOD 9 = 2 \/ p MOD 9 = 5) /\
         ~(3 divides k)
         ==> ec_curve(rational_field,&0,&0,&0,&0,&16 * (&p pow k) pow 2) =
             {NONE, SOME(&0,&4 * &p pow k), SOME(&0,--(&4 * &p pow k))}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM SYLV_CURVE_FORMS] THEN
  REWRITE_TAC[EXTENSION] THEN X_GEN_TAC `R:(real#real)option` THEN
  REWRITE_TAC[IN_EC_CURVE; IN_INSERT; NOT_IN_EMPTY] THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `k:num`; `R:(real#real)option`]
      SYLV_DUAL_DECOMPOSE) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`t:(real#real)option`; `Q:(real#real)option`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `Q:(real#real)option = NONE` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC SYLV_CURVE_TRIVIAL THEN
      MAP_EVERY EXISTS_TAC [`p:num`; `k:num`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC
     `t IN {NONE, SOME(&0,&4 * &p pow k), SOME(&0,--(&4 * &p pow k))}` THEN
    ASM_REWRITE_TAC[CONJUNCT1 ec_isog3_dual; CONJUNCT1(CONJUNCT2 ec_add);
                    IN_INSERT; NOT_IN_EMPTY];
    STRIP_TAC THEN ASM_REWRITE_TAC[EC_CURVE_J0] THEN
    REPEAT CONJ_TAC THEN TRY RATIONAL_TAC THEN CONV_TAC REAL_RING]);;

let SYLV_RANK = prove
 (`!p k. prime p /\ ~(p = 2) /\ (p MOD 9 = 2 \/ p MOD 9 = 5) /\
         ~(3 divides k)
         ==> group_rank(ec_group(rational_field,&0,&0,&0,&0,
                                 &16 * (&p pow k) pow 2)) = 0 /\
             group_rank(ec_group(rational_field,&0,&0,&0,&0,
                                 --(&432 * (&p pow k) pow 2))) = 0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(&p pow k = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ] THEN ASM_MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC EC_RANK_FINITE THEN
  ASM_SIMP_TAC[SYLV_CURVE_POINTS; SYLV_DUAL_CURVE_POINTS; FINITE_INSERT;
               FINITE_EMPTY; RATIONAL_NUM; EC_DISC_J0] THEN
  ASM_REWRITE_TAC[REAL_ENTIRE; REAL_POW_EQ_0; REAL_NEG_EQ_0] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN RATIONAL_TAC);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_sylvester_iface;;
type_invention_error := ellport_sylvester_tie;;
