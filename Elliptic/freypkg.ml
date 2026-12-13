(* ========================================================================= *)
(* The Frey package and the Frey curve.                                      *)
(*                                                                           *)
(* frey_package (a,b,c,p): a, b, c nonzero integers, p >= 5 prime,           *)
(* a^p + b^p = c^p, a and b coprime, a = 3 mod 4 and b even. The curve       *)
(* frey_curve (a,b,c,p) over Q and its integral model frey_curve_int are     *)
(* (1, (b^p - 1 - a^p)/4, 0, -a^p b^p/16, 0): frey.ml's integral model of    *)
(* y^2 = x(x - a^p)(x + b^p).                                                *)
(*                                                                           *)
(*   FREY_PACKAGE_OF_COUNTEREXAMPLE: every counterexample to FLT for a       *)
(*   prime p >= 5 gives a Frey package                                       *)
(*   the discriminant: 256 Delta = (abc)^(2p) (FREY_CURVE_INT_DISC), q       *)
(*   divides Delta iff q divides abc, c4 is prime to every q dividing        *)
(*   abc (semistable), v_q(Delta) = 2p v_q(abc) at odd q, v_2(Delta) + 8 =   *)
(*   2p v_2(abc), p divides v_l(Delta) at odd l (peu ramifiee)               *)
(*   FREY_NO_GOOD_MODEL: no integral model is good at a prime dividing abc   *)
(*   at good odd q the reduction has full 2-torsion and 4 divides            *)
(*   #E~(F_q) (FREY_TWO_TORSION_REDUCTION); a_3 = 0 when 3 is good, for      *)
(*   every integral model (FREY_TRACE_THREE_MODEL)                           *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecgalq.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_freypkg_iface = !the_interface;;
let ellport_freypkg_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Definitions: the Frey package, the Frey curve and its                     *)
(* integral model.                                                           *)
(* ------------------------------------------------------------------------- *)

let frey_package = new_definition
 `frey_package (a:int,b:int,c:int,p:num) <=>
        ~(a = &0) /\ ~(b = &0) /\ ~(c = &0) /\ prime p /\ 5 <= p /\
        a pow p + b pow p = c pow p /\ coprime(a,b) /\
        (a == &3) (mod &4) /\ (&2:int) divides b`;;

let frey_curve = new_definition
 `frey_curve (a:int,b:int,c:int,p:num) =
        (&1,(real_of_int b pow p - &1 - real_of_int a pow p) / &4,&0,
         --(real_of_int a pow p * real_of_int b pow p) / &16,
         &0):real#real#real#real#real`;;

let frey_curve_int = new_definition
 `frey_curve_int (a:int,b:int,c:int,p:num) =
        (&1,(b pow p - &1 - a pow p) div &4,&0,
         --(a pow p * b pow p) div &16,&0):int#int#int#int#int`;;

(* ------------------------------------------------------------------------- *)
(* The package from a counterexample, the integral model, the                *)
(* discriminant and c4, semistability.                                       *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The Frey package of a counterexample: divide by gcd(a,b), put the         *)
(* even one of a, b, c into the b slot ((a,b,c) -> (b,a,c) or                *)
(* (a,-c,-b)), then make a = 3 mod 4 by (a,b,c) -> (-a,-b,-c).               *)
(* ------------------------------------------------------------------------- *)

let FPA_CONG_M1_3 = prove
 (`!y:int. (y == --(&1)) (mod &4) <=> (y == &3) (mod &4)`,
  GEN_TAC THEN REWRITE_TAC[int_congruent] THEN EQ_TAC THEN
  DISCH_THEN(X_CHOOSE_TAC `d:int`) THENL
   [EXISTS_TAC `d - &1:int`; EXISTS_TAC `d + &1:int`] THEN
  POP_ASSUM MP_TAC THEN INT_ARITH_TAC);;

let FPA_COPRIME_SUM_POW = prove
 (`!a b c:int p.
        ~(p = 0) /\ coprime(a,b) /\ a pow p + b pow p = c pow p
        ==> coprime(a,c)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `coprime((a:int) pow p,c pow p)` MP_TAC THENL
   [MATCH_MP_TAC(INTEGER_RULE
     `!u v w:int. coprime(u,v) /\ u + v = w ==> coprime(u,w)`) THEN
    EXISTS_TAC `(b:int) pow p` THEN
    ASM_REWRITE_TAC[INT_COPRIME_LPOW; INT_COPRIME_RPOW];
    ASM_REWRITE_TAC[INT_COPRIME_LPOW; INT_COPRIME_RPOW]]);;

let FPA_PACKAGE_SIGN = prove
 (`!a b c:int p.
        ~(a = &0) /\ ~(b = &0) /\ ~(c = &0) /\ prime p /\ 5 <= p /\
        a pow p + b pow p = c pow p /\ coprime(a,b) /\ (&2:int) divides b
        ==> ?a' b' c'. frey_package (a',b',c',p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ODD p` ASSUME_TAC THENL
   [SUBGOAL_THEN `~(p = 2)` MP_TAC THENL
     [UNDISCH_TAC `5 <= p` THEN ARITH_TAC; ASM_MESON_TAC[PRIME_ODD]];
    ALL_TAC] THEN
  MP_TAC(SPEC `a:int` INT_ODD_MOD4) THEN ANTS_TAC THENL
   [MATCH_MP_TAC INT_COPRIME_TWO_DIVIDES THEN EXISTS_TAC `b:int` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[FPA_CONG_M1_3]] THEN
  STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC [`a:int`; `b:int`; `c:int`] THEN
    ASM_REWRITE_TAC[frey_package];
    MAP_EVERY EXISTS_TAC [`--a:int`; `--b:int`; `--c:int`] THEN
    ASM_REWRITE_TAC[frey_package; INT_NEG_EQ_0; INT_POW_NEG; GSYM NOT_ODD;
                    INT_COPRIME_NEG; INT_DIVIDES_RNEG] THEN
    UNDISCH_TAC `(a:int) pow p + b pow p = c pow p` THEN INT_ARITH_TAC]);;

let FPA_PACKAGE_EVEN = prove
 (`!a b c:int p.
        ~(a = &0) /\ ~(b = &0) /\ ~(c = &0) /\ prime p /\ 5 <= p /\
        a pow p + b pow p = c pow p /\ coprime(a,b)
        ==> ?a' b' c'. frey_package (a',b',c',p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ODD p /\ ~(p = 0)` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `~(p = 2) /\ ~(p = 0)` MP_TAC THENL
     [UNDISCH_TAC `5 <= p` THEN ARITH_TAC; ASM_MESON_TAC[PRIME_ODD]];
    ALL_TAC] THEN
  ASM_CASES_TAC `(&2:int) divides b` THENL
   [MATCH_MP_TAC FPA_PACKAGE_SIGN THEN
    MAP_EVERY EXISTS_TAC [`a:int`; `b:int`; `c:int`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `(&2:int) divides a` THENL
   [MATCH_MP_TAC FPA_PACKAGE_SIGN THEN
    MAP_EVERY EXISTS_TAC [`b:int`; `a:int`; `c:int`] THEN
    ONCE_REWRITE_TAC[INT_COPRIME_SYM] THEN ONCE_REWRITE_TAC[INT_ADD_SYM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `int_prime(&2)` ASSUME_TAC THENL
   [REWRITE_TAC[INT_PRIME; PRIME_2]; ALL_TAC] THEN
  SUBGOAL_THEN `(&2:int) divides c` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_PRIME_DIVPOW THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(a:int) pow p + b pow p = c pow p` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC INT_ODD_ADD THEN
    ASM_MESON_TAC[INT_PRIME_DIVPOW];
    ALL_TAC] THEN
  MATCH_MP_TAC FPA_PACKAGE_SIGN THEN
  MAP_EVERY EXISTS_TAC [`a:int`; `--c:int`; `--b:int`] THEN
  ASM_REWRITE_TAC[INT_NEG_EQ_0; INT_POW_NEG; GSYM NOT_ODD; INT_COPRIME_RNEG;
                  INT_DIVIDES_RNEG] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `(a:int) pow p + b pow p = c pow p` THEN INT_ARITH_TAC;
    MATCH_MP_TAC FPA_COPRIME_SUM_POW THEN
    MAP_EVERY EXISTS_TAC [`b:int`; `p:num`] THEN ASM_REWRITE_TAC[]]);;

let FREY_PACKAGE_OF_COUNTEREXAMPLE = prove
 (`!a b c:int p.
        ~(a = &0) /\ ~(b = &0) /\ ~(c = &0) /\ prime p /\ 5 <= p /\
        a pow p + b pow p = c pow p
        ==> ?a' b' c'. frey_package (a',b',c',p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `5 <= p` THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`a:int`; `b:int`] INT_GCD_COPRIME_EXISTS) THEN
  MP_TAC(SPECL [`a:int`; `b:int`] INT_GCD_EQ_0) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`gcd(a:int,b)`,`g:int`) THEN GEN_TAC THEN DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:int` (X_CHOOSE_THEN `b1:int`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC
     (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))) THEN
  SUBGOAL_THEN `(g:int) divides c` MP_TAC THENL
   [MATCH_MP_TAC INT_DIVIDES_POW2_REV THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(a1 * g) pow p + (b1 * g:int) pow p = c pow p` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[INT_POW_MUL] THEN
    MATCH_MP_TAC INT_DIVIDES_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC INT_DIVIDES_LMUL THEN REWRITE_TAC[INT_DIVIDES_REFL];
    REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `c1:int` SUBST_ALL_TAC)] THEN
  MATCH_MP_TAC FPA_PACKAGE_EVEN THEN
  MAP_EVERY EXISTS_TAC [`a1:int`; `b1:int`; `c1:int`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_ENTIRE; DE_MORGAN_THM]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`(g:int) pow p`; `(a1:int) pow p + b1 pow p`;
                `(c1:int) pow p`] INT_EQ_MUL_LCANCEL) THEN
  ASM_REWRITE_TAC[INT_POW_EQ_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  UNDISCH_TAC `(a1 * g) pow p + (b1 * g:int) pow p = (g * c1) pow p` THEN
  REWRITE_TAC[INT_POW_MUL] THEN CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* The integral Frey model and its discriminant.                             *)
(* ------------------------------------------------------------------------- *)

let FPA_POW_CONG_MINUS1 = prove
 (`!a:int p. ODD p /\ (a == &3) (mod &4) ==> (a pow p == --(&1)) (mod &4)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a:int == --(&1)) (mod &4)` MP_TAC THENL
   [UNDISCH_TAC `(a:int == &3) (mod &4)` THEN REWRITE_TAC[int_congruent] THEN
    DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN EXISTS_TAC `d + &1:int` THEN
    UNDISCH_TAC `a - &3:int = &4 * d` THEN INT_ARITH_TAC;
    DISCH_THEN(MP_TAC o SPEC `p:num` o MATCH_MP INT_CONG_POW) THEN
    ASM_REWRITE_TAC[INT_POW_NEG; INT_POW_ONE; GSYM NOT_ODD]]);;

let FPA_PACKAGE_ODD = prove
 (`!a b c p. frey_package(a,b,c,p) ==> ODD p /\ ~(p = 0)`,
  REWRITE_TAC[frey_package] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP PRIME_ODD) THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC `5 <= p` THEN ASM_REWRITE_TAC[] THEN
  ARITH_TAC);;

let FPA_FREY_DIVIDES = prove
 (`!a b c p.
        frey_package(a,b,c,p)
        ==> (&4:int) divides (b pow p - &1 - a pow p) /\
            (&16:int) divides --(a pow p * b pow p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FPA_PACKAGE_ODD) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [frey_package]) THEN
  MP_TAC(SPECL [`b:int`; `p:num`] INT_EVEN_POW_32) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`a:int`; `p:num`] FPA_POW_CONG_MINUS1) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[int_congruent; int_divides] THEN
  DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN DISCH_THEN(X_CHOOSE_TAC `e:int`) THEN
  CONJ_TAC THENL
   [EXISTS_TAC `&8 * e - d:int` THEN
    UNDISCH_TAC `a pow p - --(&1):int = &4 * d` THEN
    UNDISCH_TAC `(b:int) pow p = &32 * e` THEN INT_ARITH_TAC;
    EXISTS_TAC `--(&2 * e * a pow p):int` THEN
    UNDISCH_TAC `(b:int) pow p = &32 * e` THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC INT_RING]);;

let FPA_FREY_INT_COEFFS = prove
 (`!a b c p A1 A2 A3 A4 A6.
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6)
        ==> A1 = &1 /\ A3 = &0 /\ A6 = &0`,
  REWRITE_TAC[frey_curve_int; PAIR_EQ] THEN MESON_TAC[]);;

let FPA_INT_INVARIANTS = prove
 (`!A B A2 A4:int.
        &4 * A2 = B - &1 - A /\ &16 * A4 = --(A * B)
        ==> ec_b2(integer_ring,&1,A2,&0,A4,&0) = B - A /\
            &8 * ec_b4(integer_ring,&1,A2,&0,A4,&0) = --(A * B) /\
            ec_b6(integer_ring,&1,A2,&0,A4,&0) = &0 /\
            ec_c4(integer_ring,&1,A2,&0,A4,&0) = A pow 2 + A * B + B pow 2 /\
            &256 * ec_disc(integer_ring,&1,A2,&0,A4,&0) =
            (A * B * (A + B)) pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ec_disc; ec_c4; ec_b2; ec_b4; ec_b6; ec_b8; ring_sub;
              INTEGER_RING; INTEGER_RING_OF_NUM; INTEGER_RING_POW] THEN
  REPEAT CONJ_TAC THEN
  UNDISCH_TAC `&16 * A4:int = --(A * B)` THEN
  UNDISCH_TAC `&4 * A2:int = B - &1 - A` THEN CONV_TAC INT_RING);;

let FREY_CURVE_INT = prove
 (`!a b c p A1 A2 A3 A4 A6.
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6)
        ==> &4 * A2 = b pow p - &1 - a pow p /\
            &16 * A4 = --(a pow p * b pow p) /\
            frey_curve (a,b,c,p) =
            (real_of_int A1,real_of_int A2,real_of_int A3,real_of_int A4,
             real_of_int A6)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP FPA_FREY_DIVIDES) MP_TAC) THEN
  REWRITE_TAC[frey_curve_int; PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[INT_MUL_DIV_EQ] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[frey_curve; PAIR_EQ; int_of_num_th] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `real_of_int` o
    GEN_REWRITE_RULE I [GSYM(CONJUNCT1 INT_MUL_DIV_EQ)]) THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `real_of_int` o
    GEN_REWRITE_RULE I [GSYM(CONJUNCT1 INT_MUL_DIV_EQ)]) THEN
  REWRITE_TAC[int_mul_th; int_sub_th; int_neg_th; int_pow_th;
              int_of_num_th] THEN
  REAL_ARITH_TAC);;

let FREY_CURVE_INT_DISC = prove
 (`!a b c p A1 A2 A3 A4 A6.
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6)
        ==> &256 * ec_disc(integer_ring,A1,A2,A3,A4,A6) =
            (a * b * c) pow (2 * p) /\
            ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FREY_CURVE_INT) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FPA_FREY_INT_COEFFS o CONJUNCT2) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THEN
  MP_TAC(SPECL [`(a:int) pow p`; `(b:int) pow p`; `A2:int`; `A4:int`]
    FPA_INT_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FPA_PACKAGE_ODD o CONJUNCT1) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [frey_package] o
    CONJUNCT1) THEN
  SUBGOAL_THEN
   `(a pow p * b pow p * (a pow p + b pow p)) pow 2 =
    (a * b * c:int) pow (2 * p)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM INT_POW_MUL; INT_POW_POW] THEN
    REWRITE_TAC[MULT_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((a * b * c:int) pow (2 * p) = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_POW_EQ_0; INT_ENTIRE; MULT_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `~((a * b * c:int) pow (2 * p) = &0)` THEN
  UNDISCH_TAC
   `(a pow p * b pow p * (a pow p + b pow p)) pow 2 =
    (a * b * c:int) pow (2 * p)` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_comb(lhs(concl th)) &&
    rator(lhs(concl th)) = `( * ) (&256:int)`)) THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The rational discriminant, divisibility of the integral discriminant,     *)
(* c4, semistability and the 2-division polynomial.                          *)
(* ------------------------------------------------------------------------- *)

let FPA_DISC_RAT = prove
 (`!A B:real.
        ec_disc(rational_field,&1,(B - &1 - A) / &4,&0,--(A * B) / &16,&0) =
        (A * B * (A + B)) pow 2 / &256`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8;
              RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  CONV_TAC REAL_FIELD);;

let FREY_CURVE_DISC = prove
 (`!a b c p a1 a2 a3 a4 a6.
        frey_package (a,b,c,p) /\ frey_curve (a,b,c,p) = (a1,a2,a3,a4,a6)
        ==> ec_disc(rational_field,a1,a2,a3,a4,a6) =
            real_of_int(a * b * c) pow (2 * p) / &256`,
  REPEAT GEN_TAC THEN REWRITE_TAC[frey_curve; PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
   (REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM))) THEN
  REWRITE_TAC[FPA_DISC_RAT; frey_package] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `real_of_int a pow p + real_of_int b pow p = real_of_int c pow p`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_pow_th; GSYM int_add_th; GSYM int_eq];
    ALL_TAC] THEN
  REWRITE_TAC[int_mul_th; GSYM REAL_POW_MUL; REAL_POW_POW] THEN
  REWRITE_TAC[MULT_SYM]);;

let FPA_EVEN_CORE = prove
 (`!D x:int n.
        &256 * D = x pow n /\ (&2:int) divides x /\ 9 <= n
        ==> (&2:int) divides D`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_divides; LE_EXISTS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `y:int` SUBST1_TAC)
    (X_CHOOSE_THEN `d:num` SUBST1_TAC))) THEN
  REWRITE_TAC[INT_POW_MUL; INT_POW_ADD] THEN
  DISCH_THEN(fun th ->
    EXISTS_TAC `(&2:int) pow d * y pow 9 * y pow d` THEN MP_TAC th) THEN
  CONV_TAC INT_RING);;

let FREY_CURVE_INT_DISC_EVEN = prove
 (`!a b c p A1 A2 A3 A4 A6.
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6)
        ==> (&2:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC FPA_EVEN_CORE THEN
  MAP_EVERY EXISTS_TAC [`a * b * c:int`; `2 * p`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o MATCH_MP FREY_CURVE_INT_DISC);
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [frey_package] o
      CONJUNCT1) THEN
    MATCH_MP_TAC INT_DIVIDES_LMUL THEN MATCH_MP_TAC INT_DIVIDES_RMUL THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [frey_package] o
      CONJUNCT1) THEN
    UNDISCH_TAC `5 <= p` THEN ARITH_TAC]);;

let FREY_CURVE_INT_DISC_DIVIDES = prove
 (`!a b c p A1 A2 A3 A4 A6 q.
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6) /\ prime q
        ==> ((&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) <=>
             (&q:int) divides a * b * c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`] FREY_CURVE_INT_DISC_EVEN) THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`] FREY_CURVE_INT_DISC) THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`] FPA_PACKAGE_ODD) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ec_disc(integer_ring,A1,A2,A3,A4,A6)`,`D:int`) THEN
  GEN_TAC THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `int_prime(&q)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_PRIME]; ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC INT_PRIME_DIVPOW THEN EXISTS_TAC `2 * p` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&256 * D = (a * b * c:int) pow (2 * p)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC INT_DIVIDES_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `q = 2` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`&q:int`; `&256:int`; `D:int`] INT_PRIME_DIVPROD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&256 * D = (a * b * c:int) pow (2 * p)` THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC INT_DIVIDES_RPOW THEN
    ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `~a ==> a \/ b ==> b`) THEN
  SUBST1_TAC(SYM(INT_REDUCE_CONV `(&2:int) pow 8`)) THEN
  ASM_MESON_TAC[FREY_PRIME_DIVIDES_POW2]);;

let FPA_C4_PRIME = prove
 (`!A B C:int q.
        coprime(A,B) /\ A + B = C /\ prime q /\ (&q:int) divides A * B * C
        ==> ~((&q:int) divides A pow 2 + A * B + B pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(&q:int) divides &1` MP_TAC THENL
   [MATCH_MP_TAC(INTEGER_RULE
     `!x y d:int. coprime(x,y) /\ d divides x /\ d divides y
                  ==> d divides &1`) THEN
    MAP_EVERY EXISTS_TAC
     [`(A pow 2 + A * B + B pow 2):int`; `A * B * C:int`] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `A + B:int = C` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[INT_COPRIME_RMUL] THEN
    UNDISCH_TAC `coprime(A:int,B)` THEN CONV_TAC INTEGER_RULE;
    SIMP_TAC[INT_DIVIDES_ONE_POS; INT_POS; INT_OF_NUM_EQ] THEN
    ASM_MESON_TAC[PRIME_1]]);;

let FREY_CURVE_INT_C4 = prove
 (`!a b c p A1 A2 A3 A4 A6 q.
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6) /\
        prime q /\ (&q:int) divides a * b * c
        ==> ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`] FREY_CURVE_INT) THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`] FPA_FREY_INT_COEFFS) THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`] FPA_PACKAGE_ODD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`(a:int) pow p`; `(b:int) pow p`; `A2:int`; `A4:int`]
    FPA_INT_INVARIANTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o el 3 o CONJUNCTS) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [frey_package]) THEN
  MATCH_MP_TAC FPA_C4_PRIME THEN EXISTS_TAC `(c:int) pow p` THEN
  ASM_REWRITE_TAC[INT_COPRIME_LPOW; INT_COPRIME_RPOW; GSYM INT_POW_MUL] THEN
  MATCH_MP_TAC INT_DIVIDES_RPOW THEN ASM_REWRITE_TAC[]);;

let FREY_CURVE_INT_SEMISTABLE = prove
 (`!a b c p A1 A2 A3 A4 A6.
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6)
        ==> !q. prime q /\
                (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
                ==> ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`;
                      `A2:int`; `A3:int`; `A4:int`; `A6:int`; `q:num`]
                FREY_CURVE_INT_C4) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`; `q:num`]
    FREY_CURVE_INT_DISC_DIVIDES) THEN
  ASM_REWRITE_TAC[]);;

let FREY_CURVE_INT_PSI2 = prove
 (`!a b c p A1 A2 A3 A4 A6 x.
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6)
        ==> &8 * (&4 * x pow 3 +
                  ec_b2(integer_ring,A1,A2,A3,A4,A6) * x pow 2 +
                  &2 * ec_b4(integer_ring,A1,A2,A3,A4,A6) * x +
                  ec_b6(integer_ring,A1,A2,A3,A4,A6)) =
            &2 * x * (&4 * x - a pow p) * (&4 * x + b pow p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FREY_CURVE_INT) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FPA_FREY_INT_COEFFS o CONJUNCT2) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THEN
  MP_TAC(SPECL [`(a:int) pow p`; `(b:int) pow p`; `A2:int`; `A4:int`]
    FPA_INT_INVARIANTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[el 0 (CONJUNCTS th); el 2 (CONJUNCTS th)] THEN
    MP_TAC(el 1 (CONJUNCTS th))) THEN
  SPEC_TAC(`ec_b4(integer_ring,&1,A2,&0,A4,&0)`,`w:int`) THEN
  GEN_TAC THEN CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* Valuations of the discriminant; no integral model is good at a            *)
(* prime dividing abc.                                                       *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Integral models over Q: c4 and Delta of real_of_int coefficients, and     *)
(* the index of an integer m D = x^k.                                        *)
(* ------------------------------------------------------------------------- *)

let FPB_EC_C4_INT = prove
 (`!A1 A2 A3 A4 A6:int.
        ec_c4(rational_field,real_of_int A1,real_of_int A2,real_of_int A3,
              real_of_int A4,real_of_int A6) =
        real_of_int(ec_c4(integer_ring,A1,A2,A3,A4,A6))`,
  REWRITE_TAC[ec_c4; ec_b2; ec_b4; RATIONAL_FIELD_CLAUSES;
              RATIONAL_FIELD_OPS; INTEGER_RING; INTEGER_RING_POW;
              INTEGER_RING_OF_NUM; ring_sub] THEN
  REWRITE_TAC[int_sub_th; int_add_th; int_mul_th; int_neg_th;
              int_of_num_th; int_pow_th] THEN
  REAL_ARITH_TAC);;

let FPB_INDEX_SCALED_POW = prove
 (`!q m D x:int k.
        prime q /\ ~(m = 0) /\ &m * D = x pow k /\ ~(D = &0)
        ==> index q m + index q (num_of_int(abs D)) =
            k * index q (num_of_int(abs x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `index q (m * num_of_int(abs D)) =
    index q (num_of_int(abs x) EXP k)`
  MP_TAC THENL
   [AP_TERM_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_MUL;
                GSYM INT_OF_NUM_POW] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `abs:int->int` o
      check (is_eq o concl)) THEN
    REWRITE_TAC[INT_ABS_MUL; INT_ABS_POW; INT_ABS_NUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INDEX_EXP] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC(GEN_ALL INDEX_MUL) THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
  SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
  ASM_REWRITE_TAC[INT_ABS_ZERO]);;

(* ------------------------------------------------------------------------- *)
(* Valuations of the discriminant of the integral Frey model.                *)
(* ------------------------------------------------------------------------- *)

let FPB_DISC_INDEX_SUM = prove
 (`!a b c p A1 A2 A3 A4 A6 q.
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6) /\ prime q
        ==> index q 256 +
            index q (num_of_int(abs(ec_disc(integer_ring,A1,A2,A3,A4,A6)))) =
            (2 * p) * index q (num_of_int(abs(a * b * c)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`] FREY_CURVE_INT_DISC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC FPB_INDEX_SCALED_POW THEN
  ASM_REWRITE_TAC[ARITH_EQ]);;

let FREY_CURVE_INT_DISC_INDEX = prove
 (`!a b c p A1 A2 A3 A4 A6 q.
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6) /\
        prime q /\ ~(q = 2)
        ==> index q (num_of_int(abs(ec_disc(integer_ring,A1,A2,A3,A4,A6)))) =
            2 * p * index q (num_of_int(abs(a * b * c)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`; `q:num`]
    FPB_DISC_INDEX_SUM) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `index q 256 = 0` SUBST1_TAC THENL
   [MATCH_MP_TAC INDEX_ZERO THEN
    SUBST1_TAC(ARITH_RULE `256 = 2 EXP 8`) THEN DISCH_TAC THEN
    MP_TAC(SPECL [`8`; `q:num`; `2`] PRIME_DIVEXP) THEN
    ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2];
    ARITH_TAC]);;

let FREY_CURVE_INT_DISC_INDEX_2 = prove
 (`!a b c p A1 A2 A3 A4 A6.
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6)
        ==> index 2 (num_of_int(abs(ec_disc(integer_ring,A1,A2,A3,A4,A6)))) +
            8 =
            2 * p * index 2 (num_of_int(abs(a * b * c)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`; `2`]
    FPB_DISC_INDEX_SUM) THEN
  ASM_REWRITE_TAC[PRIME_2] THEN
  SUBGOAL_THEN `index 2 256 = 8` SUBST1_TAC THENL
   [SUBST1_TAC(ARITH_RULE `256 = 2 EXP 8`) THEN
    SIMP_TAC[INDEX_EXP; PRIME_2; INDEX_REFL] THEN ARITH_TAC;
    ARITH_TAC]);;

let FREY_CURVE_INT_DISC_INDEX_P = prove
 (`!a b c p A1 A2 A3 A4 A6.
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6)
        ==> (!q. prime q /\ ~(q = 2)
                 ==> p divides
                     index q (num_of_int(abs(ec_disc(integer_ring,A1,A2,A3,
                                                     A4,A6))))) /\
            ~(p divides
              index 2
               (num_of_int(abs(ec_disc(integer_ring,A1,A2,A3,A4,A6)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                  `A3:int`; `A4:int`; `A6:int`; `q:num`]
      FREY_CURVE_INT_DISC_INDEX) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`]
    FREY_CURVE_INT_DISC_INDEX_2) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `prime p /\ 5 <= p` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[frey_package]; ALL_TAC] THEN
  SPEC_TAC(`index 2 (num_of_int(abs(a * b * c)))`,`v:num`) THEN
  SPEC_TAC(`index 2 (num_of_int(abs(ec_disc(integer_ring,A1,A2,A3,A4,A6))))`,
           `w:num`) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(ASSUME_TAC o SYM) THEN DISCH_TAC THEN
  SUBGOAL_THEN `p divides 2 EXP 3` MP_TAC THENL
   [MATCH_MP_TAC(NUMBER_RULE
     `!p w v. p divides w /\ w + 2 EXP 3 = 2 * p * v
              ==> p divides 2 EXP 3`) THEN
    MAP_EVERY EXISTS_TAC [`w:num`; `v:num`] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN MP_TAC(SPECL [`3`; `p:num`; `2`] PRIME_DIVEXP) THEN
    ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2] THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The rational discriminant at odd l: v_l(Delta) = 2p v_l(abc).             *)
(* ------------------------------------------------------------------------- *)

let FPB_RAT_PORD_DIV_NUM = prove
 (`!l n x. prime l /\ ~(l divides n) /\ rat_pint l x /\ ~(x = &0)
           ==> rat_pord l (x / &n) = rat_pord l x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  MP_TAC(SPECL [`l:num`; `&n:real`] RAT_PINT_INV) THEN
  ASM_SIMP_TAC[RAT_PINT_NUM; GSYM RAT_PMULT_1; KODPORD_NUM_UNIT] THEN
  STRIP_TAC THEN REWRITE_TAC[real_div] THEN
  ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
  MATCH_MP_TAC RAT_PORD_UNIT_MUL THEN
  ASM_SIMP_TAC[REAL_INV_INV; REAL_INV_EQ_0; RAT_PINT_NUM]);;

let FREY_CURVE_PEU_RAMIFIEE = prove
 (`!a b c p a1 a2 a3 a4 a6 l.
        frey_package (a,b,c,p) /\ frey_curve (a,b,c,p) = (a1,a2,a3,a4,a6) /\
        prime l /\ ~(l = 2)
        ==> p divides rat_pord l (ec_disc(rational_field,a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `a1:real`; `a2:real`;
                `a3:real`; `a4:real`; `a6:real`] FREY_CURVE_DISC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `~(real_of_int(a * b * c) = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq; INT_ENTIRE] THEN
    ASM_MESON_TAC[frey_package];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(l = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  MP_TAC(SPECL [`l:num`; `256`; `real_of_int(a * b * c) pow (2 * p)`]
    FPB_RAT_PORD_DIV_NUM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RAT_PINT_POW; RAT_PINT_INT; REAL_POW_NZ] THEN
    SUBST1_TAC(ARITH_RULE `256 = 2 EXP 8`) THEN DISCH_TAC THEN
    MP_TAC(SPECL [`8`; `l:num`; `2`] PRIME_DIVEXP) THEN
    ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RAT_PORD_POW; RAT_PINT_INT] THEN
  REWRITE_TAC[GSYM MULT_ASSOC] THEN MATCH_MP_TAC DIVIDES_LMUL THEN
  MATCH_MP_TAC DIVIDES_RMUL THEN REWRITE_TAC[DIVIDES_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The Frey integral model is l-minimal at every l dividing abc, so every    *)
(* integral model of the Frey curve is bad at l.                             *)
(* ------------------------------------------------------------------------- *)

let FREY_NO_GOOD_MODEL = prove
 (`!a b c p a1 a2 a3 a4 a6 A1 A2 A3 A4 A6 l.
        frey_package (a,b,c,p) /\ frey_curve (a,b,c,p) = (a1,a2,a3,a4,a6) /\
        ec_rational_model (a1,a2,a3,a4,a6)
         (real_of_int A1,real_of_int A2,real_of_int A3,real_of_int A4,
          real_of_int A6) /\
        prime l /\ (&l:int) divides a * b * c
        ==> (&l:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?B1 B2 B3 B4 B6:int.
                  frey_curve_int (a,b,c,p) = (B1,B2,B3,B4,B6)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[frey_curve_int; PAIR_EQ] THEN MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `B1:int`; `B2:int`;
                `B3:int`; `B4:int`; `B6:int`] FREY_CURVE_INT) THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  SUBGOAL_THEN `~(l = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_pminimal l (real_of_int B1,real_of_int B2,real_of_int B3,
                   real_of_int B4,real_of_int B6)`
  MP_TAC THENL
   [MATCH_MP_TAC EC_PMINIMAL_C4 THEN
    ASM_SIMP_TAC[RAT_PINT_INT; FPB_EC_C4_INT; RAT_PMULT_INT] THEN
    MATCH_MP_TAC FREY_CURVE_INT_C4 THEN
    MAP_EVERY EXISTS_TAC [`a:int`; `b:int`; `c:int`; `p:num`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ec_pminimal] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ec_rational_model] o
    check (can (term_match [] `ec_rational_model x y`) o concl)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:real`; `r:real`; `s:real`; `t:real`] THEN
  STRIP_TAC THEN
  DISCH_THEN(MP_TAC o SPECL
   [`u:real`; `r:real`; `s:real`; `t:real`; `real_of_int A1`;
    `real_of_int A2`; `real_of_int A3`; `real_of_int A4`;
    `real_of_int A6`]) THEN
  ASM_SIMP_TAC[RAT_PINT_INT] THEN DISCH_THEN(MP_TAC o SPEC `1`) THEN
  ASM_SIMP_TAC[QGF_DISC_INT; RAT_PMULT_INT] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `B1:int`; `B2:int`;
                `B3:int`; `B4:int`; `B6:int`; `l:num`]
    FREY_CURVE_INT_DISC_DIVIDES) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Reduction at good odd primes: 2-torsion, 4 divides the point              *)
(* count, and a_3 = 0.                                                       *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* FPC part 1. Generalities: powers of h = 1/2, the square of a point, the   *)
(* 2-torsion points of a general Weierstrass curve, and Lagrange for E[n].   *)
(* ------------------------------------------------------------------------- *)

let FPC_HALF_POW = prove
 (`!f h x:A.
        h IN ring_carrier f /\ x IN ring_carrier f /\
        ring_mul f (ring_of_num f 2) h = ring_1 f
        ==> ring_mul f (ring_pow f h 2) (ring_mul f (ring_of_num f 4) x) = x /\
            ring_mul f (ring_pow f h 4) (ring_mul f (ring_of_num f 16) x) = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN RING_TAC);;

let FPC_EC_GROUP_POW_2 = prove
 (`!f a1 a2 a3 a4 a6 p:(A#A)option.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> group_pow (ec_group(f,a1,a2,a3,a4,a6)) p 2 =
            ec_add(f,a1,a2,a3,a4,a6) p p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[num_CONV `2`; num_CONV `1`; group_pow] THEN
  ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 ec_add)]);;

let FPC_TORS2_NONE = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> NONE IN ec_tors(f,a1,a2,a3,a4,a6) 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ec_tors; IN_ELIM_THM; FPC_EC_GROUP_POW_2] THEN
  REWRITE_TAC[ec_curve; ec_add]);;

let FPC_TORS2_POINT = prove
 (`!f a1 a2 a3 a4 a6 x y:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        ring_add f (ring_mul f (ring_of_num f 2) y)
                   (ring_add f (ring_mul f a1 x) a3) = ring_0 f
        ==> SOME(x,y) IN ec_tors(f,a1,a2,a3,a4,a6) 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ec_tors; IN_ELIM_THM; FPC_EC_GROUP_POW_2] THEN
  REWRITE_TAC[EC_ADD_EQ_NONE] THEN
  UNDISCH_TAC `ec_curve(f,a1,a2,a3,a4,a6) (SOME(x:A,y))` THEN
  REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `ring_add f (ring_mul f (ring_of_num f 2) y)
               (ring_add f (ring_mul f a1 x) a3) = ring_0 (f:A ring)` THEN
  POP_ASSUM(K ALL_TAC) THEN RING_TAC);;

let FPC_TORS_CARD_DIVIDES = prove
 (`!f a1 a2 a3 a4 a6:A n.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> CARD(ec_tors(f,a1,a2,a3,a4,a6) n) divides
            CARD(ec_curve(f,a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(ec_curve(f:A ring,a1,a2,a3,a4,a6))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_CARD_FIBRES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_tors(f:A ring,a1,a2,a3,a4,a6) n`] LAGRANGE_THEOREM) THEN
  ASM_SIMP_TAC[EC_TORS_SUBGROUP; EC_GROUP_CURVE]);;

(* ------------------------------------------------------------------------- *)
(* FPC part 2. The curve (1,a2,0,a4,0) with 4 a2 = v - 1 - u and             *)
(* 16 a4 = -uv over a field of characteristic not 2: its discriminant is     *)
(* (uv(u+v))^2 / 256, and its 2-torsion is O, (0,0), (u/4,-u/8) and          *)
(* (-v/4,v/8); so E[2] has 4 points when u, v and u + v are nonzero.         *)
(* ------------------------------------------------------------------------- *)

let FPC_FREY_TORS2_POINTS = prove
 (`!f h u v a2 a4:A.
        field f /\
        h IN ring_carrier f /\ u IN ring_carrier f /\ v IN ring_carrier f /\
        ring_mul f (ring_of_num f 2) h = ring_1 f /\
        a2 = ring_mul f (ring_pow f h 2)
                        (ring_sub f (ring_sub f v (ring_1 f)) u) /\
        a4 = ring_mul f (ring_pow f h 4) (ring_neg f (ring_mul f u v))
        ==> ring_mul f (ring_of_num f 256)
                       (ec_disc(f,ring_1 f,a2,ring_0 f,a4,ring_0 f)) =
            ring_pow f (ring_mul f u (ring_mul f v (ring_add f u v))) 2 /\
            {NONE, SOME(ring_0 f,ring_0 f),
             SOME(ring_mul f u (ring_pow f h 2),
                  ring_neg f (ring_mul f u (ring_pow f h 3))),
             SOME(ring_neg f (ring_mul f v (ring_pow f h 2)),
                  ring_mul f v (ring_pow f h 3))}
            SUBSET ec_tors(f,ring_1 f,a2,ring_0 f,a4,ring_0 f) 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FPC_TORS2_NONE;
    MATCH_MP_TAC FPC_TORS2_POINT;
    MATCH_MP_TAC FPC_TORS2_POINT;
    MATCH_MP_TAC FPC_TORS2_POINT] THEN
  ASM_REWRITE_TAC[ec_curve] THEN REPEAT CONJ_TAC THEN
  (RING_CARRIER_TAC ORELSE RING_TAC));;

(* ------------------------------------------------------------------------- *)
(* FPC part 3. E[2] of the curve (1,a2,0,a4,0) over a field, with            *)
(* 4 a2 = v - 1 - u and 16 a4 = -uv, has 4 points when u, v, u + v <> 0.     *)
(* ------------------------------------------------------------------------- *)

let FPC_TWO_TORSION_FIELD = prove
 (`!(f:A ring) a2 a4 u v.
        field f /\ ~(ring_char f = 2) /\
        a2 IN ring_carrier f /\ a4 IN ring_carrier f /\
        u IN ring_carrier f /\ v IN ring_carrier f /\
        ring_mul f (ring_of_num f 4) a2 =
        ring_sub f (ring_sub f v (ring_1 f)) u /\
        ring_mul f (ring_of_num f 16) a4 = ring_neg f (ring_mul f u v) /\
        ~(u = ring_0 f) /\ ~(v = ring_0 f) /\ ~(ring_add f u v = ring_0 f)
        ==> ~(ec_disc(f,ring_1 f,a2,ring_0 f,a4,ring_0 f) = ring_0 f) /\
            CARD(ec_tors(f,ring_1 f,a2,ring_0 f,a4,ring_0 f) 2) = 4`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `f:A ring` FIELD_TWO_NZ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  ABBREV_TAC `h = ring_inv f (ring_of_num f 2):A` THEN
  SUBGOAL_THEN `(h:A) IN ring_carrier f /\
                ring_mul f (ring_of_num f 2) h = ring_1 f`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN ASM_SIMP_TAC[RING_INV; RING_OF_NUM; FIELD_MUL_RINV];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(h = ring_0 (f:A ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `ring_mul f (ring_of_num f 2) h = ring_1 (f:A ring)` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_OF_NUM] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `a2 = ring_mul f (ring_pow f h 2)
                    (ring_sub f (ring_sub f v (ring_1 f)) u) /\
    a4 = ring_mul f (ring_pow f h 4) (ring_neg f (ring_mul f u v)):A`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `h:A`; `a2:A`] FPC_HALF_POW) THEN
    MP_TAC(ISPECL [`f:A ring`; `h:A`; `a4:A`] FPC_HALF_POW) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `h:A`; `u:A`; `v:A`; `a2:A`; `a4:A`]
    FPC_FREY_TORS2_POINTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_var o lhs o concl))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_add f u v IN ring_carrier f /\
    ring_mul f v (ring_add f u v) IN ring_carrier f /\
    ring_mul f u (ring_mul f v (ring_add f u v)) IN ring_carrier f /\
    ring_pow f h 2 IN ring_carrier f /\
    ring_mul f u (ring_pow f h 2) IN ring_carrier f /\
    ring_mul f v (ring_pow f h 2) IN ring_carrier (f:A ring)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_pow f (ring_mul f u (ring_mul f v (ring_add f u v))) 2 =
      ring_0 (f:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; INTEGRAL_DOMAIN_MUL_EQ_0;
                 ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc(f,ring_1 f,a2,ring_0 f,a4,ring_0 f) = ring_0 (f:A ring))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(ring_pow f (ring_mul f u (ring_mul f v (ring_add f u v))) 2 =
        ring_0 (f:A ring))` THEN
    UNDISCH_TAC
     `ring_mul f (ring_of_num f 256)
                 (ec_disc(f,ring_1 f,a2,ring_0 f,a4,ring_0 f)) =
      ring_pow f (ring_mul f u (ring_mul f v (ring_add f u v))) 2:A` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_OF_NUM];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_1 f:A`; `a2:A`; `ring_0 f:A`; `a4:A`;
                 `ring_0 f:A`; `2`] EC_TORSION_CARD_LE) THEN
  ASM_REWRITE_TAC[RING_0; RING_1; ARITH_EQ; GSYM ec_tors] THEN
  CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
  MATCH_MP_TAC(ARITH_RULE `4 <= n /\ n <= 4 ==> n = 4`) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] CARD_SUBSET) o
    check (fun th -> is_binary "SUBSET" (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ARITH_RULE `m = 4 ==> m <= n ==> 4 <= n`) THEN
  SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
  SUBGOAL_THEN
   `~(ring_0 f = ring_mul f u (ring_pow f h 2)) /\
    ~(ring_0 f = ring_neg f (ring_mul f v (ring_pow f h 2))) /\
    ~(ring_mul f u (ring_pow f h 2) =
      ring_neg f (ring_mul f v (ring_pow f h 2):A))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0;
                   ARITH_EQ];
      ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN ASM_SIMP_TAC[RING_NEG_EQ_0] THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0;
                   ARITH_EQ];
      DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_mul f (ring_add f u v) (ring_pow f h 2) = ring_0 (f:A ring)`
      MP_TAC THENL
       [UNDISCH_TAC
         `ring_mul f u (ring_pow f h 2) =
          ring_neg f (ring_mul f v (ring_pow f h 2):A)` THEN
        UNDISCH_TAC `(h:A) IN ring_carrier f` THEN
        UNDISCH_TAC `(u:A) IN ring_carrier f` THEN
        UNDISCH_TAC `(v:A) IN ring_carrier f` THEN
        POP_ASSUM_LIST(K ALL_TAC) THEN RING_TAC;
        ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0;
                     ARITH_EQ]]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; option_DISTINCT; option_INJ;
                  PAIR_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* FPC part 4. The same for an integral model (1,A2,0,A4,0) with             *)
(* 4 A2 = W - 1 - U and 16 A4 = -UW, mapped into any field of                *)
(* characteristic p <> 2 not dividing U, W, U + W; then also 4 | #E.         *)
(* ------------------------------------------------------------------------- *)

let FPC_TWO_TORSION_INT = prove
 (`!(f:A ring) A1 A2 A3 A4 A6 U W:int.
        field f /\ ~(ring_char f = 2) /\
        A1 = &1 /\ A3 = &0 /\ A6 = &0 /\
        &4 * A2 = W - &1 - U /\ &16 * A4 = --(U * W) /\
        ~((&(ring_char f):int) divides U) /\
        ~((&(ring_char f):int) divides W) /\
        ~((&(ring_char f):int) divides (U + W))
        ==> ~(ec_disc(f,ring_of_int f A1,ring_of_int f A2,ring_of_int f A3,
                      ring_of_int f A4,ring_of_int f A6) = ring_0 f) /\
            CARD(ec_tors(f,ring_of_int f A1,ring_of_int f A2,
                         ring_of_int f A3,ring_of_int f A4,
                         ring_of_int f A6) 2) = 4 /\
            (FINITE(ring_carrier f)
             ==> 4 divides
                 CARD(ec_curve(f,ring_of_int f A1,ring_of_int f A2,
                               ring_of_int f A3,ring_of_int f A4,
                               ring_of_int f A6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[RING_OF_INT_1; RING_OF_INT_0] THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_of_int f A2:A`; `ring_of_int f A4:A`;
                 `ring_of_int f U:A`; `ring_of_int f W:A`]
    FPC_TWO_TORSION_FIELD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INT] THEN
    REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; GSYM RING_OF_INT_1;
                GSYM RING_OF_INT_MUL; GSYM RING_OF_INT_SUB;
                GSYM RING_OF_INT_NEG; GSYM RING_OF_INT_ADD] THEN
    ASM_REWRITE_TAC[RING_OF_INT_EQ_0];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_1 f:A`; `ring_of_int f A2:A`;
                 `ring_0 f:A`; `ring_of_int f A4:A`; `ring_0 f:A`; `2`]
    FPC_TORS_CARD_DIVIDES) THEN
  ASM_REWRITE_TAC[RING_1; RING_0; RING_OF_INT]);;

(* ------------------------------------------------------------------------- *)
(* FPC part 5. Two arithmetic facts: a prime not dividing xyz divides none   *)
(* of x^n, y^n, z^n; and t = 4 - N with 4 | N and t^2 <= 12 forces t = 0.    *)
(* ------------------------------------------------------------------------- *)

let FPC_PRIME_POW_NOT_DIVIDES = prove
 (`!q:num x:int y:int z:int n:num.
        prime q /\ ~((&q:int) divides x * y * z)
        ==> ~((&q:int) divides x pow n) /\ ~((&q:int) divides y pow n) /\
            ~((&q:int) divides z pow n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((&q:int) divides x) /\ ~((&q:int) divides y) /\
                ~((&q:int) divides z)` MP_TAC THENL
   [UNDISCH_TAC `~((&q:int) divides x * y * z)` THEN
    ASM_SIMP_TAC[PRIME_INT_DIVPROD_EQ; DE_MORGAN_THM];
    ASM_MESON_TAC[INT_PRIME_DIVPOW; INT_PRIME]]);;

let FPC_TRACE_ZERO_ARITH = prove
 (`!N. 4 divides N /\ (&3 + &1 - &N:int) pow 2 <= &4 * &3
       ==> &3 + &1 - &N:int = &0`,
  GEN_TAC THEN REWRITE_TAC[num_divides; int_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `k:int`) MP_TAC) THEN
  SUBGOAL_THEN `(&4:int) divides (&3 + &1 - &N)` MP_TAC THENL
   [REWRITE_TAC[int_divides] THEN EXISTS_TAC `&1 - k:int` THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN
  REWRITE_TAC[INT_LE_SQUARE_ABS] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* FPC part 6. The Frey curve: E~[2], 4 | #E~(F_q) and a_3 = 0.              *)
(* ------------------------------------------------------------------------- *)

let FPC_FREY_GOOD = prove
 (`!a b c p A1 A2 A3 A4 A6 q.
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6) /\
        prime q /\ ~(q = 2) /\
        ~((&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6))
        ==> ~(ec_disc(integer_mod_ring q,A1 rem &q,A2 rem &q,A3 rem &q,
                      A4 rem &q,A6 rem &q) = ring_0 (integer_mod_ring q)) /\
            CARD(ec_tors (integer_mod_ring q,A1 rem &q,A2 rem &q,A3 rem &q,
                          A4 rem &q,A6 rem &q) 2) = 4 /\
            4 divides CARD(ec_curve(integer_mod_ring q,A1 rem &q,A2 rem &q,
                                    A3 rem &q,A4 rem &q,A6 rem &q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`; `q:num`]
    FREY_CURVE_INT_DISC_DIVIDES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`] FREY_CURVE_INT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(A1:int) = &1 /\ (A3:int) = &0 /\ (A6:int) = &0`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6)` THEN
    REWRITE_TAC[frey_curve_int; PAIR_EQ] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `frey_package (a,b,c,p)` THEN
  REWRITE_TAC[frey_package] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `a:int`; `b:int`; `c:int`; `p:num`]
    FPC_PRIME_POW_NOT_DIVIDES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_mod_ring q`; `A1:int`; `A2:int`; `A3:int`;
                 `A4:int`; `A6:int`; `(a:int) pow p`; `(b:int) pow p`]
    FPC_TWO_TORSION_INT) THEN
  REWRITE_TAC[INTEGER_MOD_RING_CHAR; INTEGER_MOD_RING_OF_INT;
              FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC `q:num` PRIME_IMP_NZ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[]);;

let FREY_TWO_TORSION_REDUCTION = prove
 (`!a b c p A1 A2 A3 A4 A6 q.
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6) /\
        prime q /\ ~(q = 2) /\
        ~((&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6))
        ==> CARD(ec_tors (integer_mod_ring q,A1 rem &q,A2 rem &q,A3 rem &q,
                         A4 rem &q,A6 rem &q) 2) = 4 /\
            4 divides CARD(ec_curve(integer_mod_ring q,A1 rem &q,A2 rem &q,
                                    A3 rem &q,A4 rem &q,A6 rem &q))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FPC_FREY_GOOD) THEN SIMP_TAC[]);;

let FREY_TRACE_THREE = prove
 (`!a b c p A1 A2 A3 A4 A6.
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6) /\
        ~((&3:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6))
        ==> ec_trace(integer_mod_ring 3,A1 rem &3,A2 rem &3,A3 rem &3,
                     A4 rem &3,A6 rem &3) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`; `3`] FPC_FREY_GOOD) THEN
  ASM_REWRITE_TAC[PRIME_3; ARITH_EQ] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_mod_ring 3`; `(A1:int) rem &3`; `(A2:int) rem &3`;
                 `(A3:int) rem &3`; `(A4:int) rem &3`; `(A6:int) rem &3`]
    EC_TRACE_HASSE) THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING; PRIME_3;
                  ARITH_EQ; INTEGER_MOD_RING_CARRIER_REM] THEN
  SIMP_TAC[CARD_INTEGER_MOD_RING; ARITH_EQ; ec_trace] THEN
  DISCH_TAC THEN MATCH_MP_TAC FPC_TRACE_ZERO_ARITH THEN
  ASM_REWRITE_TAC[]);;

let FREY_TRACE_THREE_MODEL = prove
 (`!a b c p a1 a2 a3 a4 a6 A1 A2 A3 A4 A6.
        frey_package (a,b,c,p) /\ frey_curve (a,b,c,p) = (a1,a2,a3,a4,a6) /\
        ec_rational_model (a1,a2,a3,a4,a6)
         (real_of_int A1,real_of_int A2,real_of_int A3,real_of_int A4,
          real_of_int A6) /\
        ~((&3:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6))
        ==> ec_trace(integer_mod_ring 3,A1 rem &3,A2 rem &3,A3 rem &3,
                     A4 rem &3,A6 rem &3) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `a1:real`; `a2:real`;
                `a3:real`; `a4:real`; `a6:real`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`; `3`] FREY_NO_GOOD_MODEL) THEN
  ASM_REWRITE_TAC[PRIME_3] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?B1 B2 B3 B4 B6:int.
                  frey_curve_int (a,b,c,p) = (B1,B2,B3,B4,B6)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`&1:int`; `((b:int) pow p - &1 - a pow p) div &4`; `&0:int`;
      `--((a:int) pow p * b pow p) div &16`; `&0:int`] THEN
    REWRITE_TAC[frey_curve_int];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `B1:int`; `B2:int`;
                `B3:int`; `B4:int`; `B6:int`; `3`]
    FREY_CURVE_INT_DISC_DIVIDES) THEN
  ASM_REWRITE_TAC[PRIME_3] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `B1:int`; `B2:int`;
                `B3:int`; `B4:int`; `B6:int`] FREY_TRACE_THREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `B1:int`; `B2:int`;
                `B3:int`; `B4:int`; `B6:int`] FREY_CURVE_INT) THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  MP_TAC(SPECL [`B1:int`; `B2:int`; `B3:int`; `B4:int`; `B6:int`;
                `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `3`]
    EC_TRACE_INTEGRAL_MODEL_INVARIANT) THEN
  ASM_REWRITE_TAC[PRIME_3]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_freypkg_iface;;
type_invention_error := ellport_freypkg_tie;;
