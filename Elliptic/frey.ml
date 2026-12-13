(* ========================================================================= *)
(* Reduction types and the Frey curve.                                       *)
(* * Over any field, moving a singular point (x0,y0) of a Weierstrass        *)
(*   cubic to the origin gives y^2 + a1 xy = x^3 + (a2 + 3 x0) x^2, whose    *)
(*   tangent cone has discriminant b2 + 12 x0, and c4 = (b2 + 12 x0)^2. So   *)
(*   the singularity is a node exactly when c4 <> 0.                         *)
(* * For a p-integral model over Q, ec_good_reduction (p does not divide     *)
(*   Delta) gives a nonsingular reduction, and ec_multiplicative_reduction   *)
(*   (p | Delta, p does not divide c4) a singular reduction whose singular   *)
(*   points are all nodes.                                                   *)
(* * FREY_SEMISTABLE: if a^p + b^p = c^p with p >= 5 prime, abc <> 0 and     *)
(*   gcd(a,b) = 1, then after normalizing signs and order to A = -1 mod 4    *)
(*   and 32 | B, the Frey curve y^2 = x(x - A)(x + B) has an integral model  *)
(*   (via (u,r,s,t) = (2,0,1,0)) with Delta = (abc)^(2p) / 2^8 and           *)
(*   c4 = A^2 + AB + B^2 coprime to Delta. Its reduction is multiplicative   *)
(*   at the primes dividing abc and good at all others: the curve is         *)
(*   semistable with bad primes those dividing abc.                          *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/edsval.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_frey_iface = !the_interface;;
let ellport_frey_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Singular points over any field: the translation to the origin and the     *)
(* formula c4 = (b2 + 12 x0)^2.                                              *)
(* ------------------------------------------------------------------------- *)

let EC_SINGULAR_C4 = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
        ==> ec_c4(f,a1,a2,a3,a4,a6) =
            ring_pow f (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                                   (ring_mul f (ring_of_num f 12) x0)) 2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_points] THEN
  REWRITE_TAC[TAUT `p /\ ~(p /\ ~q) <=> p /\ q`] THEN
  REWRITE_TAC[ec_curve; ec_c4; ec_b2; ec_b4] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

let EC_SINGULAR_TRANSLATE = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
        ==> ec_cov(f,a1,a2,a3,a4,a6) (ring_1 f,x0,ring_0 f,y0) =
            (f,a1,ring_add f a2 (ring_mul f (ring_of_num f 3) x0),
             ring_0 f,ring_0 f,ring_0 f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_points] THEN
  REWRITE_TAC[TAUT `p /\ ~(p /\ ~q) <=> p /\ q`] THEN
  REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN
  REWRITE_TAC[ec_cov; ring_div; RING_POW_ONE; RING_INV_1; PAIR_EQ] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Reduction types for p-integral models over Q. Reduction commutes with     *)
(* c4; when p does not divide c4, every singular point of the reduction      *)
(* is a node.                                                                *)
(* ------------------------------------------------------------------------- *)

let EC_REDUCE_C4 = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\ rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6
        ==> rat_pint p (ec_c4(rational_field,a1,a2,a3,a4,a6)) /\
            ec_c4(integer_mod_ring p,rat_reduce p a1,rat_reduce p a2,
                  rat_reduce p a3,rat_reduce p a4,rat_reduce p a6) =
            rat_reduce p (ec_c4(rational_field,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ec_c4; ec_b2; ec_b4; RATIONAL_FIELD_CLAUSES;
              RATIONAL_FIELD_OPS] THEN
  W(fun (asl,w) ->
    MP_TAC(RAT_REDUCE_RULE (ASSUME `prime p`)
     (map ASSUME [`rat_pint p a1`; `rat_pint p a2`; `rat_pint p a3`;
                  `rat_pint p a4`; `rat_pint p a6`]) (rand(lhand w)))) THEN
  SIMP_TAC[]);;

let EC_REDUCE_NODE = prove
 (`!p a1 a2 a3 a4 a6 x0 y0.
        prime p /\ rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        ~rat_pmult p 1 (ec_c4(rational_field,a1,a2,a3,a4,a6)) /\
        ec_curve(integer_mod_ring p,rat_reduce p a1,rat_reduce p a2,
                 rat_reduce p a3,rat_reduce p a4,rat_reduce p a6)
                (SOME(x0,y0)) /\
        ~ec_points(integer_mod_ring p,rat_reduce p a1,rat_reduce p a2,
                   rat_reduce p a3,rat_reduce p a4,rat_reduce p a6)
                  (SOME(x0,y0))
        ==> ~(ring_add (integer_mod_ring p)
               (ec_b2(integer_mod_ring p,rat_reduce p a1,rat_reduce p a2,
                      rat_reduce p a3,rat_reduce p a4,rat_reduce p a6))
               (ring_mul (integer_mod_ring p)
                  (ring_of_num (integer_mod_ring p) 12) x0) =
              ring_0 (integer_mod_ring p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `rat_reduce p a1`; `rat_reduce p a2`;
                 `rat_reduce p a3`; `rat_reduce p a4`; `rat_reduce p a6`;
                 `x0:int`; `y0:int`] EC_SINGULAR_C4) THEN
  ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; RAT_REDUCE_IN_CARRIER] THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] EC_REDUCE_C4) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `~rat_pmult p 1 (ec_c4(rational_field,a1,a2,a3,a4,a6))` THEN
  REWRITE_TAC[] THEN
  MP_TAC(SPECL [`p:num`; `ec_c4(rational_field,a1,a2,a3,a4,a6)`]
    RAT_REDUCE_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_comb(rhs(concl th)) &&
    fst(strip_comb(rhs(concl th))) = `rat_reduce`)) THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[RING_POW_ZERO; ARITH_EQ; INTEGER_MOD_RING_ZERO]);;

let ec_good_reduction = new_definition
 `ec_good_reduction p (a1,a2,a3,a4,a6) <=>
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        ~rat_pmult p 1 (ec_disc(rational_field,a1,a2,a3,a4,a6))`;;

let ec_multiplicative_reduction = new_definition
 `ec_multiplicative_reduction p (a1,a2,a3,a4,a6) <=>
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        rat_pmult p 1 (ec_disc(rational_field,a1,a2,a3,a4,a6)) /\
        ~rat_pmult p 1 (ec_c4(rational_field,a1,a2,a3,a4,a6))`;;

let EC_GOOD_REDUCTION = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\ ec_good_reduction p (a1,a2,a3,a4,a6)
        ==> ~(ec_disc(integer_mod_ring p,rat_reduce p a1,rat_reduce p a2,
                      rat_reduce p a3,rat_reduce p a4,rat_reduce p a6) =
              ring_0(integer_mod_ring p))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_good_reduction] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] EC_REDUCE_DISC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~rat_pmult p 1 (ec_disc(rational_field,a1,a2,a3,a4,a6))` THEN
  MP_TAC(SPECL [`p:num`; `ec_disc(rational_field,a1,a2,a3,a4,a6)`]
    RAT_REDUCE_EQ_0) THEN
  ASM_REWRITE_TAC[INTEGER_MOD_RING_ZERO] THEN MESON_TAC[]);;

let EC_MULTIPLICATIVE_REDUCTION = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\ ec_multiplicative_reduction p (a1,a2,a3,a4,a6)
        ==> ec_disc(integer_mod_ring p,rat_reduce p a1,rat_reduce p a2,
                    rat_reduce p a3,rat_reduce p a4,rat_reduce p a6) =
            ring_0(integer_mod_ring p) /\
            !x0 y0.
              ec_curve(integer_mod_ring p,rat_reduce p a1,rat_reduce p a2,
                       rat_reduce p a3,rat_reduce p a4,rat_reduce p a6)
                      (SOME(x0,y0)) /\
              ~ec_points(integer_mod_ring p,rat_reduce p a1,rat_reduce p a2,
                         rat_reduce p a3,rat_reduce p a4,rat_reduce p a6)
                        (SOME(x0,y0))
              ==> ~(ring_add (integer_mod_ring p)
                     (ec_b2(integer_mod_ring p,rat_reduce p a1,rat_reduce p a2,
                            rat_reduce p a3,rat_reduce p a4,rat_reduce p a6))
                     (ring_mul (integer_mod_ring p)
                        (ring_of_num (integer_mod_ring p) 12) x0) =
                    ring_0 (integer_mod_ring p))`,
  REWRITE_TAC[ec_multiplicative_reduction] THEN REPEAT STRIP_TAC THENL
   [MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                  `a6:real`] EC_REDUCE_DISC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RAT_REDUCE_EQ_0; INTEGER_MOD_RING_ZERO];
    MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                  `a6:real`; `x0:int`; `y0:int`] EC_REDUCE_NODE) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Integer helpers: parity, odd numbers mod 4, and prime divisors of the     *)
(* Frey discriminant.                                                        *)
(* ------------------------------------------------------------------------- *)

let INT_ODD_MOD4 = prove
 (`!x:int. ~((&2:int) divides x)
           ==> (x == --(&1)) (mod &4) \/ (--x == --(&1)) (mod &4)`,
  GEN_TAC THEN REWRITE_TAC[int_congruent] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`x:int`; `&4:int`] INT_DIVISION) THEN
  REWRITE_TAC[INT_ARITH `~(&4:int = &0)`; INT_ABS_NUM] THEN
  ABBREV_TAC `q = x div &4` THEN ABBREV_TAC `r = x rem &4` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `r:int = &0 \/ r = &1 \/ r = &2 \/ r = &3` MP_TAC THENL
   [UNDISCH_TAC `&0:int <= r` THEN UNDISCH_TAC `r:int < &4` THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THENL
   [UNDISCH_TAC `~((&2:int) divides x)` THEN REWRITE_TAC[int_divides] THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    EXISTS_TAC `&2 * q:int` THEN ASM_INT_ARITH_TAC;
    DISJ2_TAC THEN EXISTS_TAC `--q:int` THEN ASM_INT_ARITH_TAC;
    UNDISCH_TAC `~((&2:int) divides x)` THEN REWRITE_TAC[int_divides] THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    EXISTS_TAC `&2 * q + &1:int` THEN ASM_INT_ARITH_TAC;
    DISJ1_TAC THEN EXISTS_TAC `q + &1:int` THEN ASM_INT_ARITH_TAC]);;

let INT_COPRIME_TWO_DIVIDES = prove
 (`!a b:int. coprime(a,b) /\ (&2:int) divides b ==> ~((&2:int) divides a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(&2:int) divides &1` MP_TAC THENL
   [MATCH_MP_TAC(INTEGER_RULE
     `!a b d:int. coprime(a,b) /\ d divides a /\ d divides b
                  ==> d divides &1`) THEN
    MAP_EVERY EXISTS_TAC [`a:int`; `b:int`] THEN ASM_REWRITE_TAC[];
    SIMP_TAC[INT_DIVIDES_ONE_POS; INT_POS] THEN INT_ARITH_TAC]);;

let INT_ODD_ADD = prove
 (`!x y:int. ~((&2:int) divides x) /\ ~((&2:int) divides y)
             ==> (&2:int) divides (x + y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP INT_ODD_MOD4)
                             (MP_TAC o MATCH_MP INT_ODD_MOD4)) THEN
  REWRITE_TAC[int_congruent; int_divides] THEN
  DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_TAC `d:int`)) THEN
  DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_TAC `e:int`)) THENL
   [EXISTS_TAC `&2 * e + &2 * d - &1:int`;
    EXISTS_TAC `&2 * d - &2 * e:int`;
    EXISTS_TAC `&2 * e - &2 * d:int`;
    EXISTS_TAC `&1 - &2 * d - &2 * e:int`] THEN
  ASM_INT_ARITH_TAC);;

let INT_EVEN_POW_32 = prove
 (`!x:int p. (&2:int) divides x /\ 5 <= p ==> (&32:int) divides x pow p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `y:int` SUBST1_TAC) MP_TAC) THEN
  SIMP_TAC[LE_EXISTS; LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `k:num` THEN
  DISCH_THEN(K ALL_TAC) THEN
  EXISTS_TAC `(&2:int) pow k * y pow (5 + k)` THEN
  REWRITE_TAC[INT_POW_MUL; INT_POW_ADD] THEN CONV_TAC INT_RING);;

let FREY_PRIME_DIVIDES_POW2 = prove
 (`!l k. prime l /\ (&l:int) divides &2 pow k ==> l = 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:num`; `&l:int`; `&2:int`] INT_PRIME_DIVPOW) THEN
  ASM_REWRITE_TAC[INT_PRIME; GSYM num_divides] THEN
  ASM_MESON_TAC[DIVIDES_PRIME_PRIME; PRIME_2]);;

let FREY_PRIME_DIVISORS = prove
 (`!l A b C. prime l
       ==> ((&l:int) divides &4 * (A * b * C) pow 2 <=>
            (&l:int) divides A * (&32 * b) * C)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `int_prime(&l)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_PRIME]; ALL_TAC] THEN
  ASM_CASES_TAC `l = 2` THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `a /\ b ==> (a <=> b)`) THEN
    CONJ_TAC THEN REWRITE_TAC[int_divides] THENL
     [EXISTS_TAC `(&2 * (A * b * C) pow 2):int`;
      EXISTS_TAC `(&16 * A * b * C):int`] THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((&l:int) divides &4) /\ ~((&l:int) divides &32)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INT_ARITH `&4:int = &2 pow 2 /\ &32:int = &2 pow 5`] THEN
    ASM_MESON_TAC[FREY_PRIME_DIVIDES_POW2];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INT_PRIME_DIVPROD_EQ] THEN
  SUBGOAL_THEN
   `(&l:int) divides (A * b * C) pow 2 <=> (&l:int) divides A * b * C`
  SUBST1_TAC THENL
   [EQ_TAC THENL
     [ASM_MESON_TAC[INT_PRIME_DIVPOW];
      SIMP_TAC[INT_POW_2; INT_DIVIDES_RMUL]];
    ASM_SIMP_TAC[INT_PRIME_DIVPROD_EQ] THEN CONV_TAC TAUT]);;

(* ------------------------------------------------------------------------- *)
(* The Frey model of y^2 = x(x - A)(x + B), for A = -1 mod 4, 32 | B and     *)
(* gcd(A,B) = 1, and the normalization of a solution of A + B = C.           *)
(* ------------------------------------------------------------------------- *)

let FREY_CURVE = prove
 (`!A B:int.
        (A == --(&1)) (mod &4) /\ (&32:int) divides B /\ coprime(A,B) /\
        ~(A * B * (A + B) = &0)
        ==> ?a2 a4 D:int.
              ec_cov(rational_field,&0,real_of_int(B - A),&0,
                     real_of_int(--(A * B)),&0) (&2,&0,&1,&0) =
              (rational_field,&1,real_of_int a2,&0,real_of_int a4,&0) /\
              &256 * D = (A * B * (A + B)) pow 2 /\
              ec_disc(rational_field,&1,real_of_int a2,&0,real_of_int a4,&0) =
              real_of_int D /\
              ec_c4(rational_field,&1,real_of_int a2,&0,real_of_int a4,&0) =
              real_of_int(A pow 2 + A * B + B pow 2) /\
              coprime(A pow 2 + A * B + B pow 2,D) /\
              (!l. prime l
                   ==> ((&l:int) divides D <=>
                        (&l:int) divides A * B * (A + B)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `j:int` o GEN_REWRITE_RULE I [int_congruent]) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `b:int` o GEN_REWRITE_RULE I [int_divides]) THEN
  MAP_EVERY EXISTS_TAC
   [`(&8 * b - j):int`; `(--(&2 * A * b)):int`;
    `(&4 * (A * b * (A + B)) pow 2):int`] THEN
  SUBGOAL_THEN `(A:int) = &4 * j - &1` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `(A:int) - --(&1) = &4 * j` THEN INT_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `B:int`)) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ec_cov; PAIR_EQ] THEN
    SIMP_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS; RATIONAL_CLOSED] THEN
    REWRITE_TAC[int_sub_th; int_add_th; int_mul_th; int_neg_th;
                int_of_num_th; int_pow_th] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  CONJ_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8;
                RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
    REWRITE_TAC[int_sub_th; int_add_th; int_mul_th; int_neg_th;
                int_of_num_th; int_pow_th] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ec_c4; ec_b2; ec_b4;
                RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
    REWRITE_TAC[int_sub_th; int_add_th; int_mul_th; int_neg_th;
                int_of_num_th; int_pow_th] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[INT_COPRIME_RMUL; INT_COPRIME_RPOW; ARITH_EQ] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[int_coprime] THEN
      MAP_EVERY EXISTS_TAC
       [`(&1 - &4 * (&4 * j pow 2 - &2 * j + &32 * j * b - &8 * b +
                     &256 * b pow 2)):int`;
        `(&4 * (&4 * j pow 2 - &2 * j + &32 * j * b - &8 * b +
                &256 * b pow 2) pow 2):int`] THEN
      CONV_TAC INT_RING;
      MP_TAC(ISPECL [`&4 * j - &1:int`; `&32 * b:int`]
       (INTEGER_RULE `!A B:int. coprime(A,B)
                        ==> coprime(A pow 2 + A * B + B pow 2,A)`)) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`&4 * j - &1:int`; `&32 * b:int`; `b:int`]
       (INTEGER_RULE `!A B b:int. coprime(A,B) /\ B = &32 * b
                        ==> coprime(A pow 2 + A * B + B pow 2,b)`)) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`&4 * j - &1:int`; `&32 * b:int`]
       (INTEGER_RULE `!A B:int. coprime(A,B)
                        ==> coprime(A pow 2 + A * B + B pow 2,A + B)`)) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SIMP_TAC[FREY_PRIME_DIVISORS]);;

let FREY_NORMALIZE = prove
 (`!A B C:int.
        A + B = C /\ coprime(A,B) /\ ~(A * B * C = &0) /\
        ((&32:int) divides A \/ (&32:int) divides B \/ (&32:int) divides C)
        ==> ?A' B'. (A' == --(&1)) (mod &4) /\ (&32:int) divides B' /\
                    coprime(A',B') /\ ~(A' * B' * (A' + B') = &0) /\
                    (A' * B' * (A' + B') = A * B * C \/
                     A' * B' * (A' + B') = --(A * B * C))`,
  SUBGOAL_THEN
   `!X Y:int. (&32:int) divides Y /\ coprime(X,Y) /\ ~(X * Y * (X + Y) = &0)
              ==> ?A' B'. (A' == --(&1)) (mod &4) /\ (&32:int) divides B' /\
                          coprime(A',B') /\ ~(A' * B' * (A' + B') = &0) /\
                          (A' * B' * (A' + B') = X * Y * (X + Y) \/
                           A' * B' * (A' + B') = --(X * Y * (X + Y)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `X:int` INT_ODD_MOD4) THEN ANTS_TAC THENL
     [MATCH_MP_TAC INT_COPRIME_TWO_DIVIDES THEN EXISTS_TAC `Y:int` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(&32:int) divides Y` THEN REWRITE_TAC[int_divides] THEN
      DISCH_THEN(X_CHOOSE_THEN `k:int` SUBST1_TAC) THEN
      EXISTS_TAC `&16 * k:int` THEN INT_ARITH_TAC;
      STRIP_TAC THENL
       [MAP_EVERY EXISTS_TAC [`X:int`; `Y:int`] THEN ASM_REWRITE_TAC[];
        MAP_EVERY EXISTS_TAC [`--X:int`; `--Y:int`] THEN
        ASM_REWRITE_TAC[INT_DIVIDES_RNEG] THEN
        REPEAT CONJ_TAC THENL
         [UNDISCH_TAC `coprime(X:int,Y)` THEN CONV_TAC INTEGER_RULE;
          UNDISCH_TAC `~(X * Y * (X + Y):int = &0)` THEN
          REWRITE_TAC[CONTRAPOS_THM] THEN CONV_TAC INT_RING;
          DISJ2_TAC THEN CONV_TAC INT_RING]]];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`B:int`; `A:int`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [UNDISCH_TAC `coprime(A:int,B)` THEN CONV_TAC INTEGER_RULE;
        UNDISCH_TAC `~(A * B * C:int = &0)` THEN
        UNDISCH_TAC `A + B:int = C` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        REWRITE_TAC[CONTRAPOS_THM] THEN CONV_TAC INT_RING];
      MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
      MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
      UNDISCH_TAC `A + B:int = C` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC(TAUT `(p <=> q)
        ==> a /\ b /\ c /\ d /\ p ==> a /\ b /\ c /\ d /\ q`) THEN
      REWRITE_TAC[INT_ARITH `B * A * (B + A):int = A * B * (A + B)`]];
    FIRST_X_ASSUM(MP_TAC o SPECL [`A:int`; `B:int`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      UNDISCH_TAC `A + B:int = C` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[]] THEN
    ASM_MESON_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL [`A:int`; `--C:int`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[INT_DIVIDES_RNEG] THEN CONJ_TAC THENL
       [UNDISCH_TAC `coprime(A:int,B)` THEN
        UNDISCH_TAC `A + B:int = C` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        CONV_TAC INTEGER_RULE;
        UNDISCH_TAC `~(A * B * C:int = &0)` THEN
        UNDISCH_TAC `A + B:int = C` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        REWRITE_TAC[CONTRAPOS_THM] THEN CONV_TAC INT_RING];
      MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
      MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
      UNDISCH_TAC `A + B:int = C` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC(TAUT `(p <=> q)
        ==> a /\ b /\ c /\ d /\ p ==> a /\ b /\ c /\ d /\ q`) THEN
      REWRITE_TAC[INT_ARITH
       `A * --(A + B) * (A + --(A + B)):int = A * B * (A + B)`]]]);;

(* ------------------------------------------------------------------------- *)
(* The Frey curve of a solution of a^p + b^p = c^p, and its                  *)
(* semistability.                                                            *)
(* ------------------------------------------------------------------------- *)

let FREY_FERMAT = prove
 (`!p a b c:int.
        prime p /\ 5 <= p /\ a pow p + b pow p = c pow p /\
        ~(a * b * c = &0) /\ coprime(a,b)
        ==> ?A B a2 a4 D:int.
              (A == --(&1)) (mod &4) /\ (&32:int) divides B /\ coprime(A,B) /\
              (A * B * (A + B)) pow 2 = (a * b * c) pow (2 * p) /\
              ec_cov(rational_field,&0,real_of_int(B - A),&0,
                     real_of_int(--(A * B)),&0) (&2,&0,&1,&0) =
              (rational_field,&1,real_of_int a2,&0,real_of_int a4,&0) /\
              &256 * D = (a * b * c) pow (2 * p) /\
              ec_disc(rational_field,&1,real_of_int a2,&0,real_of_int a4,&0) =
              real_of_int D /\
              ec_c4(rational_field,&1,real_of_int a2,&0,real_of_int a4,&0) =
              real_of_int(A pow 2 + A * B + B pow 2) /\
              coprime(A pow 2 + A * B + B pow 2,D) /\
              (!l. prime l
                   ==> ((&l:int) divides D <=> (&l:int) divides a * b * c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ int_prime(&2)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[INT_PRIME; PRIME_2]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`(a:int) pow p`; `(b:int) pow p`; `(c:int) pow p`]
    FREY_NORMALIZE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INT_COPRIME_LPOW; INT_COPRIME_RPOW] THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM INT_POW_MUL; INT_POW_EQ_0] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `(&2:int) divides a` THENL
     [DISJ1_TAC THEN MATCH_MP_TAC INT_EVEN_POW_32 THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `(&2:int) divides b` THENL
     [DISJ2_TAC THEN DISJ1_TAC THEN MATCH_MP_TAC INT_EVEN_POW_32 THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISJ2_TAC THEN DISJ2_TAC THEN MATCH_MP_TAC INT_EVEN_POW_32 THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INT_PRIME_DIVPOW THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    MATCH_MP_TAC INT_ODD_ADD THEN
    ASM_MESON_TAC[INT_PRIME_DIVPOW];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:int` (X_CHOOSE_THEN `B:int`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
  MP_TAC(SPECL [`A:int`; `B:int`] FREY_CURVE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a2:int` (X_CHOOSE_THEN `a4:int`
    (X_CHOOSE_THEN `D:int` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`A:int`; `B:int`; `a2:int`; `a4:int`; `D:int`] THEN
  SUBGOAL_THEN `(A * B * (A + B)) pow 2 = (a * b * c:int) pow (2 * p)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (is_disj o concl)) THEN
    REWRITE_TAC[INT_POW_NEG; ARITH] THEN
    REWRITE_TAC[GSYM INT_POW_MUL; INT_POW_POW] THEN REWRITE_TAC[MULT_SYM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `l:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `prime l`)]) o
    check (fun th -> is_forall(concl th))) THEN
  SUBGOAL_THEN `int_prime(&l)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_PRIME]; ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (is_disj o concl)) THEN
  REWRITE_TAC[INT_DIVIDES_RNEG; GSYM INT_POW_MUL] THEN
  ASM_MESON_TAC[INT_PRIME_DIVPOW; INT_DIVIDES_RPOW]);;

let FREY_SEMISTABLE = prove
 (`!p a b c:int.
        prime p /\ 5 <= p /\ a pow p + b pow p = c pow p /\
        ~(a * b * c = &0) /\ coprime(a,b)
        ==> ?A B a2 a4:int.
              (A * B * (A + B)) pow 2 = (a * b * c) pow (2 * p) /\
              ec_cov(rational_field,&0,real_of_int(B - A),&0,
                     real_of_int(--(A * B)),&0) (&2,&0,&1,&0) =
              (rational_field,&1,real_of_int a2,&0,real_of_int a4,&0) /\
              !l. prime l
                  ==> (if (&l:int) divides a * b * c
                       then ec_multiplicative_reduction l
                              (&1,real_of_int a2,&0,real_of_int a4,&0)
                       else ec_good_reduction l
                              (&1,real_of_int a2,&0,real_of_int a4,&0))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP FREY_FERMAT) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`A:int`; `B:int`; `a2:int`; `a4:int`; `D:int`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`A:int`; `B:int`; `a2:int`; `a4:int`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(l = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  REWRITE_TAC[ec_good_reduction; ec_multiplicative_reduction] THEN
  ASM_SIMP_TAC[RAT_PINT_INT; RAT_PINT_NUM; RAT_PMULT_INT] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(&l:int) divides &1` MP_TAC THENL
   [MATCH_MP_TAC(INTEGER_RULE
     `!a b d:int. coprime(a,b) /\ d divides a /\ d divides b
                  ==> d divides &1`) THEN
    MAP_EVERY EXISTS_TAC [`(A pow 2 + A * B + B pow 2):int`; `D:int`] THEN
    ASM_SMT_TAC[];
    SIMP_TAC[INT_DIVIDES_ONE_POS; INT_POS; INT_OF_NUM_EQ] THEN
    ASM_REWRITE_TAC[]]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_frey_iface;;
type_invention_error := ellport_frey_tie;;
