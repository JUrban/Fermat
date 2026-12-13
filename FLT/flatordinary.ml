(* ========================================================================= *)
(* Part B1 of the flat tangent bound: flat extensions of V by V are          *)
(* ordinary. The setting is that of flatcases.ml: Z_p = padic_integer_ring   *)
(* p sits in c, algebraically closed and algebraic over Q_p through h, by h  *)
(* o padic_integer_inclusion p; g is an absolute value of c whose closed     *)
(* unit ball is the integral closure of Z_p; inertia elements are the t      *)
(* with g(t y - y) < 1 whenever g y <= 1; and p >= 3.                        *)
(*                                                                           *)
(* Points of finite flat cocommutative Hopf algebras over Z_p. A point of    *)
(* p-power order, fixed by inertia and reducing to the counit, is the counit *)
(* (HOPF_POINTS_PADIC_INERTIA_FIXED_TRIVIAL): its Cartier pairings are       *)
(* p-power roots of unity congruent to 1 mod p in the unit ball, trivial by  *)
(* RING_PRIME_POWER_ROOT_OF_UNITY_ADIC_TRIVIAL. So inertia acts trivially    *)
(* when its displacements lie in an inertia-fixed set                        *)
(* (HOPF_POINTS_PADIC_INERTIA_TRIVIAL_EXTENSION), and by the cyclotomic      *)
(* exponent chi when its twisted displacements lie in a subgroup on which it *)
(* acts by chi (HOPF_POINTS_PADIC_INERTIA_CYCLOTOMIC_EXTENSION, through the  *)
(* Cartier dual and CARTIER_PAIRING_POW_LEFT). A point reducing to the       *)
(* counit whose displacements lie in a Galois-stable subgroup N lies in N    *)
(* (HOPF_POINTS_PADIC_INERTIA_QUOTIENT_TRIVIAL, on finflat's quotient model  *)
(* by N), the cyclotomic statement holds for a Galois-stable subgroup        *)
(* (HOPF_POINTS_PADIC_INERTIA_CYCLOTOMIC_SUBGROUP, on its closure model),    *)
(* and for a chain N1, N2, N3 of points whose steps are cyclotomic, trivial, *)
(* cyclotomic and trivial, inertia acts on every displacement by chi         *)
(* (HOPF_POINTS_PADIC_INERTIA_DISPLACEMENT_CYCLOTOMIC, through the reduction *)
(* kernel).                                                                  *)
(*                                                                           *)
(* Flat extensions of V = k^2 by V. Let act be in the third case of          *)
(* flatcases' FLAT_GALOIS_MODULE_PADIC_CASES: a G-stable line k u, with      *)
(* inertia acting trivially on V / k u and by its exponent on u. If V x V    *)
(* with t(x,y) = (act t x, act t y + z t (act t x)) is a flat Galois module  *)
(* over Z_p, inertia acts on its inertia displacements by the exponent       *)
(* (FLAT_EXTENSION_PADIC_INERTIA_DISPLACEMENT). With an inertia element      *)
(* whose exponent is not 1 mod p, the shear lemma                            *)
(* FREE_MODULE_2_ORDINARY_SHEAR then gives a linear X with z + dX ordinary   *)
(* (FLAT_EXTENSION_PADIC_ORDINARY_SHEAR).                                    *)
(* ========================================================================= *)

needs "FLT/flatcases.ml";;
needs "FLT/localfield_kummer.ml";;

(* ------------------------------------------------------------------------- *)
(* p-power roots of unity congruent to 1 in a p-adically separated ring.     *)
(* With p cancellable, (1 + y)^p - 1 - p y is divisible by p^(n+2) when p^n  *)
(* divides y (RING_DIVIDES_BINOMIAL_PRIME_POWER), so an x with x^(p^k) = 1   *)
(* and p dividing x - 1 is 1 (RING_PRIME_POWER_ROOT_OF_UNITY_ADIC_TRIVIAL).  *)
(* In the unit ball of a nonarchimedean field, an a with 0 < |a| < 1 is      *)
(* cancellable and separating (NONARCHIMEDEAN_UNIT_BALL_ADIC); for the       *)
(* normalized absolute value of c, |p| = 1/p (PADIC_ABSOLUTE_VALUE_P) and an *)
(* inertia-fixed z with |z| < 1 has |z| <= 1/p                               *)
(* (PADIC_INERTIA_FIXED_SMALL_LE).                                           *)
(* ------------------------------------------------------------------------- *)

let RING_DIVIDES_BINOMIAL_PRIME_POWER = prove
 (`!(r:A ring) p n y.
        prime p /\ 3 <= p /\ 1 <= n /\
        ring_divides r (ring_pow r (ring_of_num r p) n) y
        ==> ring_divides r (ring_pow r (ring_of_num r p) (n + 2))
             (ring_sub r (ring_sub r (ring_pow r (ring_add r (ring_1 r) y) p)
                                     (ring_1 r))
                         (ring_mul r (ring_of_num r p) y))`,
  REPEAT GEN_TAC THEN ABBREV_TAC `P:A = ring_of_num r p` THEN
  SUBGOAL_THEN `(P:A) IN ring_carrier r` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_divides]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:num->A. (!k. f k IN ring_carrier r)
        ==> ring_sum r (0..p) f =
            ring_add r (f 0) (ring_add r (f 1) (ring_sum r (2..p) f))`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `f:num->A`; `0`; `p:num`]
      RING_SUM_CLAUSES_LEFT) THEN
    MP_TAC(ISPECL [`r:A ring`; `f:num->A`; `1`; `p:num`]
      RING_SUM_CLAUSES_LEFT) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[ARITH_RULE `3 <= p ==> 1 <= p`; LE_0] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub r (ring_sub r (ring_pow r (ring_add r (ring_1 r) y) p)
                           (ring_1 r))
               (ring_mul r P (y:A)) =
    ring_sum r (2..p)
      (\k. ring_mul r (ring_of_num r (binom(p,k))) (ring_pow r y k))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `ring_add r (ring_1 r) (y:A) = ring_add r y (ring_1 r)`
    SUBST1_TAC THENL [ASM_MESON_TAC[RING_ADD_SYM; RING_1]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_BINOMIAL_THEOREM; RING_1; RING_POW_ONE] THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_POW] THEN
    ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; RING_POW] THEN
    REWRITE_TAC[binom; BINOM_1; RING_POW_0; RING_OF_NUM_1] THEN
    ASM_SIMP_TAC[RING_POW_1; RING_MUL_LID; RING_1] THEN
    MATCH_MP_TAC(RING_RULE
     `!x y s:A. x IN ring_carrier r /\ y IN ring_carrier r /\
                s IN ring_carrier r
                ==> ring_sub r (ring_sub r (ring_add r (ring_1 r)
                     (ring_add r (ring_mul r x y) s)) (ring_1 r))
                     (ring_mul r x y) = s`) THEN
    ASM_SIMP_TAC[RING_SUM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_forall o concl)) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_divides]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!k. ring_pow r y k =
        ring_mul r (ring_pow r P (n * k)) (ring_pow r (z:A) k)`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[RING_MUL_POW; RING_POW; RING_POW_MUL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
                                             lhs(concl th) = `y:A`)) THEN
  SUBGOAL_THEN
   `!m j w. m <= j /\ w IN ring_carrier r
            ==> ring_divides r (ring_pow r P m)
                               (ring_mul r (ring_pow r P j) (w:A))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ring_divides] THEN
    ASM_SIMP_TAC[RING_POW; RING_MUL] THEN
    EXISTS_TAC `ring_mul r (ring_pow r P (j - m)) (w:A)` THEN
    ASM_SIMP_TAC[RING_POW; RING_MUL; RING_MUL_ASSOC; GSYM RING_POW_ADD;
                 ARITH_RULE `m:num <= j ==> m + (j - m) = j`];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_SUM_CLOSED THEN
  ASM_SIMP_TAC[RING_DIVIDES_0; RING_DIVIDES_ADD; RING_POW] THEN
  X_GEN_TAC `k:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `k = 2` THENL
   [MP_TAC(SPECL [`2`; `p:num`] DIVIDES_PRIME_BINOM) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_THEN `c:num` SUBST1_TAC) THEN
    ASM_REWRITE_TAC[RING_OF_NUM_MUL] THEN
    SUBGOAL_THEN
     `ring_mul r (ring_mul r P (ring_of_num r c))
                 (ring_mul r (ring_pow r P (n * 2)) (ring_pow r z 2)) =
      ring_mul r (ring_pow r P (n * 2 + 1))
                 (ring_mul r (ring_of_num r c) (ring_pow r (z:A) 2))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_POW_ADD; RING_POW_1] THEN
      ASM_SIMP_TAC[RING_MUL_AC; RING_POW; RING_OF_NUM; RING_MUL];
      FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_MUL; RING_POW; RING_OF_NUM] THEN ASM_ARITH_TAC];
    MATCH_MP_TAC RING_DIVIDES_LMUL THEN REWRITE_TAC[RING_OF_NUM] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_POW] THEN
    TRANS_TAC LE_TRANS `n * 3` THEN
    ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC]);;

let RING_PTH_ROOT_OF_UNITY_ADIC_TRIVIAL = prove
 (`!(r:A ring) p y.
        prime p /\ 3 <= p /\
        (!n x. x IN ring_carrier r /\
               ring_divides r (ring_pow r (ring_of_num r p) (n + 1))
                              (ring_mul r (ring_of_num r p) x)
               ==> ring_divides r (ring_pow r (ring_of_num r p) n) x) /\
        (!x. (!n. ring_divides r (ring_pow r (ring_of_num r p) n) x)
             ==> x = ring_0 r) /\
        ring_divides r (ring_of_num r p) y /\
        ring_pow r (ring_add r (ring_1 r) y) p = ring_1 r
        ==> y = ring_0 r`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_divides]; ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
  SUBGOAL_THEN
   `!n. ring_divides r (ring_pow r (ring_of_num r p) (n + 1)) (y:A)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [ASM_SIMP_TAC[ADD_CLAUSES; RING_POW_1; RING_OF_NUM]; ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (is_imp o snd o strip_forall o
      concl)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(SUC n + 1) + 1 = (n + 1) + 2` SUBST1_TAC THENL
     [ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `p:num`; `n + 1`; `y:A`]
      RING_DIVIDES_BINOMIAL_PRIME_POWER) THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 <= n + 1`] THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_1; RING_SUB_LZERO; RING_DIVIDES_NEG_EQ;
                 RING_POW; RING_MUL; RING_OF_NUM];
    ALL_TAC] THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[ADD1] THEN
  ASM_REWRITE_TAC[RING_POW_0; ring_divides; RING_1] THEN
  EXISTS_TAC `y:A` THEN ASM_SIMP_TAC[RING_MUL_LID]);;

let RING_DIVIDES_PRIME_POW_SUB_1 = prove
 (`!(r:A ring) p x.
        prime p /\ 3 <= p /\ x IN ring_carrier r /\
        ring_divides r (ring_of_num r p) (ring_sub r x (ring_1 r))
        ==> ring_divides r (ring_of_num r p)
                           (ring_sub r (ring_pow r x p) (ring_1 r))`,
  REPEAT GEN_TAC THEN ABBREV_TAC `P:A = ring_of_num r p` THEN
  SUBGOAL_THEN `(P:A) IN ring_carrier r` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_add r (ring_1 r) (ring_sub r x (ring_1 r)) = (x:A)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_RULE
     `!x:A. x IN ring_carrier r
            ==> ring_add r (ring_1 r) (ring_sub r x (ring_1 r)) = x`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `p:num`; `1`; `ring_sub r x (ring_1 r):A`]
    RING_DIVIDES_BINOMIAL_PRIME_POWER) THEN
  ASM_SIMP_TAC[RING_POW_1; LE_REFL; ARITH] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sub r (ring_pow r x p) (ring_1 r) =
    ring_add r (ring_sub r (ring_sub r (ring_pow r x p) (ring_1 r))
                           (ring_mul r P (ring_sub r x (ring_1 r))))
               (ring_mul r P (ring_sub r x (ring_1 r))):A`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `!a b:A. a IN ring_carrier r /\ b IN ring_carrier r
              ==> a = ring_add r (ring_sub r a b) b`) THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_POW; RING_1];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_DIVIDES_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_DIVIDES_TRANS THEN
    EXISTS_TAC `ring_pow r P 3:A` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ring_divides] THEN ASM_SIMP_TAC[RING_POW] THEN
    EXISTS_TAC `ring_pow r P 2:A` THEN
    ASM_SIMP_TAC[RING_POW; GSYM(CONJUNCT2 ring_pow); ARITH];
    MATCH_MP_TAC RING_DIVIDES_RMUL THEN
    ASM_SIMP_TAC[RING_SUB; RING_1; RING_DIVIDES_REFL]]);;

let RING_PRIME_POWER_ROOT_OF_UNITY_ADIC_TRIVIAL = prove
 (`!(r:A ring) p k x.
        prime p /\ 3 <= p /\
        (!n x. x IN ring_carrier r /\
               ring_divides r (ring_pow r (ring_of_num r p) (n + 1))
                              (ring_mul r (ring_of_num r p) x)
               ==> ring_divides r (ring_pow r (ring_of_num r p) n) x) /\
        (!x. (!n. ring_divides r (ring_pow r (ring_of_num r p) n) x)
             ==> x = ring_0 r) /\
        x IN ring_carrier r /\
        ring_divides r (ring_of_num r p) (ring_sub r x (ring_1 r)) /\
        ring_pow r x (p EXP k) = ring_1 r
        ==> x = ring_1 r`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN GEN_TAC THEN STRIP_TAC THENL
   [UNDISCH_TAC `ring_pow r x (p EXP 0) = ring_1 r:A` THEN
    REWRITE_TAC[EXP] THEN
    MP_TAC(ISPECL [`r:A ring`; `x:A`] RING_POW_1) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow r x p = ring_1 r:A` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_POW THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_DIVIDES_PRIME_POW_SUB_1 THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`r:A ring`; `x:A`; `p:num`; `p EXP k`] RING_POW_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[GSYM(CONJUNCT2 EXP)]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `p:num`; `ring_sub r x (ring_1 r):A`]
    RING_PTH_ROOT_OF_UNITY_ADIC_TRIVIAL) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_add r (ring_1 r) (ring_sub r x (ring_1 r)) = (x:A)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `!x:A. x IN ring_carrier r
            ==> ring_add r (ring_1 r) (ring_sub r x (ring_1 r)) = x`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `x:A`; `ring_1 r:A`] RING_SUB_EQ_0) THEN
  ASM_REWRITE_TAC[RING_1] THEN MESON_TAC[]);;

let PADIC_ABSOLUTE_VALUE_P = prove
 (`!p (c:C ring) h g.
        prime p /\ field_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier(padic_number_field p)
             ==> g(h x) =
                 if x = ring_0(padic_number_field p) then &0
                 else &p zpow
                      --(dedekind_valuation
                           (padic_integer_ring p,padic_number_field p)
                           (padic_integer_inclusion p)
                           (ideal_generated (padic_integer_ring p)
                             {padic_integer_map p (&p)}) x))
        ==> g(ring_of_num c p) = inv(&p)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `m = ideal_generated (padic_integer_ring p)
                   {padic_integer_map p (&p)}` THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `p:num` INTEGER_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `dedekind_domain(padic_integer_ring p) /\
    prime_ideal (padic_integer_ring p) m /\
    ~(m = {ring_0(padic_integer_ring p)}) /\
    ring_monomorphism(padic_integer_ring p,padic_number_field p)
      (padic_integer_inclusion p)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DVR_IMP_DEDEKIND; MAXIMAL_IMP_PRIME_IDEAL] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[MAXIMAL_IDEAL_0; DVR];
      REWRITE_TAC[padic_integer_inclusion; padic_number_field;
                  RING_MONOMORPHISM_FRACTIONATE]];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> concl th =
      `ring_monomorphism(padic_integer_ring p,padic_number_field p)
                        (padic_integer_inclusion p)`)) THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_number_field p,c)
     (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC]
      THEN
  ABBREV_TAC `t = padic_integer_map p (&p)` THEN
  SUBGOAL_THEN `t = ring_of_num (padic_integer_ring p) p` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN
    FIRST_ASSUM(MP_TAC o SPEC `p:num` o
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM o
      MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o check (fun th ->
        concl th = `ring_monomorphism(integer_ring,padic_integer_ring p)
                                     (padic_integer_map p)`)) THEN
    REWRITE_TAC[INTEGER_RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `t IN ring_carrier(padic_integer_ring p) /\
    ~(t = ring_0(padic_integer_ring p))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
    EXPAND_TAC "t" THEN
    MP_TAC(ISPECL [`integer_ring`; `padic_integer_ring p`;
                   `padic_integer_map p`; `&p:int`] RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV; INT_OF_NUM_EQ] THEN
    ASM_MESON_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num c p =
    (h:((num->int->bool)#(num->int->bool)->bool)->C)
    (padic_integer_inclusion p t)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`padic_integer_ring p`; `padic_number_field p`;
                   `padic_integer_inclusion p`] RING_HOMOMORPHISM_RING_OF_NUM)
                       THEN
    MP_TAC(ISPECL [`padic_number_field p`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `t = ring_of_num (padic_integer_ring p) p`)) THEN
  SUBGOAL_THEN
   `padic_integer_inclusion p t IN ring_carrier(padic_number_field p)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `~(padic_integer_inclusion p t = ring_0(padic_number_field p))`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`; `padic_number_field p`;
    `padic_integer_inclusion p`; `m:(num->int->bool)->bool`;
    `t:num->int->bool`]
   DEDEKIND_VALUATION_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `m:(num->int->bool)->bool`;
                 `m:(num->int->bool)->bool`] IDEAL_VALUATION_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[REAL_ZPOW_MINUS1]);;

let PADIC_INERTIA_FIXED_SMALL_LE = prove
 (`!p (c:C ring) h g z.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier(padic_number_field p)
             ==> g(h x) =
                 if x = ring_0(padic_number_field p) then &0
                 else &p zpow
                      --(dedekind_valuation
                           (padic_integer_ring p,padic_number_field p)
                           (padic_integer_inclusion p)
                           (ideal_generated (padic_integer_ring p)
                             {padic_integer_map p (&p)}) x)) /\
        z IN ring_carrier c /\ g z < &1 /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1)
             ==> t z = z)
        ==> g z <= inv(&p)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `z:C = ring_0 c` THENL
   [UNDISCH_TAC `nonarchimedean_absolute_value c (g:C->real)` THEN
    REWRITE_TAC[nonarchimedean_absolute_value; absolute_value] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_0 c:C` o CONJUNCT1 o CONJUNCT1) THEN
    ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `z:C`]
    PADIC_ALGEBRAIC_CLOSURE_INERTIA_FIXED_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(num->int->bool)#(num->int->bool)->bool`
    STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:(num->int->bool)#(num->int->bool)->bool` o
    check (fun th -> is_forall(concl th) && not(free_in `z:C` (concl th)))) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `v = dedekind_valuation (padic_integer_ring p,padic_number_field p)
         (padic_integer_inclusion p)
         (ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)})
         (a:(num->int->bool)#(num->int->bool)->bool)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= (&p:real)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `--v <= --(&1:int)` ASSUME_TAC THENL
   [REWRITE_TAC[INT_LE_NEG2] THEN REWRITE_TAC[GSYM INT_NOT_LT] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `(g:C->real) z < &1` THEN ASM_REWRITE_TAC[REAL_NOT_LT] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM(SPEC `&p:real` REAL_ZPOW_0)] THEN
    MATCH_MP_TAC REAL_ZPOW_MONO THEN ASM_REWRITE_TAC[] THEN
    POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM REAL_ZPOW_MINUS1] THEN
  MATCH_MP_TAC REAL_ZPOW_MONO THEN ASM_REWRITE_TAC[]);;

let NONARCHIMEDEAN_UNIT_BALL_ADIC = prove
 (`!(k:A ring) f a.
        field k /\ nonarchimedean_absolute_value k f /\
        a IN ring_carrier k /\ ~(a = ring_0 k) /\ f a < &1
        ==> (!n x. x IN ring_carrier k /\ f x <= &1 /\
                   ring_divides
                    (subring_generated k {y | y IN ring_carrier k /\ f y <= &1})
                    (ring_pow k a (n + 1)) (ring_mul k a x)
                   ==> ring_divides
                        (subring_generated k
                          {y | y IN ring_carrier k /\ f y <= &1})
                        (ring_pow k a n) x) /\
            (!x. (!n. ring_divides
                       (subring_generated k
                         {y | y IN ring_carrier k /\ f y <= &1})
                       (ring_pow k a n) x)
                 ==> x = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  ABBREV_TAC `ob = {x | x IN ring_carrier k /\ (f:A->real) x <= &1}` THEN
  SUBGOAL_THEN `ob subring_of (k:A ring)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `f:A->real`]
      NONARCHIMEDEAN_UNIT_BALL_VALUATION_SUBRING) THEN
    ASM_SIMP_TAC[valuation_subring];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ring_divides; CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED] THEN
  EXPAND_TAC "ob" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [absolute_value]) THEN
  SUBGOAL_THEN
   `!n. ring_pow k a n IN ring_carrier k /\
        (f:A->real)(ring_pow k a n) <= &1`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[RING_POW; ABSOLUTE_VALUE_POW;
                              FIELD_NONTRIVIAL] THEN
    MATCH_MP_TAC REAL_POW_1_LE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (K ALL_TAC) (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC))))
          THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `a:A`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_MUL; RING_POW] THEN
    UNDISCH_TAC
     `ring_mul k a x = ring_mul k (ring_pow k a (n + 1)) (z:A)` THEN
    REWRITE_TAC[GSYM ADD1; ring_pow] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW];
    ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `0`) THEN REWRITE_TAC[RING_POW_0] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (K ALL_TAC)) THEN
  REFUTE_THEN ASSUME_TAC THEN
  SUBGOAL_THEN `&0 < (f:A->real) x` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_LE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`(f:A->real) a`; `(f:A->real) x`] REAL_ARCH_POW_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o check (is_forall o concl)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC `(f:A->real) a pow n < f x` THEN
  ASM_SIMP_TAC[RING_POW; ABSOLUTE_VALUE_POW; REAL_NOT_LT; FIELD_NONTRIVIAL] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POW_LE]);;

let RING_SUM_DIFFERENCE_MUL = prove
 (`!(r:A ring) s (a:K->A) a' w f c.
        FINITE s /\ c IN ring_carrier r /\
        (!y. y IN s
             ==> a y IN ring_carrier r /\ a' y IN ring_carrier r /\
                 w y IN ring_carrier r /\ f y IN ring_carrier r /\
                 ring_sub r (a y) (a' y) = ring_mul r c (w y))
        ==> ring_sub r (ring_sum r s (\y. ring_mul r (a y) (f y)))
                       (ring_sum r s (\y. ring_mul r (a' y) (f y))) =
            ring_mul r c (ring_sum r s (\y. ring_mul r (w y) (f y)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM RING_SUM_SUB; RING_MUL; GSYM RING_SUM_LMUL] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN ASM_SIMP_TAC[GSYM RING_SUB_RDISTRIB; RING_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* Inertia-fixed points reducing to the counit and inertia-trivial           *)
(* extensions of points.                                                     *)
(* ------------------------------------------------------------------------- *)

let HOPF_POINTS_PADIC_INERTIA_FIXED_TRIVIAL = prove
 (`!p (c:C ring) h g (s:B ring) hs d e i b q k.
        prime p /\ 3 <= p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
        hopf_cocommutative (padic_integer_ring p,s) hs d /\
        FINITE b /\
        module_basis (padic_integer_ring p)
         (algebra_module (padic_integer_ring p,s) hs) b /\
        q IN hopf_points (padic_integer_ring p,s,c)
              (hs,h o padic_integer_inclusion p) /\
        (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                 (h o padic_integer_inclusion p)) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1)
             ==> hopf_point_action s t q = q) /\
        (!x. x IN ring_carrier s
             ==> g(ring_sub c (q x) ((h o padic_integer_inclusion p)(e x)))
                 < &1) /\
        group_pow (hopf_point_group (padic_integer_ring p,s,c)
                    (hs,h o padic_integer_inclusion p) (d,e,i)) q (p EXP k) =
        group_id (hopf_point_group (padic_integer_ring p,s,c)
                   (hs,h o padic_integer_inclusion p) (d,e,i))
        ==> q = group_id (hopf_point_group (padic_integer_ring p,s,c)
                          (hs,h o padic_integer_inclusion p) (d,e,i))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `u = (h:((num->int->bool)#(num->int->bool)->bool)->C) o
        padic_integer_inclusion p` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 ALGEBRAIC_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(c:C ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`padic_number_field p`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_INTEGER_RING_EMBEDDED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,padic_number_field p)
      (padic_integer_inclusion p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    REWRITE_TAC[padic_integer_inclusion; padic_number_field;
                RING_MONOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  (* the normalized absolute value has the same balls *)
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_ALGEBRAIC_EXTENSION_ABSOLUTE_VALUE) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g':C->real` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))))) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier c ==> ((g:C->real) x <= &1 <=> (g':C->real) x <= &1)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `g':C->real`]
    ABSOLUTE_VALUE_SAME_UNIT_BALL) THEN
  ASM_SIMP_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE] THEN DISCH_TAC THEN
  (* the Cartier dual and its points *)
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                 `hs:(num->int->bool)->B`; `b:B->bool`]
    ALGEBRA_MODULE_DUAL_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:B->B->num->int->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                 `hs:(num->int->bool)->B`; `b:B->bool`]
    FINITE_FLAT_ALGEBRA_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET ring_carrier s` ASSUME_TAC THENL
   [UNDISCH_TAC `module_basis (padic_integer_ring p)
                  (algebra_module (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B)) b` THEN
    REWRITE_TAC[algebra_module] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                 `hs:(num->int->bool)->B`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`; `b:B->bool`]
    CARTIER_DUAL_HOPF_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `bd:(B->num->int->bool)->bool` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                 `hs:(num->int->bool)->B`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`] RING_HOMOMORPHISM_CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`;
                 `cartier_ring (padic_integer_ring p,s)
                   (hs:(num->int->bool)->B) (d,e)`;
                 `\a. RESTRICTION (ring_carrier s)
                        (\x. ring_mul (padic_integer_ring p) a
                              ((e:B->num->int->bool) x))`;
                 `bd:(B->num->int->bool)->bool`]
    FINITE_FLAT_ALGEBRA_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`;
                 `cartier_ring (padic_integer_ring p,s)
                   (hs:(num->int->bool)->B) (d,e)`; `c:C ring`;
                 `\a. RESTRICTION (ring_carrier s)
                        (\x. ring_mul (padic_integer_ring p) a
                              ((e:B->num->int->bool) x))`;
                 `u:(num->int->bool)->C`;
                 `cartier_comul (padic_integer_ring p,s)
                   (hs:(num->int->bool)->B)`;
                 `\ph:B->num->int->bool. ph (ring_1 s)`;
                 `dual_module_map (algebra_module (padic_integer_ring p,s)
                   (hs:(num->int->bool)->B)) (i:B->B)`;
                 `bd:(B->num->int->bool)->bool`] HOPF_POINTS_CARD_CHAR_0) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                 `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`] HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the prime and its absolute value *)
  ABBREV_TAC `P = ring_of_num c p:C` THEN
  SUBGOAL_THEN `(P:C) IN ring_carrier c /\ ~(P = ring_0 c)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[RING_OF_NUM] THEN
    UNDISCH_TAC `ring_char(c:C ring) = 0` THEN
    REWRITE_TAC[RING_CHAR_EQ_0] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_SMT_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g':C->real) P = inv(&p)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC PADIC_ABSOLUTE_VALUE_P THEN
    EXISTS_TAC `h:((num->int->bool)#(num->int->bool)->bool)->C` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [absolute_value] o
    MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE o check (fun th ->
      concl th = `nonarchimedean_absolute_value c (g':C->real)`)) THEN
  SUBGOAL_THEN `(g':C->real)(ring_inv c P) = &p` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:C ring`; `g':C->real`] ABSOLUTE_VALUE_1) THEN
    ASM_SIMP_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE; FIELD_NONTRIVIAL] THEN
    SUBGOAL_THEN `ring_1 c = ring_mul c P (ring_inv c P):C` SUBST1_TAC THENL
     [ASM_SIMP_TAC[FIELD_MUL_RINV]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_INV] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_NZ) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  (* point values *)
  SUBGOAL_THEN `ring_homomorphism(s,padic_integer_ring p)
                  (e:B->num->int->bool)` ASSUME_TAC THENL
   [UNDISCH_TAC `hopf_algebra (padic_integer_ring p,s)
                  (hs:(num->int->bool)->B) (d,e,i)` THEN
    SIMP_TAC[hopf_algebra; algebra_homomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(s,c) (q:B->C)` ASSUME_TAC THENL
   [UNDISCH_TAC `(q:B->C) IN hopf_points (padic_integer_ring p,s,c)
                  (hs:(num->int->bool)->B,u)` THEN
    SIMP_TAC[IN_HOPF_POINTS; algebra_homomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier s
        ==> (q:B->C) y IN ring_carrier c /\
            (e:B->num->int->bool) y IN ring_carrier(padic_integer_ring p) /\
            (u:(num->int->bool)->C)(e y) IN ring_carrier c`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  (* values of q - counit are p times unit-ball elements *)
  SUBGOAL_THEN
   `!y. y IN ring_carrier s
        ==> ?w. w IN ring_carrier c /\ (g':C->real) w <= &1 /\
                ring_sub c ((q:B->C) y)
                  ((u:(num->int->bool)->C)((e:B->num->int->bool) y)) =
                ring_mul c P w`
  (LABEL_TAC "small") THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    ABBREV_TAC
     `z = ring_sub c ((q:B->C) y)
           ((u:(num->int->bool)->C)((e:B->num->int->bool) y))` THEN
    SUBGOAL_THEN `(z:C) IN ring_carrier c` ASSUME_TAC THENL
     [EXPAND_TAC "z" THEN ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
    SUBGOAL_THEN `(g':C->real) z <= inv(&p)` ASSUME_TAC THENL
     [MATCH_MP_TAC PADIC_INERTIA_FIXED_SMALL_LE THEN
      MAP_EVERY EXISTS_TAC
       [`c:C ring`; `h:((num->int->bool)#(num->int->bool)->bool)->C`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [UNDISCH_TAC
         `!x. x IN ring_carrier s
              ==> (g:C->real)
                   (ring_sub c ((q:B->C) x)
                     ((u:(num->int->bool)->C)((e:B->num->int->bool) x)))
                  < &1` THEN
        DISCH_THEN(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC
         `!x. x IN ring_carrier c
              ==> ((g:C->real) x < &1 <=> (g':C->real) x < &1) /\
                  (g x = &1 <=> g' x = &1)` THEN
        DISCH_THEN(MP_TAC o SPEC `z:C`) THEN ASM_REWRITE_TAC[] THEN
        MESON_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
      SUBGOAL_THEN
       `t IN group_carrier(galois_group(padic_integer_ring p,c)
                            (u:(num->int->bool)->C))`
      ASSUME_TAC THENL
       [REWRITE_TAC[IN_GALOIS_GROUP] THEN ASM_REWRITE_TAC[] THEN
        EXPAND_TAC "u" THEN REWRITE_TAC[o_THM] THEN
        REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_homomorphism(c,c) (t:C->C)` ASSUME_TAC THENL
       [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
        ALL_TAC] THEN
      SUBGOAL_THEN `!x. x IN ring_carrier c ==> (t:C->C) x IN ring_carrier c`
      ASSUME_TAC THENL [ASM_SMT_TAC[PERMUTES_IN_IMAGE]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `t:C->C` o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "hopf_point_action"
                                 with Failure _ -> false)) (concl th))) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:C` THEN STRIP_TAC THEN
        UNDISCH_TAC
         `!x. x IN ring_carrier c
              ==> ((g:C->real) x < &1 <=> (g':C->real) x < &1) /\
                  (g x = &1 <=> g' x = &1)` THEN
        DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_SUB]) THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) && free_in `t:C->C` (concl th) &&
          free_in `g':C->real` (concl th))) THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(g:C->real) x <= &1` THEN
        UNDISCH_TAC
         `!x. x IN ring_carrier c ==> ((g:C->real) x <= &1 <=> (g':C->real) x
             <= &1)` THEN
        DISCH_THEN(MP_TAC o SPEC `x:C`) THEN ASM_REWRITE_TAC[] THEN
        MESON_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[hopf_point_action; FUN_EQ_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `y:B`) THEN
      ASM_REWRITE_TAC[RESTRICTION; o_THM] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
        is_eq(concl th) && rhs(concl th) = `z:C`)) THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP] o
        check (fun th -> concl th =
          `(t:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                    (u:(num->int->bool)->C))`)) THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
                    (ASSUME `ring_homomorphism(c,c) (t:C->C)`)];
      ALL_TAC] THEN
    EXISTS_TAC `ring_mul c (ring_inv c P) z:C` THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_INV];
      SUBGOAL_THEN `(g':C->real)(ring_mul c (ring_inv c P) z) = &p * g' z`
      SUBST1_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `&p * inv(&p)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_POS];
        FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_NZ) THEN
        REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN CONV_TAC REAL_FIELD];
      ASM_SIMP_TAC[RING_MUL_ASSOC; FIELD_MUL_RINV; RING_MUL_LID; RING_INV]];
    ALL_TAC] THEN
  (* pairing with the identity *)
  SUBGOAL_THEN
   `!ph. ph IN hopf_points (padic_integer_ring p,
                            cartier_ring (padic_integer_ring p,s)
                              (hs:(num->int->bool)->B) (d,e),c)
                ((\a. RESTRICTION (ring_carrier s)
                        (\x. ring_mul (padic_integer_ring p) a (e x))),u)
         ==> ring_sum c b
              (\y. ring_mul c ((u:(num->int->bool)->C)(e y)) (ph(l y))) =
             ring_1 c`
  (LABEL_TAC "one") THENL
   [X_GEN_TAC `ph:(B->num->int->bool)->C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                   `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                   `d:B->(B#B->num->int->bool)->bool`;
                   `e:B->num->int->bool`; `i:B->B`; `b:B->bool`;
                   `l:B->B->num->int->bool`; `ph:(B->num->int->bool)->C`;
                   `q:B->C`; `0`] CARTIER_PAIRING_POW) THEN
    ASM_REWRITE_TAC[group_pow; RING_POW_0] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier s` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[RESTRICTION; o_THM];
    ALL_TAC] THEN
  (* each pairing value is 1 *)
  ABBREV_TAC `ob = {x | x IN ring_carrier c /\ (g':C->real) x <= &1}` THEN
  SUBGOAL_THEN `ob subring_of (c:C ring)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:C ring`; `g':C->real`]
      NONARCHIMEDEAN_UNIT_BALL_VALUATION_SUBRING) THEN
    ASM_SIMP_TAC[valuation_subring];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
  SUBGOAL_THEN `(P:C) IN ob` ASSUME_TAC THENL
   [EXPAND_TAC "ob" THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC REAL_INV_LE_1 THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ph. ph IN hopf_points (padic_integer_ring p,
                            cartier_ring (padic_integer_ring p,s)
                              (hs:(num->int->bool)->B) (d,e),c)
                ((\a. RESTRICTION (ring_carrier s)
                        (\x. ring_mul (padic_integer_ring p) a (e x))),u)
         ==> ring_sum c b (\y. ring_mul c ((q:B->C) y) (ph(l y))) =
             ring_1 c`
  ASSUME_TAC THENL
   [X_GEN_TAC `ph:(B->num->int->bool)->C` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!y. y IN b
          ==> (ph:(B->num->int->bool)->C)(l y) IN ob /\ (q:B->C) y IN ob`
    ASSUME_TAC THENL
     [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(y:B) IN ring_carrier s` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `integral_element (padic_integer_ring p,c) (u:(num->int->bool)->C)
          ((ph:(B->num->int->bool)->C)(l(y:B))) /\
        integral_element (padic_integer_ring p,c) u ((q:B->C) y)`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_FINITE_INTEGRAL THENL
         [MAP_EVERY EXISTS_TAC
           [`cartier_ring (padic_integer_ring p,s)
              (hs:(num->int->bool)->B) (d,e)`;
            `\a. RESTRICTION (ring_carrier s)
                   (\x. ring_mul (padic_integer_ring p) a
                         ((e:B->num->int->bool) x))`] THEN
          UNDISCH_TAC `(ph:(B->num->int->bool)->C) IN
                       hopf_points (padic_integer_ring p,
                         cartier_ring (padic_integer_ring p,s)
                           (hs:(num->int->bool)->B) (d,e),c)
                        ((\a. RESTRICTION (ring_carrier s)
                           (\x. ring_mul (padic_integer_ring p) a (e
                               x))),u)` THEN
          SIMP_TAC[IN_HOPF_POINTS] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
          MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                         `hs:(num->int->bool)->B`;
                         `d:B->(B#B->num->int->bool)->bool`;
                         `e:B->num->int->bool`; `i:B->B`] CARTIER_RING) THEN
          ASM_SIMP_TAC[];
          MAP_EVERY EXISTS_TAC [`s:B ring`; `hs:(num->int->bool)->B`] THEN
          UNDISCH_TAC `(q:B->C) IN hopf_points (padic_integer_ring p,s,c)
                         (hs:(num->int->bool)->B,u)` THEN
          SIMP_TAC[IN_HOPF_POINTS] THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      EXPAND_TAC "ob" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MP_TAC(MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER (ASSUME
       `integral_element (padic_integer_ring p,c) (u:(num->int->bool)->C)
          ((ph:(B->num->int->bool)->C)(l(y:B)))`)) THEN
      MP_TAC(MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER (ASSUME
       `integral_element (padic_integer_ring p,c) (u:(num->int->bool)->C)
          ((q:B->C) y)`)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN b
          ==> ?w. w IN ob /\
                  ring_sub c ((q:B->C) y)
                    ((u:(num->int->bool)->C)((e:B->num->int->bool) y)) =
                  ring_mul c P w`
    MP_TAC THENL
     [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      REMOVE_THEN "small" (MP_TAC o SPEC `y:B`) THEN
      ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      EXPAND_TAC "ob" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
      REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
      X_GEN_TAC `w:B->C` THEN DISCH_TAC] THEN
    SUBGOAL_THEN `!y:B. y IN b ==> y IN ring_carrier s` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET o check (fun th ->
      concl th = `ob subring_of (c:C ring)`)) THEN
    SUBGOAL_THEN
     `!y. y IN b
          ==> (ph:(B->num->int->bool)->C)(l y) IN ring_carrier c /\
              (w:B->C) y IN ring_carrier c`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum c b (\y. ring_mul c ((u:(num->int->bool)->C)
                       ((e:B->num->int->bool) y))
                     ((ph:(B->num->int->bool)->C)
                       ((l:B->B->num->int->bool) y))) = ring_1 c`
    (LABEL_TAC "oneph") THENL
     [USE_THEN "one" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub c (ring_sum c b (\y. ring_mul c ((q:B->C) y)
                    ((ph:(B->num->int->bool)->C)(l y)))) (ring_1 c) =
      ring_mul c P (ring_sum c b (\y. ring_mul c ((w:B->C) y) (ph(l y))))`
    ASSUME_TAC THENL
     [REMOVE_THEN "oneph" (fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
      MATCH_MP_TAC RING_SUM_DIFFERENCE_MUL THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow c (ring_sum c b (\y. ring_mul c ((q:B->C) y)
                    ((ph:(B->num->int->bool)->C)(l y)))) (p EXP k) =
      ring_1 c`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                     `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                     `d:B->(B#B->num->int->bool)->bool`;
                     `e:B->num->int->bool`; `i:B->B`; `b:B->bool`;
                     `l:B->B->num->int->bool`; `ph:(B->num->int->bool)->C`;
                     `q:B->C`; `p EXP k`] CARTIER_PAIRING_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REMOVE_THEN "oneph" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; o_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum c b (\y. ring_mul c ((q:B->C) y)
                    ((ph:(B->num->int->bool)->C)(l y))) IN ob /\
      ring_sum c b (\y. ring_mul c ((w:B->C) y) (ph(l y))) IN ob`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN
      MATCH_MP_TAC(REWRITE_RULE[] (ISPEC `\x:C. x IN ob` (ISPEC `c:C ring`
        RING_SUM_CLOSED))) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`c:C ring`; `g':C->real`; `P:C`]
      NONARCHIMEDEAN_UNIT_BALL_ADIC) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_INV_LT_1 THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!x:C Q. x IN ring_carrier c /\ (g':C->real) x <= &1 /\ Q <=> x IN ob /\ Q`
    (fun th -> REWRITE_TAC[th]) THENL
     [EXPAND_TAC "ob" THEN REWRITE_TAC[IN_ELIM_THM; CONJ_ASSOC]; ALL_TAC] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`subring_generated c (ob:C->bool)`; `p:num`; `k:num`;
                   `ring_sum c b (\y. ring_mul c ((q:B->C) y)
                      ((ph:(B->num->int->bool)->C)(l y)))`]
      RING_PRIME_POWER_ROOT_OF_UNITY_ADIC_TRIVIAL) THEN
    ASM_SIMP_TAC[RING_POW_SUBRING_GENERATED; RING_OF_NUM_SUBRING_GENERATED;
                 CONJUNCT2 SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED;
                 CARRIER_SUBRING_GENERATED_SUBRING] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ring_divides] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 CONJUNCT2 SUBRING_GENERATED] THEN
    EXISTS_TAC `ring_sum c b (\y. ring_mul c ((w:B->C) y)
                  ((ph:(B->num->int->bool)->C)(l y)))` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* conclude by separation of points *)
  FIRST_X_ASSUM(fun pq ->
    if is_forall(concl pq) && free_in `q:B->C` (concl pq) &&
       free_in `l:B->B->num->int->bool` (concl pq)
    then
     MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                    `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                    `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                    `i:B->B`; `b:B->bool`; `l:B->B->num->int->bool`; `q:B->C`;
                    `RESTRICTION (ring_carrier s)
                      ((u:(num->int->bool)->C) o (e:B->num->int->bool))`]
       CARTIER_PAIRING_SEPARATES_POINTS) THEN
     ASM_REWRITE_TAC[LE_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
      [MP_TAC(ISPEC `hopf_point_group (padic_integer_ring p,s,c)
                      (hs:(num->int->bool)->B,u:(num->int->bool)->C) (d,e,i)`
         GROUP_ID) THEN
       ASM_REWRITE_TAC[];
       X_GEN_TAC `ph:(B->num->int->bool)->C` THEN DISCH_TAC THEN
       TRANS_TAC EQ_TRANS `ring_1 c:C` THEN CONJ_TAC THENL
        [MATCH_MP_TAC pq THEN ASM_REWRITE_TAC[];
         CONV_TAC SYM_CONV THEN
         TRANS_TAC EQ_TRANS
          `ring_sum c b (\y. ring_mul c ((u:(num->int->bool)->C)
                          ((e:B->num->int->bool) y))
                         ((ph:(B->num->int->bool)->C)
                          ((l:B->B->num->int->bool) y)))` THEN
         CONJ_TAC THENL
          [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
           SUBGOAL_THEN `(y:B) IN ring_carrier s` ASSUME_TAC THENL
            [ASM SET_TAC[]; ALL_TAC] THEN
           ASM_REWRITE_TAC[RESTRICTION; o_THM];
           USE_THEN "one" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]]
    else failwith "pq"));;

let HOPF_POINTS_PADIC_INERTIA_TRIVIAL_EXTENSION = prove
 (`!p (c:C ring) h g (s:B ring) hs d e i b k n.
        prime p /\ 3 <= p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
        hopf_cocommutative (padic_integer_ring p,s) hs d /\
        FINITE b /\
        module_basis (padic_integer_ring p)
         (algebra_module (padic_integer_ring p,s) hs) b /\
        (!q. q IN hopf_points (padic_integer_ring p,s,c)
                   (hs,h o padic_integer_inclusion p)
             ==> group_pow (hopf_point_group (padic_integer_ring p,s,c)
                             (hs,h o padic_integer_inclusion p) (d,e,i))
                   q (p EXP k) =
                 group_id (hopf_point_group (padic_integer_ring p,s,c)
                            (hs,h o padic_integer_inclusion p) (d,e,i))) /\
        (!t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               q IN n
               ==> hopf_point_action s t q = q) /\
        (!t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               q IN hopf_points (padic_integer_ring p,s,c)
                     (hs,h o padic_integer_inclusion p)
               ==> group_div (hopf_point_group (padic_integer_ring p,s,c)
                               (hs,h o padic_integer_inclusion p) (d,e,i))
                     (hopf_point_action s t q) q IN n)
        ==> !t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                      (h o padic_integer_inclusion p)) /\
                  (!y. y IN ring_carrier c /\ g y <= &1
                       ==> g(ring_sub c (t y) y) < &1) /\
                  q IN hopf_points (padic_integer_ring p,s,c)
                        (hs,h o padic_integer_inclusion p)
                  ==> hopf_point_action s t q = q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`t:C->C`; `q:B->C`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 ALGEBRAIC_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_INTEGER_RING_EMBEDDED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    CONJUNCT1 o CONJUNCT2) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                 `hs:(num->int->bool)->B`; `b:B->bool`]
    FINITE_FLAT_ALGEBRA_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                 `hs:(num->int->bool)->B`;
                 `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
                  padic_integer_inclusion p`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`] HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `hopf_point_action s t (q:B->C) IN
    hopf_points (padic_integer_ring p,s,c)
     (hs:(num->int->bool)->B,
      (h:((num->int->bool)#(num->int->bool)->bool)->C) o
      padic_integer_inclusion p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HOPF_POINT_ACTION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `oc = {y | y IN ring_carrier c /\ (g:C->real) y <= &1}` THEN
  ABBREV_TAC `mc = {y | y IN ring_carrier c /\ (g:C->real) y < &1}` THEN
  SUBGOAL_THEN
   `(oc:C->bool) subring_of c /\
    maximal_ideal (subring_generated c oc) (mc:C->bool)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["oc"; "mc"] THEN
    ASM_SIMP_TAC[NONARCHIMEDEAN_UNIT_BALL_MAXIMAL_IDEAL] THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`]
      NONARCHIMEDEAN_UNIT_BALL_VALUATION_SUBRING) THEN
    ASM_SIMP_TAC[valuation_subring];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q' x. q' IN hopf_points (padic_integer_ring p,s,c)
                  (hs:(num->int->bool)->B,
                   (h:((num->int->bool)#(num->int->bool)->bool)->C) o
                   padic_integer_inclusion p) /\
           x IN ring_carrier s
           ==> (q':B->C) x IN oc`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `integral_element (padic_integer_ring p,c)
       ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
        padic_integer_inclusion p) ((q':B->C) x)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_FINITE_INTEGRAL THEN
      MAP_EVERY EXISTS_TAC [`s:B ring`; `hs:(num->int->bool)->B`] THEN
      UNDISCH_TAC `(q':B->C) IN hopf_points (padic_integer_ring p,s,c)
                    (hs:(num->int->bool)->B,
                     (h:((num->int->bool)#(num->int->bool)->bool)->C) o
                     padic_integer_inclusion p)` THEN
      SIMP_TAC[IN_HOPF_POINTS] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER (ASSUME
     `integral_element (padic_integer_ring p,c)
       ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
        padic_integer_inclusion p) ((q':B->C) x)`)) THEN
    DISCH_TAC THEN EXPAND_TAC "oc" THEN ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                 `hs:(num->int->bool)->B`;
                 `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
                  padic_integer_inclusion p`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`; `oc:C->bool`; `mc:C->bool`;
                 `hopf_point_action s t (q:B->C)`; `q:B->C`]
    HOPF_POINTS_REDUCTION_CONGRUENT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC
         `a:num->int->bool` THEN
      DISCH_TAC THEN
      SUBGOAL_THEN
       `integral_element (padic_integer_ring p,c)
         ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
          padic_integer_inclusion p)
         (((h:((num->int->bool)#(num->int->bool)->bool)->C) o
           padic_integer_inclusion p) a)`
      MP_TAC THENL [ASM_SIMP_TAC[INTEGRAL_ELEMENT_IMAGE]; ALL_TAC] THEN
      DISCH_THEN(fun th -> MP_TAC(MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER th) THEN
                           ASSUME_TAC th) THEN
      EXPAND_TAC "oc" THEN ASM_SIMP_TAC[IN_ELIM_THM];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      REWRITE_TAC[hopf_point_action; RESTRICTION; o_THM] THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "mc" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      SUBGOAL_THEN `(q:B->C) x IN oc` MP_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      EXPAND_TAC "oc" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      UNDISCH_TAC `t IN group_carrier(galois_group(padic_integer_ring p,c)
                     ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                      padic_integer_inclusion p))` THEN
      REWRITE_TAC[IN_GALOIS_GROUP] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(t:C->C)((q:B->C) x) IN ring_carrier c` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`t:C->C`; `ring_carrier c:C->bool`; `(q:B->C) x`]
          PERMUTES_IN_IMAGE) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_SUB]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `group_div (hopf_point_group (padic_integer_ring p,s,c)
                     (hs:(num->int->bool)->B,
                      (h:((num->int->bool)#(num->int->bool)->bool)->C) o
                      padic_integer_inclusion p) (d,e,i))
          (hopf_point_action s t (q:B->C)) q =
    group_id (hopf_point_group (padic_integer_ring p,s,c)
                    (hs:(num->int->bool)->B,
                     (h:((num->int->bool)#(num->int->bool)->bool)->C) o
                     padic_integer_inclusion p) (d,e,i))`
  MP_TAC THENL
   [MATCH_MP_TAC HOPF_POINTS_PADIC_INERTIA_FIXED_TRIVIAL THEN
    MAP_EVERY EXISTS_TAC [`g:C->real`; `b:B->bool`; `k:num`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`hopf_point_group (padic_integer_ring p,s,c)
          (hs:(num->int->bool)->B,
           (h:((num->int->bool)#(num->int->bool)->bool)->C) o
           padic_integer_inclusion p) (d,e,i)`;
        `hopf_point_action s t (q:B->C)`; `q:B->C`] GROUP_DIV) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `t':C->C` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && free_in `n:(B->C)->bool` (concl th) &&
        not(can (find_term (fun t -> try fst(dest_const t) = "group_div"
                                     with Failure _ -> false)) (concl th))))
                                         THEN
      ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o check (fun th ->
        is_forall(concl th) && free_in `mc:C->bool` (concl th))) THEN
      ASM_REWRITE_TAC[group_div] THEN
      EXPAND_TAC "mc" THEN SIMP_TAC[IN_ELIM_THM];
      MP_TAC(ISPECL
       [`hopf_point_group (padic_integer_ring p,s,c)
          (hs:(num->int->bool)->B,
           (h:((num->int->bool)#(num->int->bool)->bool)->C) o
           padic_integer_inclusion p) (d,e,i)`;
        `hopf_point_action s t (q:B->C)`; `q:B->C`] GROUP_DIV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
       `group_div (hopf_point_group (padic_integer_ring p,s,c)
                    (hs:(num->int->bool)->B,
                     (h:((num->int->bool)#(num->int->bool)->bool)->C) o
                     padic_integer_inclusion p) (d,e,i))
         (hopf_point_action s t (q:B->C)) q` o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `p EXP k`)) (concl th))) THEN
      ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL
     [`hopf_point_group (padic_integer_ring p,s,c)
        (hs:(num->int->bool)->B,
         (h:((num->int->bool)#(num->int->bool)->bool)->C) o
         padic_integer_inclusion p) (d,e,i)`;
      `hopf_point_action s t (q:B->C)`; `q:B->C`] GROUP_DIV_EQ_ID) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC TAUT]);;

(* ------------------------------------------------------------------------- *)
(* Cyclotomic extensions of points through the Cartier dual: powers of dual  *)
(* points pair as powers (CARTIER_PAIRING_POW_LEFT), the annihilator of a    *)
(* cyclotomic subgroup is inertia-fixed and contains the dual displacements, *)
(* and HOPF_POINTS_PADIC_INERTIA_TRIVIAL_EXTENSION on the dual gives         *)
(* HOPF_POINTS_PADIC_INERTIA_CYCLOTOMIC_EXTENSION.                           *)
(* ------------------------------------------------------------------------- *)

let CARTIER_PAIRING_POW_LEFT = prove
 (`!r s w (h:A->B) (u:A->W) d e i b l ph q n.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        ring_homomorphism(r,w) u /\
        FINITE b /\ module_basis r (algebra_module (r,s) h) b /\
        (!y. y IN b
             ==> l y IN group_carrier(FST(dual_module r
                                            (algebra_module (r,s) h)))) /\
        (!x. x IN ring_carrier s
             ==> x = ring_sum s b (\y. ring_mul s (h(l y x)) y)) /\
        ph IN hopf_points (r,cartier_ring (r,s) h (d,e),w)
               ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
                u) /\
        q IN hopf_points (r,s,w) (h,u)
        ==> ring_sum w b
             (\y. ring_mul w (q y)
                   (group_pow
                     (hopf_point_group (r,cartier_ring (r,s) h (d,e),w)
                       ((\a. RESTRICTION (ring_carrier s)
                               (\x. ring_mul r a (e x))),u)
                       (cartier_comul (r,s) h,(\ph. ph (ring_1 s)),
                        dual_module_map (algebra_module (r,s) h) i))
                     ph n (l y))) =
            ring_pow w (ring_sum w b (\y. ring_mul w (q y) (ph(l y)))) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET ring_carrier s` ASSUME_TAC THENL
   [UNDISCH_TAC `module_basis r (algebra_module (r,s) (h:A->B)) b` THEN
    REWRITE_TAC[algebra_module] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `b:B->bool`] CARTIER_DUAL_HOPF_ALGEBRA)
                     THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `cartier_ring (r,s) (h:A->B) (d,e)`; `w:W ring`;
                 `\a. RESTRICTION (ring_carrier s)
                        (\x. ring_mul r a ((e:B->A) x))`;
                 `u:A->W`; `cartier_comul (r,s) (h:A->B)`;
                 `\ph:B->A. ph (ring_1 s)`;
                 `dual_module_map (algebra_module (r,s) (h:A->B)) (i:B->B)`]
    HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(s,w) (q:B->W) /\
                !a. a IN ring_carrier r ==> q((h:A->B) a) = (u:A->W) a`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(q:B->W) IN hopf_points (r,s,w) (h:A->B,u:A->W)` THEN
    SIMP_TAC[IN_HOPF_POINTS; algebra_homomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,s) (h:A->B)` ASSUME_TAC THENL
   [UNDISCH_TAC `hopf_algebra (r,s) (h:A->B) (d,e,i)` THEN
    SIMP_TAC[hopf_algebra];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_ALGEBRA_MODULE) THEN
  SUBGOAL_THEN
   `!y:B. y IN b ==> (l:B->B->A) y (ring_1 s) IN ring_carrier r`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `!y:B. y IN b
            ==> (l:B->B->A) y IN
                group_carrier(FST(dual_module r
                                   (algebra_module (r,s) (h:A->B))))` THEN
    DISCH_THEN(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[IN_DUAL_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
    STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[RING_1];
    ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[group_pow; ring_pow] THENL
   [TRANS_TAC EQ_TRANS `(q:B->W) (ring_1 s)` THEN CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[]] THEN
    FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
      [MATCH_MP th (ISPEC `s:B ring` RING_1)]) o check (fun th ->
        is_forall(concl th) && free_in `ring_sum:(B
            ring)->(B->bool)->(B->B)->B` (concl th) &&
        free_in `l:B->B->A` (concl th))) THEN
    SUBGOAL_THEN
     `!y. y IN b
          ==> ring_mul s ((h:A->B)((l:B->B->A) y (ring_1 s))) y IN
              ring_carrier s`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[];
        ASM SET_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUM
                  (ASSUME `ring_homomorphism(s,w) (q:B->W)`)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier s` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->B)((l:B->B->A) y (ring_1 s)) IN ring_carrier s`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION; o_THM; RING_1;
                 MATCH_MP RING_HOMOMORPHISM_MUL
                  (ASSUME `ring_homomorphism(s,w) (q:B->W)`)] THEN
    SUBGOAL_THEN
     `(q:B->W) y IN ring_carrier w /\
      (u:A->W)((l:B->B->A) y (ring_1 s)) IN ring_carrier w`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
       [EXISTS_TAC `s:B ring`; EXISTS_TAC `r:A ring`] THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[RING_MUL_SYM]];
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                   `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`;
                   `l:B->B->A`; `ph:(B->A)->W`;
                   `group_pow (hopf_point_group (r,cartier_ring (r,s) (h:A->B)
                       (d,e),w:W ring)
                   ((\a. RESTRICTION (ring_carrier s)
                           (\x. ring_mul r a ((e:B->A) x))),u:A->W)
                   (cartier_comul (r,s) h,(\ph:B->A. ph (ring_1 s)),
                    dual_module_map (algebra_module (r,s) h) (i:B->B))) ph
                        n:(B->A)->W`; `q:B->W`]
      CARTIER_PAIRING_MUL_LEFT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MP_TAC(ISPECL [`hopf_point_group (r,cartier_ring (r,s) (h:A->B)
         (d,e),w:W ring)
                   ((\a. RESTRICTION (ring_carrier s)
                           (\x. ring_mul r a ((e:B->A) x))),u:A->W)
                   (cartier_comul (r,s) h,(\ph:B->A. ph (ring_1 s)),
                    dual_module_map (algebra_module (r,s) h) (i:B->B))`;
                        `ph:(B->A)->W`; `n:num`] GROUP_POW) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]]);;

let HOPF_POINTS_PADIC_INERTIA_CYCLOTOMIC_EXTENSION = prove
 (`!p (c:C ring) h g (s:B ring) hs d e i b k n (chi:(C->C)->num).
        prime p /\ 3 <= p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
        hopf_cocommutative (padic_integer_ring p,s) hs d /\
        FINITE b /\
        module_basis (padic_integer_ring p)
         (algebra_module (padic_integer_ring p,s) hs) b /\
        (!q. q IN hopf_points (padic_integer_ring p,s,c)
                   (hs,h o padic_integer_inclusion p)
             ==> group_pow (hopf_point_group (padic_integer_ring p,s,c)
                             (hs,h o padic_integer_inclusion p) (d,e,i))
                   q (p EXP k) =
                 group_id (hopf_point_group (padic_integer_ring p,s,c)
                            (hs,h o padic_integer_inclusion p) (d,e,i))) /\
        n subgroup_of hopf_point_group (padic_integer_ring p,s,c)
                        (hs,h o padic_integer_inclusion p) (d,e,i) /\
        (!t z. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               z IN ring_carrier c /\ ring_pow c z (p EXP k) = ring_1 c
               ==> t z = ring_pow c z (chi t)) /\
        (!t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               q IN n
               ==> hopf_point_action s t q =
                   group_pow (hopf_point_group (padic_integer_ring p,s,c)
                               (hs,h o padic_integer_inclusion p) (d,e,i))
                     q (chi t)) /\
        (!t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               q IN hopf_points (padic_integer_ring p,s,c)
                     (hs,h o padic_integer_inclusion p)
               ==> group_div (hopf_point_group (padic_integer_ring p,s,c)
                               (hs,h o padic_integer_inclusion p) (d,e,i))
                     (hopf_point_action s t q)
                     (group_pow (hopf_point_group (padic_integer_ring p,s,c)
                                  (hs,h o padic_integer_inclusion p) (d,e,i))
                        q (chi t)) IN n)
        ==> !t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                      (h o padic_integer_inclusion p)) /\
                  (!y. y IN ring_carrier c /\ g y <= &1
                       ==> g(ring_sub c (t y) y) < &1) /\
                  q IN hopf_points (padic_integer_ring p,s,c)
                        (hs,h o padic_integer_inclusion p)
                  ==> hopf_point_action s t q =
                      group_pow (hopf_point_group (padic_integer_ring p,s,c)
                                  (hs,h o padic_integer_inclusion p) (d,e,i))
                        q (chi t)`,
  let has_const name th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = name))
        (concl th) in
  let USE_FACT lab tms =
    USE_THEN lab (fun th -> MP_TAC(SPECL tms th) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC]) in
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `u = (h:((num->int->bool)#(num->int->bool)->bool)->C) o
        padic_integer_inclusion p` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 ALGEBRAIC_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(c:C ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`padic_number_field p`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_INTEGER_RING_EMBEDDED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    CONJUNCT1 o CONJUNCT2) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                 `hs:(num->int->bool)->B`; `b:B->bool`]
    ALGEBRA_MODULE_DUAL_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:B->B->num->int->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                 `hs:(num->int->bool)->B`; `b:B->bool`]
    FINITE_FLAT_ALGEBRA_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET ring_carrier s` ASSUME_TAC THENL
   [UNDISCH_TAC `module_basis (padic_integer_ring p)
                  (algebra_module (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B)) b` THEN
    REWRITE_TAC[algebra_module] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                 `hs:(num->int->bool)->B`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`; `b:B->bool`]
    CARTIER_DUAL_HOPF_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `bd:(B->num->int->bool)->bool` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                 `hs:(num->int->bool)->B`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`] RING_HOMOMORPHISM_CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`;
                 `cartier_ring (padic_integer_ring p,s)
                   (hs:(num->int->bool)->B) (d,e)`;
                 `\a. RESTRICTION (ring_carrier s)
                        (\x. ring_mul (padic_integer_ring p) a
                              ((e:B->num->int->bool) x))`;
                 `bd:(B->num->int->bool)->bool`]
    FINITE_FLAT_ALGEBRA_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`;
                 `cartier_ring (padic_integer_ring p,s)
                   (hs:(num->int->bool)->B) (d,e)`; `c:C ring`;
                 `\a. RESTRICTION (ring_carrier s)
                        (\x. ring_mul (padic_integer_ring p) a
                              ((e:B->num->int->bool) x))`;
                 `u:(num->int->bool)->C`;
                 `cartier_comul (padic_integer_ring p,s)
                   (hs:(num->int->bool)->B)`;
                 `\ph:B->num->int->bool. ph (ring_1 s)`;
                 `dual_module_map (algebra_module (padic_integer_ring p,s)
                   (hs:(num->int->bool)->B)) (i:B->B)`;
                 `bd:(B->num->int->bool)->bool`] HOPF_POINTS_CARD_CHAR_0) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                 `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`; `b:B->bool`] HOPF_POINTS_CARD_CHAR_0) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                 `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`] HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`;
                 `cartier_ring (padic_integer_ring p,s)
                   (hs:(num->int->bool)->B) (d,e)`; `c:C ring`;
                 `\a. RESTRICTION (ring_carrier s)
                        (\x. ring_mul (padic_integer_ring p) a
                              ((e:B->num->int->bool) x))`;
                 `u:(num->int->bool)->C`;
                 `cartier_comul (padic_integer_ring p,s)
                   (hs:(num->int->bool)->B)`;
                 `\ph:B->num->int->bool. ph (ring_1 s)`;
                 `dual_module_map (algebra_module (padic_integer_ring p,s)
                   (hs:(num->int->bool)->B)) (i:B->B)`] HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC `sd = cartier_ring (padic_integer_ring p,s)
                     (hs:(num->int->bool)->B) (d,e)` THEN
  ABBREV_TAC `P = hopf_points (padic_integer_ring p,s,c)
                    (hs:(num->int->bool)->B,u:(num->int->bool)->C)` THEN
  ABBREV_TAC `Pd = hopf_points (padic_integer_ring p,sd,c)
                    ((\a. RESTRICTION (ring_carrier s)
                           (\x. ring_mul (padic_integer_ring p) a
                                 ((e:B->num->int->bool) x))),
                     u:(num->int->bool)->C)` THEN
  ABBREV_TAC `G = hopf_point_group (padic_integer_ring p,s,c)
                    (hs:(num->int->bool)->B,u:(num->int->bool)->C)
                    (d,e,i)` THEN
  ABBREV_TAC `Gd = hopf_point_group (padic_integer_ring p,sd,c)
                    ((\a. RESTRICTION (ring_carrier s)
                           (\x. ring_mul (padic_integer_ring p) a
                                 ((e:B->num->int->bool) x))),
                     u:(num->int->bool)->C)
                    (cartier_comul (padic_integer_ring p,s)
                      (hs:(num->int->bool)->B),
                     (\ph:B->num->int->bool. ph (ring_1 s)),
                     dual_module_map (algebra_module (padic_integer_ring p,s)
                       hs) (i:B->B))` THEN
  ABBREV_TAC `Gal = group_carrier(galois_group(padic_integer_ring p,c)
                                    (u:(num->int->bool)->C))` THEN
  ABBREV_TAC
   `pr = \(ph:(B->num->int->bool)->C) (q:B->C).
           ring_sum c b (\y. ring_mul c (q y)
                              (ph((l:B->B->num->int->bool) y)))` THEN
  SUBGOAL_THEN
   `!(ph:(B->num->int->bool)->C) (q:B->C).
        ring_sum c b (\y. ring_mul c (q y) (ph((l:B->B->num->int->bool) y))) =
        pr ph q`
  (LABEL_TAC "prdef") THENL
   [EXPAND_TAC "pr" THEN REWRITE_TAC[]; ALL_TAC] THEN
FIRST_X_ASSUM(LABEL_TAC "Hdiv" o check (fun th ->
    is_forall(concl th) && has_const "group_div" th)) THEN
  FIRST_X_ASSUM(LABEL_TAC "Hn" o check (fun th ->
    is_forall(concl th) && free_in `n:(B->C)->bool` (concl th) &&
    not(has_const "group_div" th))) THEN
  FIRST_X_ASSUM(LABEL_TAC "Hcyc" o check (fun th ->
    is_forall(concl th) && free_in `chi:(C->C)->num` (concl th) &&
    has_const "ring_pow" th && not(has_const "hopf_point_action" th))) THEN
  FIRST_X_ASSUM(LABEL_TAC "Hord" o check (fun th ->
    is_forall(concl th) && free_in `k:num` (concl th) &&
    has_const "group_pow" th)) THEN
  SUBGOAL_THEN `!(ph:(B->num->int->bool)->C) (q:B->C). pr ph q IN ring_carrier
      (c:C ring)`
  (LABEL_TAC "P0") THENL
   [REWRITE_TAC[GSYM(ASSUME `!(ph:(B->num->int->bool)->C) (q:B->C).
        ring_sum c b (\y. ring_mul c (q y) (ph((l:B->B->num->int->bool) y))) =
        pr ph q`); RING_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_id G IN (P:(B->C)->bool) /\
                group_id Gd IN (Pd:((B->num->int->bool)->C)->bool)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `G:(B->C) group` GROUP_ID) THEN
    MP_TAC(ISPEC `Gd:((B->num->int->bool)->C) group` GROUP_ID) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(ph:(B->num->int->bool)->C) (q:B->C) m.
        ph IN Pd /\ q IN P
        ==> pr ph (group_pow G q m) = ring_pow (c:C ring) (pr ph q) m`
  (LABEL_TAC "P2") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                   `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                   `d:B->(B#B->num->int->bool)->bool`;
                   `e:B->num->int->bool`; `i:B->B`; `b:B->bool`;
                   `l:B->B->num->int->bool`; `ph:(B->num->int->bool)->C`;
                   `q:B->C`; `m:num`] CARTIER_PAIRING_POW) THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(ph:(B->num->int->bool)->C) (q:B->C) m.
        ph IN Pd /\ q IN P
        ==> pr (group_pow Gd ph m) q = ring_pow (c:C ring) (pr ph q) m`
  (LABEL_TAC "P3") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                   `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                   `d:B->(B#B->num->int->bool)->bool`;
                   `e:B->num->int->bool`; `i:B->B`; `b:B->bool`;
                   `l:B->B->num->int->bool`; `ph:(B->num->int->bool)->C`;
                   `q:B->C`; `m:num`] CARTIER_PAIRING_POW_LEFT) THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(ph:(B->num->int->bool)->C). ph IN Pd ==> pr ph (group_id (G:(B->C)
       group)) = ring_1 (c:C ring)`
  (LABEL_TAC "P1") THENL
   [X_GEN_TAC `ph:(B->num->int->bool)->C` THEN DISCH_TAC THEN
    USE_THEN "P2" (MP_TAC o SPECL [`ph:(B->num->int->bool)->C`;
                                   `group_id G:B->C`; `0`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[group_pow; RING_POW_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q:B->C. q IN P
             ==> pr (group_id (Gd:((B->num->int->bool)->C) group)) q =
                 ring_1 (c:C ring)`
  (LABEL_TAC "P1d") THENL
   [X_GEN_TAC `q:B->C` THEN DISCH_TAC THEN
    USE_THEN "P3" (MP_TAC o SPECL [`group_id Gd:(B->num->int->bool)->C`;
                                   `q:B->C`; `0`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[group_pow; RING_POW_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(ph:(B->num->int->bool)->C) (q:B->C).
        ph IN Pd /\ q IN P
        ==> ring_pow (c:C ring) (pr ph q) (p EXP k) = ring_1 c`
  (LABEL_TAC "P4") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "P2" (MP_TAC o SPECL [`ph:(B->num->int->bool)->C`;
                                   `q:B->C`; `p EXP k`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    SUBGOAL_THEN `group_pow G (q:B->C) (p EXP k) = group_id G` SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; USE_THEN "P1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:C->C. t IN Gal
             ==> ring_homomorphism(c,c) t /\
                 (!z. z IN ring_carrier c ==> t z IN ring_carrier c)`
  (LABEL_TAC "GalHom") THENL
   [X_GEN_TAC `t:C->C` THEN EXPAND_TAC "Gal" THEN
    REWRITE_TAC[IN_GALOIS_GROUP] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(c,c) (t:C->C)` ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(ph:(B->num->int->bool)->C) (q1:B->C) q2.
        ph IN Pd /\ q1 IN P /\ q2 IN P
        ==> pr ph (group_mul G q1 q2) =
            ring_mul (c:C ring) (pr ph q1) (pr ph q2)`
  (LABEL_TAC "P5") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                   `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                   `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                   `i:B->B`] HOPF_POINT_GROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                   `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                   `d:B->(B#B->num->int->bool)->bool`;
                   `e:B->num->int->bool`; `i:B->B`; `b:B->bool`;
                   `l:B->B->num->int->bool`; `ph:(B->num->int->bool)->C`;
                   `q1:B->C`; `q2:B->C`] CARTIER_PAIRING_MUL_RIGHT) THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(ph1:(B->num->int->bool)->C) ph2 (q:B->C).
        ph1 IN Pd /\ ph2 IN Pd /\ q IN P
        ==> pr (group_mul Gd ph1 ph2) q =
            ring_mul (c:C ring) (pr ph1 q) (pr ph2 q)`
  (LABEL_TAC "P5d") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`padic_integer_ring p`;
                   `cartier_ring (padic_integer_ring p,s)
                     (hs:(num->int->bool)->B) (d,e)`; `c:C ring`;
                   `\a. RESTRICTION (ring_carrier s)
                          (\x. ring_mul (padic_integer_ring p) a
                                ((e:B->num->int->bool) x))`;
                   `u:(num->int->bool)->C`;
                   `cartier_comul (padic_integer_ring p,s)
                     (hs:(num->int->bool)->B)`;
                   `\ph:B->num->int->bool. ph (ring_1 s)`;
                   `dual_module_map (algebra_module (padic_integer_ring p,s)
                     (hs:(num->int->bool)->B)) (i:B->B)`] HOPF_POINT_GROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                   `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                   `d:B->(B#B->num->int->bool)->bool`;
                   `e:B->num->int->bool`; `i:B->B`; `b:B->bool`;
                   `l:B->B->num->int->bool`; `ph1:(B->num->int->bool)->C`;
                   `ph2:(B->num->int->bool)->C`; `q:B->C`]
      CARTIER_PAIRING_MUL_LEFT) THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t (ph:(B->num->int->bool)->C) (q:B->C).
        t IN Gal /\ ph IN Pd /\ q IN P
        ==> pr (hopf_point_action sd t ph) (hopf_point_action s t q) =
            t (pr ph q)`
  (LABEL_TAC "P6") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "GalHom" (MP_TAC o SPEC `t:C->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                   `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                   `d:B->(B#B->num->int->bool)->bool`;
                   `e:B->num->int->bool`; `i:B->B`; `b:B->bool`;
                   `l:B->B->num->int->bool`; `ph:(B->num->int->bool)->C`;
                   `q:B->C`; `t:C->C`] CARTIER_PAIRING_GALOIS) THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(q:B->C) q'.
        q IN P /\ q' IN P /\
        (!ph:(B->num->int->bool)->C. ph IN Pd ==> pr ph q = (pr ph q':C))
        ==> q = q'`
  (LABEL_TAC "P7") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                   `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                   `d:B->(B#B->num->int->bool)->bool`;
                   `e:B->num->int->bool`; `i:B->B`; `b:B->bool`;
                   `l:B->B->num->int->bool`; `q:B->C`; `q':B->C`]
      CARTIER_PAIRING_SEPARATES_POINTS) THEN
    ASM_REWRITE_TAC[LE_REFL; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(ph:(B->num->int->bool)->C) ph'.
        ph IN Pd /\ ph' IN Pd /\
        (!q:B->C. q IN P ==> pr ph q = (pr ph' q:C))
        ==> ph = ph'`
  (LABEL_TAC "P7d") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                   `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                   `d:B->(B#B->num->int->bool)->bool`;
                   `e:B->num->int->bool`; `i:B->B`; `b:B->bool`;
                   `l:B->B->num->int->bool`; `ph:(B->num->int->bool)->C`;
                   `ph':(B->num->int->bool)->C`]
      CARTIER_PAIRING_SEPARATES_DUAL_POINTS) THEN
    ASM_REWRITE_TAC[LE_REFL; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t (ph:(B->num->int->bool)->C) (q:B->C).
        t IN Gal /\
        (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
             ==> g(ring_sub c (t y) y) < &1) /\
        ph IN Pd /\ q IN P
        ==> t (pr ph q) = ring_pow (c:C ring) (pr ph q) (chi t)`
  (LABEL_TAC "P8") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      free_in `chi:(C->C)->num` (concl th) &&
      free_in `ring_pow:C ring->C->num->C` (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(ph:(B->num->int->bool)->C) (q:B->C).
        ph IN Pd /\ q IN P ==> ~(pr ph q = ring_0 (c:C ring))`
  (LABEL_TAC "P9") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "P4" (MP_TAC o SPECL [`ph:(B->num->int->bool)->C`; `q:B->C`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[RING_POW_ZERO; EXP_EQ_0] THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
    MESON_TAC[FIELD_NONTRIVIAL; ASSUME `field(c:C ring)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(n:(B->C)->bool) SUBSET P` ASSUME_TAC THENL
   [UNDISCH_TAC `(n:(B->C)->bool) subgroup_of G` THEN
    ASM_SIMP_TAC[subgroup_of];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:B->C. x IN P /\ y IN P ==> group_mul G (group_div G x y) y = x`
  (LABEL_TAC "divmul") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(x:B->C) IN group_carrier G /\ y IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[group_div] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                 GROUP_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:(B->num->int->bool)->C.
        x IN Pd /\ y IN Pd ==> group_mul Gd (group_div Gd x y) y = x`
  (LABEL_TAC "divmuld") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(x:(B->num->int->bool)->C) IN group_carrier Gd /\
                  y IN group_carrier Gd`
    STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[group_div] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                 GROUP_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t (q:B->C). t IN Gal /\ q IN P ==> hopf_point_action s t q IN P`
  (LABEL_TAC "actP") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                   `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                   `t:C->C`; `q:B->C`] HOPF_POINT_ACTION) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t (ph:(B->num->int->bool)->C).
        t IN Gal /\ ph IN Pd ==> hopf_point_action sd t ph IN Pd`
  (LABEL_TAC "actPd") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `sd:(B->num->int->bool) ring`;
                   `c:C ring`;
                   `\a. RESTRICTION (ring_carrier s)
                          (\x. ring_mul (padic_integer_ring p) a
                                ((e:B->num->int->bool) x))`;
                   `u:(num->int->bool)->C`;
                   `t:C->C`; `ph:(B->num->int->bool)->C`] HOPF_POINT_ACTION)
                       THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN Gal
        ==> (!q:B->C. q IN P ==> ?q0. q0 IN P /\ hopf_point_action s t q0 = q)
            /\
            (!q1 q2:B->C. q1 IN P /\ q2 IN P /\
                          hopf_point_action s t q1 = hopf_point_action s t q2
                          ==> q1 = q2)`
  (LABEL_TAC "autP") THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                   `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                   `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                   `i:B->B`; `t:C->C`] HOPF_POINT_ACTION_AUTOMORPHISM) THEN
    ASM_REWRITE_TAC[group_automorphism; GROUP_ISOMORPHISM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `IMAGE (hopf_point_action s (t:C->C)) P = (P:(B->C)->bool)` THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!q:B->C. q IN n ==> q IN P` (LABEL_TAC "nP") THENL
   [UNDISCH_TAC `(n:(B->C)->bool) SUBSET P` THEN REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC
   `nd = {ph:(B->num->int->bool)->C |
          ph IN Pd /\ !q:B->C. q IN n ==> pr ph q = ring_1 (c:C ring)}` THEN
  SUBGOAL_THEN
   `!t (ph:(B->num->int->bool)->C).
        t IN Gal /\
        (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
             ==> g(ring_sub c (t y) y) < &1) /\
        ph IN nd
        ==> hopf_point_action sd t ph = ph`
  (LABEL_TAC "fixnd") THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "nd" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN
    USE_THEN "P7d" MATCH_MP_TAC THEN
    USE_FACT "actPd" [`t:C->C`; `ph:(B->num->int->bool)->C`] THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `q:B->C` THEN DISCH_TAC THEN
    USE_THEN "autP" (MP_TAC o SPEC `t:C->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `q:B->C` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `q0:B->C`
      (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
    USE_FACT "actP" [`t:C->C`; `q0:B->C`] THEN
    SUBGOAL_THEN `group_pow G (q0:B->C) (chi(t:C->C)) IN P` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G:(B->C) group`; `q0:B->C`; `chi(t:C->C):num`]
        GROUP_POW) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_FACT "Hdiv" [`t:C->C`; `q0:B->C`] THEN
    USE_FACT "nP" [`group_div G (hopf_point_action s t (q0:B->C))
                       (group_pow G q0 (chi(t:C->C)))`] THEN
    USE_FACT "divmul" [`hopf_point_action s t (q0:B->C)`;
                       `group_pow G (q0:B->C) (chi(t:C->C))`] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th])
        THEN
    USE_FACT "P5" [`ph:(B->num->int->bool)->C`;
                   `group_div G (hopf_point_action s t (q0:B->C))
                      (group_pow G q0 (chi(t:C->C)))`;
                   `group_pow G (q0:B->C) (chi(t:C->C))`] THEN
    USE_FACT "P6" [`t:C->C`; `ph:(B->num->int->bool)->C`; `q0:B->C`] THEN
    USE_FACT "P8" [`t:C->C`; `ph:(B->num->int->bool)->C`; `q0:B->C`] THEN
    USE_FACT "P2" [`ph:(B->num->int->bool)->C`; `q0:B->C`; `chi(t:C->C):num`]
        THEN
    SUBGOAL_THEN
     `pr (ph:(B->num->int->bool)->C)
        (group_div G (hopf_point_action s t (q0:B->C))
           (group_pow G q0 (chi(t:C->C)))) = ring_1 (c:C ring)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && free_in `n:(B->C)->bool` (concl th) &&
        free_in `pr:((B->num->int->bool)->C)->(B->C)->C` (concl th))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_LID; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN Gal /\
        (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
             ==> g(ring_sub c (t y) y) < &1)
        ==> !q:B->C. q IN n ==> ?q1. q1 IN n /\ hopf_point_action s t q1 = q`
  (LABEL_TAC "surjn") THENL
   [X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`n:(B->C)->bool`; `hopf_point_action (s:B ring) (t:C->C)`]
      SURJECTIVE_IFF_INJECTIVE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `P:(B->C)->bool` THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `q1:B->C` THEN
        DISCH_TAC THEN USE_FACT "Hn" [`t:C->C`; `q1:B->C`] THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBGROUP_POW THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      MAP_EVERY X_GEN_TAC [`x:B->C`; `y:B->C`] THEN STRIP_TAC THEN
      USE_THEN "autP" (MP_TAC o SPEC `t:C->C`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
      USE_THEN "nP" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t (ph:(B->num->int->bool)->C).
        t IN Gal /\
        (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
             ==> g(ring_sub c (t y) y) < &1) /\
        ph IN Pd
        ==> group_div Gd (hopf_point_action sd t ph) ph IN nd`
  (LABEL_TAC "dispnd") THENL
   [REPEAT STRIP_TAC THEN
    USE_FACT "actPd" [`t:C->C`; `ph:(B->num->int->bool)->C`] THEN
    SUBGOAL_THEN
     `group_div Gd (hopf_point_action sd t (ph:(B->num->int->bool)->C)) ph
      IN Pd`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`Gd:((B->num->int->bool)->C) group`;
                     `hopf_point_action sd t (ph:(B->num->int->bool)->C)`;
                     `ph:(B->num->int->bool)->C`] GROUP_DIV) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "nd" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `q:B->C` THEN DISCH_TAC THEN
    USE_FACT "nP" [`q:B->C`] THEN
    SUBGOAL_THEN
     `pr (hopf_point_action sd t (ph:(B->num->int->bool)->C)) (q:B->C) =
      (pr ph q:C)`
    ASSUME_TAC THENL
     [USE_THEN "surjn" (MP_TAC o SPEC `t:C->C`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `q:B->C`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `q1:B->C`
        (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
      USE_FACT "nP" [`q1:B->C`] THEN
      USE_FACT "P6" [`t:C->C`; `ph:(B->num->int->bool)->C`; `q1:B->C`] THEN
      USE_FACT "P8" [`t:C->C`; `ph:(B->num->int->bool)->C`; `q1:B->C`] THEN
      USE_FACT "Hn" [`t:C->C`; `q1:B->C`] THEN
      USE_FACT "P2" [`ph:(B->num->int->bool)->C`; `q1:B->C`;
                     `chi(t:C->C):num`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_FACT "P9" [`ph:(B->num->int->bool)->C`; `q:B->C`] THEN
    USE_FACT "divmuld" [`hopf_point_action sd t (ph:(B->num->int->bool)->C)`;
                        `ph:(B->num->int->bool)->C`] THEN
    USE_FACT "P5d"
     [`group_div Gd (hopf_point_action sd t (ph:(B->num->int->bool)->C)) ph`;
      `ph:(B->num->int->bool)->C`; `q:B->C`] THEN
    SUBGOAL_THEN
     `ring_mul (c:C ring)
        (pr (group_div Gd (hopf_point_action sd t
               (ph:(B->num->int->bool)->C)) ph) (q:B->C))
        (pr ph q) = pr ph q`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && has_const "ring_mul" th &&
        has_const "group_mul" th)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC [`c:C ring`; `pr (ph:(B->num->int->bool)->C)
        (q:B->C):C`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_1; RING_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ph:(B->num->int->bool)->C.
        ph IN Pd ==> group_pow Gd ph (p EXP k) = group_id Gd`
  (LABEL_TAC "ordd") THENL
   [X_GEN_TAC `ph:(B->num->int->bool)->C` THEN DISCH_TAC THEN
    USE_THEN "P7d" MATCH_MP_TAC THEN
    SUBGOAL_THEN `group_pow Gd (ph:(B->num->int->bool)->C) (p EXP k) IN Pd`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`Gd:((B->num->int->bool)->C) group`;
                     `ph:(B->num->int->bool)->C`; `p EXP k`] GROUP_POW) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:B->C` THEN DISCH_TAC THEN
    USE_FACT "P3" [`ph:(B->num->int->bool)->C`; `q:B->C`; `p EXP k`] THEN
    USE_FACT "P4" [`ph:(B->num->int->bool)->C`; `q:B->C`] THEN
    USE_FACT "P1d" [`q:B->C`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`;
                 `sd:(B->num->int->bool) ring`;
                 `\a. RESTRICTION (ring_carrier s)
                        (\x. ring_mul (padic_integer_ring p) a
                              ((e:B->num->int->bool) x))`;
                 `cartier_comul (padic_integer_ring p,s)
                   (hs:(num->int->bool)->B)`;
                 `\ph:B->num->int->bool. ph (ring_1 s)`;
                 `dual_module_map (algebra_module (padic_integer_ring p,s)
                   (hs:(num->int->bool)->B)) (i:B->B)`;
                 `bd:(B->num->int->bool)->bool`; `k:num`;
                 `nd:((B->num->int->bool)->C)->bool`]
    HOPF_POINTS_PADIC_INERTIA_TRIVIAL_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "K1d")] THEN
  MAP_EVERY X_GEN_TAC [`t:C->C`; `q:B->C`] THEN STRIP_TAC THEN
  USE_THEN "P7" MATCH_MP_TAC THEN
  USE_FACT "actP" [`t:C->C`; `q:B->C`] THEN
  SUBGOAL_THEN `group_pow G (q:B->C) (chi(t:C->C)) IN P` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:(B->C) group`; `q:B->C`; `chi(t:C->C):num`]
      GROUP_POW) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `ph:(B->num->int->bool)->C` THEN DISCH_TAC THEN
  USE_FACT "K1d" [`t:C->C`; `ph:(B->num->int->bool)->C`] THEN
  USE_FACT "P6" [`t:C->C`; `ph:(B->num->int->bool)->C`; `q:B->C`] THEN
  USE_FACT "P8" [`t:C->C`; `ph:(B->num->int->bool)->C`; `q:B->C`] THEN
  USE_FACT "P2" [`ph:(B->num->int->bool)->C`; `q:B->C`; `chi(t:C->C):num`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
   `hopf_point_action sd t (ph:(B->num->int->bool)->C) = ph`]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Quotient and closure models and chains of points.                         *)
(* ------------------------------------------------------------------------- *)

let HOPF_POINTS_PADIC_INERTIA_QUOTIENT_TRIVIAL = prove
 (`!p (c:C ring) h g (s:B ring) hs d e i b k N q.
        prime p /\ 3 <= p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
        hopf_cocommutative (padic_integer_ring p,s) hs d /\
        FINITE b /\
        module_basis (padic_integer_ring p)
         (algebra_module (padic_integer_ring p,s) hs) b /\
        (!q. q IN hopf_points (padic_integer_ring p,s,c)
                   (hs,h o padic_integer_inclusion p)
             ==> group_pow (hopf_point_group (padic_integer_ring p,s,c)
                             (hs,h o padic_integer_inclusion p) (d,e,i))
                   q (p EXP k) =
                 group_id (hopf_point_group (padic_integer_ring p,s,c)
                            (hs,h o padic_integer_inclusion p) (d,e,i))) /\
        N subgroup_of hopf_point_group (padic_integer_ring p,s,c)
                        (hs,h o padic_integer_inclusion p) (d,e,i) /\
        (!t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               q IN N
               ==> hopf_point_action s t q IN N) /\
        q IN hopf_points (padic_integer_ring p,s,c)
              (hs,h o padic_integer_inclusion p) /\
        (!x. x IN ring_carrier s
             ==> g(ring_sub c (q x) ((h o padic_integer_inclusion p)(e x)))
                 < &1) /\
        (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                 (h o padic_integer_inclusion p)) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1)
             ==> group_div (hopf_point_group (padic_integer_ring p,s,c)
                             (hs,h o padic_integer_inclusion p) (d,e,i))
                   (hopf_point_action s t q) q IN N)
        ==> q IN N`,
  let has_const name th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = name))
        (concl th) in
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `u = (h:((num->int->bool)#(num->int->bool)->bool)->C) o
        padic_integer_inclusion p` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    galois_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 ALGEBRAIC_IMP_FIELD_EXTENSION; galois_extension;
                 ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                 SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(c:C ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`padic_number_field p`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_INTEGER_RING_EMBEDDED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  SUBGOAL_THEN `PID(padic_integer_ring p)` ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` INTEGER_ADIC_COMPLETION) THEN
    ASM_SIMP_TAC[DVR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier c /\
        (!t. t IN group_carrier(galois_group(padic_integer_ring p,c) u)
             ==> t y = y)
        ==> ?a b. a IN ring_carrier(padic_integer_ring p) /\
                  b IN ring_carrier(padic_integer_ring p) /\
                  ~(b = ring_0(padic_integer_ring p)) /\
                  ring_mul c (u b) y = (u:(num->int->bool)->C) a`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `padic_number_field p`;
                   `c:C ring`; `padic_integer_inclusion p`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`; `y:C`]
      FIELD_OF_FRACTIONS_GALOIS_DESCENT) THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                 `hs:(num->int->bool)->B`; `b:B->bool`]
    FINITE_FLAT_ALGEBRA_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                 `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`; `b:B->bool`] HOPF_POINTS_SEPARATE_CHAR_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                 `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`] HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                 `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`; `N:(B->C)->bool`] HOPF_INVARIANTS_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d':B->(B#B->num->int->bool)->bool`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                 `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`; `N:(B->C)->bool`] HOPF_INVARIANTS_SUBRING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(N:(B->C)->bool) subgroup_of
      hopf_point_group (padic_integer_ring p,s,c)
        (hs:(num->int->bool)->B,u:(num->int->bool)->C) (d,e,i)` THEN
    ASM_SIMP_TAC[subgroup_of];
    STRIP_TAC] THEN
  ABBREV_TAC `iv = hopf_invariants (padic_integer_ring p,s,c)
                     (hs:(num->int->bool)->B,u:(num->int->bool)->C) d
                     (N:(B->C)->bool)` THEN
  SUBGOAL_THEN `ring_carrier(subring_generated s iv) = (iv:B->bool) /\
                iv SUBSET ring_carrier s`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `subring_generated s (iv:B->bool)`;
                 `hs:(num->int->bool)->B`] FINITE_FLAT_ALGEBRA_PID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b':B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `subring_generated s (iv:B->bool)`;
                 `c:C ring`; `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                 `d':B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`] HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC `s' = subring_generated s (iv:B->bool)` THEN
  ABBREV_TAC `G = hopf_point_group (padic_integer_ring p,s,c)
                    (hs:(num->int->bool)->B,u:(num->int->bool)->C)
                    (d,e,i)` THEN
  ABBREV_TAC `G' = hopf_point_group (padic_integer_ring p,s',c)
                    (hs:(num->int->bool)->B,u:(num->int->bool)->C)
                    (d',e,i)` THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_epimorphism] o
    check (fun th -> has_const "group_epimorphism" th)) THEN
  MP_TAC(ISPECL [`G:(B->C) group`; `G':(B->C) group`;
                 `RESTRICTION (iv:B->bool):(B->C)->B->C`]
    GROUP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION iv (q:B->C) IN
    hopf_points (padic_integer_ring p,s',c)
     (hs:(num->int->bool)->B,u:(num->int->bool)->C)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && has_const "hopf_points" th &&
      has_const "RESTRICTION" th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                            (u:(num->int->bool)->C)) /\
        (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
             ==> g(ring_sub c (t y) y) < &1)
        ==> hopf_point_action s' t (RESTRICTION iv (q:B->C)) =
            RESTRICTION iv q`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
      has_const "hopf_invariants" th = false && has_const "RESTRICTION" th &&
      has_const "hopf_point_action" th && not(has_const "group_div" th)
      then MP_TAC(SPECL [`t:C->C`; `q:B->C`] th) else failwith "") THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    SUBGOAL_THEN
     `hopf_point_action s t (q:B->C) IN
      hopf_points (padic_integer_ring p,s,c)
       (hs:(num->int->bool)->B,u:(num->int->bool)->C)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HOPF_POINT_ACTION THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_div G (hopf_point_action s t (q:B->C)) q IN
      group_kernel (G,G') (RESTRICTION (iv:B->bool))`
    MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && has_const "group_div" th)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G':(B->C) group`;
                   `RESTRICTION iv (hopf_point_action s t (q:B->C))`;
                   `RESTRICTION iv (q:B->C)`] GROUP_DIV_EQ_ID) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && has_const "hopf_points" th &&
        has_const "RESTRICTION" th)) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL [`G:(B->C) group`; `G':(B->C) group`;
                   `RESTRICTION (iv:B->bool):(B->C)->B->C`]
      GROUP_HOMOMORPHISM_DIV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`hopf_point_action s t (q:B->C)`; `q:B->C`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow G' (RESTRICTION iv (q:B->C)) (p EXP k) = group_id G'`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:(B->C) group`; `G':(B->C) group`;
                   `RESTRICTION (iv:B->bool):(B->C)->B->C`]
      GROUP_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`q:B->C`; `p EXP k`]) THEN
    MP_TAC(ISPECL [`RESTRICTION (iv:B->bool):(B->C)->B->C`; `G:(B->C) group`;
                   `G':(B->C) group`] GROUP_HOMOMORPHISM_OF_ID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN iv
        ==> (g:C->real)(ring_sub c (RESTRICTION iv (q:B->C) x)
               ((u:(num->int->bool)->C)((e:B->num->int->bool) x))) < &1`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && free_in `q:B->C` (concl th))) THEN
    UNDISCH_TAC `(iv:B->bool) SUBSET ring_carrier s` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `RESTRICTION iv (q:B->C) = group_id G'` MP_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`; `s':B ring`; `hs:(num->int->bool)->B`;
                   `d':B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                   `i:B->B`; `b':B->bool`; `RESTRICTION iv (q:B->C)`; `k:num`]
      HOPF_POINTS_PADIC_INERTIA_FIXED_TRIVIAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && has_const "group_kernel" th)) THEN
  REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN ASM_REWRITE_TAC[]);;

let HOPF_POINTS_PADIC_INERTIA_CYCLOTOMIC_SUBGROUP = prove
 (`!p (c:C ring) h g (s:B ring) hs d e i b k P0 n (chi:(C->C)->num).
        prime p /\ 3 <= p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
        hopf_cocommutative (padic_integer_ring p,s) hs d /\
        FINITE b /\
        module_basis (padic_integer_ring p)
         (algebra_module (padic_integer_ring p,s) hs) b /\
        (!q. q IN hopf_points (padic_integer_ring p,s,c)
                   (hs,h o padic_integer_inclusion p)
             ==> group_pow (hopf_point_group (padic_integer_ring p,s,c)
                             (hs,h o padic_integer_inclusion p) (d,e,i))
                   q (p EXP k) =
                 group_id (hopf_point_group (padic_integer_ring p,s,c)
                            (hs,h o padic_integer_inclusion p) (d,e,i))) /\
        P0 subgroup_of hopf_point_group (padic_integer_ring p,s,c)
                         (hs,h o padic_integer_inclusion p) (d,e,i) /\
        (!t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               q IN P0
               ==> hopf_point_action s t q IN P0) /\
        n subgroup_of hopf_point_group (padic_integer_ring p,s,c)
                        (hs,h o padic_integer_inclusion p) (d,e,i) /\
        n SUBSET P0 /\
        (!t z. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               z IN ring_carrier c /\ ring_pow c z (p EXP k) = ring_1 c
               ==> t z = ring_pow c z (chi t)) /\
        (!t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               q IN n
               ==> hopf_point_action s t q =
                   group_pow (hopf_point_group (padic_integer_ring p,s,c)
                               (hs,h o padic_integer_inclusion p) (d,e,i))
                     q (chi t)) /\
        (!t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               q IN P0
               ==> group_div (hopf_point_group (padic_integer_ring p,s,c)
                               (hs,h o padic_integer_inclusion p) (d,e,i))
                     (hopf_point_action s t q)
                     (group_pow (hopf_point_group (padic_integer_ring p,s,c)
                                  (hs,h o padic_integer_inclusion p) (d,e,i))
                        q (chi t)) IN n)
        ==> !t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                      (h o padic_integer_inclusion p)) /\
                  (!y. y IN ring_carrier c /\ g y <= &1
                       ==> g(ring_sub c (t y) y) < &1) /\
                  q IN P0
                  ==> hopf_point_action s t q =
                      group_pow (hopf_point_group (padic_integer_ring p,s,c)
                                  (hs,h o padic_integer_inclusion p) (d,e,i))
                        q (chi t)`,
  let has_const name th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = name))
        (concl th) in
  let USE_FACT lab tms =
    USE_THEN lab (fun th -> MP_TAC(SPECL tms th) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC]) in
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `u = (h:((num->int->bool)#(num->int->bool)->bool)->C) o
        padic_integer_inclusion p` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    galois_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 ALGEBRAIC_IMP_FIELD_EXTENSION; galois_extension;
                 ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                 SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(c:C ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`padic_number_field p`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_INTEGER_RING_EMBEDDED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  SUBGOAL_THEN `PID(padic_integer_ring p)` ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` INTEGER_ADIC_COMPLETION) THEN
    ASM_SIMP_TAC[DVR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier c /\
        (!t. t IN group_carrier(galois_group(padic_integer_ring p,c) u)
             ==> t y = y)
        ==> ?a b. a IN ring_carrier(padic_integer_ring p) /\
                  b IN ring_carrier(padic_integer_ring p) /\
                  ~(b = ring_0(padic_integer_ring p)) /\
                  ring_mul c (u b) y = (u:(num->int->bool)->C) a`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `padic_number_field p`;
                   `c:C ring`; `padic_integer_inclusion p`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`; `y:C`]
      FIELD_OF_FRACTIONS_GALOIS_DESCENT) THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                 `hs:(num->int->bool)->B`; `b:B->bool`]
    FINITE_FLAT_ALGEBRA_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                 `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`; `b:B->bool`] HOPF_POINTS_SEPARATE_CHAR_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                 `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`] HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC `G = hopf_point_group (padic_integer_ring p,s,c)
                    (hs:(num->int->bool)->B,u:(num->int->bool)->C)
                    (d,e,i)` THEN
  FIRST_X_ASSUM(LABEL_TAC "Hdiv" o check (fun th ->
    is_forall(concl th) && has_const "group_div" th)) THEN
  FIRST_X_ASSUM(LABEL_TAC "Hn" o check (fun th ->
    is_forall(concl th) && free_in `n:(B->C)->bool` (concl th) &&
    not(has_const "group_div" th))) THEN
  FIRST_X_ASSUM(LABEL_TAC "Hcyc" o check (fun th ->
    is_forall(concl th) && free_in `chi:(C->C)->num` (concl th) &&
    has_const "ring_pow" th && not(has_const "hopf_point_action" th))) THEN
  FIRST_X_ASSUM(LABEL_TAC "Hord" o check (fun th ->
    is_forall(concl th) && free_in `k:num` (concl th) &&
    has_const "group_pow" th)) THEN
  FIRST_X_ASSUM(LABEL_TAC "HP0" o check (fun th ->
    is_forall(concl th) && free_in `P0:(B->C)->bool` (concl th) &&
    not(has_const "group_div" th))) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                 `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`; `P0:(B->C)->bool`] HOPF_VANISHING_IDEAL_CLOSURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC `j = hopf_vanishing_ideal (s:B ring,c:C ring)
      (P0:(B->C)->bool)` THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `hs:(num->int->bool)->B`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`; `j:B->bool`] HOPF_ALGEBRA_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `hs:(num->int->bool)->B`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`; `j:B->bool`] HOPF_COCOMMUTATIVE_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                 `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`; `j:B->bool`] HOPF_POINT_GROUP_QUOTIENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  SUBGOAL_THEN `ring_ideal s (j:B->bool)` ASSUME_TAC THENL
   [UNDISCH_TAC `hopf_ideal (padic_integer_ring p,s) (hs:(num->int->bool)->B)
                   (d,e,i) (j:B->bool)` THEN SIMP_TAC[hopf_ideal];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ring_coset s (j:B->bool)) (ring_carrier s) SUBSET
    ring_carrier(quotient_ring s j)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:B ring`; `j:B->bool`] RING_HOMOMORPHISM_RING_COSET) THEN
    ASM_SIMP_TAC[ring_homomorphism];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [hopf_algebra] o
    check (fun th -> has_const "quotient_ring" th &&
                     has_const "hopf_algebra" th)) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `quotient_ring s (j:B->bool)`;
                 `ring_coset s (j:B->bool) o (hs:(num->int->bool)->B)`]
    FINITE_FLAT_ALGEBRA_PID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bj:(B->bool)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `quotient_ring s (j:B->bool)`;
                 `c:C ring`; `ring_coset s (j:B->bool) o
                     (hs:(num->int->bool)->B)`;
                 `u:(num->int->bool)->C`;
                 `hopf_quotient_comul (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B) d (j:B->bool)`;
                 `hopf_quotient_counit s (e:B->num->int->bool) (j:B->bool)`;
                 `hopf_quotient_antipode s (i:B->B) (j:B->bool)`]
    HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC `sj = quotient_ring s (j:B->bool)` THEN
  ABBREV_TAC `Pj = hopf_points (padic_integer_ring p,sj,c)
                    (ring_coset s (j:B->bool) o (hs:(num->int->bool)->B),
                     u:(num->int->bool)->C)` THEN
  ABBREV_TAC `Gj = hopf_point_group (padic_integer_ring p,sj,c)
                    (ring_coset s (j:B->bool) o (hs:(num->int->bool)->B),
                     u:(num->int->bool)->C)
                    (hopf_quotient_comul (padic_integer_ring p,s) hs d j,
                     hopf_quotient_counit s (e:B->num->int->bool) j,
                     hopf_quotient_antipode s (i:B->B) j)` THEN
  ABBREV_TAC `fj = \q:(B->bool)->C.
                     RESTRICTION (ring_carrier s) (q o ring_coset s
                         (j:B->bool))` THEN
  SUBGOAL_THEN
   `!q:(B->bool)->C.
       RESTRICTION (ring_carrier s) (q o ring_coset s (j:B->bool)) = fj q`
  (LABEL_TAC "Fdef") THENL [EXPAND_TAC "fj" THEN REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> has_const "group_monomorphism" th))
      THEN
  ASM_REWRITE_TAC[group_monomorphism] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "fjinj" o REWRITE_RULE[ASSUME
   `group_carrier Gj = (Pj:((B->bool)->C)->bool)`] o check (fun th ->
    is_forall(concl th) && free_in `fj:((B->bool)->C)->B->C` (concl th) &&
    not(has_const "RESTRICTION" th))) THEN
  SUBGOAL_THEN `!q:B->C. q IN P0 ==> q IN hopf_points (padic_integer_ring p,s,c)
                    (hs:(num->int->bool)->B,u:(num->int->bool)->C)`
  (LABEL_TAC "P0P") THENL
   [UNDISCH_TAC `(P0:(B->C)->bool) subgroup_of G` THEN
    ASM_SIMP_TAC[subgroup_of; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!q:B->C. q IN n ==> q IN P0` (LABEL_TAC "nP0") THENL
   [UNDISCH_TAC `(n:(B->C)->bool) SUBSET P0` THEN REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!q':(B->bool)->C. q' IN Pj ==> fj q' IN (P0:(B->C)->bool)) /\
    (!q:B->C. q IN P0
              ==> ?q'. q' IN Pj /\ q = (fj:((B->bool)->C)->B->C) q')`
  (CONJUNCTS_THEN2 (LABEL_TAC "fjP0") (LABEL_TAC "fjsurj")) THENL
   [UNDISCH_TAC `IMAGE (fj:((B->bool)->C)->B->C) Pj = P0` THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t (q':(B->bool)->C).
        (fj:((B->bool)->C)->B->C) (hopf_point_action sj t q') =
        hopf_point_action (s:B ring) t (fj q')`
  (LABEL_TAC "eqvj") THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`sj:(B->bool) ring`; `s:B ring`; `ring_coset s (j:B->bool)`;
                   `t:C->C`; `q':(B->bool)->C`] HOPF_POINT_ACTION_COMPOSE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "Fdef" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q':(B->bool)->C. q' IN Pj ==> group_pow Gj q' (p EXP k) = group_id Gj`
  (LABEL_TAC "ordj") THENL
   [X_GEN_TAC `q':(B->bool)->C` THEN DISCH_TAC THEN
    USE_THEN "fjinj" MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`Gj:((B->bool)->C) group`; `q':(B->bool)->C`; `p EXP k`]
      GROUP_POW) THEN
    MP_TAC(ISPEC `Gj:((B->bool)->C) group` GROUP_ID) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`Gj:((B->bool)->C) group`; `G:(B->C) group`;
                   `fj:((B->bool)->C)->B->C`] GROUP_HOMOMORPHISM_POW) THEN
    MP_TAC(ISPECL [`fj:((B->bool)->C)->B->C`; `Gj:((B->bool)->C) group`;
                   `G:(B->C) group`] GROUP_HOMOMORPHISM_OF_ID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(MP_TAC o SPECL [`q':(B->bool)->C`; `p EXP k`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "Hord" MATCH_MP_TAC THEN
    USE_THEN "P0P" MATCH_MP_TAC THEN USE_THEN "fjP0" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `nj = {q':(B->bool)->C | q' IN Pj /\ fj q' IN
      (n:(B->C)->bool)}` THEN
  SUBGOAL_THEN `nj subgroup_of (Gj:((B->bool)->C) group)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`Gj:((B->bool)->C) group`; `G:(B->C) group`;
                   `fj:((B->bool)->C)->B->C`; `n:(B->C)->bool`]
      SUBGROUP_OF_HOMOMORPHIC_PREIMAGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t (q':(B->bool)->C).
        t IN group_carrier(galois_group(padic_integer_ring p,c)
                            (u:(num->int->bool)->C)) /\
        (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
             ==> g(ring_sub c (t y) y) < &1) /\
        q' IN Pj
        ==> hopf_point_action sj t q' IN Pj`
  (LABEL_TAC "actPj") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `sj:(B->bool) ring`; `c:C ring`;
                   `ring_coset s (j:B->bool) o (hs:(num->int->bool)->B)`;
                   `u:(num->int->bool)->C`; `t:C->C`; `q':(B->bool)->C`]
      HOPF_POINT_ACTION) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(q':(B->bool)->C) m. q' IN Pj
        ==> group_pow Gj q' m IN Pj /\
            (fj:((B->bool)->C)->B->C) (group_pow Gj q' m) =
            group_pow G (fj q') m`
  (LABEL_TAC "powj") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`Gj:((B->bool)->C) group`; `q':(B->bool)->C`; `m:num`]
      GROUP_POW) THEN
    MP_TAC(ISPECL [`Gj:((B->bool)->C) group`; `G:(B->C) group`;
                   `fj:((B->bool)->C)->B->C`] GROUP_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`q':(B->bool)->C`;
        `m:num`]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t (q':(B->bool)->C).
        t IN group_carrier(galois_group(padic_integer_ring p,c)
                            (u:(num->int->bool)->C)) /\
        (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
             ==> g(ring_sub c (t y) y) < &1) /\
        q' IN nj
        ==> hopf_point_action sj t q' = group_pow Gj q' (chi t)`
  (LABEL_TAC "Hnj") THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "nj" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN USE_THEN "fjinj" MATCH_MP_TAC THEN
    USE_FACT "actPj" [`t:C->C`; `q':(B->bool)->C`] THEN
    USE_FACT "powj" [`q':(B->bool)->C`; `chi(t:C->C):num`] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "eqvj" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "Hn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t (q':(B->bool)->C).
        t IN group_carrier(galois_group(padic_integer_ring p,c)
                            (u:(num->int->bool)->C)) /\
        (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
             ==> g(ring_sub c (t y) y) < &1) /\
        q' IN Pj
        ==> group_div Gj (hopf_point_action sj t q') (group_pow Gj q' (chi t))
            IN nj`
  (LABEL_TAC "Hdivj") THENL
   [REPEAT STRIP_TAC THEN
    USE_FACT "actPj" [`t:C->C`; `q':(B->bool)->C`] THEN
    USE_FACT "powj" [`q':(B->bool)->C`; `chi(t:C->C):num`] THEN
    EXPAND_TAC "nj" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`Gj:((B->bool)->C) group`;
                     `hopf_point_action sj t (q':(B->bool)->C)`;
                     `group_pow Gj (q':(B->bool)->C) (chi(t:C->C))`]
        GROUP_DIV) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`Gj:((B->bool)->C) group`; `G:(B->C) group`;
                   `fj:((B->bool)->C)->B->C`] GROUP_HOMOMORPHISM_DIV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`hopf_point_action sj t (q':(B->bool)->C)`;
                               `group_pow Gj (q':(B->bool)->C)
                                   (chi(t:C->C))`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "eqvj" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "Hdiv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "fjP0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`;
                 `sj:(B->bool) ring`;
                 `ring_coset s (j:B->bool) o (hs:(num->int->bool)->B)`;
                 `hopf_quotient_comul (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B) d (j:B->bool)`;
                 `hopf_quotient_counit s (e:B->num->int->bool) (j:B->bool)`;
                 `hopf_quotient_antipode s (i:B->B) (j:B->bool)`;
                 `bj:(B->bool)->bool`; `k:num`; `nj:((B->bool)->C)->bool`;
                 `chi:(C->C)->num`]
    HOPF_POINTS_PADIC_INERTIA_CYCLOTOMIC_EXTENSION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "K2j")] THEN
  MAP_EVERY X_GEN_TAC [`t:C->C`; `q:B->C`] THEN STRIP_TAC THEN
  USE_FACT "fjsurj" [`q:B->C`] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `q':(B->bool)->C`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  USE_THEN "eqvj" (fun th -> REWRITE_TAC[GSYM th]) THEN
  USE_FACT "K2j" [`t:C->C`; `q':(B->bool)->C`] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && has_const "hopf_point_action" th)) THEN
  USE_FACT "powj" [`q':(B->bool)->C`; `chi(t:C->C):num`] THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[CONJUNCT2 th]));;

let HOPF_POINTS_PADIC_INERTIA_DISPLACEMENT_CYCLOTOMIC = prove
 (`!p (c:C ring) h g (s:B ring) hs d e i b k N1 N2 N3 (chi:(C->C)->num).
        prime p /\ 3 <= p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
        hopf_cocommutative (padic_integer_ring p,s) hs d /\
        FINITE b /\
        module_basis (padic_integer_ring p)
         (algebra_module (padic_integer_ring p,s) hs) b /\
        (!q. q IN hopf_points (padic_integer_ring p,s,c)
                   (hs,h o padic_integer_inclusion p)
             ==> group_pow (hopf_point_group (padic_integer_ring p,s,c)
                             (hs,h o padic_integer_inclusion p) (d,e,i))
                   q (p EXP k) =
                 group_id (hopf_point_group (padic_integer_ring p,s,c)
                            (hs,h o padic_integer_inclusion p) (d,e,i))) /\
        N1 subgroup_of hopf_point_group (padic_integer_ring p,s,c)
                         (hs,h o padic_integer_inclusion p) (d,e,i) /\
        N3 subgroup_of hopf_point_group (padic_integer_ring p,s,c)
                         (hs,h o padic_integer_inclusion p) (d,e,i) /\
        (!t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               q IN N1
               ==> hopf_point_action s t q IN N1) /\
        (!t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               q IN N3
               ==> hopf_point_action s t q IN N3) /\
        (!t z. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               z IN ring_carrier c /\ ring_pow c z (p EXP k) = ring_1 c
               ==> t z = ring_pow c z (chi t)) /\
        (!t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               q IN N1
               ==> hopf_point_action s t q =
                   group_pow (hopf_point_group (padic_integer_ring p,s,c)
                               (hs,h o padic_integer_inclusion p) (d,e,i))
                     q (chi t)) /\
        (!t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               q IN N2
               ==> group_div (hopf_point_group (padic_integer_ring p,s,c)
                               (hs,h o padic_integer_inclusion p) (d,e,i))
                     (hopf_point_action s t q) q IN N1) /\
        (!t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               q IN N3
               ==> group_div (hopf_point_group (padic_integer_ring p,s,c)
                               (hs,h o padic_integer_inclusion p) (d,e,i))
                     (hopf_point_action s t q)
                     (group_pow (hopf_point_group (padic_integer_ring p,s,c)
                                  (hs,h o padic_integer_inclusion p) (d,e,i))
                        q (chi t)) IN N2) /\
        (!t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               q IN hopf_points (padic_integer_ring p,s,c)
                     (hs,h o padic_integer_inclusion p)
               ==> group_div (hopf_point_group (padic_integer_ring p,s,c)
                               (hs,h o padic_integer_inclusion p) (d,e,i))
                     (hopf_point_action s t q) q IN N3)
        ==> !t t' q.
              t IN group_carrier(galois_group(padic_integer_ring p,c)
                                  (h o padic_integer_inclusion p)) /\
              (!y. y IN ring_carrier c /\ g y <= &1
                   ==> g(ring_sub c (t y) y) < &1) /\
              t' IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
              (!y. y IN ring_carrier c /\ g y <= &1
                   ==> g(ring_sub c (t' y) y) < &1) /\
              q IN hopf_points (padic_integer_ring p,s,c)
                    (hs,h o padic_integer_inclusion p)
              ==> hopf_point_action s t'
                    (group_div (hopf_point_group (padic_integer_ring p,s,c)
                                 (hs,h o padic_integer_inclusion p) (d,e,i))
                       (hopf_point_action s t q) q) =
                  group_pow (hopf_point_group (padic_integer_ring p,s,c)
                              (hs,h o padic_integer_inclusion p) (d,e,i))
                    (group_div (hopf_point_group (padic_integer_ring p,s,c)
                                 (hs,h o padic_integer_inclusion p) (d,e,i))
                       (hopf_point_action s t q) q)
                    (chi t')`,
  let has_const name th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = name))
        (concl th) in
  let USE_FACT lab tms =
    USE_THEN lab (fun th -> MP_TAC(SPECL tms th) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC]) in
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `u = (h:((num->int->bool)#(num->int->bool)->bool)->C) o
        padic_integer_inclusion p` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 ALGEBRAIC_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_INTEGER_RING_EMBEDDED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    CONJUNCT1 o CONJUNCT2) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  ABBREV_TAC `G = hopf_point_group (padic_integer_ring p,s,c)
                    (hs:(num->int->bool)->B,u:(num->int->bool)->C)
                    (d,e,i)` THEN
  ABBREV_TAC `P = hopf_points (padic_integer_ring p,s,c)
                    (hs:(num->int->bool)->B,u:(num->int->bool)->C)` THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                 `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                 `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                 `i:B->B`] HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_X_ASSUM(LABEL_TAC "H4" o check (fun th ->
    is_forall(concl th) && free_in `N3:(B->C)->bool` (concl th) &&
    has_const "group_div" th && not(has_const "group_pow" th))) THEN
  FIRST_X_ASSUM(LABEL_TAC "H3" o check (fun th ->
    is_forall(concl th) && free_in `N2:(B->C)->bool` (concl th) &&
    free_in `N3:(B->C)->bool` (concl th))) THEN
  FIRST_X_ASSUM(LABEL_TAC "H2" o check (fun th ->
    is_forall(concl th) && free_in `N2:(B->C)->bool` (concl th) &&
    free_in `N1:(B->C)->bool` (concl th))) THEN
  FIRST_X_ASSUM(LABEL_TAC "H1" o check (fun th ->
    is_forall(concl th) && free_in `N1:(B->C)->bool` (concl th) &&
    has_const "group_pow" th && not(has_const "group_div" th))) THEN
  FIRST_X_ASSUM(LABEL_TAC "Hcyc" o check (fun th ->
    is_forall(concl th) && free_in `chi:(C->C)->num` (concl th) &&
    has_const "ring_pow" th && not(has_const "hopf_point_action" th))) THEN
  FIRST_X_ASSUM(LABEL_TAC "S3" o check (fun th ->
    is_forall(concl th) && free_in `N3:(B->C)->bool` (concl th) &&
    not(has_const "group_div" th) && not(has_const "group_pow" th))) THEN
  FIRST_X_ASSUM(LABEL_TAC "S1" o check (fun th ->
    is_forall(concl th) && free_in `N1:(B->C)->bool` (concl th) &&
    not(has_const "group_div" th) && not(has_const "group_pow" th))) THEN
  FIRST_X_ASSUM(LABEL_TAC "Hord" o check (fun th ->
    is_forall(concl th) && free_in `k:num` (concl th) &&
    has_const "group_pow" th && not(free_in `chi:(C->C)->num` (concl th)))) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                 `hs:(num->int->bool)->B`; `b:B->bool`]
    FINITE_FLAT_ALGEBRA_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `oc = {y | y IN ring_carrier c /\ (g:C->real) y <= &1}` THEN
  ABBREV_TAC `mc = {y | y IN ring_carrier c /\ (g:C->real) y < &1}` THEN
  SUBGOAL_THEN
   `(oc:C->bool) subring_of c /\
    maximal_ideal (subring_generated c oc) (mc:C->bool)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["oc"; "mc"] THEN
    ASM_SIMP_TAC[NONARCHIMEDEAN_UNIT_BALL_MAXIMAL_IDEAL] THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`]
      NONARCHIMEDEAN_UNIT_BALL_VALUATION_SUBRING) THEN
    ASM_SIMP_TAC[valuation_subring];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q' x. q' IN (P:(B->C)->bool) /\ x IN ring_carrier s
           ==> (q':B->C) x IN oc`
  (LABEL_TAC "inoc") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `integral_element (padic_integer_ring p,c) (u:(num->int->bool)->C)
        ((q':B->C) x)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_FINITE_INTEGRAL THEN
      MAP_EVERY EXISTS_TAC [`s:B ring`; `hs:(num->int->bool)->B`] THEN
      UNDISCH_TAC `(q':B->C) IN P` THEN
      REWRITE_TAC[GSYM(ASSUME
       `hopf_points (padic_integer_ring p,s,c)
          (hs:(num->int->bool)->B,u:(num->int->bool)->C) = P`)] THEN
      SIMP_TAC[IN_HOPF_POINTS] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER (ASSUME
     `integral_element (padic_integer_ring p,c) (u:(num->int->bool)->C)
        ((q':B->C) x)`)) THEN
    DISCH_TAC THEN EXPAND_TAC "oc" THEN ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (u:(num->int->bool)->C) (ring_carrier(padic_integer_ring p))
    SUBSET oc`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `a:num->int->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `integral_element (padic_integer_ring p,c) (u:(num->int->bool)->C)
        (u a)`
    MP_TAC THENL [ASM_SIMP_TAC[INTEGRAL_ELEMENT_IMAGE]; ALL_TAC] THEN
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER th) THEN
                         ASSUME_TAC th) THEN
    EXPAND_TAC "oc" THEN ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                            (u:(num->int->bool)->C))
        ==> ring_homomorphism(c,c) t /\
            (!a. a IN ring_carrier(padic_integer_ring p) ==> t(u a) = u a) /\
            (!y. y IN ring_carrier c
                 ==> t y IN ring_carrier c /\
                     ((g:C->real)(t y) < &1 <=> g y < &1))`
  (LABEL_TAC "galball") THENL
   [X_GEN_TAC `t:C->C` THEN REWRITE_TAC[IN_GALOIS_GROUP] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(c,c) (t:C->C)` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_automorphism c (t:C->C)` THEN
      SIMP_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN ring_carrier c ==> ((g:C->real)(t y) <= &1 <=> g y <= &1)`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:C` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(t:C->C) z IN ring_carrier c` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `c:C ring` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC INTEGRAL_ELEMENT_AUTOMORPHISM THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `c:C ring` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NONARCHIMEDEAN_AUTOMORPHISM_UNIT_BALL THEN
      EXISTS_TAC `c:C ring` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(s,padic_integer_ring p) (e:B->num->int->bool)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `hopf_algebra (padic_integer_ring p,s) (hs:(num->int->bool)->B)
                  (d,e,i)` THEN SIMP_TAC[hopf_algebra; algebra_homomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(f:B->C) x. f IN P /\ x IN ring_carrier s
                 ==> f x IN ring_carrier c /\
                     (u:(num->int->bool)->C)((e:B->num->int->bool) x) IN
                     ring_carrier c`
  (LABEL_TAC "valc") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [USE_FACT "inoc" [`f:B->C`; `x:B`] THEN
      UNDISCH_TAC `(f:B->C) x IN oc` THEN EXPAND_TAC "oc" THEN
      SIMP_TAC[IN_ELIM_THM];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `padic_integer_ring p` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `R = {f | f IN P /\
             !x. x IN ring_carrier s
                 ==> (g:C->real)(ring_sub c ((f:B->C) x)
                        ((u:(num->int->bool)->C)((e:B->num->int->bool) x)))
                     < &1}` THEN
  SUBGOAL_THEN
   `R = {f | f IN P /\
             !x. x IN ring_carrier s
                 ==> ring_sub c ((f:B->C) x)
                       ((u:(num->int->bool)->C)((e:B->num->int->bool) x))
                     IN mc}`
  (LABEL_TAC "Req") THENL
   [EXPAND_TAC "R" THEN EXPAND_TAC "mc" THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `f:B->C` THEN
    ASM_CASES_TAC `(f:B->C) IN P` THEN ASM_REWRITE_TAC[] THEN
    EQ_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC RING_SUB THEN
    USE_THEN "valc" (MP_TAC o SPECL [`f:B->C`; `x:B`]) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(R:(B->C)->bool) subgroup_of G` ASSUME_TAC THENL
   [USE_THEN "Req" SUBST1_TAC THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                   `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                   `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                   `i:B->B`; `oc:C->bool`; `mc:C->bool`]
      HOPF_POINTS_REDUCTION_SUBGROUP) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t (f:B->C). t IN group_carrier(galois_group(padic_integer_ring p,c)
                                    (u:(num->int->bool)->C)) /\ f IN R
                 ==> hopf_point_action s t f IN R`
  (LABEL_TAC "RS") THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "R" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                     `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                     `t:C->C`; `f:B->C`] HOPF_POINT_ACTION) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "galball" (MP_TAC o SPEC `t:C->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_FACT "valc" [`f:B->C`; `x:B`] THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check (fun th ->
      is_conj(concl th) && free_in `x:B` (concl th) &&
      not(is_forall(concl th)))) THEN
    REWRITE_TAC[hopf_point_action; RESTRICTION; o_THM] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(u:(num->int->bool)->C)((e:B->num->int->bool) x) =
      t(u(e x))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`] RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`(f:B->C) x`;
                               `(u:(num->int->bool)->C)((e:B->num->int->bool)
                                   x)`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `ring_sub c ((f:B->C) x) ((u:(num->int->bool)->C)((e:B->num->int->bool) x))
      IN ring_carrier c`
    ASSUME_TAC THENL [MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC]
        THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t (q:B->C).
        t IN group_carrier(galois_group(padic_integer_ring p,c)
                            (u:(num->int->bool)->C)) /\
        (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
             ==> g(ring_sub c (t y) y) < &1) /\
        q IN P
        ==> group_div G (hopf_point_action s t q) q IN R`
  (LABEL_TAC "RD") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `hopf_point_action s t (q:B->C) IN P` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                     `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                     `t:C->C`; `q:B->C`] HOPF_POINT_ACTION) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "Req" SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`G:(B->C) group`; `hopf_point_action s t (q:B->C)`;
                     `q:B->C`] GROUP_DIV) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                   `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                   `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                   `i:B->B`; `oc:C->bool`; `mc:C->bool`;
                   `hopf_point_action s t (q:B->C)`; `q:B->C`]
      HOPF_POINTS_REDUCTION_CONGRUENT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      REWRITE_TAC[hopf_point_action; RESTRICTION; o_THM] THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "mc" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      USE_FACT "inoc" [`q:B->C`; `x:B`] THEN
      UNDISCH_TAC `(q:B->C) x IN oc` THEN
      EXPAND_TAC "oc" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      USE_THEN "galball" (MP_TAC o SPEC `t:C->C`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      SUBGOAL_THEN `(t:C->C)((q:B->C) x) IN ring_carrier c` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_SUB];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                   `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                   `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                   `i:B->B`] HOPF_POINT_GROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[group_div];
    ALL_TAC] THEN
  REMOVE_THEN "Req" (K ALL_TAC) THEN
  SUBGOAL_THEN `!x:B->C. x IN R ==> x IN N3` (LABEL_TAC "RN3") THENL
   [X_GEN_TAC `x:B->C` THEN EXPAND_TAC "R" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`; `s:B ring`; `hs:(num->int->bool)->B`;
                   `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                   `i:B->B`; `b:B->bool`; `k:num`; `N3:(B->C)->bool`;
                   `x:B->C`] HOPF_POINTS_PADIC_INERTIA_QUOTIENT_TRIVIAL) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    USE_THEN "H4" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:B->C. x IN R /\ x IN N2 ==> x IN N1` (LABEL_TAC "RN21") THENL
   [X_GEN_TAC `x:B->C` THEN EXPAND_TAC "R" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`; `s:B ring`; `hs:(num->int->bool)->B`;
                   `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                   `i:B->B`; `b:B->bool`; `k:num`; `N1:(B->C)->bool`;
                   `x:B->C`] HOPF_POINTS_PADIC_INERTIA_QUOTIENT_TRIVIAL) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    USE_THEN "H2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t (q:B->C).
        t IN group_carrier(galois_group(padic_integer_ring p,c)
                            (u:(num->int->bool)->C)) /\
        (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
             ==> g(ring_sub c (t y) y) < &1) /\
        q IN R
        ==> group_div G (hopf_point_action s t q) (group_pow G q (chi t)) IN
            R INTER N1`
  (LABEL_TAC "HdivR") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `group_div G (hopf_point_action s t (q:B->C)) (group_pow G q (chi t)) IN R`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [USE_THEN "RS" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC IN_SUBGROUP_POW THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[IN_INTER] THEN USE_THEN "RN21" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "H3" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "RN3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t (q:B->C).
        t IN group_carrier(galois_group(padic_integer_ring p,c)
                            (u:(num->int->bool)->C)) /\
        (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
             ==> g(ring_sub c (t y) y) < &1) /\
        q IN R
        ==> hopf_point_action s t q = group_pow G q (chi t)`
  (LABEL_TAC "K3R") THENL
   [MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`; `s:B ring`; `hs:(num->int->bool)->B`;
                   `d:B->(B#B->num->int->bool)->bool`; `e:B->num->int->bool`;
                   `i:B->B`; `b:B->bool`; `k:num`; `R:(B->C)->bool`;
                   `(R:(B->C)->bool) INTER N1`; `chi:(C->C)->num`]
      HOPF_POINTS_PADIC_INERTIA_CYCLOTOMIC_SUBGROUP) THEN
    ANTS_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    ASM_SIMP_TAC[SUBGROUP_OF_INTER; INTER_SUBSET; IN_INTER] THEN
    USE_THEN "HdivR" (ACCEPT_TAC o REWRITE_RULE[IN_INTER]);
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`t:C->C`; `t':C->C`; `q:B->C`] THEN STRIP_TAC THEN
  USE_THEN "K3R" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "RD" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Roots of unity, module endomorphisms and the action of a flat Galois      *)
(* module: a ring endomorphism of an algebraically closed field of           *)
(* characteristic 0 acts on the p-th roots of unity by a power, unique mod   *)
(* p, and the action of a flat Galois module composes like the Galois group. *)
(* ------------------------------------------------------------------------- *)

let ROOTS_OF_UNITY_PRIME_PRIMITIVE = prove
 (`!(c:C ring) p.
        algebraically_closed_field c /\ ring_char c = 0 /\ prime p
        ==> {x | x IN ring_carrier c /\ ring_pow c x p = ring_1 c} HAS_SIZE p /\
            ?z. z IN ring_carrier c /\ ring_order c z = p /\
                ring_pow c z p = ring_1 c /\ ~(z = ring_1 c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `z:C` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[RING_POW_RING_ORDER];
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_order c (ring_1 c:C) = p` THEN
    REWRITE_TAC[RING_ORDER_1] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    ASM_MESON_TAC[PRIME_1]]);;

let RING_HOMOMORPHISM_ROOTS_OF_UNITY_EXPONENT = prove
 (`!(c:C ring) p t.
        algebraically_closed_field c /\ ring_char c = 0 /\ prime p /\
        ring_homomorphism(c,c) t
        ==> ?n. !z. z IN ring_carrier c /\ ring_pow c z p = ring_1 c
                    ==> t z = ring_pow c z n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`] ROOTS_OF_UNITY_PRIME_PRIMITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `z0:C` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `field(c:C ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:C->C) z0 IN ring_carrier c /\ ring_pow c (t z0) p = ring_1 c`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `c:C ring` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
        RING_HOMOMORPHISM_POW) THEN
      MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
        RING_HOMOMORPHISM_1) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      DISCH_THEN(MP_TAC o SPECL [`z0:C`; `p:num`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`; `z0:C`; `(t:C->C) z0`]
    FIELD_ROOTS_OF_UNITY_PRIME_GENERATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `a:num` THEN X_GEN_TAC `z:C` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`; `z0:C`; `z:C`]
    FIELD_ROOTS_OF_UNITY_PRIME_GENERATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`] RING_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`z0:C`; `m:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_POW_POW] THEN AP_TERM_TAC THEN ARITH_TAC);;

let RING_HOMOMORPHISM_ROOTS_OF_UNITY_EXPONENT_UNIQUE = prove
 (`!(c:C ring) p t m n.
        algebraically_closed_field c /\ ring_char c = 0 /\ prime p /\
        (!z. z IN ring_carrier c /\ ring_pow c z p = ring_1 c
             ==> t z = ring_pow c z m) /\
        (!z. z IN ring_carrier c /\ ring_pow c z p = ring_1 c
             ==> t z = ring_pow c z n)
        ==> (m == n) (mod p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`] ROOTS_OF_UNITY_PRIME_PRIMITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z0:C` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`c:C ring`; `z0:C`; `m:num`; `n:num`] RING_POW_EQ_GEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_MESON_TAC[]);;

let FLAT_GALOIS_MODULE_ACTION_COMPOSE = prove
 (`!(r:A ring) (w:W ring) u (M:X group) m g g' x.
        ring_homomorphism(r,w) u /\ flat_galois_module (r,w) u M m /\
        g IN group_carrier(galois_group(r,w) u) /\
        g' IN group_carrier(galois_group(r,w) u) /\
        x IN group_carrier M
        ==> m g (m g' x) = m (group_mul (galois_group(r,w) u) g g') x`,
  let has_const name th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = name))
        (concl th) in
  REPEAT GEN_TAC THEN REWRITE_TAC[flat_galois_module] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
    STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`s:(num->A) ring`; `h:A->num->A`;
    `d:(num->A)->((num->A)#(num->A)->A)->bool`; `e:(num->A)->A`;
    `i:(num->A)->num->A`; `f:((num->A)->W)->X`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:(num->A) ring`; `w:W ring`; `h:A->num->A`;
                 `u:A->W`; `d:(num->A)->((num->A)#(num->A)->A)->bool`;
                 `e:(num->A)->A`; `i:(num->A)->num->A`] HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?q. q IN hopf_points (r:A ring,s,w) (h,u) /\ (f:((num->A)->W)->X) q = x`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      (try fst(dest_const(rator(rator(lhs(concl th))))) = "IMAGE"
       with Failure _ -> false))) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `x:X`) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:(num->A) ring`; `w:W ring`; `h:A->num->A`;
                 `u:A->W`] HOPF_POINT_ACTION_GROUP_ACTION) THEN
  ASM_REWRITE_TAC[group_action] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_mul (galois_group(r:A ring,w:W ring) (u:A->W)) g g' IN
    group_carrier(galois_group(r,w) u)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "comp" o check (fun th ->
    is_forall(concl th) && has_const "group_mul" th)) THEN
  FIRST_X_ASSUM(LABEL_TAC "eqv" o check (fun th ->
    is_forall(concl th) && free_in `m:(W->W)->X->X` (concl th) &&
    has_const "hopf_point_action" th)) THEN
  SUBGOAL_THEN
   `hopf_point_action s g' (q:(num->A)->W) IN hopf_points (r:A ring,s,w) (h,u)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(m:(W->W)->X->X) g' ((f:((num->A)->W)->X) q) =
    f (hopf_point_action s g' q)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN USE_THEN "eqv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(m:(W->W)->X->X) g ((f:((num->A)->W)->X) (hopf_point_action s g' q)) =
    f (hopf_point_action s g (hopf_point_action s g' q))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN USE_THEN "eqv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(m:(W->W)->X->X) (group_mul (galois_group(r:A ring,w:W ring) (u:A->W)) g g')
      ((f:((num->A)->W)->X) q) =
    f (hopf_point_action s (group_mul (galois_group(r,w) u) g g') q)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN USE_THEN "eqv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  USE_THEN "comp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let MODULE_HOMOMORPHISM_ENDO_CLAUSES = prove
 (`!r (G:B group) (e:A->B->B) f.
        module_homomorphism r ((G,e),(G,e)) f
        ==> (!x. x IN group_carrier G ==> f x IN group_carrier G) /\
            f (group_id G) = group_id G /\
            (!x y. x IN group_carrier G /\ y IN group_carrier G
                   ==> f (group_mul G x y) = group_mul G (f x) (f y) /\
                       f (group_div G x y) = group_div G (f x) (f y)) /\
            (!a x. a IN ring_carrier r /\ x IN group_carrier G
                   ==> f (e a x) = e a (f x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[module_homomorphism] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

let PROD_GROUP_DIV_COMPONENTS = prove
 (`!(G:A group) (H:B group) x y.
        group_div (prod_group G H) x y =
        (group_div G (FST x) (FST y),group_div H (SND x) (SND y))`,
  REWRITE_TAC[FORALL_PAIR_THM; group_div; PROD_GROUP]);;

let PROD_GROUP_POW_COMPONENTS = prove
 (`!(G:A group) (H:B group) x n.
        x IN group_carrier(prod_group G H)
        ==> group_pow (prod_group G H) x n =
            (group_pow G (FST x) n,group_pow H (SND x) n)`,
  REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS] THEN
  SIMP_TAC[GROUP_POW_PROD_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* Flat extensions of V by V: inertia acts on displacements by its exponent. *)
(* ------------------------------------------------------------------------- *)

let FLAT_EXTENSION_PADIC_INERTIA_DISPLACEMENT = prove
 (`!p (c:C ring) h g (k:K ring) act z u.
        prime p /\ 3 <= p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        field k /\ ring_char k = p /\
        (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                 (h o padic_integer_inclusion p))
             ==> module_homomorphism k (free_module k {j:num | j < 2},
                                        free_module k {j | j < 2}) (act t) /\
                 module_homomorphism k (free_module k {j:num | j < 2},
                                        free_module k {j | j < 2}) (z t)) /\
        flat_galois_module (padic_integer_ring p,c)
         (h o padic_integer_inclusion p)
         (prod_group (FST(free_module k {j:num | j < 2}))
                     (FST(free_module k {j:num | j < 2})))
         (\t (x,y). act t x,
                    group_mul (FST(free_module k {j:num | j < 2}))
                      (act t y) (z t (act t x))) /\
        u IN group_carrier(FST(free_module k {j:num | j < 2})) /\
        (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                 (h o padic_integer_inclusion p))
             ==> ?a. a IN ring_carrier k /\
                     act t u = SND(free_module k {j:num | j < 2}) a u) /\
        (!t v. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               v IN group_carrier(FST(free_module k {j:num | j < 2}))
               ==> ?a. a IN ring_carrier k /\
                       act t v =
                       group_mul (FST(free_module k {j:num | j < 2})) v
                        (SND(free_module k {j:num | j < 2}) a u)) /\
        (!t n. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               (!y. y IN ring_carrier c /\ ring_pow c y p = ring_1 c
                    ==> t y = ring_pow c y n)
               ==> act t u =
                   SND(free_module k {j:num | j < 2}) (ring_of_num k n) u)
        ==> !t t' n x1 x2.
              t IN group_carrier(galois_group(padic_integer_ring p,c)
                                  (h o padic_integer_inclusion p)) /\
              (!y. y IN ring_carrier c /\ g y <= &1
                   ==> g(ring_sub c (t y) y) < &1) /\
              t' IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
              (!y. y IN ring_carrier c /\ g y <= &1
                   ==> g(ring_sub c (t' y) y) < &1) /\
              (!y. y IN ring_carrier c /\ ring_pow c y p = ring_1 c
                   ==> t' y = ring_pow c y n) /\
              x1 IN group_carrier(FST(free_module k {j:num | j < 2})) /\
              x2 IN group_carrier(FST(free_module k {j:num | j < 2}))
              ==> act t' (group_div (FST(free_module k {j:num | j < 2}))
                            (act t x1) x1) =
                  SND(free_module k {j:num | j < 2}) (ring_of_num k n)
                    (group_div (FST(free_module k {j:num | j < 2}))
                       (act t x1) x1) /\
                  group_mul (FST(free_module k {j:num | j < 2}))
                    (act t' (group_div (FST(free_module k {j:num | j < 2}))
                               (group_mul (FST(free_module k {j:num | j < 2}))
                                  (act t x2) (z t (act t x1))) x2))
                    (z t' (act t' (group_div
                                     (FST(free_module k {j:num | j < 2}))
                                     (act t x1) x1))) =
                  SND(free_module k {j:num | j < 2}) (ring_of_num k n)
                    (group_div (FST(free_module k {j:num | j < 2}))
                       (group_mul (FST(free_module k {j:num | j < 2}))
                          (act t x2) (z t (act t x1))) x2)`,
  let has_const name th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = name))
        (concl th) in
  let USE_FACT lab tms =
    USE_THEN lab (fun th -> MP_TAC(SPECL tms th) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC]) in
  let mvth th = MP (REWRITE_RULE[PAIR] (ISPECL
      [`k:K ring`; `FST(V:(num->K) group#(K->(num->K)->num->K))`;
       `SND(V:(num->K) group#(K->(num->K)->num->K))`] th))
      (ASSUME `module (k:K ring) (V:(num->K) group#(K->(num->K)->num->K))`) in
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `hp = (h:((num->int->bool)#(num->int->bool)->bool)->C) o
         padic_integer_inclusion p` THEN
  ABBREV_TAC `V = free_module (k:K ring) {j:num | j < 2}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 ALGEBRAIC_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(c:C ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`padic_number_field p`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_INTEGER_RING_EMBEDDED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN `PID(padic_integer_ring p)` ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` INTEGER_ADIC_COMPLETION) THEN
    ASM_SIMP_TAC[DVR];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [flat_galois_module] o
    check (fun th -> has_const "flat_galois_module" th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(num->num->int->bool) ring`
   (X_CHOOSE_THEN `hs:(num->int->bool)->num->num->int->bool`
   (X_CHOOSE_THEN
     `d:(num->num->int->bool)->
        ((num->num->int->bool)#(num->num->int->bool)->num->int->bool)->bool`
   (X_CHOOSE_THEN `e:(num->num->int->bool)->num->int->bool`
   (X_CHOOSE_THEN `i:(num->num->int->bool)->num->num->int->bool`
   (X_CHOOSE_THEN `f:((num->num->int->bool)->C)->(num->K)#(num->K)`
     STRIP_ASSUME_TAC)))))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [hopf_algebra] o
    check (fun th -> has_const "hopf_algebra" th)) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:(num->num->int->bool) ring`;
                 `hs:(num->int->bool)->num->num->int->bool`]
    FINITE_FLAT_ALGEBRA_PID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(num->num->int->bool)->bool` STRIP_ASSUME_TAC)
      THEN
  ABBREV_TAC `Gal = group_carrier(galois_group(padic_integer_ring p,c)
                                    (hp:(num->int->bool)->C))` THEN
  ABBREV_TAC `P = hopf_points (padic_integer_ring p,s,c)
                    (hs:(num->int->bool)->num->num->int->bool,
                     hp:(num->int->bool)->C)` THEN
  ABBREV_TAC `G = hopf_point_group (padic_integer_ring p,s,c)
                    (hs:(num->int->bool)->num->num->int->bool,
                     hp:(num->int->bool)->C) (d,e,i)` THEN
  ABBREV_TAC `EV = prod_group (FST(V:(num->K) group#(K->(num->K)->num->K)))
                              (FST V)` THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:(num->num->int->bool) ring`;
                 `c:C ring`; `hs:(num->int->bool)->num->num->int->bool`;
                 `hp:(num->int->bool)->C`;
                 `d:(num->num->int->bool)->
                    ((num->num->int->bool)#(num->num->int->bool)->
                     num->int->bool)->bool`;
                 `e:(num->num->int->bool)->num->int->bool`;
                 `i:(num->num->int->bool)->num->num->int->bool`]
    HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM] o
    check (fun th -> has_const "group_isomorphism" th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fhom")
    (CONJUNCTS_THEN2 (LABEL_TAC "fimg") (LABEL_TAC "finj"))) THEN
  SUBGOAL_THEN `module (k:K ring) (V:(num->K) group#(K->(num->K)->num->K))`
  ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN REWRITE_TAC[MODULE_FREE_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN P ==> FST((f:((num->num->int->bool)->C)->(num->K)#(num->K)) q)
                     IN group_carrier(FST(V:(num->K)
                         group#(K->(num->K)->num->K))) /\
                   SND(f q) IN group_carrier(FST V)`
  (LABEL_TAC "fcar") THENL
   [X_GEN_TAC `q:(num->num->int->bool)->C` THEN DISCH_TAC THEN
    USE_THEN "fhom" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [group_homomorphism]) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `q:(num->num->int->bool)->C`) THEN
    EXPAND_TAC "EV" THEN ASM_REWRITE_TAC[PROD_GROUP] THEN
    DISCH_THEN(MP_TAC o ONCE_REWRITE_RULE[GSYM PAIR]) THEN
    REWRITE_TAC[IN_CROSS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t q. t IN Gal /\ q IN P
          ==> (f:((num->num->int->bool)->C)->(num->K)#(num->K))
                (hopf_point_action s t q) =
              ((act:(C->C)->(num->K)->num->K) t (FST(f q)),
               group_mul (FST(V:(num->K) group#(K->(num->K)->num->K)))
                 (act t (SND(f q)))
                 ((z:(C->C)->(num->K)->num->K) t (act t (FST(f q)))))`
  (LABEL_TAC "fact") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`t:C->C`; `q:(num->num->int->bool)->C`] o
      check (fun th -> is_forall(concl th) &&
                       has_const "hopf_point_action" th &&
                       free_in `act:(C->C)->(num->K)->num->K` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM PAIR] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN Gal
        ==> (!x. x IN group_carrier(FST(V:(num->K) group#(K->(num->K)->num->K)))
                 ==> (act:(C->C)->(num->K)->num->K) t x IN group_carrier(FST
                     V) /\
                     (z:(C->C)->(num->K)->num->K) t x IN group_carrier(FST V))
                         /\
            act t (group_id(FST V)) = group_id(FST V) /\
            z t (group_id(FST V)) = group_id(FST V) /\
            (!x y. x IN group_carrier(FST V) /\ y IN group_carrier(FST V)
                   ==> act t (group_mul (FST V) x y) =
                       group_mul (FST V) (act t x) (act t y) /\
                       z t (group_mul (FST V) x y) =
                       group_mul (FST V) (z t x) (z t y) /\
                       act t (group_div (FST V) x y) =
                       group_div (FST V) (act t x) (act t y) /\
                       z t (group_div (FST V) x y) =
                       group_div (FST V) (z t x) (z t y)) /\
            (!a x. a IN ring_carrier k /\ x IN group_carrier(FST V)
                   ==> act t (SND V a x) = SND V a (act t x) /\
                       z t (SND V a x) = SND V a (z t x))`
  (LABEL_TAC "lin") THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:C->C` o check (fun th ->
      is_forall(concl th) && has_const "module_homomorphism" th)) THEN
    ASM_REWRITE_TAC[] THEN
    (let mh f th = MP (REWRITE_RULE[PAIR] (ISPECL
      [`k:K ring`; `FST(V:(num->K) group#(K->(num->K)->num->K))`;
       `SND(V:(num->K) group#(K->(num->K)->num->K))`; f]
      MODULE_HOMOMORPHISM_ENDO_CLAUSES)) th in
    DISCH_THEN(CONJUNCTS_THEN2
      (fun th -> MP_TAC(mh `(act:(C->C)->(num->K)->num->K) t` th))
      (fun th -> MP_TAC(mh `(z:(C->C)->(num->K)->num->K) t` th))) THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:((num->num->int->bool)->C)->(num->K)#(num->K)) (group_id G) =
    (group_id(FST(V:(num->K) group#(K->(num->K)->num->K))),group_id(FST V)) /\
    (!x y. x IN P /\ y IN P
           ==> f (group_div G x y) =
               (group_div (FST V) (FST(f x)) (FST(f y)),
                group_div (FST V) (SND(f x)) (SND(f y)))) /\
    (!q n. q IN P
           ==> f (group_pow G q n) =
               (SND V (ring_of_num k n) (FST(f q)),
                SND V (ring_of_num k n) (SND(f q))))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "fhom" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [group_homomorphism]) THEN
    USE_THEN "fhom" (ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
    USE_THEN "fhom" (ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "EV" THEN REWRITE_TAC[PROD_GROUP];
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
          has_const "group_div" th && not(has_const "group_pow" th)
        then MP_TAC(SPECL [`x:(num->num->int->bool)->C`;
                           `y:(num->num->int->bool)->C`] th)
        else failwith "") THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      EXPAND_TAC "EV" THEN REWRITE_TAC[PROD_GROUP_DIV_COMPONENTS];
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
          has_const "group_pow" th
        then MP_TAC(SPECL [`q:(num->num->int->bool)->C`; `n:num`] th)
        else failwith "") THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      USE_FACT "fcar" [`q:(num->num->int->bool)->C`] THEN
      EXPAND_TAC "EV" THEN
      W(MP_TAC o PART_MATCH (lhand o rand) PROD_GROUP_POW_COMPONENTS o
        lhand o snd) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[PROD_GROUP] THEN ONCE_REWRITE_TAC[GSYM PAIR] THEN
        REWRITE_TAC[IN_CROSS] THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[PAIR_EQ] THEN
      MP_TAC(ISPECL [`k:K ring`; `FST(V:(num->K) group#(K->(num->K)->num->K))`;
                     `SND(V:(num->K) group#(K->(num->K)->num->K))`]
        MODULE_OF_NUM_SMUL) THEN
      ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th])];
    ALL_TAC] THEN
  ABBREV_TAC `ku = {SND(V:(num->K) group#(K->(num->K)->num->K)) a u |
                    a IN ring_carrier k}` THEN
  SUBGOAL_THEN
   `(ku:(num->K)->bool) subgroup_of FST(V:(num->K)
       group#(K->(num->K)->num->K)) /\
    (!a x. a IN ring_carrier k /\ x IN ku ==> SND V a x IN ku) /\
    (!x. x IN ku ==> x IN group_carrier(FST V))`
  (LABEL_TAC "ku") THENL
   [MP_TAC(ISPECL [`k:K ring`; `FST(V:(num->K) group#(K->(num->K)->num->K))`;
                   `SND(V:(num->K) group#(K->(num->K)->num->K))`; `u:num->K`]
      MODULE_SPAN_SING) THEN
    MP_TAC(ISPECL [`k:K ring`; `V:(num->K) group#(K->(num->K)->num->K)`;
                   `{u:num->K}`] SUBMODULE_MODULE_SPAN) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `submodule k (V:(num->K) group#(K->(num->K)->num->K)) ku` THEN
    GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [GSYM PAIR] THEN
    REWRITE_TAC[submodule] THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[] THEN MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t x. t IN Gal /\ x IN ku
          ==> (act:(C->C)->(num->K)->num->K) t x IN ku`
  (LABEL_TAC "kuact") THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "ku" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `a:K` STRIP_ASSUME_TAC)) THEN
    USE_FACT "lin" [`t:C->C`] THEN
    FIRST_ASSUM(MP_TAC o SPEC `t:C->C` o check (fun th ->
      is_forall(concl th) && free_in `u:num->K` (concl th) &&
      not(has_const "ring_of_num" th) && not(has_const "group_mul" th))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `b:K` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC `ring_mul k a b:K` THEN ASM_SIMP_TAC[RING_MUL] THEN
    MP_TAC(ISPECL [`k:K ring`; `V:(num->K) group#(K->(num->K)->num->K)`]
      MODULE_MUL_SMUL_GEN) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `chi = \t:C->C. @n. !y. y IN ring_carrier c /\ ring_pow c y p = ring_1 c
                           ==> t y = ring_pow c y n` THEN
  SUBGOAL_THEN
   `!t. t IN Gal
        ==> ring_homomorphism(c,c) t /\
            !y. y IN ring_carrier c /\ ring_pow c y p = ring_1 c
                ==> t y = ring_pow c y ((chi:(C->C)->num) t)`
  (LABEL_TAC "chispec") THENL
   [X_GEN_TAC `t:C->C` THEN EXPAND_TAC "Gal" THEN
    REWRITE_TAC[IN_GALOIS_GROUP] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(c,c) (t:C->C)` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_automorphism c (t:C->C)` THEN
      SIMP_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "chi" THEN CONV_TAC SELECT_CONV THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_ROOTS_OF_UNITY_EXPONENT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t n. t IN Gal /\
          (!y. y IN ring_carrier c /\ ring_pow c y p = ring_1 c
               ==> t y = ring_pow c y n)
          ==> ring_of_num k n = ring_of_num (k:K ring) ((chi:(C->C)->num) t)`
  (LABEL_TAC "chiuniq") THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RING_OF_NUM_EQ] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_ROOTS_OF_UNITY_EXPONENT_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`c:C ring`; `t:C->C`] THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "chispec" (MP_TAC o SPEC `t:C->C`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abelian_group(FST(V:(num->K) group#(K->(num->K)->num->K))) /\
    (!x. x IN group_carrier(FST V) ==> SND V (ring_0 k) x = group_id(FST V)) /\
    (!a. a IN ring_carrier k ==> SND V a (group_id(FST V)) = group_id(FST V)) /\
    (!a x. a IN ring_carrier k /\ x IN group_carrier(FST V)
           ==> SND V a x IN group_carrier(FST V))`
  (LABEL_TAC "vfacts") THENL
   [REWRITE_TAC[mvth MODULE_IMP_ABELIAN_GROUP; mvth MODULE_0_SMUL;
                mvth MODULE_SMUL_ID] THEN
    SIMP_TAC[mvth MODULE_SMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t x. t IN Gal /\
          (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
               ==> g(ring_sub c (t y) y) < &1) /\
          x IN ku
          ==> (act:(C->C)->(num->K)->num->K) t x =
              SND (V:(num->K) group#(K->(num->K)->num->K))
                  (ring_of_num k ((chi:(C->C)->num) t)) x`
  (LABEL_TAC "kuchi") THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "ku" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `a:K` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
    USE_THEN "lin" (fun th -> MP_TAC(CONJUNCT1(MP (SPECL [`a:K`; `u:num->K`]
      (CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2(MP (SPEC `t:C->C` th)
        (ASSUME `(t:C->C) IN Gal`))))))) (CONJ (ASSUME `(a:K) IN ring_carrier
            k`)
        (ASSUME `(u:num->K) IN group_carrier
                   (FST(V:(num->K) group#(K->(num->K)->num->K)))`))))) THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "chispec" (MP_TAC o SPEC `t:C->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`t:C->C`; `(chi:(C->C)->num) t`] o
      check (fun th -> is_forall(concl th) && has_const "ring_of_num" th &&
                       free_in `u:num->K` (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC(mvth MODULE_SMUL_SMUL_SYM) THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t x. t IN Gal /\
          (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
               ==> g(ring_sub c (t y) y) < &1) /\
          x IN group_carrier(FST(V:(num->K) group#(K->(num->K)->num->K)))
          ==> group_div (FST V) ((act:(C->C)->(num->K)->num->K) t x) x IN ku`
  (LABEL_TAC "dispku") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`t:C->C`; `x:num->K`] o check (fun th ->
      is_forall(concl th) && has_const "group_mul" th &&
      free_in `u:num->K` (concl th) && not(has_const "ring_of_num" th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:K` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    SUBGOAL_THEN `SND(V:(num->K) group#(K->(num->K)->num->K)) a u IN
                  group_carrier(FST V)` ASSUME_TAC THENL
     [MATCH_MP_TAC(mvth MODULE_SMUL) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`FST(V:(num->K) group#(K->(num->K)->num->K))`;
                   `group_mul (FST(V:(num->K) group#(K->(num->K)->num->K)))
                      x (SND V a u)`; `x:num->K`;
                   `SND(V:(num->K) group#(K->(num->K)->num->K)) a u`]
      ABELIAN_GROUP_DIV_EQ) THEN
    REWRITE_TAC[mvth MODULE_IMP_ABELIAN_GROUP] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; DISCH_THEN SUBST1_TAC] THEN
    EXPAND_TAC "ku" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `a:K` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `N1 = {q | q IN P /\
              FST((f:((num->num->int->bool)->C)->(num->K)#(num->K)) q) =
              group_id(FST(V:(num->K) group#(K->(num->K)->num->K))) /\
              SND(f q) IN ku}` THEN
  ABBREV_TAC
   `N2 = {q | q IN P /\
              FST((f:((num->num->int->bool)->C)->(num->K)#(num->K)) q) =
              group_id(FST(V:(num->K) group#(K->(num->K)->num->K)))}` THEN
  ABBREV_TAC
   `N3 = {q | q IN P /\
              FST((f:((num->num->int->bool)->C)->(num->K)#(num->K)) q) IN
                  ku}` THEN
  SUBGOAL_THEN `(N1:((num->num->int->bool)->C)->bool) subgroup_of G /\
                (N3:((num->num->int->bool)->C)->bool) subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN
       `N1 = {x | x IN group_carrier G /\
                  (f:((num->num->int->bool)->C)->(num->K)#(num->K)) x IN
                  {group_id(FST(V:(num->K) group#(K->(num->K)->num->K)))}
                  CROSS ku}`
      SUBST1_TAC THENL
       [EXPAND_TAC "N1" THEN ASM_REWRITE_TAC[IN_CROSS_FST_SND; IN_SING];
        ALL_TAC] THEN
      MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `EV:((num->K)#(num->K)) group` THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "EV" THEN
      REWRITE_TAC[CROSS_SUBGROUP_OF_PROD_GROUP; TRIVIAL_SUBGROUP_OF] THEN
      USE_THEN "ku" (ACCEPT_TAC o CONJUNCT1);
      SUBGOAL_THEN
       `N3 = {x | x IN group_carrier G /\
                  (f:((num->num->int->bool)->C)->(num->K)#(num->K)) x IN
                  ku CROSS
                  group_carrier(FST(V:(num->K) group#(K->(num->K)->num->K)))}`
      SUBST1_TAC THENL
       [EXPAND_TAC "N3" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
        X_GEN_TAC `q:(num->num->int->bool)->C` THEN
        ASM_REWRITE_TAC[IN_CROSS_FST_SND] THEN
        ASM_CASES_TAC `(q:(num->num->int->bool)->C) IN P` THEN
        ASM_REWRITE_TAC[] THEN USE_FACT "fcar" [`q:(num->num->int->bool)->C`]
            THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `EV:((num->K)#(num->K)) group` THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "EV" THEN
      REWRITE_TAC[CROSS_SUBGROUP_OF_PROD_GROUP; CARRIER_SUBGROUP_OF] THEN
      USE_THEN "ku" (ACCEPT_TAC o CONJUNCT1)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t q. t IN Gal /\ q IN P
          ==> hopf_point_action s t (q:(num->num->int->bool)->C) IN P`
  (LABEL_TAC "actP") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `s:(num->num->int->bool) ring`;
                   `c:C ring`; `hs:(num->int->bool)->num->num->int->bool`;
                   `hp:(num->int->bool)->C`; `t:C->C`;
                   `q:(num->num->int->bool)->C`] HOPF_POINT_ACTION) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(q:(num->num->int->bool)->C) m. q IN P ==> group_pow G q m IN P`
  (LABEL_TAC "powP") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:((num->num->int->bool)->C) group`;
                   `q:(num->num->int->bool)->C`; `m:num`] GROUP_POW) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(x:(num->num->int->bool)->C) y. x IN P /\ y IN P ==> group_div G x y IN P`
  (LABEL_TAC "divP") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:((num->num->int->bool)->C) group`;
                   `x:(num->num->int->bool)->C`;
                   `y:(num->num->int->bool)->C`] GROUP_DIV) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t q. t IN Gal /\ q IN P /\
          FST((f:((num->num->int->bool)->C)->(num->K)#(num->K)) q) =
          group_id(FST(V:(num->K) group#(K->(num->K)->num->K)))
          ==> f (hopf_point_action s t q) =
              (group_id(FST V),(act:(C->C)->(num->K)->num->K) t (SND(f q)))`
  (LABEL_TAC "fact0") THENL
   [REPEAT STRIP_TAC THEN USE_FACT "fact" [`t:C->C`;
       `q:(num->num->int->bool)->C`] THEN
    USE_FACT "lin" [`t:C->C`] THEN USE_FACT "fcar"
        [`q:(num->num->int->bool)->C`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(act:(C->C)->(num->K)->num->K) t
                    (SND((f:((num->num->int->bool)->C)->(num->K)#(num->K)) q))
                  IN group_carrier(FST(V:(num->K) group#(K->(num->K)->num->K)))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t (q:(num->num->int->bool)->C).
        t IN Gal /\ q IN N1 ==> hopf_point_action s t q IN N1`
  (LABEL_TAC "S1") THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "N1" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN
    USE_FACT "actP" [`t:C->C`; `q:(num->num->int->bool)->C`] THEN
    USE_FACT "fact0" [`t:C->C`; `q:(num->num->int->bool)->C`] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "kuact" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t (q:(num->num->int->bool)->C).
        t IN Gal /\ q IN N3 ==> hopf_point_action s t q IN N3`
  (LABEL_TAC "S3") THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "N3" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN
    USE_FACT "actP" [`t:C->C`; `q:(num->num->int->bool)->C`] THEN
    USE_FACT "fact" [`t:C->C`; `q:(num->num->int->bool)->C`] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "kuact" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t (q:(num->num->int->bool)->C). t IN Gal /\
          (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
               ==> g(ring_sub c (t y) y) < &1) /\
          q IN N1
          ==> hopf_point_action s t q =
              group_pow G q ((chi:(C->C)->num) t)`
  (LABEL_TAC "H1") THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "N1" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN USE_THEN "finj" MATCH_MP_TAC THEN
    USE_FACT "actP" [`t:C->C`; `q:(num->num->int->bool)->C`] THEN
    USE_FACT "powP" [`q:(num->num->int->bool)->C`; `(chi:(C->C)->num) t`] THEN
    USE_FACT "fact0" [`t:C->C`; `q:(num->num->int->bool)->C`] THEN
    USE_FACT "kuchi" [`t:C->C`;
      `SND((f:((num->num->int->bool)->C)->(num->K)#(num->K)) q)`] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`q:(num->num->int->bool)->C`;
                                `(chi:(C->C)->num) t`] o check (fun th ->
      is_forall(concl th) && has_const "group_pow" th &&
      has_const "ring_of_num" th &&
      free_in `f:((num->num->int->bool)->C)->(num->K)#(num->K)` (concl th)))
          THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN CONV_TAC SYM_CONV THEN
    USE_THEN "vfacts" (MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN P /\ y IN P
          ==> (f:((num->num->int->bool)->C)->(num->K)#(num->K))
                (group_div G x y) =
              (group_div (FST(V:(num->K) group#(K->(num->K)->num->K)))
                 (FST(f x)) (FST(f y)),
               group_div (FST V) (SND(f x)) (SND(f y)))`
  (LABEL_TAC "fdiv") THENL
   [FIRST_ASSUM(ACCEPT_TAC o check (fun th ->
      is_forall(concl th) && has_const "group_div" th &&
      not(has_const "group_pow" th) &&
      free_in `f:((num->num->int->bool)->C)->(num->K)#(num->K)` (concl th) &&
      not(has_const "hopf_point_action" th)));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q n. q IN P
          ==> (f:((num->num->int->bool)->C)->(num->K)#(num->K))
                (group_pow G q n) =
              (SND(V:(num->K) group#(K->(num->K)->num->K)) (ring_of_num k n)
                 (FST(f q)),
               SND V (ring_of_num k n) (SND(f q)))`
  (LABEL_TAC "fpow") THENL
   [FIRST_ASSUM(ACCEPT_TAC o check (fun th ->
      is_forall(concl th) && has_const "group_pow" th &&
      has_const "ring_of_num" th &&
      free_in `f:((num->num->int->bool)->C)->(num->K)#(num->K)` (concl th)));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t (q:(num->num->int->bool)->C). t IN Gal /\
          (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
               ==> g(ring_sub c (t y) y) < &1) /\
          q IN N2
          ==> group_div G (hopf_point_action s t q) q IN N1`
  (LABEL_TAC "H2") THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "N2" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN EXPAND_TAC "N1" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    USE_FACT "actP" [`t:C->C`; `q:(num->num->int->bool)->C`] THEN
    USE_FACT "divP" [`hopf_point_action s t (q:(num->num->int->bool)->C)`;
                     `q:(num->num->int->bool)->C`] THEN
    USE_FACT "fact0" [`t:C->C`; `q:(num->num->int->bool)->C`] THEN
    USE_FACT "fdiv" [`hopf_point_action s t (q:(num->num->int->bool)->C)`;
                     `q:(num->num->int->bool)->C`] THEN
    USE_FACT "fcar" [`q:(num->num->int->bool)->C`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_DIV_REFL THEN REWRITE_TAC[GROUP_ID];
      USE_THEN "dispku" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t (q:(num->num->int->bool)->C). t IN Gal /\
          (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
               ==> g(ring_sub c (t y) y) < &1) /\
          q IN N3
          ==> group_div G (hopf_point_action s t q)
                (group_pow G q ((chi:(C->C)->num) t)) IN N2`
  (LABEL_TAC "H3") THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "N3" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN EXPAND_TAC "N2" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    USE_FACT "actP" [`t:C->C`; `q:(num->num->int->bool)->C`] THEN
    USE_FACT "powP" [`q:(num->num->int->bool)->C`; `(chi:(C->C)->num) t`] THEN
    USE_FACT "divP" [`hopf_point_action s t (q:(num->num->int->bool)->C)`;
                     `group_pow G (q:(num->num->int->bool)->C)
                        ((chi:(C->C)->num) t)`] THEN
    USE_FACT "fact" [`t:C->C`; `q:(num->num->int->bool)->C`] THEN
    USE_FACT "fpow" [`q:(num->num->int->bool)->C`; `(chi:(C->C)->num) t`] THEN
    USE_FACT "fdiv" [`hopf_point_action s t (q:(num->num->int->bool)->C)`;
                     `group_pow G (q:(num->num->int->bool)->C)
                        ((chi:(C->C)->num) t)`] THEN
    USE_FACT "kuchi" [`t:C->C`;
      `FST((f:((num->num->int->bool)->C)->(num->K)#(num->K)) q)`] THEN
    USE_FACT "fcar" [`q:(num->num->int->bool)->C`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_DIV_REFL THEN
    USE_THEN "vfacts" (MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t (q:(num->num->int->bool)->C). t IN Gal /\
          (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
               ==> g(ring_sub c (t y) y) < &1) /\
          q IN P
          ==> group_div G (hopf_point_action s t q) q IN N3`
  (LABEL_TAC "H4") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "N3" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    USE_FACT "actP" [`t:C->C`; `q:(num->num->int->bool)->C`] THEN
    USE_FACT "divP" [`hopf_point_action s t (q:(num->num->int->bool)->C)`;
                     `q:(num->num->int->bool)->C`] THEN
    USE_FACT "fact" [`t:C->C`; `q:(num->num->int->bool)->C`] THEN
    USE_FACT "fdiv" [`hopf_point_action s t (q:(num->num->int->bool)->C)`;
                     `q:(num->num->int->bool)->C`] THEN
    USE_FACT "fcar" [`q:(num->num->int->bool)->C`] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "dispku" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_id G IN (P:((num->num->int->bool)->C)->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `G:((num->num->int->bool)->C) group` GROUP_ID) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q:(num->num->int->bool)->C.
        q IN P ==> group_pow G q (p EXP 1) = group_id G`
  (LABEL_TAC "Hord1") THENL
   [X_GEN_TAC `q:(num->num->int->bool)->C` THEN DISCH_TAC THEN
    USE_THEN "finj" MATCH_MP_TAC THEN
    USE_FACT "powP" [`q:(num->num->int->bool)->C`; `p EXP 1`] THEN
    USE_FACT "fpow" [`q:(num->num->int->bool)->C`; `p EXP 1`] THEN
    USE_FACT "fcar" [`q:(num->num->int->bool)->C`] THEN
    SUBGOAL_THEN `ring_of_num k (p EXP 1) = ring_0 (k:K ring)` ASSUME_TAC THENL
     [REWRITE_TAC[EXP_1; RING_OF_NUM_EQ_0] THEN ASM_REWRITE_TAC[DIVIDES_REFL];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN
    USE_THEN "vfacts" (fun th -> CONJ_TAC THEN
      MATCH_MP_TAC(CONJUNCT1(CONJUNCT2 th)) THEN ASM_REWRITE_TAC[]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t y. t IN Gal /\
          (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
               ==> g(ring_sub c (t y) y) < &1) /\
          y IN ring_carrier c /\ ring_pow c y (p EXP 1) = ring_1 c
          ==> t y = ring_pow c y ((chi:(C->C)->num) t)`
  (LABEL_TAC "Hcyc1") THENL
   [REWRITE_TAC[EXP_1] THEN REPEAT STRIP_TAC THEN
    USE_THEN "chispec" (MP_TAC o SPEC `t:C->C`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`;
                 `s:(num->num->int->bool) ring`;
                 `hs:(num->int->bool)->num->num->int->bool`;
                 `d:(num->num->int->bool)->
                    ((num->num->int->bool)#(num->num->int->bool)->
                     num->int->bool)->bool`;
                 `e:(num->num->int->bool)->num->int->bool`;
                 `i:(num->num->int->bool)->num->num->int->bool`;
                 `b:(num->num->int->bool)->bool`; `1`;
                 `N1:((num->num->int->bool)->C)->bool`;
                 `N2:((num->num->int->bool)->C)->bool`;
                 `N3:((num->num->int->bool)->C)->bool`; `chi:(C->C)->num`]
    HOPF_POINTS_PADIC_INERTIA_DISPLACEMENT_CYCLOTOMIC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "K3c")] THEN
  MAP_EVERY X_GEN_TAC [`t:C->C`; `t':C->C`; `n:num`; `x1:num->K`; `x2:num->K`]
      THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `?q. q IN P /\
        (f:((num->num->int->bool)->C)->(num->K)#(num->K)) q = (x1,x2)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "fimg" (MP_TAC o REWRITE_RULE[EXTENSION; IN_IMAGE]) THEN
    DISCH_THEN(MP_TAC o SPEC `(x1:num->K),(x2:num->K)`) THEN
    EXPAND_TAC "EV" THEN ASM_REWRITE_TAC[PROD_GROUP; IN_CROSS] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  USE_FACT "actP" [`t:C->C`; `q:(num->num->int->bool)->C`] THEN
  USE_FACT "divP" [`hopf_point_action s t (q:(num->num->int->bool)->C)`;
                   `q:(num->num->int->bool)->C`] THEN
  USE_FACT "K3c" [`t:C->C`; `t':C->C`; `q:(num->num->int->bool)->C`] THEN
  USE_FACT "fact" [`t:C->C`; `q:(num->num->int->bool)->C`] THEN
  USE_FACT "fdiv" [`hopf_point_action s t (q:(num->num->int->bool)->C)`;
                   `q:(num->num->int->bool)->C`] THEN
  USE_FACT "fact" [`t':C->C`; `group_div G (hopf_point_action s t
      (q:(num->num->int->bool)->C)) q`] THEN
  USE_FACT "fpow" [`group_div G (hopf_point_action s t
      (q:(num->num->int->bool)->C)) q`; `(chi:(C->C)->num) t'`] THEN
  USE_FACT "chiuniq" [`t':C->C`; `n:num`] THEN
  SUBGOAL_THEN
   `(f:((num->num->int->bool)->C)->(num->K)#(num->K))
      (group_div G (hopf_point_action s t q) q) =
    (group_div (FST(V:(num->K) group#(K->(num->K)->num->K)))
       ((act:(C->C)->(num->K)->num->K) t x1) x1,
     group_div (FST V)
       (group_mul (FST V) (act t x2) ((z:(C->C)->(num->K)->num->K) t (act t
           x1)))
       x2)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:((num->num->int->bool)->C)->(num->K)#(num->K))
      (hopf_point_action s t' (group_div G (hopf_point_action s t q) q)) =
    f (group_pow G (group_div G (hopf_point_action s t q) q)
         ((chi:(C->C)->num) t'))`
  MP_TAC THENL [AP_TERM_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[PAIR_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Linear algebra on k^2: free module identities and the shear lemma.        *)
(* ------------------------------------------------------------------------- *)

let FREE_MODULE_MUL_REARRANGE = prove
 (`!(r:A ring) (s:I->bool) a b c d.
        a IN group_carrier(FST(free_module r s)) /\
        b IN group_carrier(FST(free_module r s)) /\
        c IN group_carrier(FST(free_module r s)) /\
        d IN group_carrier(FST(free_module r s))
        ==> group_mul (FST(free_module r s))
              (group_mul (FST(free_module r s)) a b)
              (group_mul (FST(free_module r s)) c d) =
            group_mul (FST(free_module r s))
              (group_mul (FST(free_module r s)) a c)
              (group_mul (FST(free_module r s)) b d)`,
  REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
  REWRITE_TAC[FREE_MODULE_OPERATIONS; RESTRICTION_EXTENSION] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
  MATCH_MP_TAC(RING_RULE
   `ring_add (r:A ring) (ring_add r a b) (ring_add r c d) =
    ring_add r (ring_add r a c) (ring_add r b d)`) THEN
  ASM_SIMP_TAC[]);;

let FREE_MODULE_SMUL_SHIFT = prove
 (`!(r:A ring) (s:I->bool) c q x.
        c IN ring_carrier r /\ q IN ring_carrier r /\
        x IN group_carrier(FST(free_module r s))
        ==> group_div (FST(free_module r s))
              (SND(free_module r s) c (SND(free_module r s) q x))
              (SND(free_module r s) c x) =
            SND(free_module r s) (ring_mul r c (ring_sub r q (ring_1 r))) x`,
  REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
  REWRITE_TAC[FREE_MODULE_OPERATIONS; FREE_MODULE_INV_DIV;
              RESTRICTION_EXTENSION] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
  MATCH_MP_TAC(RING_RULE
   `ring_sub (r:A ring) (ring_mul r c (ring_mul r q x)) (ring_mul r c x) =
    ring_mul r (ring_mul r c (ring_sub r q (ring_1 r))) x`) THEN
  ASM_SIMP_TAC[]);;

let FREE_MODULE_PAIR_ACTION_ADD = prove
 (`!(r:A ring) (s:I->bool) f z x1 x2 y1 y2.
        module_homomorphism r (free_module r s,free_module r s) f /\
        module_homomorphism r (free_module r s,free_module r s) z /\
        x1 IN group_carrier(FST(free_module r s)) /\
        x2 IN group_carrier(FST(free_module r s)) /\
        y1 IN group_carrier(FST(free_module r s)) /\
        y2 IN group_carrier(FST(free_module r s))
        ==> group_mul (FST(free_module r s))
              (f (group_mul (FST(free_module r s)) x2 y2))
              (z (f (group_mul (FST(free_module r s)) x1 y1))) =
            group_mul (FST(free_module r s))
              (group_mul (FST(free_module r s)) (f x2) (z (f x1)))
              (group_mul (FST(free_module r s)) (f y2) (z (f y1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun (t,v) -> MP_TAC(MP (REWRITE_RULE[PAIR] (ISPECL
     [`r:A ring`; `FST(free_module (r:A ring) (s:I->bool))`;
      `SND(free_module (r:A ring) (s:I->bool))`; v]
     MODULE_HOMOMORPHISM_ENDO_CLAUSES)) (ASSUME t)))
   [`module_homomorphism r (free_module r s,free_module r s)
       (f:(I->A)->I->A)`,`f:(I->A)->I->A`;
    `module_homomorphism r (free_module r s,free_module r s)
       (z:(I->A)->I->A)`,`z:(I->A)->I->A`] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC FREE_MODULE_MUL_REARRANGE THEN ASM_SIMP_TAC[]);;

let FREE_MODULE_PAIR_ACTION_SMUL = prove
 (`!(r:A ring) (s:I->bool) f z a x1 x2.
        module_homomorphism r (free_module r s,free_module r s) f /\
        module_homomorphism r (free_module r s,free_module r s) z /\
        a IN ring_carrier r /\
        x1 IN group_carrier(FST(free_module r s)) /\
        x2 IN group_carrier(FST(free_module r s))
        ==> group_mul (FST(free_module r s))
              (f (SND(free_module r s) a x2))
              (z (f (SND(free_module r s) a x1))) =
            SND(free_module r s) a
              (group_mul (FST(free_module r s)) (f x2) (z (f x1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun (t,v) -> MP_TAC(MP (REWRITE_RULE[PAIR] (ISPECL
     [`r:A ring`; `FST(free_module (r:A ring) (s:I->bool))`;
      `SND(free_module (r:A ring) (s:I->bool))`; v]
     MODULE_HOMOMORPHISM_ENDO_CLAUSES)) (ASSUME t)))
   [`module_homomorphism r (free_module r s,free_module r s)
       (f:(I->A)->I->A)`,`f:(I->A)->I->A`;
    `module_homomorphism r (free_module r s,free_module r s)
       (z:(I->A)->I->A)`,`z:(I->A)->I->A`] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (s:I->bool)`]
    MODULE_SMUL_MUL_GEN) THEN
  REWRITE_TAC[MODULE_FREE_MODULE] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[]);;

let FREE_MODULE_2_ORDINARY_SHEAR = prove
 (`!(G:H group) (k:K ring) act z u KK (I:H->bool) (ex:H->num->bool).
        field k /\
        group_action G (group_carrier(FST(free_module k {j:num | j < 2})))
          act /\
        (!g. g IN group_carrier G
             ==> module_homomorphism k (free_module k {j:num | j < 2},
                                        free_module k {j | j < 2}) (z g)) /\
        u IN group_carrier(FST(free_module k {j:num | j < 2})) /\
        ~(u = group_id(FST(free_module k {j:num | j < 2}))) /\
        (!g. g IN group_carrier G
             ==> ?a. a IN ring_carrier k /\
                     act g u = SND(free_module k {j:num | j < 2}) a u) /\
        I SUBSET group_carrier G /\
        (!x. x IN KK
             ==> FST x IN group_carrier(FST(free_module k {j:num | j < 2})) /\
                 SND x IN group_carrier(FST(free_module k {j:num | j < 2}))) /\
        (!x y. x IN KK /\ y IN KK
               ==> (group_mul (FST(free_module k {j:num | j < 2}))
                      (FST x) (FST y),
                    group_mul (FST(free_module k {j:num | j < 2}))
                      (SND x) (SND y))
                   IN KK) /\
        (!a x. a IN ring_carrier k /\ x IN KK
               ==> (SND(free_module k {j:num | j < 2}) a (FST x),
                    SND(free_module k {j:num | j < 2}) a (SND x)) IN KK) /\
        (!g x. g IN group_carrier G /\ x IN KK
               ==> (act g (FST x),
                    group_mul (FST(free_module k {j:num | j < 2}))
                      (act g (SND x)) (z g (act g (FST x)))) IN KK) /\
        (!g x1 x2. g IN I /\
                   x1 IN group_carrier(FST(free_module k {j:num | j < 2})) /\
                   x2 IN group_carrier(FST(free_module k {j:num | j < 2}))
                   ==> (group_div (FST(free_module k {j:num | j < 2}))
                          (act g x1) x1,
                        group_div (FST(free_module k {j:num | j < 2}))
                          (group_mul (FST(free_module k {j:num | j < 2}))
                             (act g x2) (z g (act g x1))) x2) IN KK) /\
        (!g n x. g IN I /\ ex g n /\ x IN KK
                 ==> act g (FST x) =
                     SND(free_module k {j:num | j < 2}) (ring_of_num k n)
                       (FST x) /\
                     group_mul (FST(free_module k {j:num | j < 2}))
                       (act g (SND x)) (z g (act g (FST x))) =
                     SND(free_module k {j:num | j < 2}) (ring_of_num k n)
                       (SND x)) /\
        (!g. g IN I ==> ?n. ex g n) /\
        (!x. x IN KK
             ==> ?a. a IN ring_carrier k /\
                     FST x = SND(free_module k {j:num | j < 2}) a u) /\
        (?w. (u,w) IN KK) /\
        (!w. (group_id(FST(free_module k {j:num | j < 2})),w) IN KK
             ==> ?a. a IN ring_carrier k /\
                     w = SND(free_module k {j:num | j < 2}) a u)
        ==> ?X. module_homomorphism k (free_module k {j:num | j < 2},
                                       free_module k {j | j < 2}) X /\
                (!g. g IN group_carrier G
                     ==> ?a. a IN ring_carrier k /\
                             group_mul (FST(free_module k {j:num | j < 2}))
                              (z g u)
                              (group_div (FST(free_module k {j:num | j < 2}))
                                (act g (X (act (group_inv G g) u))) (X u)) =
                             SND(free_module k {j:num | j < 2}) a u) /\
                (!g v. g IN I /\
                       v IN group_carrier(FST(free_module k {j:num | j < 2}))
                       ==> ?a. a IN ring_carrier k /\
                               group_mul (FST(free_module k {j:num | j < 2}))
                                (z g v)
                                (group_div (FST(free_module k {j:num | j < 2}))
                                  (act g (X (act (group_inv G g) v))) (X v)) =
                               SND(free_module k {j:num | j < 2}) a u) /\
                (!g. g IN I
                     ==> group_mul (FST(free_module k {j:num | j < 2}))
                          (z g u)
                          (group_div (FST(free_module k {j:num | j < 2}))
                            (act g (X (act (group_inv G g) u))) (X u)) =
                         group_id(FST(free_module k {j:num | j < 2})))`,
  let LABEL_CONJS names =
    DISCH_THEN(fun th -> EVERY (map2 (fun n c -> LABEL_TAC n c) names
                                     (CONJUNCTS th))) in
  let USE_FACT lab tms =
    USE_THEN lab (fun th -> MP_TAC(SPECL tms th) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC]) in
  let USE_FACTS lab tms =
    USE_THEN lab (fun th -> MP_TAC(SPECL tms th) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN STRIP_ASSUME_TAC]) in
  let VEC_TAC tm =
    REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
    REWRITE_TAC[FREE_MODULE_OPERATIONS; FREE_MODULE_INV_DIV;
                RESTRICTION_EXTENSION] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
    MATCH_MP_TAC(RING_RULE tm) THEN ASM_SIMP_TAC[] in
  let lemma_l1 = prove
   (`!(r:A ring) (s:I->bool) a x y.
          a IN group_carrier(FST(free_module r s)) /\
          x IN group_carrier(FST(free_module r s)) /\
          y IN group_carrier(FST(free_module r s))
          ==> group_mul (FST(free_module r s)) a
                (group_div (FST(free_module r s)) x y) =
              group_div (FST(free_module r s))
                (group_mul (FST(free_module r s)) x a) y`,
    VEC_TAC
     `ring_add (r:A ring) a (ring_sub r x y) =
      ring_sub r (ring_add r x a) y`) in
  let lemma_l2 = prove
   (`!(r:A ring) (s:I->bool) a x y w.
          a IN group_carrier(FST(free_module r s)) /\
          x IN group_carrier(FST(free_module r s)) /\
          y IN group_carrier(FST(free_module r s)) /\
          w IN group_carrier(FST(free_module r s))
          ==> group_mul (FST(free_module r s)) a
                (group_div (FST(free_module r s)) x y) =
              group_div (FST(free_module r s))
                (group_div (FST(free_module r s))
                   (group_mul (FST(free_module r s)) x a) w)
                (group_div (FST(free_module r s)) y w)`,
    VEC_TAC
     `ring_add (r:A ring) a (ring_sub r x y) =
      ring_sub r (ring_sub r (ring_add r x a) w) (ring_sub r y w)`) in
  let lemma_l3 = prove
   (`!(r:A ring) (s:I->bool) a x.
          a IN group_carrier(FST(free_module r s)) /\
          x IN group_carrier(FST(free_module r s))
          ==> group_mul (FST(free_module r s)) a
                (group_div (FST(free_module r s)) x
                   (group_mul (FST(free_module r s)) x a)) =
              group_id(FST(free_module r s))`,
    VEC_TAC
     `ring_add (r:A ring) a (ring_sub r x (ring_add r x a)) = ring_0 r`) in
  let lemma_l4 = prove
   (`!(r:A ring) (s:I->bool) c x y.
          c IN ring_carrier r /\
          x IN group_carrier(FST(free_module r s)) /\
          y IN group_carrier(FST(free_module r s))
          ==> group_div (FST(free_module r s)) x (SND(free_module r s) c y) =
              group_mul (FST(free_module r s)) x
                (SND(free_module r s) (ring_neg r c) y)`,
    VEC_TAC
     `ring_sub (r:A ring) x (ring_mul r c y) =
      ring_add r x (ring_mul r (ring_neg r c) y)`) in
  let lemma_l5 = prove
   (`!(r:A ring) (s:I->bool) c x.
          c IN ring_carrier r /\
          x IN group_carrier(FST(free_module r s))
          ==> group_mul (FST(free_module r s)) (SND(free_module r s) c x)
                (SND(free_module r s) (ring_neg r c) x) =
              group_id(FST(free_module r s))`,
    VEC_TAC
     `ring_add (r:A ring) (ring_mul r c x) (ring_mul r (ring_neg r c) x) =
      ring_0 r`) in
  REPEAT GEN_TAC THEN
  LABEL_CONJS ["fld"; "actn"; "zlin"; "uV"; "unz"; "Hstab"; "IG";
               "HKV"; "HKadd"; "HKmul"; "HKG"; "HKdisp"; "HKex"; "Hexn";
               "HKfst"; "Hw"; "HK0"] THEN
  REMOVE_THEN "Hw" (X_CHOOSE_THEN `w1:num->K` (LABEL_TAC "uw1")) THEN
  SUBGOAL_THEN
   `(w1:num->K) IN group_carrier(FST(free_module (k:K ring) {j:num | j < 2}))`
  (LABEL_TAC "w1V") THENL
   [USE_THEN "HKV" (MP_TAC o SPEC `(u:num->K,w1:num->K)`) THEN
    USE_THEN "uw1" (fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?j. j < 2 /\ ~((u:num->K) j = ring_0 (k:K ring))`
  (X_CHOOSE_THEN `j0:num` (CONJUNCTS_THEN2 (LABEL_TAC "j0") (LABEL_TAC "uj0")))
  THENL
   [USE_THEN "unz" MP_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `u:num->K`;
                   `group_id(FST(free_module (k:K ring) {j:num | j < 2}))`]
      FREE_MODULE_2_EQ) THEN
    ASM_SIMP_TAC[GROUP_ID] THEN
    REWRITE_TAC[FREE_MODULE_OPERATIONS; RESTRICTION; IN_ELIM_THM; ARITH] THEN
    MESON_TAC[ARITH_RULE `0 < 2 /\ 1 < 2`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x i. x IN group_carrier(FST(free_module (k:K ring) {j:num | j < 2})) /\
          i < 2 ==> (x:num->K) i IN ring_carrier k`
  (LABEL_TAC "coord") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
    EXISTS_TAC `{j:num | j < 2}` THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(u:num->K) j0 IN ring_carrier (k:K ring) /\
    ring_inv k ((u:num->K) j0) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "coord" (MP_TAC o SPECL [`u:num->K`; `j0:num`]) THEN
    ASM_SIMP_TAC[RING_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?X. module_homomorphism (k:K ring)
          (free_module k {j:num | j < 2},free_module k {j:num | j < 2}) X /\
        X (u:num->K) = (w1:num->K)`
  (X_CHOOSE_THEN `X:(num->K)->(num->K)`
    (CONJUNCTS_THEN2 (LABEL_TAC "Xlin") (LABEL_TAC "Xu"))) THENL
   [EXISTS_TAC
     `\v:num->K. SND(free_module (k:K ring) {j:num | j < 2})
                   (ring_div k (v(j0:num)) ((u:num->K) j0)) (w1:num->K)` THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:num->K` THEN DISCH_TAC THEN
      MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
        MODULE_SMUL_GEN) THEN EXISTS_TAC `k:K ring` THEN
      ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN MATCH_MP_TAC RING_DIV THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`x:num->K`; `y:num->K`] THEN STRIP_TAC THEN
      REWRITE_TAC[FREE_MODULE_OPERATIONS; RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM; ring_div] THEN
      SUBGOAL_THEN `(x:num->K) j0 IN ring_carrier k /\
                    (y:num->K) j0 IN ring_carrier k /\
                    (w1:num->K) i IN ring_carrier k`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; RING_TAC];
      MAP_EVERY X_GEN_TAC [`a:K`; `x:num->K`] THEN STRIP_TAC THEN
      REWRITE_TAC[FREE_MODULE_OPERATIONS; RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM; ring_div] THEN
      SUBGOAL_THEN `(x:num->K) j0 IN ring_carrier k /\
                    (w1:num->K) i IN ring_carrier k`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; RING_TAC];
      REWRITE_TAC[ring_div] THEN ASM_SIMP_TAC[FIELD_MUL_RINV] THEN
      MP_TAC(ISPECL [`k:K ring`;
                     `SND(free_module (k:K ring) {j:num | j < 2})
                        (ring_1 k) (w1:num->K)`; `w1:num->K`]
        FREE_MODULE_2_EQ) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
          MODULE_SMUL_GEN) THEN EXISTS_TAC `k:K ring` THEN
        ASM_REWRITE_TAC[MODULE_FREE_MODULE; RING_1];
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[FREE_MODULE_OPERATIONS; RESTRICTION; IN_ELIM_THM; ARITH] THEN
      CONJ_TAC THEN MATCH_MP_TAC RING_MUL_LID THEN ASM_SIMP_TAC[ARITH]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN group_carrier(FST(free_module (k:K ring) {j:num | j < 2}))
        ==> (X:(num->K)->(num->K)) v IN
            group_carrier(FST(free_module k {j:num | j < 2}))`
  (LABEL_TAC "Xin") THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `k:K ring` THEN
    USE_THEN "Xlin" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a v. a IN ring_carrier (k:K ring) /\
          v IN group_carrier(FST(free_module k {j:num | j < 2}))
          ==> (X:(num->K)->(num->K)) (SND(free_module k {j:num | j < 2}) a v) =
              SND(free_module k {j:num | j < 2}) a (X v)`
  (LABEL_TAC "Xsmul") THENL
   [USE_THEN "Xlin" (MP_TAC o REWRITE_RULE[MODULE_HOMOMORPHISM_GEN]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier(FST(free_module (k:K ring) {j:num | j < 2})) /\
          y IN group_carrier(FST(free_module k {j:num | j < 2}))
          ==> (X:(num->K)->(num->K))
                (group_div (FST(free_module k {j:num | j < 2})) x y) =
              group_div (FST(free_module k {j:num | j < 2})) (X x) (X y)`
  (LABEL_TAC "Xdiv") THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_DIV THEN
    USE_THEN "Xlin" (MP_TAC o REWRITE_RULE[MODULE_HOMOMORPHISM_GEN]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier (G:H group) /\
          x IN group_carrier(FST(free_module (k:K ring) {j:num | j < 2}))
          ==> (act:H->(num->K)->(num->K)) g x IN
              group_carrier(FST(free_module k {j:num | j < 2})) /\
              act g (act (group_inv G g) x) = x /\
              act (group_inv G g) (act g x) = x`
  (LABEL_TAC "actf") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "actn" (MP_TAC o REWRITE_RULE[group_action]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a1")
      (CONJUNCTS_THEN2 (LABEL_TAC "a2") (LABEL_TAC "a3"))) THEN
    CONJ_TAC THENL
     [USE_THEN "a1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `group_inv G (g:H) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G (g:H) (group_inv G g) = group_id G /\
      group_mul G (group_inv G g) g = group_id G`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_RINV; GROUP_MUL_LINV]; ALL_TAC] THEN
    USE_THEN "a3" (MP_TAC o SPECL [`g:H`; `group_inv G (g:H)`; `x:num->K`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "a3" (MP_TAC o SPECL [`group_inv G (g:H)`; `g:H`; `x:num->K`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "a2" (MP_TAC o SPEC `x:num->K`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier (G:H group) /\
          x IN group_carrier(FST(free_module (k:K ring) {j:num | j < 2}))
          ==> (z:H->(num->K)->(num->K)) g x IN
              group_carrier(FST(free_module k {j:num | j < 2}))`
  (LABEL_TAC "zV") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "zlin" (MP_TAC o SPEC `g:H`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN KK
        ==> ?b. b IN ring_carrier (k:K ring) /\
                group_div (FST(free_module k {j:num | j < 2})) (SND x)
                  ((X:(num->K)->(num->K)) (FST x)) =
                SND(free_module k {j:num | j < 2}) b (u:num->K)`
  (LABEL_TAC "Fx") THENL
   [X_GEN_TAC `x:(num->K)#(num->K)` THEN DISCH_TAC THEN
    USE_THEN "HKV" (MP_TAC o SPEC `x:(num->K)#(num->K)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "HKfst" (MP_TAC o SPEC `x:(num->K)#(num->K)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:K` STRIP_ASSUME_TAC) THEN
    USE_THEN "HKmul" (MP_TAC o SPECL [`ring_neg k (a:K)`;
                                      `(u:num->K,w1:num->K)`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_NEG]; REWRITE_TAC[FST; SND]] THEN
    DISCH_TAC THEN
    USE_THEN "HKadd" (MP_TAC o SPECL
     [`x:(num->K)#(num->K)`;
      `(SND(free_module (k:K ring) {j:num | j < 2}) (ring_neg k a) (u:num->K),
        SND(free_module k {j:num | j < 2}) (ring_neg k a) (w1:num->K))`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[FST; SND]] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:K ring`; `{j:num | j < 2}`; `a:K`; `u:num->K`]
      lemma_l5) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    DISCH_TAC THEN
    USE_THEN "HK0" (MP_TAC o SPEC
     `group_mul (FST(free_module (k:K ring) {j:num | j < 2}))
        (SND(x:(num->K)#(num->K)))
        (SND(free_module k {j:num | j < 2}) (ring_neg k a) (w1:num->K))`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:K` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `b:K` THEN ASM_REWRITE_TAC[] THEN
    USE_FACT "Xsmul" [`a:K`; `u:num->K`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:K ring`; `{j:num | j < 2}`; `a:K`;
                   `SND(x:(num->K)#(num->K))`; `w1:num->K`] lemma_l4) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier (k:K ring)
        ==> (SND(free_module k {j:num | j < 2}) a (u:num->K),
             (X:(num->K)->(num->K))
               (SND(free_module k {j:num | j < 2}) a u)) IN KK`
  (LABEL_TAC "Fu") THENL
   [X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    USE_FACT "Xsmul" [`a:K`; `u:num->K`] THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "HKmul" (MP_TAC o SPECL [`a:K`; `(u:num->K,w1:num->K)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[FST; SND]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier (G:H group)
        ==> group_inv G g IN group_carrier G /\
            ((act:H->(num->K)->(num->K)) (group_inv G g) (u:num->K),
             (X:(num->K)->(num->K)) (act (group_inv G g) u)) IN KK`
  (LABEL_TAC "Fg") THENL
   [X_GEN_TAC `g:H` THEN DISCH_TAC THEN
    SUBGOAL_THEN `group_inv G (g:H) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV]; ASM_REWRITE_TAC[]] THEN
    USE_THEN "Hstab" (MP_TAC o SPEC `group_inv G (g:H)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:K` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "Fu" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `X:(num->K)->(num->K)` THEN
  CONJ_TAC THENL [USE_THEN "Xlin" ACCEPT_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `g:H` THEN DISCH_TAC THEN
      USE_THEN "Fg" (MP_TAC o SPEC `g:H`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      USE_THEN "HKG" (MP_TAC o SPECL
       [`g:H`;
        `((act:H->(num->K)->(num->K)) (group_inv G g) (u:num->K),
          (X:(num->K)->(num->K)) (act (group_inv G g) u))`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[FST; SND]] THEN
      USE_FACTS "actf" [`g:H`; `u:num->K`] THEN
      REWRITE_TAC[ASSUME `(act:H->(num->K)->(num->K)) g
                      (act (group_inv (G:H group) g) (u:num->K)) = u`] THEN
      DISCH_THEN(fun th -> USE_THEN "Fx" (MP_TAC o C MATCH_MP th)) THEN
      REWRITE_TAC[FST; SND] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:K` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `b:K` THEN CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`k:K ring`; `{j:num | j < 2}`;
        `(z:H->(num->K)->(num->K)) g (u:num->K)`;
        `(act:H->(num->K)->(num->K)) g
           ((X:(num->K)->(num->K)) (act (group_inv (G:H group) g) (u:num->K)))`;
        `(X:(num->K)->(num->K)) u`] lemma_l1) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`g:H`; `v:num->K`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(g:H) IN group_carrier G` ASSUME_TAC THENL
       [USE_THEN "IG" (MP_TAC o REWRITE_RULE[SUBSET]) THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `group_inv G (g:H) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
      USE_FACTS "actf" [`g:H`; `v:num->K`] THEN
      USE_THEN "HKdisp" (MP_TAC o SPECL
       [`g:H`; `(act:H->(num->K)->(num->K)) (group_inv G g) (v:num->K)`;
        `(X:(num->K)->(num->K))
           (act (group_inv (G:H group) g) (v:num->K))`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[ASSUME `(act:H->(num->K)->(num->K)) g
                      (act (group_inv (G:H group) g) (v:num->K)) = v`] THEN
      DISCH_THEN(fun th -> USE_THEN "Fx" (MP_TAC o C MATCH_MP th)) THEN
      REWRITE_TAC[FST; SND] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:K` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `b:K` THEN CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`k:K ring`; `{j:num | j < 2}`;
        `(z:H->(num->K)->(num->K)) g (v:num->K)`;
        `(act:H->(num->K)->(num->K)) g
           ((X:(num->K)->(num->K)) (act (group_inv (G:H group) g) (v:num->K)))`;
        `(X:(num->K)->(num->K)) v`;
        `(X:(num->K)->(num->K)) (act (group_inv (G:H group) g) (v:num->K))`]
        lemma_l2) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "Xdiv" (MP_TAC o SPECL
       [`v:num->K`;
        `(act:H->(num->K)->(num->K)) (group_inv G g) (v:num->K)`]) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[GSYM th])] THEN
      FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `g:H` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(g:H) IN group_carrier G` ASSUME_TAC THENL
       [USE_THEN "IG" (MP_TAC o REWRITE_RULE[SUBSET]) THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "Hexn" (MP_TAC o SPEC `g:H`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `n:num`)] THEN
      USE_THEN "Fg" (MP_TAC o SPEC `g:H`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      USE_THEN "HKex" (MP_TAC o SPECL
       [`g:H`; `n:num`;
        `((act:H->(num->K)->(num->K)) (group_inv G g) (u:num->K),
          (X:(num->K)->(num->K)) (act (group_inv G g) u))`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[FST; SND]] THEN
      USE_FACTS "actf" [`g:H`; `u:num->K`] THEN
      REWRITE_TAC[ASSUME `(act:H->(num->K)->(num->K)) g
                      (act (group_inv (G:H group) g) (u:num->K)) = u`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC) THEN
      SUBGOAL_THEN
       `(X:(num->K)->(num->K)) u =
        group_mul (FST(free_module (k:K ring) {j:num | j < 2}))
          ((act:H->(num->K)->(num->K)) g
             (X (act (group_inv (G:H group) g) u)))
          ((z:H->(num->K)->(num->K)) g u)`
      SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS
         `SND(free_module (k:K ring) {j:num | j < 2}) (ring_of_num k n)
            ((X:(num->K)->(num->K))
               ((act:H->(num->K)->(num->K)) (group_inv (G:H group) g)
                  (u:num->K)))` THEN
        CONJ_TAC THENL
         [USE_THEN "Xsmul" (MP_TAC o SPECL
           [`ring_of_num (k:K ring) n`;
            `(act:H->(num->K)->(num->K)) (group_inv (G:H group) g) (u:num->K)`])
          THEN
          ANTS_TAC THENL [ASM_SIMP_TAC[RING_OF_NUM]; ALL_TAC] THEN
          ASM_REWRITE_TAC[];
          FIRST_ASSUM(ACCEPT_TAC o SYM)];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`k:K ring`; `{j:num | j < 2}`;
        `(z:H->(num->K)->(num->K)) g (u:num->K)`;
        `(act:H->(num->K)->(num->K)) g
           ((X:(num->K)->(num->K)) (act (group_inv (G:H group) g) (u:num->K)))`]
        lemma_l3) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Flat implies ordinary.                                                    *)
(* ------------------------------------------------------------------------- *)

let FLAT_EXTENSION_PADIC_ORDINARY_SHEAR = prove
 (`!p (c:C ring) h g (k:K ring) act z u t0 n0.
        prime p /\ 3 <= p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        field k /\ ring_char k = p /\
        group_action (galois_group(padic_integer_ring p,c)
                       (h o padic_integer_inclusion p))
         (group_carrier(FST(free_module k {j:num | j < 2}))) act /\
        (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                 (h o padic_integer_inclusion p))
             ==> module_homomorphism k (free_module k {j:num | j < 2},
                                        free_module k {j | j < 2}) (act t) /\
                 module_homomorphism k (free_module k {j:num | j < 2},
                                        free_module k {j | j < 2}) (z t)) /\
        flat_galois_module (padic_integer_ring p,c)
         (h o padic_integer_inclusion p)
         (prod_group (FST(free_module k {j:num | j < 2}))
                     (FST(free_module k {j:num | j < 2})))
         (\t (x,y). act t x,
                    group_mul (FST(free_module k {j:num | j < 2}))
                      (act t y) (z t (act t x))) /\
        u IN group_carrier(FST(free_module k {j:num | j < 2})) /\
        ~(u = group_id(FST(free_module k {j:num | j < 2}))) /\
        (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                 (h o padic_integer_inclusion p))
             ==> ?a. a IN ring_carrier k /\
                     act t u = SND(free_module k {j:num | j < 2}) a u) /\
        (!t v. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               v IN group_carrier(FST(free_module k {j:num | j < 2}))
               ==> ?a. a IN ring_carrier k /\
                       act t v =
                       group_mul (FST(free_module k {j:num | j < 2})) v
                        (SND(free_module k {j:num | j < 2}) a u)) /\
        (!t n. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               (!y. y IN ring_carrier c /\ ring_pow c y p = ring_1 c
                    ==> t y = ring_pow c y n)
               ==> act t u =
                   SND(free_module k {j:num | j < 2}) (ring_of_num k n) u) /\
        t0 IN group_carrier(galois_group(padic_integer_ring p,c)
                              (h o padic_integer_inclusion p)) /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (t0 y) y) < &1) /\
        (!y. y IN ring_carrier c /\ ring_pow c y p = ring_1 c
             ==> t0 y = ring_pow c y n0) /\
        ~((n0 == 1) (mod p))
        ==> ?X. module_homomorphism k (free_module k {j:num | j < 2},
                                       free_module k {j | j < 2}) X /\
                (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                         (h o padic_integer_inclusion p))
                     ==> ?a. a IN ring_carrier k /\
                             group_mul (FST(free_module k {j:num | j < 2}))
                              (z t u)
                              (group_div (FST(free_module k {j:num | j < 2}))
                                (act t (X (act (group_inv
                                  (galois_group(padic_integer_ring p,c)
                                    (h o padic_integer_inclusion p)) t) u)))
                                (X u)) =
                             SND(free_module k {j:num | j < 2}) a u) /\
                (!t v. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                           (h o padic_integer_inclusion p)) /\
                       (!y. y IN ring_carrier c /\ g y <= &1
                            ==> g(ring_sub c (t y) y) < &1) /\
                       v IN group_carrier(FST(free_module k {j:num | j < 2}))
                       ==> ?a. a IN ring_carrier k /\
                               group_mul (FST(free_module k {j:num | j < 2}))
                                (z t v)
                                (group_div (FST(free_module k {j:num | j < 2}))
                                  (act t (X (act (group_inv
                                    (galois_group(padic_integer_ring p,c)
                                      (h o padic_integer_inclusion p)) t) v)))
                                  (X v)) =
                               SND(free_module k {j:num | j < 2}) a u) /\
                (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                         (h o padic_integer_inclusion p)) /\
                     (!y. y IN ring_carrier c /\ g y <= &1
                          ==> g(ring_sub c (t y) y) < &1)
                     ==> group_mul (FST(free_module k {j:num | j < 2}))
                          (z t u)
                          (group_div (FST(free_module k {j:num | j < 2}))
                            (act t (X (act (group_inv
                              (galois_group(padic_integer_ring p,c)
                                (h o padic_integer_inclusion p)) t) u)))
                            (X u)) =
                         group_id(FST(free_module k {j:num | j < 2})))`,
  let has_const name th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = name))
        (concl th) in
  let USE_FACT lab tms =
    USE_THEN lab (fun th -> MP_TAC(SPECL tms th) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC]) in
  let mvth th = MP (REWRITE_RULE[PAIR] (ISPECL
      [`k:K ring`; `FST(V:(num->K) group#(K->(num->K)->num->K))`;
       `SND(V:(num->K) group#(K->(num->K)->num->K))`] th))
      (ASSUME `module (k:K ring) (V:(num->K) group#(K->(num->K)->num->K))`) in
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `hp = (h:((num->int->bool)#(num->int->bool)->bool)->C) o
         padic_integer_inclusion p` THEN
  ABBREV_TAC `V = free_module (k:K ring) {j:num | j < 2}` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `k:K ring`; `act:(C->C)->(num->K)->num->K`;
                 `z:(C->C)->(num->K)->num->K`; `u:num->K`]
    FLAT_EXTENSION_PADIC_INERTIA_DISPLACEMENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "K4d")] THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 ALGEBRAIC_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(c:C ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`padic_number_field p`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_INTEGER_RING_EMBEDDED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN `module (k:K ring) (V:(num->K) group#(K->(num->K)->num->K))`
  ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN REWRITE_TAC[MODULE_FREE_MODULE]; ALL_TAC] THEN
  ABBREV_TAC `GG = galois_group(padic_integer_ring p,c)
      (hp:(num->int->bool)->C)` THEN
  ABBREV_TAC `Gal = group_carrier(GG:(C->C) group)` THEN
  ABBREV_TAC
   `II = {t | t IN Gal /\
              (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
                   ==> g(ring_sub c (t y) y) < &1)}` THEN
  ABBREV_TAC
   `ex = \(t:C->C) (n:num). !y. y IN ring_carrier c /\ ring_pow c y p = ring_1 c
                               ==> t y = ring_pow c y n` THEN
  SUBGOAL_THEN
   `!t n. ex t n <=>
          !y. y IN ring_carrier c /\ ring_pow c y p = ring_1 c
              ==> (t:C->C) y = ring_pow c y n`
  (LABEL_TAC "exdef") THENL [EXPAND_TAC "ex" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN II <=>
        t IN Gal /\
        (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
             ==> g(ring_sub c (t y) y) < &1)`
  (LABEL_TAC "IIdef") THENL
   [EXPAND_TAC "II" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN Gal
        ==> (!x. x IN group_carrier(FST(V:(num->K) group#(K->(num->K)->num->K)))
                 ==> (act:(C->C)->(num->K)->num->K) t x IN group_carrier(FST
                     V) /\
                     (z:(C->C)->(num->K)->num->K) t x IN group_carrier(FST V))
                         /\
            act t (group_id(FST V)) = group_id(FST V) /\
            z t (group_id(FST V)) = group_id(FST V) /\
            (!x y. x IN group_carrier(FST V) /\ y IN group_carrier(FST V)
                   ==> act t (group_mul (FST V) x y) =
                       group_mul (FST V) (act t x) (act t y) /\
                       z t (group_mul (FST V) x y) =
                       group_mul (FST V) (z t x) (z t y) /\
                       act t (group_div (FST V) x y) =
                       group_div (FST V) (act t x) (act t y) /\
                       z t (group_div (FST V) x y) =
                       group_div (FST V) (z t x) (z t y)) /\
            (!a x. a IN ring_carrier k /\ x IN group_carrier(FST V)
                   ==> act t (SND V a x) = SND V a (act t x) /\
                       z t (SND V a x) = SND V a (z t x))`
  (LABEL_TAC "lin") THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:C->C` o check (fun th ->
      is_forall(concl th) && has_const "module_homomorphism" th)) THEN
    ASM_REWRITE_TAC[] THEN
    (let mh f th = MP (REWRITE_RULE[PAIR] (ISPECL
      [`k:K ring`; `FST(V:(num->K) group#(K->(num->K)->num->K))`;
       `SND(V:(num->K) group#(K->(num->K)->num->K))`; f]
      MODULE_HOMOMORPHISM_ENDO_CLAUSES)) th in
    DISCH_THEN(CONJUNCTS_THEN2
      (fun th -> MP_TAC(mh `(act:(C->C)->(num->K)->num->K) t` th))
      (fun th -> MP_TAC(mh `(z:(C->C)->(num->K)->num->K) t` th))) THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);
    ALL_TAC] THEN
  SUBGOAL_THEN `!t:C->C. t IN II ==> ?n. ex t (n:num)` (LABEL_TAC "exIn") THENL
   [X_GEN_TAC `t:C->C` THEN USE_THEN "IIdef" (fun th -> REWRITE_TAC[th]) THEN
    EXPAND_TAC "Gal" THEN EXPAND_TAC "GG" THEN
    REWRITE_TAC[IN_GALOIS_GROUP] THEN STRIP_TAC THEN
    USE_THEN "exdef" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_ROOTS_OF_UNITY_EXPONENT THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_automorphism c (t:C->C)` THEN
    SIMP_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t0:C->C) IN II /\ ex t0 (n0:num)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `KK = {x:(num->K)#(num->K) |
          FST x IN group_carrier(FST(V:(num->K) group#(K->(num->K)->num->K))) /\
          SND x IN group_carrier(FST V) /\
          (?a. a IN ring_carrier k /\ FST x = SND V a u) /\
          (!t n. t IN II /\ ex t n
                 ==> (act:(C->C)->(num->K)->num->K) t (FST x) =
                     SND V (ring_of_num k n) (FST x) /\
                     group_mul (FST V) (act t (SND x))
                       ((z:(C->C)->(num->K)->num->K) t (act t (FST x))) =
                     SND V (ring_of_num k n) (SND x))}` THEN
  SUBGOAL_THEN
   `!x. x IN KK <=>
        FST x IN group_carrier(FST(V:(num->K) group#(K->(num->K)->num->K))) /\
        SND x IN group_carrier(FST V) /\
        (?a. a IN ring_carrier k /\ FST x = SND V a u) /\
        (!t n. t IN II /\ ex t n
               ==> (act:(C->C)->(num->K)->num->K) t (FST x) =
                   SND V (ring_of_num k n) (FST x) /\
                   group_mul (FST V) (act t (SND x))
                     ((z:(C->C)->(num->K)->num->K) t (act t (FST x))) =
                   SND V (ring_of_num k n) (SND x))`
  (LABEL_TAC "KKdef") THENL
   [EXPAND_TAC "KK" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t x1 x2.
        t IN II /\
        x1 IN group_carrier(FST(V:(num->K) group#(K->(num->K)->num->K))) /\
        x2 IN group_carrier(FST V)
        ==> (group_div (FST V) ((act:(C->C)->(num->K)->num->K) t x1) x1,
             group_div (FST V)
               (group_mul (FST V) (act t x2)
                  ((z:(C->C)->(num->K)->num->K) t (act t x1))) x2) IN KK`
  (LABEL_TAC "SH5") THENL
   [REPEAT GEN_TAC THEN USE_THEN "IIdef" (fun th -> REWRITE_TAC[th]) THEN
    STRIP_TAC THEN USE_THEN "KKdef" (fun th -> REWRITE_TAC[th]) THEN
    USE_FACT "lin" [`t:C->C`] THEN
    SUBGOAL_THEN
     `(act:(C->C)->(num->K)->num->K) t x1 IN
      group_carrier(FST(V:(num->K) group#(K->(num->K)->num->K))) /\
      act t x2 IN group_carrier(FST V) /\
      (z:(C->C)->(num->K)->num->K) t (act t x1) IN group_carrier(FST V)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_DIV];
      ASM_SIMP_TAC[GROUP_DIV; GROUP_MUL];
      FIRST_ASSUM(MP_TAC o SPECL [`t:C->C`; `x1:num->K`] o check (fun th ->
        is_forall(concl th) && has_const "group_mul" th &&
        free_in `u:num->K` (concl th) && not(has_const "ring_of_num" th) &&
        not(free_in `KK:(num->K)#(num->K)->bool` (concl th)))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:K` (CONJUNCTS_THEN2 ASSUME_TAC
        SUBST1_TAC)) THEN
      EXISTS_TAC `a:K` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `SND(V:(num->K) group#(K->(num->K)->num->K)) a u IN
                    group_carrier(FST V)` ASSUME_TAC THENL
       [MATCH_MP_TAC(mvth MODULE_SMUL) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`FST(V:(num->K) group#(K->(num->K)->num->K))`;
                     `group_mul (FST(V:(num->K) group#(K->(num->K)->num->K)))
                        x1 (SND V a u)`; `x1:num->K`;
                     `SND(V:(num->K) group#(K->(num->K)->num->K)) a u`]
        ABELIAN_GROUP_DIV_EQ) THEN
      REWRITE_TAC[mvth MODULE_IMP_ABELIAN_GROUP] THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; DISCH_THEN SUBST1_TAC] THEN
      REFL_TAC;
      MAP_EVERY X_GEN_TAC [`t':C->C`; `n:num`] THEN
      USE_THEN "IIdef" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "exdef" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
      USE_THEN "K4d" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `r0 = ring_of_num (k:K ring) n0` THEN
  SUBGOAL_THEN
   `ring_sub k (r0:K) (ring_1 k) IN ring_carrier k /\
    ~(ring_sub k r0 (ring_1 k) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r0" THEN SIMP_TAC[RING_SUB; RING_OF_NUM; RING_1] THEN
    SIMP_TAC[RING_SUB_EQ_0; RING_OF_NUM; RING_1] THEN
    REWRITE_TAC[GSYM RING_OF_NUM_1; RING_OF_NUM_EQ] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `c0 = ring_inv (k:K ring) (ring_sub k r0 (ring_1 k))` THEN
  SUBGOAL_THEN
   `(c0:K) IN ring_carrier k /\
    ring_mul k c0 (ring_sub k r0 (ring_1 k)) = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c0" THEN ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV]; ALL_TAC] THEN
  SUBGOAL_THEN `(r0:K) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "r0" THEN REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(act:(C->C)->(num->K)->num->K) t0 u =
    SND(V:(num->K) group#(K->(num->K)->num->K)) r0 u`
  ASSUME_TAC THENL
   [EXPAND_TAC "r0" THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?w. (u:num->K,w:num->K) IN KK` (LABEL_TAC "SH9") THENL
   [SUBGOAL_THEN `SND(V:(num->K) group#(K->(num->K)->num->K)) c0 u IN
                  group_carrier(FST V)` ASSUME_TAC THENL
     [MATCH_MP_TAC(mvth MODULE_SMUL) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `group_id(FST(V:(num->K) group#(K->(num->K)->num->K))) IN
                  group_carrier(FST V)` ASSUME_TAC THENL
     [REWRITE_TAC[GROUP_ID]; ALL_TAC] THEN
    USE_FACT "SH5" [`t0:C->C`;
      `SND(V:(num->K) group#(K->(num->K)->num->K)) c0 u`;
      `group_id(FST(V:(num->K) group#(K->(num->K)->num->K)))`] THEN
    SUBGOAL_THEN
     `group_div (FST(V:(num->K) group#(K->(num->K)->num->K)))
        ((act:(C->C)->(num->K)->num->K) t0 (SND V c0 u)) (SND V c0 u) = u`
    MP_TAC THENL
     [USE_THEN "lin" (fun th -> MP_TAC(CONJUNCT1(MP (SPECL [`c0:K`; `u:num->K`]
        (CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2(MP (SPEC `t0:C->C` th)
          (ASSUME `(t0:C->C) IN Gal`))))))) (CONJ (ASSUME `(c0:K) IN
              ring_carrier k`)
          (ASSUME `(u:num->K) IN group_carrier
                     (FST(V:(num->K) group#(K->(num->K)->num->K)))`))))) THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:K ring`; `{j:num | j < 2}`; `c0:K`; `r0:K`; `u:num->K`]
        FREE_MODULE_SMUL_SHIFT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC(mvth MODULE_1_SMUL) THEN ASM_REWRITE_TAC[];
      DISCH_THEN(fun eq -> FIRST_X_ASSUM(fun th ->
        if free_in `KK:(num->K)#(num->K)->bool` (concl th) &&
           not(is_forall(concl th)) && has_const "group_div" th
        then MP_TAC(REWRITE_RULE[eq] th) else failwith ""))] THEN
    DISCH_TAC THEN
    EXISTS_TAC
     `group_div (FST(V:(num->K) group#(K->(num->K)->num->K)))
        (group_mul (FST V)
          ((act:(C->C)->(num->K)->num->K) t0 (group_id(FST V)))
          ((z:(C->C)->(num->K)->num->K) t0 (act t0 (SND V c0 u))))
        (group_id(FST V))` THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. (group_id(FST(V:(num->K) group#(K->(num->K)->num->K))),w) IN KK
        ==> ?a. a IN ring_carrier k /\ w = SND V a u`
  (LABEL_TAC "SH10") THENL
   [X_GEN_TAC `w:num->K` THEN USE_THEN "KKdef" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC))) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`t0:C->C`; `n0:num`] o check (fun th ->
      is_forall(concl th) && free_in `w:num->K` (concl th) &&
      has_const "ring_of_num" th)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
    USE_FACT "lin" [`t0:C->C`] THEN
    SUBGOAL_THEN
     `(act:(C->C)->(num->K)->num->K) t0 w =
      SND(V:(num->K) group#(K->(num->K)->num->K)) r0 w`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
        has_const "ring_of_num" th && free_in `w:num->K` (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_RID THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`t0:C->C`; `w:num->K`] o check (fun th ->
      is_forall(concl th) && has_const "group_mul" th &&
      free_in `u:num->K` (concl th) && not(has_const "ring_of_num" th) &&
      not(free_in `KK:(num->K)#(num->K)->bool` (concl th)))) THEN
    ANTS_TAC THENL
     [USE_THEN "IIdef" (MP_TAC o SPEC `t0:C->C`) THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `a:K` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC `ring_mul k (c0:K) a` THEN ASM_SIMP_TAC[RING_MUL] THEN
    SUBGOAL_THEN `SND(V:(num->K) group#(K->(num->K)->num->K)) a u IN
                  group_carrier(FST V)` ASSUME_TAC THENL
     [MATCH_MP_TAC(mvth MODULE_SMUL) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `SND(V:(num->K) group#(K->(num->K)->num->K))
        (ring_sub k r0 (ring_1 k)) w = SND V a u`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[mvth MODULE_SUB_SMUL; RING_1] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        free_in `r0:K` (concl th) && free_in `w:num->K` (concl th) &&
        not(has_const "ring_sub" th))) THEN
      ASM_SIMP_TAC[mvth MODULE_1_SMUL] THEN
      MP_TAC(ISPECL [`FST(V:(num->K) group#(K->(num->K)->num->K))`;
                     `group_mul (FST(V:(num->K) group#(K->(num->K)->num->K)))
                        w (SND V a u)`; `w:num->K`;
                     `SND(V:(num->K) group#(K->(num->K)->num->K)) a u`]
        ABELIAN_GROUP_DIV_EQ) THEN
      REWRITE_TAC[mvth MODULE_IMP_ABELIAN_GROUP] THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; SIMP_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[mvth MODULE_MUL_SMUL] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      has_const "ring_sub" th && free_in `w:num->K` (concl th))) THEN
    ASM_SIMP_TAC[GSYM(mvth MODULE_MUL_SMUL); mvth MODULE_1_SMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN II
        ==> t IN Gal /\
            module_homomorphism k (V,V) ((act:(C->C)->(num->K)->num->K) t) /\
            module_homomorphism k (V:(num->K) group#(K->(num->K)->num->K),V)
              ((z:(C->C)->(num->K)->num->K) t)`
  (LABEL_TAC "mhI") THENL
   [X_GEN_TAC `t:C->C` THEN USE_THEN "IIdef" (fun th -> REWRITE_TAC[th]) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && has_const "module_homomorphism" th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN KK /\ y IN KK
          ==> (group_mul (FST(V:(num->K) group#(K->(num->K)->num->K)))
                 (FST x) (FST y),
               group_mul (FST V) (SND x) (SND y)) IN KK`
  (LABEL_TAC "SH2") THENL
   [REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`x1:num->K`; `x2:num->K`; `y1:num->K`; `y2:num->K`]
        THEN
    USE_THEN "KKdef" (fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[FST; SND] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:K` (CONJUNCTS_THEN2 ASSUME_TAC
          (ASSUME_TAC o SYM))) (LABEL_TAC "K4x"))))
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:K` (CONJUNCTS_THEN2 ASSUME_TAC
          (ASSUME_TAC o SYM))) (LABEL_TAC "K4y"))))) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL];
      ASM_SIMP_TAC[GROUP_MUL];
      EXISTS_TAC `ring_add k a b:K` THEN
      ASM_SIMP_TAC[RING_ADD; mvth MODULE_ADD_SMUL];
      MAP_EVERY X_GEN_TAC [`t:C->C`; `n:num`] THEN STRIP_TAC THEN
      USE_FACT "mhI" [`t:C->C`] THEN
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (fun th ->
        is_conj(concl th) && has_const "module_homomorphism" th)) THEN
      USE_FACT "lin" [`t:C->C`] THEN
      USE_THEN "K4x" (fun th -> MP_TAC(SPECL [`t:C->C`; `n:num`] th)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      USE_THEN "K4y" (fun th -> MP_TAC(SPECL [`t:C->C`; `n:num`] th)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[mvth MODULE_SMUL_MUL; RING_OF_NUM];
        MP_TAC(ISPECL [`k:K ring`; `{j:num | j < 2}`;
                       `(act:(C->C)->(num->K)->num->K) t`;
                       `(z:(C->C)->(num->K)->num->K) t`;
                       `x1:num->K`; `x2:num->K`; `y1:num->K`; `y2:num->K`]
          FREE_MODULE_PAIR_ACTION_ADD) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[];
          REWRITE_TAC[ASSUME `free_module (k:K ring) {j:num | j < 2} = V`] THEN
          DISCH_THEN SUBST1_TAC] THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC(mvth MODULE_SMUL_MUL) THEN ASM_REWRITE_TAC[RING_OF_NUM]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a x. a IN ring_carrier k /\ x IN KK
          ==> (SND(V:(num->K) group#(K->(num->K)->num->K)) a (FST x),
               SND V a (SND x)) IN KK`
  (LABEL_TAC "SH3") THENL
   [REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:K`; `x1:num->K`; `x2:num->K`] THEN
    USE_THEN "KKdef" (fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[FST; SND] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:K` (CONJUNCTS_THEN2 ASSUME_TAC
          (ASSUME_TAC o SYM))) (LABEL_TAC "K4x"))))) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(mvth MODULE_SMUL) THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC(mvth MODULE_SMUL) THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `ring_mul k a b:K` THEN
      ASM_SIMP_TAC[RING_MUL; mvth MODULE_MUL_SMUL];
      MAP_EVERY X_GEN_TAC [`t:C->C`; `n:num`] THEN STRIP_TAC THEN
      USE_FACT "mhI" [`t:C->C`] THEN
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (fun th ->
        is_conj(concl th) && has_const "module_homomorphism" th)) THEN
      USE_FACT "lin" [`t:C->C`] THEN
      USE_THEN "K4x" (fun th -> MP_TAC(SPECL [`t:C->C`; `n:num`] th)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[] THEN MATCH_MP_TAC(mvth MODULE_SMUL_SMUL_SYM) THEN
        ASM_REWRITE_TAC[RING_OF_NUM];
        MP_TAC(ISPECL [`k:K ring`; `{j:num | j < 2}`;
                       `(act:(C->C)->(num->K)->num->K) t`;
                       `(z:(C->C)->(num->K)->num->K) t`;
                       `a:K`; `x1:num->K`; `x2:num->K`]
          FREE_MODULE_PAIR_ACTION_SMUL) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[];
          REWRITE_TAC[ASSUME `free_module (k:K ring) {j:num | j < 2} = V`] THEN
          DISCH_THEN SUBST1_TAC] THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(mvth MODULE_SMUL_SMUL_SYM) THEN
        ASM_REWRITE_TAC[RING_OF_NUM]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g0 x. g0 IN Gal /\ x IN KK
           ==> ((act:(C->C)->(num->K)->num->K) g0 (FST x),
                group_mul (FST(V:(num->K) group#(K->(num->K)->num->K)))
                  (act g0 (SND x))
                  ((z:(C->C)->(num->K)->num->K) g0 (act g0 (FST x)))) IN KK`
  (LABEL_TAC "SH4") THENL
   [REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`g0:C->C`; `x1:num->K`; `x2:num->K`] THEN
    USE_THEN "KKdef" (fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[FST; SND] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:K` (CONJUNCTS_THEN2 ASSUME_TAC
          (ASSUME_TAC o SYM))) (LABEL_TAC "K4x"))))) THEN
    USE_FACT "lin" [`g0:C->C`] THEN
    SUBGOAL_THEN
     `module_homomorphism k (V,V) ((act:(C->C)->(num->K)->num->K) g0) /\
      module_homomorphism k (V:(num->K) group#(K->(num->K)->num->K),V)
        ((z:(C->C)->(num->K)->num->K) g0)`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && has_const "module_homomorphism" th &&
        not(free_in `II:(C->C)->bool` (concl th)))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      ASM_SIMP_TAC[GROUP_MUL];
      FIRST_ASSUM(MP_TAC o SPEC `g0:C->C` o check (fun th ->
        is_forall(concl th) && free_in `u:num->K` (concl th) &&
        not(has_const "ring_of_num" th) && not(has_const "group_mul" th) &&
        not(free_in `KK:(num->K)#(num->K)->bool` (concl th)))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `a1:K` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `ring_mul k b a1:K` THEN ASM_SIMP_TAC[RING_MUL] THEN
      FIRST_X_ASSUM(fun th -> if concl th = `SND(V:(num->K)
          group#(K->(num->K)->num->K)) b u = x1`
        then SUBST1_TAC(SYM th) else failwith "") THEN
      ASM_SIMP_TAC[mvth MODULE_MUL_SMUL];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`t:C->C`; `n:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(t:C->C) IN Gal` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `t' = group_mul (GG:(C->C) group) (group_inv GG g0)
                       (group_mul GG t g0)` THEN
    SUBGOAL_THEN `(t':C->C) IN Gal /\ t' IN II /\ ex t' (n:num)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`p:num`; `c:C ring`;
                     `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                     `g:C->real`; `g0:C->C`; `t:C->C`; `n:num`]
        PADIC_INERTIA_CONJUGATE) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL
       [USE_THEN "IIdef" (MP_TAC o SPEC `t:C->C`) THEN
        USE_THEN "exdef" (MP_TAC o SPECL [`t:C->C`; `n:num`]) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[];
        ALL_TAC] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `(t':C->C) IN Gal` ASSUME_TAC THENL
       [EXPAND_TAC "t'" THEN EXPAND_TAC "Gal" THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
        ASM_MESON_TAC[GROUP_MUL; GROUP_INV];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "exdef" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
  USE_THEN "K4x" (fun th -> MP_TAC(SPECL [`t':C->C`; `n:num`] th)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN2
    (LABEL_TAC "e1") (LABEL_TAC "e2"))] THEN
  SUBGOAL_THEN `group_mul (GG:(C->C) group) g0 t' = group_mul GG t g0`
  (LABEL_TAC "gid") THENL
   [EXPAND_TAC "t'" THEN
    SUBGOAL_THEN `(g0:C->C) IN group_carrier GG /\ (t:C->C) IN group_carrier GG`
    STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL; GROUP_MUL_RINV;
                 GROUP_MUL_LID];
    ALL_TAC] THEN
  MAP_EVERY (fun (lab,a,b) ->
    MP_TAC(ISPECL [`padic_integer_ring p`; `c:C ring`; `hp:(num->int->bool)->C`;
      `prod_group (FST(V:(num->K) group#(K->(num->K)->num->K))) (FST V)`;
      `\(t:C->C) ((x:num->K),(y:num->K)).
         (act:(C->C)->(num->K)->num->K) t x,
         group_mul (FST(V:(num->K) group#(K->(num->K)->num->K))) (act t y)
           ((z:(C->C)->(num->K)->num->K) t (act t x))`;
      a; b; `(x1:num->K),(x2:num->K)`] FLAT_GALOIS_MODULE_ACTION_COMPOSE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[PROD_GROUP; IN_CROSS]; ALL_TAC] THEN
    REWRITE_TAC[ASSUME `galois_group(padic_integer_ring p,c)
                          (hp:(num->int->bool)->C) = GG`] THEN
    CONV_TAC(LAND_CONV(DEPTH_CONV GEN_BETA_CONV)) THEN
    DISCH_THEN(LABEL_TAC lab))
   [("C1",`t:C->C`,`g0:C->C`); ("C2",`g0:C->C`,`t':C->C`)] THEN
  USE_THEN "C1" (fun c1 -> USE_THEN "C2" (fun c2 -> USE_THEN "gid" (fun gid ->
    MP_TAC(TRANS c1 (SYM(REWRITE_RULE[gid] c2)))))) THEN
  REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "e2" (fun e2 -> USE_THEN "e1" (fun e1 -> REWRITE_TAC[e2; e1])) THEN
  CONJ_TAC THENL
   [USE_THEN "lin" (fun th -> ACCEPT_TAC(CONJUNCT1(MP
      (SPECL [`ring_of_num k n:K`; `x1:num->K`]
      (CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2(MP (SPEC `g0:C->C` th)
        (ASSUME `(g0:C->C) IN Gal`)))))))
      (CONJ (ISPECL [`k:K ring`; `n:num`] RING_OF_NUM)
        (ASSUME `(x1:num->K) IN group_carrier
                   (FST(V:(num->K) group#(K->(num->K)->num->K)))`)))));
    MP_TAC(ISPECL [`k:K ring`; `{j:num | j < 2}`;
                   `(act:(C->C)->(num->K)->num->K) g0`;
                   `(z:(C->C)->(num->K)->num->K) g0`;
                   `ring_of_num k n:K`; `x1:num->K`; `x2:num->K`]
      FREE_MODULE_PAIR_ACTION_SMUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_NUM];
      REWRITE_TAC[ASSUME `free_module (k:K ring) {j:num | j < 2} = V`] THEN
      SIMP_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`GG:(C->C) group`; `k:K ring`;
                 `act:(C->C)->(num->K)->num->K`;
                 `z:(C->C)->(num->K)->num->K`; `u:num->K`;
                 `KK:(num->K)#(num->K)->bool`; `II:(C->C)->bool`;
                 `ex:(C->C)->num->bool`]
    FREE_MODULE_2_ORDINARY_SHEAR) THEN
  REWRITE_TAC[ASSUME `free_module (k:K ring) {j:num | j < 2} = V`;
              ASSUME `group_carrier (GG:(C->C) group) = Gal`] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `t:C->C` o check (fun th ->
        is_forall(concl th) && has_const "module_homomorphism" th &&
        not(free_in `II:(C->C)->bool` (concl th)))) THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[SUBSET] THEN USE_THEN "IIdef" (fun th -> REWRITE_TAC[th]) THEN
      SIMP_TAC[];
      USE_THEN "KKdef" (fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[];
      REPEAT GEN_TAC THEN USE_THEN "KKdef" (fun th -> REWRITE_TAC[th]) THEN
      STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "KKdef" (fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `X:(num->K)->num->K` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `X:(num->K)->num->K` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
     `!t:C->C. t IN II <=>
        t IN Gal /\
        (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
             ==> g(ring_sub c (t y) y) < &1)`; GSYM CONJ_ASSOC]) THEN
    ASM_REWRITE_TAC[]]);;
