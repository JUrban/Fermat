(* ========================================================================= *)
(* Torsion by reduction for general Weierstrass models. At an odd prime p    *)
(* of good reduction, completing the square (the change of variables         *)
(* (1,0,-a1/2,-a3/2), which is p-integral since p is odd) carries the        *)
(* curve to y^2 = cubic, with an isomorphic group over Q and an isomorphic   *)
(* reduced group over F_p. So the torsion of E(Q) is finite and its order    *)
(* divides #E~(F_p). Examples: y^2 + y = x^3 - x (conductor 37) has          *)
(* trivial torsion, and y^2 + y = x^3 - x^2 - 10x - 20 (conductor 11) has    *)
(* exactly the five torsion points O, (5,5), (16,-61), (16,60), (5,-6).      *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecrank.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ectorsion_iface = !the_interface;;
let ellport_ectorsion_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Isomorphic groups have the same torsion, so the same number of torsion    *)
(* elements.                                                                 *)
(* ------------------------------------------------------------------------- *)

let GROUP_ISOMORPHISM_TORSION = prove
 (`!G H (f:A->B).
        group_isomorphism(G,H) f
        ==> IMAGE f {x | x IN group_carrier G /\
                         ?n. ~(n = 0) /\ group_pow G x n = group_id G} =
            {y | y IN group_carrier H /\
                 ?n. ~(n = 0) /\ group_pow H y n = group_id H}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [group_epimorphism] o
    MATCH_MP GROUP_ISOMORPHISM_IMP_EPIMORPHISM) THEN
  MATCH_MP_TAC(SET_RULE
   `(!x:A. x IN s /\ (f:A->B) x IN t ==> ((Q:B->bool)(f x) <=> P x))
    ==> IMAGE f s = t
        ==> IMAGE f {x | x IN s /\ P x} = {y | y IN t /\ Q y}`) THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_ELEMENT_ORDER_MONOMORPHIC_IMAGE o
    C CONJ (ASSUME `(x:A) IN group_carrier G`)) THEN
  ASM_SIMP_TAC[GSYM GROUP_ELEMENT_ORDER_NONZERO]);;

let ISOMORPHIC_GROUP_TORSION_CARD = prove
 (`!(G:A group) (H:B group).
        G isomorphic_group H
        ==> (FINITE {x | x IN group_carrier G /\
                         ?n. ~(n = 0) /\ group_pow G x n = group_id G} <=>
             FINITE {y | y IN group_carrier H /\
                         ?n. ~(n = 0) /\ group_pow H y n = group_id H}) /\
            (FINITE {x | x IN group_carrier G /\
                         ?n. ~(n = 0) /\ group_pow G x n = group_id G}
             ==> CARD {x | x IN group_carrier G /\
                           ?n. ~(n = 0) /\ group_pow G x n = group_id G} =
                 CARD {y | y IN group_carrier H /\
                           ?n. ~(n = 0) /\ group_pow H y n = group_id H})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[isomorphic_group] THEN
  DISCH_THEN(X_CHOOSE_TAC `f:A->B`) THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP GROUP_ISOMORPHISM_TORSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
  SUBGOAL_THEN
   `!x y. x IN {x | x IN group_carrier G /\
                    ?n. ~(n = 0) /\ group_pow G x n = group_id G} /\
          y IN {x | x IN group_carrier G /\
                    ?n. ~(n = 0) /\ group_pow G x n = group_id G} /\
          (f:A->B) x = f y ==> x = y`
  (fun th -> REWRITE_TAC[MATCH_MP FINITE_IMAGE_INJ_EQ th] THEN
             DISCH_TAC THEN CONV_TAC SYM_CONV THEN
             MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[th]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Completing the square: the change of variables (1,0,s,t) and its effect   *)
(* on the coefficients, over any field.                                      *)
(* ------------------------------------------------------------------------- *)

let EC_COV_SHEAR = prove
 (`!f a1 a2 a3 a4 a6 s t:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f
        ==> ec_cov(f,a1,a2,a3,a4,a6) (ring_1 f,ring_0 f,s,t) =
            (f,ring_add f a1 (ring_mul f (ring_of_num f 2) s),
             ring_sub f (ring_sub f a2 (ring_mul f s a1)) (ring_pow f s 2),
             ring_add f a3 (ring_mul f (ring_of_num f 2) t),
             ring_sub f (ring_sub f (ring_sub f a4 (ring_mul f s a3))
                                    (ring_mul f t a1))
                        (ring_mul f (ring_of_num f 2) (ring_mul f s t)),
             ring_sub f (ring_sub f a6 (ring_mul f t a3)) (ring_pow f t 2))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_cov; ring_div; RING_POW_ONE; RING_INV_1; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let EC_COV_DISC_1 = prove
 (`!f a1 a2 a3 a4 a6 r s t:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        r IN ring_carrier f /\ s IN ring_carrier f /\ t IN ring_carrier f
        ==> ec_disc(ec_cov(f,a1,a2,a3,a4,a6) (ring_1 f,r,s,t)) =
            ec_disc(f,a1,a2,a3,a4,a6)`,
  SIMP_TAC[EC_COV_INVARIANTS; RING_1; FIELD_NONTRIVIAL; RING_POW_ONE;
           RING_DIV_1; EC_INVARIANTS_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Small facts: halving preserves p-integrality for odd p; a quantity        *)
(* that is not divisible by p is nonzero; the group of a curve over a        *)
(* finite field is finite, and a change of variables preserves its order.    *)
(* ------------------------------------------------------------------------- *)

let RAT_PINT_DIV2 = prove
 (`!p x. prime p /\ ~(p = 2) /\ rat_pint p x ==> rat_pint p (x / &2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rat_pint] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `m:int` (X_CHOOSE_THEN `n:int` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC [`m:int`; `&2 * n:int`] THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`&p:int`; `&2:int`; `n:int`] INT_PRIME_DIVPROD) THEN
    ASM_REWRITE_TAC[INT_PRIME; GSYM num_divides] THEN
    ASM_MESON_TAC[DIVIDES_PRIME_PRIME; PRIME_2];
    SUBGOAL_THEN `~(real_of_int n = &0)` MP_TAC THENL
     [REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq] THEN
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(&p divides (&0:int))` THEN REWRITE_TAC[INT_DIVIDES_0];
      ASM_REWRITE_TAC[int_mul_th; int_of_num_th] THEN CONV_TAC REAL_FIELD]]);;

let RAT_PMULT_NONZERO = prove
 (`!p k x. ~(p = 1) /\ ~rat_pmult p k x ==> ~(x = &0)`,
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[TAUT `a /\ ~b ==> ~c <=> a /\ c ==> b`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[rat_pmult; real_div; REAL_MUL_LZERO] THEN
  ASM_SIMP_TAC[RAT_PINT_NUM]);;

let EC_GROUP_FINITE = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> FINITE(group_carrier(ec_group(f,a1,a2,a3,a4,a6)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[EC_GROUP] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `ec_curve(f:A ring,a1,a2,a3,a4,a6)` THEN
  ASM_SIMP_TAC[EC_CARD_FIBRES] THEN
  REWRITE_TAC[SUBSET; IN; EC_POINTS_IMP_CURVE]);;

let EC_COV_CARD_GROUP = prove
 (`!f a1 a2 a3 a4 a6 u r s t:A.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        u IN ring_carrier f /\ r IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\ ~(u = ring_0 f)
        ==> CARD(group_carrier(ec_group(ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t)))) =
            CARD(group_carrier(ec_group(f,a1,a2,a3,a4,a6)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CARD_EQ_CARD_IMP THEN
  ASM_SIMP_TAC[EC_GROUP_FINITE] THEN
  MATCH_MP_TAC ISOMORPHIC_GROUP_CARD_EQ THEN
  ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
  MATCH_MP_TAC EC_COV_ISOMORPHIC_GROUP THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The main theorem: for odd p of good reduction, the torsion of E(Q) is     *)
(* finite and its order divides #E~(F_p).                                    *)
(* ------------------------------------------------------------------------- *)

let EC_TORSION_REDUCTION_DIVIDES_ODD = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\ ~(p = 2) /\
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        ~rat_pmult p 1 (ec_disc(rational_field,a1,a2,a3,a4,a6))
        ==> FINITE {P | ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
                        ?n. ~(n = 0) /\
                            group_pow (ec_group(rational_field,a1,a2,a3,a4,a6))
                                      P n = NONE} /\
            CARD {P | ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
                      ?n. ~(n = 0) /\
                          group_pow (ec_group(rational_field,a1,a2,a3,a4,a6))
                                    P n = NONE}
            divides
            CARD(group_carrier(ec_group(integer_mod_ring p,rat_reduce p a1,
                                        rat_reduce p a2,rat_reduce p a3,
                                        rat_reduce p a4,rat_reduce p a6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rational a1 /\ rational a2 /\ rational a3 /\
                rational a4 /\ rational a6` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RAT_PINT_RATIONAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?s t. rat_pint p s /\ rat_pint p t /\ rational s /\ rational t /\
          a1 + &2 * s = &0 /\ a3 + &2 * t = &0`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXISTS_TAC [`--(a1 / &2)`; `--(a3 / &2)`] THEN
    ASM_SIMP_TAC[RAT_PINT_NEG; RAT_PINT_DIV2; RATIONAL_CLOSED] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_cov(rational_field,a1,a2,a3,a4,a6) (&1,&0,s,t) =
    (rational_field,&0,a2 - s * a1 - s pow 2,&0,
     a4 - s * a3 - t * a1 - &2 * (s * t),a6 - t * a3 - t pow 2)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                   `a4:real`; `a6:real`; `s:real`; `t:real`] EC_COV_SHEAR) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                    RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`; `&0`; `s:real`; `t:real`]
    EC_COV_DISC_1) THEN
  MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`; `&1`; `&0`; `s:real`; `t:real`]
    EC_COV_ISOMORPHIC_GROUP) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD; RATIONAL_NUM;
                  RATIONAL_FIELD_CLAUSES] THEN
  CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_EQ_CONV) THEN REWRITE_TAC[] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `a2 - s * a1 - s pow 2`;
                `a4 - s * a3 - t * a1 - &2 * (s * t)`;
                `a6 - t * a3 - t pow 2`] EC_TORSION_REDUCTION_DIVIDES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN RAT_PINT_TAC;
    STRIP_TAC] THEN
  SUBGOAL_THEN `~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RAT_PMULT_NONZERO THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `1`] THEN ASM_SMT_TAC[PRIME_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rational(a2 - s * a1 - s pow 2) /\
    rational(a4 - s * a3 - t * a1 - &2 * s * t) /\
    rational(a6 - t * a3 - t pow 2)`
  STRIP_ASSUME_TAC THENL [RATIONAL_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_RATIONAL_GROUP) THEN
  MP_TAC(SPECL [`&0`; `a2 - s * a1 - s pow 2`; `&0`;
                `a4 - s * a3 - t * a1 - &2 * s * t`;
                `a6 - t * a3 - t pow 2`] EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`ec_group(rational_field,a1,a2,a3,a4,a6)`;
    `ec_group(rational_field,&0,a2 - s * a1 - s pow 2,&0,
              a4 - s * a3 - t * a1 - &2 * s * t,a6 - t * a3 - t pow 2)`]
   ISOMORPHIC_GROUP_TORSION_CARD) THEN
  ASM_REWRITE_TAC[IN_EC_CURVE] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `CARD(group_carrier(ec_group(integer_mod_ring p,rat_reduce p a1,
                                rat_reduce p a2,rat_reduce p a3,
                                rat_reduce p a4,rat_reduce p a6))) =
    CARD(group_carrier(ec_group(integer_mod_ring p,&0:int,
                                rat_reduce p (a2 - s * a1 - s pow 2),&0,
                                rat_reduce p
                                 (a4 - s * a3 - t * a1 - &2 * s * t),
                                rat_reduce p (a6 - t * a3 - t pow 2))))`
  SUBST1_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  RAT_REDUCE_TAC[] THEN
  SUBGOAL_THEN
   `ring_add (integer_mod_ring p) (rat_reduce p a1)
     (ring_mul (integer_mod_ring p) (ring_of_num (integer_mod_ring p) 2)
       (rat_reduce p s)) = &0 /\
    ring_add (integer_mod_ring p) (rat_reduce p a3)
     (ring_mul (integer_mod_ring p) (ring_of_num (integer_mod_ring p) 2)
       (rat_reduce p t)) = &0`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2(RAT_REDUCE_RULE (ASSUME `prime p`)
       [ASSUME `rat_pint p a1`; ASSUME `rat_pint p s`] `a1 + &2 * s`));
     GSYM(CONJUNCT2(RAT_REDUCE_RULE (ASSUME `prime p`)
       [ASSUME `rat_pint p a3`; ASSUME `rat_pint p t`] `a3 + &2 * t`))] THEN
    ASM_SIMP_TAC[RAT_REDUCE_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `rat_reduce p a1`; `rat_reduce p a2`;
                 `rat_reduce p a3`; `rat_reduce p a4`; `rat_reduce p a6`;
                 `ring_1(integer_mod_ring p)`; `ring_0(integer_mod_ring p)`;
                 `rat_reduce p s`; `rat_reduce p t`] EC_COV_CARD_GROUP) THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `rat_reduce p a1`; `rat_reduce p a2`;
                 `rat_reduce p a3`; `rat_reduce p a4`; `rat_reduce p a6`;
                 `rat_reduce p s`; `rat_reduce p t`] EC_COV_SHEAR) THEN
  ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING; PRIME_IMP_NZ;
               RAT_REDUCE_IN_CARRIER; RING_0; RING_1; FIELD_NONTRIVIAL]);;

(* ------------------------------------------------------------------------- *)
(* Consequences. When the reduction is good, the group of E~ is the whole    *)
(* curve over F_p. A subset of the torsion that is at least as big as        *)
(* E~(F_p) is all of it, and coprime point counts at two odd good primes     *)
(* force trivial torsion.                                                    *)
(* ------------------------------------------------------------------------- *)

let EC_REDUCE_GROUP_CARRIER = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        ~rat_pmult p 1 (ec_disc(rational_field,a1,a2,a3,a4,a6))
        ==> group_carrier(ec_group(integer_mod_ring p,rat_reduce p a1,
                                   rat_reduce p a2,rat_reduce p a3,
                                   rat_reduce p a4,rat_reduce p a6)) =
            ec_curve(integer_mod_ring p,rat_reduce p a1,rat_reduce p a2,
                     rat_reduce p a3,rat_reduce p a4,rat_reduce p a6)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EC_GROUP_NONSINGULAR THEN
  ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; RAT_REDUCE_IN_CARRIER;
               ec_nonsingular] THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_REDUCE_DISC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[INTEGER_MOD_RING_ZERO; RAT_REDUCE_EQ_0]);;

let EC_TORSION_FROM_REDUCTION_ODD = prove
 (`!p a1 a2 a3 a4 a6 s.
        prime p /\ ~(p = 2) /\
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        ~rat_pmult p 1 (ec_disc(rational_field,a1,a2,a3,a4,a6)) /\
        FINITE s /\
        s SUBSET {P | ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
                      ?n. ~(n = 0) /\
                          group_pow (ec_group(rational_field,a1,a2,a3,a4,a6))
                                    P n = NONE} /\
        CARD(ec_curve(integer_mod_ring p,rat_reduce p a1,rat_reduce p a2,
                      rat_reduce p a3,rat_reduce p a4,rat_reduce p a6))
        <= CARD s
        ==> {P | ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
                 ?n. ~(n = 0) /\
                     group_pow (ec_group(rational_field,a1,a2,a3,a4,a6))
                               P n = NONE} = s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(CARD(ec_curve(integer_mod_ring p,rat_reduce p a1,rat_reduce p a2,
                    rat_reduce p a3,rat_reduce p a4,rat_reduce p a6)) = 0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_mod_ring p`; `rat_reduce p a1`; `rat_reduce p a2`;
                   `rat_reduce p a3`; `rat_reduce p a4`; `rat_reduce p a6`]
      EC_CARD_FIBRES) THEN
    ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
                 PRIME_IMP_NZ; RAT_REDUCE_IN_CARRIER; CARD_EQ_0] THEN
    DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `NONE:(int#int)option` THEN REWRITE_TAC[IN; ec_curve];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_TORSION_REDUCTION_DIVIDES_ODD) THEN
  ASM_SIMP_TAC[EC_REDUCE_GROUP_CARRIER] THEN
  ABBREV_TAC
   `t = {P | ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
             ?n. ~(n = 0) /\
                 group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P n =
                 NONE}` THEN
  ABBREV_TAC
   `N = CARD(ec_curve(integer_mod_ring p,rat_reduce p a1,rat_reduce p a2,
                      rat_reduce p a3,rat_reduce p a4,rat_reduce p a6))` THEN
  STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`s:(real#real)option->bool`; `t:(real#real)option->bool`]
    CARD_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`CARD(t:(real#real)option->bool)`; `N:num`] DIVIDES_LE) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (term_match [] `x <= CARD(s:(real#real)option->bool)`)
        (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(N = 0)` (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "N" THEN ASM_REWRITE_TAC[]; ARITH_TAC]);;

let EC_TORSION_TRIVIAL_ODD = prove
 (`!p q a1 a2 a3 a4 a6.
        prime p /\ ~(p = 2) /\ prime q /\ ~(q = 2) /\
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        rat_pint q a1 /\ rat_pint q a2 /\ rat_pint q a3 /\
        rat_pint q a4 /\ rat_pint q a6 /\
        ~rat_pmult p 1 (ec_disc(rational_field,a1,a2,a3,a4,a6)) /\
        ~rat_pmult q 1 (ec_disc(rational_field,a1,a2,a3,a4,a6)) /\
        coprime(CARD(ec_curve(integer_mod_ring p,rat_reduce p a1,
                              rat_reduce p a2,rat_reduce p a3,
                              rat_reduce p a4,rat_reduce p a6)),
                CARD(ec_curve(integer_mod_ring q,rat_reduce q a1,
                              rat_reduce q a2,rat_reduce q a3,
                              rat_reduce q a4,rat_reduce q a6)))
        ==> {P | ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
                 ?n. ~(n = 0) /\
                     group_pow (ec_group(rational_field,a1,a2,a3,a4,a6))
                               P n = NONE} = {NONE}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_TORSION_REDUCTION_DIVIDES_ODD) THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_TORSION_REDUCTION_DIVIDES_ODD) THEN
  ASM_SIMP_TAC[EC_REDUCE_GROUP_CARRIER] THEN
  SUBGOAL_THEN
   `group_id(ec_group(rational_field,a1,a2,a3,a4,a6)) = NONE`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
      EC_RATIONAL_GROUP) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC RAT_PINT_RATIONAL) THEN
    TRY(EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    MATCH_MP_TAC RAT_PMULT_NONZERO THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `1`] THEN ASM_MESON_TAC[PRIME_1];
    ALL_TAC] THEN
  ABBREV_TAC
   `t = {P | ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
             ?n. ~(n = 0) /\
                 group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P n =
                 NONE}` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `CARD(t:(real#real)option->bool) = 1` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [coprime] o
      check (is_comb o concl)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(NONE:(real#real)option) IN t` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM; ec_curve] THEN
    EXISTS_TAC `1` THEN REWRITE_TAC[ARITH_EQ] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th =
      `group_id(ec_group(rational_field,a1,a2,a3,a4,a6)) = NONE`)) THEN
    REWRITE_TAC[GROUP_POW_ID];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
  ASM_REWRITE_TAC[SING_SUBSET; CARD_SING]);;

(* ------------------------------------------------------------------------- *)
(* Example: y^2 + y = x^3 - x (37a, discriminant 37). It has 7 points        *)
(* over F_3 and 8 over F_5, so its torsion is trivial.                       *)
(* ------------------------------------------------------------------------- *)

let EC_CURVE_MODP_TAC =
  let mk_range n =
    let x = `x:int` in
    let mk_int i = mk_comb(`int_of_num`,mk_small_numeral i) in
    let disj = list_mk_disj(map (fun i -> mk_eq(x,mk_int i)) (0--(n-1))) in
    INT_ARITH(mk_iff(mk_conj(mk_binop `(<=):int->int->bool` (mk_int 0) x,
                             mk_binop `(<):int->int->bool` x (mk_int n)),
                     disj)) in
  fun n ->
    REWRITE_TAC[EXTENSION; FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; IN; ec_curve; option_DISTINCT;
                option_INJ; PAIR_EQ] THEN
    SIMP_TAC[INTEGER_MOD_RING_CLAUSES; INTEGER_MOD_RING_POW; ARITH;
             IN_ELIM_THM] THEN
    REWRITE_TAC[mk_range n] THEN
    MAP_EVERY X_GEN_TAC [`x:int`; `y:int`] THEN
    EQ_TAC THENL
     [REWRITE_TAC[IMP_CONJ] THEN
      DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
      DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
      CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[];
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN
      REWRITE_TAC[]];;

let EC_37A_CURVE_MOD3 = prove
 (`ec_curve(integer_mod_ring 3,&0,&0,&1,&2,&0) =
   {NONE, SOME(&0,&0), SOME(&0,&2), SOME(&1,&0), SOME(&1,&2),
    SOME(&2,&0), SOME(&2,&2)}`,
  EC_CURVE_MODP_TAC 3);;

let EC_37A_CURVE_MOD5 = prove
 (`ec_curve(integer_mod_ring 5,&0,&0,&1,&4,&0) =
   {NONE, SOME(&0,&0), SOME(&0,&4), SOME(&1,&0), SOME(&1,&4),
    SOME(&2,&2), SOME(&4,&0), SOME(&4,&4)}`,
  EC_CURVE_MODP_TAC 5);;

let EC_37A_TORSION = prove
 (`{P | ec_curve(rational_field,&0,&0,&1,--(&1),&0) P /\
        ?n. ~(n = 0) /\
            group_pow (ec_group(rational_field,&0,&0,&1,--(&1),&0)) P n =
            NONE} = {NONE}`,
  MATCH_MP_TAC EC_TORSION_TRIVIAL_ODD THEN
  MAP_EVERY EXISTS_TAC [`3`; `5`] THEN
  SUBGOAL_THEN `prime 3 /\ prime 5` STRIP_ASSUME_TAC THENL
   [CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RAT_PINT_NUM; RAT_PINT_NEG; ARITH_EQ] THEN
  SUBGOAL_THEN `ec_disc(rational_field,&0,&0,&1,--(&1),&0) = real_of_int(&37)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8; RATIONAL_FIELD_CLAUSES;
                RATIONAL_FIELD_OPS; int_of_num_th] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RAT_PMULT_INT; GSYM num_divides] THEN
  CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `rat_reduce 3 (&0) = &0 /\ rat_reduce 3 (&1) = &1 /\
    rat_reduce 3 (--(&1)) = &2 /\
    rat_reduce 5 (&0) = &0 /\ rat_reduce 5 (&1) = &1 /\
    rat_reduce 5 (--(&1)) = &4`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[GSYM int_of_num_th; GSYM int_neg_th] THEN
    ASM_SIMP_TAC[RAT_REDUCE_INT] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[EC_37A_CURVE_MOD3; EC_37A_CURVE_MOD5] THEN
  SIMP_TAC[FLT3_CARD_INSERT; CONJUNCT1 CARD_CLAUSES; FINITE_INSERT;
           FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY; option_DISTINCT;
           option_INJ; PAIR_EQ; INT_OF_NUM_EQ; ARITH_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC COPRIME_CONV);;

(* ------------------------------------------------------------------------- *)
(* Example: y^2 + y = x^3 - x^2 - 10x - 20 (11a, discriminant -11^5).        *)
(* The point (5,5) has order 5, and there are 5 points over F_3, so the      *)
(* torsion is exactly the multiples of (5,5).                                *)
(* ------------------------------------------------------------------------- *)

let GROUP_POW_TORSION_MULTIPLE = prove
 (`!G (x:A) n k.
        x IN group_carrier G /\ group_pow G x n = group_id G
        ==> group_pow G x k IN group_carrier G /\
            group_pow G (group_pow G x k) n = group_id G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM GROUP_POW_MUL] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
  ASM_SIMP_TAC[GROUP_POW_MUL; GROUP_POW_ID]);;

let EC_11A_ADD = prove
 (`ec_add(rational_field,&0,--(&1),&1,--(&10),--(&20)) (SOME(&5,&5))
         (SOME(&5,&5)) = SOME(&16,--(&61)) /\
   ec_add(rational_field,&0,--(&1),&1,--(&10),--(&20)) (SOME(&5,&5))
         (SOME(&16,--(&61))) = SOME(&16,&60) /\
   ec_add(rational_field,&0,--(&1),&1,--(&10),--(&20)) (SOME(&5,&5))
         (SOME(&16,&60)) = SOME(&5,--(&6)) /\
   ec_add(rational_field,&0,--(&1),&1,--(&10),--(&20)) (SOME(&5,&5))
         (SOME(&5,--(&6))) = NONE`,
  REWRITE_TAC[ec_add; RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_CLOSED] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let EC_11A_CURVE_MOD3 = prove
 (`ec_curve(integer_mod_ring 3,&0,&2,&1,&2,&1) =
   {NONE, SOME(&1,&0), SOME(&1,&2), SOME(&2,&0), SOME(&2,&2)}`,
  EC_CURVE_MODP_TAC 3);;

let EC_11A_TORSION = prove
 (`{P | ec_curve(rational_field,&0,--(&1),&1,--(&10),--(&20)) P /\
        ?n. ~(n = 0) /\
            group_pow (ec_group(rational_field,&0,--(&1),&1,--(&10),--(&20)))
                      P n = NONE} =
   {NONE, SOME(&5,&5), SOME(&16,--(&61)), SOME(&16,&60), SOME(&5,--(&6))}`,
  SUBGOAL_THEN
   `ec_disc(rational_field,&0,--(&1),&1,--(&10),--(&20)) =
    real_of_int(--(&161051))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8; RATIONAL_FIELD_CLAUSES;
                RATIONAL_FIELD_OPS; int_of_num_th; int_neg_th] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `prime 3` ASSUME_TAC THENL [CONV_TAC PRIME_CONV; ALL_TAC] THEN
  MATCH_MP_TAC EC_TORSION_FROM_REDUCTION_ODD THEN EXISTS_TAC `3` THEN
  ASM_SIMP_TAC[RAT_PINT_NUM; RAT_PINT_NEG; ARITH_EQ; RAT_PMULT_INT] THEN
  REWRITE_TAC[INT_DIVIDES_RNEG; GSYM num_divides] THEN
  CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `rat_reduce 3 (&0) = &0 /\ rat_reduce 3 (--(&1)) = &2 /\
    rat_reduce 3 (&1) = &1 /\ rat_reduce 3 (--(&10)) = &2 /\
    rat_reduce 3 (--(&20)) = &1`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[GSYM int_of_num_th; GSYM int_neg_th] THEN
    ASM_SIMP_TAC[RAT_REDUCE_INT] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(ec_curve(integer_mod_ring 3,&0,&2,&1,&2,&1)) = 5`
  SUBST1_TAC THENL
   [REWRITE_TAC[EC_11A_CURVE_MOD3] THEN
    SIMP_TAC[FLT3_CARD_INSERT; CONJUNCT1 CARD_CLAUSES; FINITE_INSERT;
             FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY; option_DISTINCT;
             option_INJ; PAIR_EQ; INT_OF_NUM_EQ; ARITH_EQ] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {NONE, SOME(&5:real,&5:real), SOME(&16,--(&61)), SOME(&16,&60),
            SOME(&5,--(&6))} /\
    CARD {NONE, SOME(&5:real,&5:real), SOME(&16,--(&61)), SOME(&16,&60),
          SOME(&5,--(&6))} = 5`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; option_DISTINCT; option_INJ;
                PAIR_EQ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[LE_REFL] THEN
  MP_TAC(SPECL [`&0`; `--(&1)`; `&1`; `--(&10)`; `--(&20)`]
    EC_RATIONAL_GROUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RATIONAL_NUM; RATIONAL_NEG_EQ; int_of_num_th;
                    int_neg_th] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `SOME(&5,&5) IN
    group_carrier(ec_group(rational_field,&0,--(&1),&1,--(&10),--(&20)))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN; EC_CURVE_RATIONAL_SOME; RATIONAL_NUM] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow (ec_group(rational_field,&0,--(&1),&1,--(&10),--(&20)))
              (SOME(&5,&5)) 0 = NONE /\
    group_pow (ec_group(rational_field,&0,--(&1),&1,--(&10),--(&20)))
              (SOME(&5,&5)) 1 = SOME(&5,&5) /\
    group_pow (ec_group(rational_field,&0,--(&1),&1,--(&10),--(&20)))
              (SOME(&5,&5)) 2 = SOME(&16,--(&61)) /\
    group_pow (ec_group(rational_field,&0,--(&1),&1,--(&10),--(&20)))
              (SOME(&5,&5)) 3 = SOME(&16,&60) /\
    group_pow (ec_group(rational_field,&0,--(&1),&1,--(&10),--(&20)))
              (SOME(&5,&5)) 4 = SOME(&5,--(&6)) /\
    group_pow (ec_group(rational_field,&0,--(&1),&1,--(&10),--(&20)))
              (SOME(&5,&5)) 5 = NONE`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    CONV_TAC(LAND_CONV(RAND_CONV(TOP_DEPTH_CONV num_CONV))) THEN
    ASM_REWRITE_TAC[group_pow; EC_11A_ADD; CONJUNCT1(CONJUNCT2 ec_add)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. ec_curve(rational_field,&0,--(&1),&1,--(&10),--(&20))
          (group_pow (ec_group(rational_field,&0,--(&1),&1,--(&10),--(&20)))
                     (SOME(&5,&5)) k) /\
        group_pow (ec_group(rational_field,&0,--(&1),&1,--(&10),--(&20)))
         (group_pow (ec_group(rational_field,&0,--(&1),&1,--(&10),--(&20)))
                    (SOME(&5,&5)) k) 5 = NONE`
  MP_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL
     [`ec_group(rational_field,&0,--(&1),&1,--(&10),--(&20))`;
      `SOME(&5,&5):(real#real)option`; `5`; `k:num`]
     GROUP_POW_TORSION_MULTIPLE) THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun k -> MP_TAC(SPEC k th)) [`0`; `1`; `2`; `3`; `4`]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[SUBSET; IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `5` THEN ASM_REWRITE_TAC[ARITH_EQ]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ectorsion_iface;;
type_invention_error := ellport_ectorsion_tie;;
