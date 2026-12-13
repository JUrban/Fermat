(* ========================================================================= *)
(* The commutative ring spanned by a commutative monoid of linear            *)
(* operators on complex-valued functions, and the complex case of Newton's   *)
(* identities and of the orbit norm lemma (Library/symmetric_sums.ml).       *)
(*                                                                           *)
(*   ips_operator_monoid m e   m is a set of operators on A->complex that    *)
(*                             are linear (ips_linear on the whole type),    *)
(*                             closed under composition and commuting, and   *)
(*                             e IN m is a unit: e o t = t for t IN m (e is  *)
(*                             the identity or, for operators that cut off,  *)
(*                             a projection).                                *)
(*   ips_operator_span m       the complex span of m: the closure of m under *)
(*                             zero, pointwise sums and scalar multiples     *)
(*                             (an inductive definition).                    *)
(*   ips_operator_ring m e     the ring with this carrier, zero, e, the      *)
(*                             pointwise negative and sum, and composition.  *)
(*                                                                           *)
(* Results, in the order of the file:                                        *)
(*   IPS_LINEAR_UNIV, IPS_OPERATOR_SPAN_INC, IPS_OPERATOR_SPAN_LINEAR,       *)
(*   IPS_LINEAR_COMPOSE, IPS_OPERATOR_SPAN_COMPOSE,                          *)
(*   IPS_OPERATOR_SPAN_COMMUTE, IPS_OPERATOR_SPAN_UNIT: the members of the   *)
(*     span are linear, the span is closed under composition, its members    *)
(*     commute, and e is a unit for all of them.                             *)
(*   IPS_OPERATOR_RING: so ips_operator_ring m e is a (commutative) ring;    *)
(*     its components.                                                       *)
(*   IPS_OPERATOR_RING_OF_NUM, IPS_OPERATOR_RING_UNIT_OF_NUM,                *)
(*   IPS_OPERATOR_RING_REGULAR_OF_NUM, IPS_OPERATOR_RING_SUM,                *)
(*   IPS_OPERATOR_RING_SUB: the integer n is the operator n e and is a unit  *)
(*     for n not 0; finite sums and differences are pointwise.               *)
(*   IPS_OPERATOR_ORBIT_NORM_NEWTON: the orbit norm lemma in such a ring     *)
(*     (RING_ORBIT_NORM_NEWTON without the hypothesis on the integers): for  *)
(*     operators x v, y v (v IN s) and c in the span, the product over the   *)
(*     subsets t of s of 1 - c m t is the sum of the (-1)^n q n for every    *)
(*     solution q of Newton's recursion with the power sums                  *)
(*     c^i prod (x v^i + y v^i).                                             *)
(*   COMPLEX_RING_ESYMM, COMPLEX_ESYMM_NEWTON, COMPLEX_ORBIT_NORM_NEWTON:    *)
(*     the elementary symmetric functions, Newton's identities and the       *)
(*     orbit norm lemma for complex numbers, in the notation of the complex  *)
(*     numbers (vsum, cproduct, pow).                                        *)
(*                                                                           *)
(* The order of the needs lines matters: FLT/cfunspectral.ml loads           *)
(* Multivariate/complexes.ml and with it Multivariate/metric.ml and          *)
(* Multivariate/convex.ml, which do not load after                           *)
(* Multivariate/complex_algebra.ml (metric.ml uses ii as a variable), and    *)
(* Multivariate/complex_ring.ml loads complex_algebra.ml; so it comes last.  *)
(* type_invention_error is switched off before every needs line and put      *)
(* back after the last one. The file sets the numeral priorities real and    *)
(* num (num on top) after its needs lines and restores the interface at      *)
(* the end.                                                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 17 theorems of this file are kept.  *)

let cbd_ann_algebra_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Library/symmetric_sums.ml";;
type_invention_error := false;;
needs "FLT/cfunspectral.ml";;
type_invention_error := false;;
needs "Multivariate/complex_ring.ml";;
needs "Library/symmetric_sums_lemmas.ml";;
type_invention_error := cbd_ann_algebra_saved_tie;;

let cbd_ann_algebra_saved_interface = !the_interface;;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Commutative monoids of linear operators and their complex span.           *)
(* ------------------------------------------------------------------------- *)

let ips_operator_monoid = new_definition
 `ips_operator_monoid (m:((A->complex)->(A->complex))->bool) e <=>
        e IN m /\
        (!t. t IN m ==> ips_linear (:A->complex) t /\ e o t = t) /\
        (!t u. t IN m /\ u IN m ==> t o u IN m /\ t o u = u o t)`;;

let ips_operator_span_RULES,ips_operator_span_INDUCT,ips_operator_span_CASES =
  new_inductive_definition
   `(!t. t IN m ==> ips_operator_span m t) /\
    ips_operator_span m (\(f:A->complex) (a:A). Cx(&0)) /\
    (!t u. ips_operator_span m t /\ ips_operator_span m u
           ==> ips_operator_span m (\(f:A->complex) (a:A). t f a + u f a)) /\
    (!c t. ips_operator_span m t
           ==> ips_operator_span m (\(f:A->complex) (a:A). c * t f a))`;;

let ips_operator_ring = new_definition
 `ips_operator_ring (m:((A->complex)->(A->complex))->bool) e =
        ring(ips_operator_span m,
             (\(f:A->complex) (a:A). Cx(&0)),
             e,
             (\t (f:A->complex) (a:A). --(t f a)),
             (\t u (f:A->complex) (a:A). t f a + u f a),
             (\t u. t o u))`;;

let IPS_LINEAR_UNIV = prove
 (`!t:(A->complex)->(A->complex).
        ips_linear (:A->complex) t <=>
        (!x y. t (\a. x a + y a) = (\a. t x a + t y a)) /\
        (!c x. t (\a. c * x a) = (\a. c * t x a))`,
  REWRITE_TAC[ips_linear; IN_UNIV]);;

let IPS_OPERATOR_SPAN_INC = prove
 (`!(m:((A->complex)->(A->complex))->bool) t.
        t IN m ==> t IN ips_operator_span m`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC RAND_CONV [IN] THEN
  REWRITE_TAC[ips_operator_span_RULES]);;

(* ------------------------------------------------------------------------- *)
(* The members of the span are linear, and the span is closed under          *)
(* composition.                                                              *)
(* ------------------------------------------------------------------------- *)

let IPS_OPERATOR_SPAN_LINEAR = prove
 (`!(m:((A->complex)->(A->complex))->bool) t.
        (!u. u IN m ==> ips_linear (:A->complex) u) /\
        t IN ips_operator_span m
        ==> ips_linear (:A->complex) t`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC (BINDER_CONV o LAND_CONV) [IN] THEN
  MATCH_MP_TAC ips_operator_span_INDUCT THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[IPS_LINEAR_UNIV] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING);;

let IPS_LINEAR_COMPOSE = prove
 (`(!t:(A->complex)->(A->complex).
        ips_linear (:A->complex) t
        ==> t o (\(f:A->complex) (a:A). Cx(&0)) = (\f a. Cx(&0)) /\
            (!u v. t o (\(f:A->complex) (a:A). u f a + v f a) =
                   (\f a. (t o u) f a + (t o v) f a)) /\
            (!c u. t o (\(f:A->complex) (a:A). c * u f a) =
                   (\f a. c * (t o u) f a))) /\
   (!u:(A->complex)->(A->complex).
        (\(f:A->complex) (a:A). Cx(&0)) o u = (\f a. Cx(&0))) /\
   (!(t:(A->complex)->(A->complex)) (v:(A->complex)->(A->complex))
     (u:(A->complex)->(A->complex)).
        (\(f:A->complex) (a:A). t f a + v f a) o u =
        (\f a. (t o u) f a + (v o u) f a)) /\
   (!(c:complex) (t:(A->complex)->(A->complex))
     (u:(A->complex)->(A->complex)).
        (\(f:A->complex) (a:A). c * t f a) o u = (\f a. c * (t o u) f a))`,
  CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[FUN_EQ_THM; o_THM]] THEN
  GEN_TAC THEN REWRITE_TAC[IPS_LINEAR_UNIV] THEN STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM] THEN ASM_REWRITE_TAC[ETA_AX] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`Cx(&0)`; `(\a. Cx(&0)):A->complex`]) THEN
  SIMP_TAC[COMPLEX_MUL_LZERO]);;

let IPS_OPERATOR_SPAN_COMPOSE = prove
 (`!(m:((A->complex)->(A->complex))->bool) e t u.
        ips_operator_monoid m e /\
        t IN ips_operator_span m /\ u IN ips_operator_span m
        ==> t o u IN ips_operator_span m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN] THEN
  REWRITE_TAC[ips_operator_monoid] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  SUBGOAL_THEN
   `!u:(A->complex)->(A->complex).
        ips_operator_span m u
        ==> !t. t IN m ==> ips_operator_span m (t o u)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ips_operator_span_INDUCT THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(CONJUNCT1(SPEC_ALL ips_operator_span_RULES)) THEN
      ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[IPS_LINEAR_COMPOSE; ips_operator_span_RULES];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[IPS_LINEAR_COMPOSE] THEN
      MATCH_MP_TAC(el 2 (CONJUNCTS(SPEC_ALL ips_operator_span_RULES))) THEN
      ASM_SIMP_TAC[ETA_AX];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[IPS_LINEAR_COMPOSE] THEN
      MATCH_MP_TAC(el 3 (CONJUNCTS(SPEC_ALL ips_operator_span_RULES))) THEN
      ASM_SIMP_TAC[ETA_AX]];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`u:(A->complex)->(A->complex)`,
                                      `u:(A->complex)->(A->complex)`) THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  SPEC_TAC(`t:(A->complex)->(A->complex)`,`t:(A->complex)->(A->complex)`) THEN
  MATCH_MP_TAC ips_operator_span_INDUCT THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    REWRITE_TAC[IPS_LINEAR_COMPOSE; ips_operator_span_RULES];
    REPEAT STRIP_TAC THEN REWRITE_TAC[IPS_LINEAR_COMPOSE] THEN
    MATCH_MP_TAC(el 2 (CONJUNCTS(SPEC_ALL ips_operator_span_RULES))) THEN
    ASM_SIMP_TAC[ETA_AX];
    REPEAT STRIP_TAC THEN REWRITE_TAC[IPS_LINEAR_COMPOSE] THEN
    MATCH_MP_TAC(el 3 (CONJUNCTS(SPEC_ALL ips_operator_span_RULES))) THEN
    ASM_SIMP_TAC[ETA_AX]]);;

(* ------------------------------------------------------------------------- *)
(* The members of the span commute, e is a unit for them, and so the span    *)
(* is a commutative ring under the pointwise sum and composition.            *)
(* ------------------------------------------------------------------------- *)

let IPS_OPERATOR_SPAN_COMMUTE = prove
 (`!(m:((A->complex)->(A->complex))->bool) e t u.
        ips_operator_monoid m e /\
        t IN ips_operator_span m /\ u IN ips_operator_span m
        ==> t o u = u o t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN] THEN
  REWRITE_TAC[ips_operator_monoid] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  SUBGOAL_THEN
   `!u:(A->complex)->(A->complex).
        ips_operator_span m u ==> ips_linear (:A->complex) u`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC IPS_OPERATOR_SPAN_LINEAR THEN
    EXISTS_TAC `m:((A->complex)->(A->complex))->bool` THEN
    ASM_SIMP_TAC[IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:(A->complex)->(A->complex).
        ips_operator_span m u ==> !t. t IN m ==> t o u = u o t`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ips_operator_span_INDUCT THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[IPS_LINEAR_COMPOSE];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[IPS_LINEAR_COMPOSE];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[IPS_LINEAR_COMPOSE]];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`u:(A->complex)->(A->complex)`,
                                      `u:(A->complex)->(A->complex)`) THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  SPEC_TAC(`t:(A->complex)->(A->complex)`,`t:(A->complex)->(A->complex)`) THEN
  MATCH_MP_TAC ips_operator_span_INDUCT THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[IPS_LINEAR_COMPOSE];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[IPS_LINEAR_COMPOSE];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[IPS_LINEAR_COMPOSE]]);;

let IPS_OPERATOR_SPAN_UNIT = prove
 (`!(m:((A->complex)->(A->complex))->bool) e t.
        ips_operator_monoid m e /\ t IN ips_operator_span m
        ==> e o t = t /\ t o e = t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [UNDISCH_TAC `(t:(A->complex)->(A->complex)) IN ips_operator_span m` THEN
    REWRITE_TAC[IN] THEN
    SPEC_TAC(`t:(A->complex)->(A->complex)`,
             `t:(A->complex)->(A->complex)`) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [ips_operator_monoid]) THEN
    MATCH_MP_TAC ips_operator_span_INDUCT THEN
    ASM_SIMP_TAC[IPS_LINEAR_COMPOSE];
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    MATCH_MP_TAC IPS_OPERATOR_SPAN_COMMUTE THEN
    MAP_EVERY EXISTS_TAC
     [`m:((A->complex)->(A->complex))->bool`;
      `e:(A->complex)->(A->complex)`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IPS_OPERATOR_SPAN_INC THEN
    ASM_MESON_TAC[ips_operator_monoid]]);;

let IPS_OPERATOR_RING = prove
 (`!(m:((A->complex)->(A->complex))->bool) e.
        ips_operator_monoid m e
        ==> ring_carrier(ips_operator_ring m e) = ips_operator_span m /\
            ring_0(ips_operator_ring m e) = (\f a. Cx(&0)) /\
            ring_1(ips_operator_ring m e) = e /\
            ring_neg(ips_operator_ring m e) = (\t f a. --(t f a)) /\
            ring_add(ips_operator_ring m e) = (\t u f a. t f a + u f a) /\
            ring_mul(ips_operator_ring m e) = (\t u. t o u)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC(rand(rand(snd(strip_forall(concl ips_operator_ring)))))
   (CONJUNCT2 ring_tybij)))) THEN
  REWRITE_TAC[GSYM ips_operator_ring] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[IN; ips_operator_span_RULES];
      ASM_MESON_TAC[ips_operator_monoid; IPS_OPERATOR_SPAN_INC];
      X_GEN_TAC `t:(A->complex)->(A->complex)` THEN REWRITE_TAC[IN] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN
       `(\(f:A->complex) (a:A). --(t f a)) = (\f a. --Cx(&1) * t f a)`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING;
        ASM_SIMP_TAC[ips_operator_span_RULES]];
      REWRITE_TAC[IN] THEN SIMP_TAC[ips_operator_span_RULES];
      ASM_MESON_TAC[IPS_OPERATOR_SPAN_COMPOSE];
      REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
      CONV_TAC COMPLEX_RING;
      REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
      CONV_TAC COMPLEX_RING;
      REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
      CONV_TAC COMPLEX_RING;
      REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
      CONV_TAC COMPLEX_RING;
      ASM_MESON_TAC[IPS_OPERATOR_SPAN_COMMUTE];
      REWRITE_TAC[o_ASSOC];
      ASM_MESON_TAC[IPS_OPERATOR_SPAN_UNIT];
      MAP_EVERY X_GEN_TAC
       [`t:(A->complex)->(A->complex)`; `u:(A->complex)->(A->complex)`;
        `v:(A->complex)->(A->complex)`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`m:((A->complex)->(A->complex))->bool`;
                     `t:(A->complex)->(A->complex)`]
            IPS_OPERATOR_SPAN_LINEAR) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[ips_operator_monoid]; SIMP_TAC[IPS_LINEAR_COMPOSE]]];
    DISCH_TAC THEN
    ASM_REWRITE_TAC[ring_carrier; ring_0; ring_1; ring_neg;
                    ring_add; ring_mul]]);;

(* ------------------------------------------------------------------------- *)
(* The integers, finite sums and differences in this ring.                   *)
(* ------------------------------------------------------------------------- *)

let IPS_OPERATOR_RING_OF_NUM = prove
 (`!(m:((A->complex)->(A->complex))->bool) e n.
        ips_operator_monoid m e
        ==> ring_of_num (ips_operator_ring m e) n = (\f a. Cx(&n) * e f a)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[ring_of_num; IPS_OPERATOR_RING] THEN
  REWRITE_TAC[FUN_EQ_THM; GSYM REAL_OF_NUM_SUC; CX_ADD] THEN
  CONV_TAC COMPLEX_RING);;

let IPS_OPERATOR_RING_UNIT_OF_NUM = prove
 (`!(m:((A->complex)->(A->complex))->bool) e n.
        ips_operator_monoid m e /\ ~(n = 0)
        ==> ring_unit (ips_operator_ring m e)
                      (ring_of_num (ips_operator_ring m e) n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_unit; RING_OF_NUM] THEN
  EXISTS_TAC `\(f:A->complex) (a:A). inv(Cx(&n)) * e f a:complex` THEN
  ASM_SIMP_TAC[IPS_OPERATOR_RING; IPS_OPERATOR_RING_OF_NUM] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [ips_operator_monoid]) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN] THEN
    MATCH_MP_TAC(el 3 (CONJUNCTS(SPEC_ALL ips_operator_span_RULES))) THEN
    MATCH_MP_TAC(CONJUNCT1(SPEC_ALL ips_operator_span_RULES)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ips_linear (:A->complex) e /\ (e:(A->complex)->(A->complex)) o e = e`
  MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IPS_LINEAR_UNIV; FUN_EQ_THM; o_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ETA_AX; COMPLEX_MUL_ASSOC] THEN
  ASM_SIMP_TAC[COMPLEX_MUL_RINV; CX_INJ; REAL_OF_NUM_EQ; COMPLEX_MUL_LID]);;

let IPS_OPERATOR_RING_SUM = prove
 (`!(m:((A->complex)->(A->complex))->bool) e (t:K->(A->complex)->(A->complex))
    s.
        ips_operator_monoid m e /\ FINITE s /\
        (!i. i IN s ==> t i IN ips_operator_span m)
        ==> ring_sum (ips_operator_ring m e) s t =
            (\f a. vsum s (\i. t i f a))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; VSUM_CLAUSES; FORALL_IN_INSERT;
               IPS_OPERATOR_RING; COMPLEX_VEC_0]);;

let IPS_OPERATOR_RING_SUB = prove
 (`!(m:((A->complex)->(A->complex))->bool) e.
        ips_operator_monoid m e
        ==> ring_sub (ips_operator_ring m e) = (\t u f a. t f a - u f a)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; ring_sub] THEN
  ASM_SIMP_TAC[IPS_OPERATOR_RING] THEN REWRITE_TAC[complex_sub]);;

(* ------------------------------------------------------------------------- *)
(* The complex case in the notation of the complex numbers.                  *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_ORBIT_NORM_NEWTON = prove
 (`!(s:K->bool) (x:K->complex) (y:K->complex) c (e:num->complex).
        FINITE s /\ e 0 = Cx(&1) /\
        (!n. 1 <= n /\ n <= 2 EXP (CARD s)
             ==> Cx(&n) * e n =
                 vsum (1..n)
                  (\i. (--Cx(&1)) pow (i - 1) * e(n - i) * c pow i *
                       cproduct s (\v. x v pow i + y v pow i)))
        ==> cproduct {t | t SUBSET s}
              (\t. Cx(&1) - c * cproduct t y * cproduct (s DIFF t) x) =
            vsum (0..2 EXP (CARD s)) (\n. (--Cx(&1)) pow n * e n)`,
  let lemma = prove
   (`!(s:K->bool) (f:K->complex).
          ring_product complex_ring s f = cproduct s f`,
    REWRITE_TAC[ring_product; cproduct; COMPLEX_RING_CLAUSES; IN_UNIV;
                ETA_AX; SET_RULE `{x | x IN s} = (s:K->bool)`]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `s:K->bool`; `x:K->complex`; `y:K->complex`;
                 `c:complex`; `e:num->complex`] RING_ORBIT_NORM_NEWTON) THEN
  REWRITE_TAC[lemma; COMPLEX_RING_CLAUSES; IN_UNIV; COMPLEX_RING_OF_NUM;
              COMPLEX_RING_POW; COMPLEX_RING_SUB] THEN
  SIMP_TAC[COMPLEX_RING_SUM; FINITE_NUMSEG] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `n:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  SIMP_TAC[FIELD_REGULAR; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV;
           CX_INJ; REAL_OF_NUM_EQ] THEN
  UNDISCH_TAC `1 <= n` THEN ARITH_TAC);;

the_interface := cbd_ann_algebra_saved_interface;;
