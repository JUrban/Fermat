(* ========================================================================= *)
(* Exponential sums with points on a circle or a line, and the separation of *)
(* point masses by monomial moments.                                         *)
(*                                                                           *)
(* Let c j be complex coefficients ("masses") and p j complex numbers        *)
(* ("points"), for j in an index set s. The file is about the question when  *)
(* the vanishing of the moments, the sums over j of c j * p j pow n, forces  *)
(* the mass of every single point a, the sum of the c j with p j = a, to     *)
(* vanish. Sums over index sets are sums of families (family_sums,           *)
(* family_sum, family_summable of Multivariate/family_sums.ml); for index    *)
(* sets of natural numbers the main results are also stated for series       *)
(* (sums, summable).                                                         *)
(*                                                                           *)
(* Main theorem (EXPONENTIAL_SUMS_CIRCLE_LINE, and for series                *)
(* EXPONENTIAL_SUMS_CIRCLE_LINE_SERIES). Let norm(p j) <= r for all j in s,  *)
(* and let each point lie on the circle of radius t about 0 or on the line   *)
(* through 0 spanned by e:                                                   *)
(*                                                                           *)
(*      !j. j IN s ==> norm(p j) = t \/ p j IN span {e}                      *)
(*                                                                           *)
(* If ((\j. c j * p j pow n) family_sums Cx(&0)) s for all n >= n0, then     *)
(* (c family_sums Cx(&0)) {j | j IN s /\ p j = a} for every a other than 0,  *)
(* and also for a = 0 if n0 = 0 (a mass at 0 is seen by the moment of order  *)
(* 0 only). No lower bound for the norms of the points is needed, and the    *)
(* points on the line may accumulate anywhere.                               *)
(*                                                                           *)
(* The hypothesis on the position of the points cannot be dropped, even for  *)
(* countably many different points in a disc that does not contain 0. Let a  *)
(* closed disc B with centre a be covered up to a set of measure zero by     *)
(* disjoint closed discs B_1, B_2, ... inside B with centres a_k other than  *)
(* a (Vitali). By the mean value property of the holomorphic functions z^n,  *)
(* area(B) * a^n is the sum over k of area(B_k) * a_k^n for every n, so the  *)
(* masses 1 at a and -area(B_k) / area(B) at a_k have vanishing moments of   *)
(* all orders, while the mass at the point a is 1. Equivalently the sum of   *)
(* the masses divided by z - a_k vanishes for all z outside B: a series of   *)
(* Wolff (1921). What fails in the proof is the access to the point a from   *)
(* the region where that sum is known to vanish: it is cut off by the other  *)
(* points.                                                                   *)
(*                                                                           *)
(* Tools, each a statement of independent use:                               *)
(*                                                                           *)
(*   WOLFF_DENJOY_HOLOMORPHIC, WOLFF_DENJOY_HOLOMORPHIC_CLOSURE: for a       *)
(*     summable family c the Wolff-Denjoy series, the sum over j of          *)
(*     c j / (z - p j), is holomorphic on every open set that contains no    *)
(*     pole p j, hence on the complement of the closure of the poles         *)
(*   WOLFF_DENJOY_RESIDUE: if z tends to a through a set w on which          *)
(*     k * norm(z - a) <= norm(z - p j) for all poles other than a (a Stolz  *)
(*     angle with respect to the other poles), then z - a times the series   *)
(*     tends to the sum of the c j with p j = a                              *)
(*   WOLFF_DENJOY_SUMS_AT_INFINITY, WOLFF_DENJOY_EQ_0: for norm z greater    *)
(*     than a bound r of the poles the series is the sum over n of the       *)
(*     moment of order n divided by z pow (n + 1); it vanishes there if all  *)
(*     moments do                                                            *)
(*   WIENER_POINT_MASS (Wiener's lemma for point masses): if norm(p j) <=    *)
(*     norm z for all j and z is not 0, the Cesaro means of the moments      *)
(*     divided by z pow n tend to the mass at z; with                        *)
(*     NORM_CESARO_POW_LE and LIM_CESARO_POW on the Cesaro means of the      *)
(*     powers of a point of the closed unit disc                             *)
(*   EXPONENTIAL_SUMS_ACCESSIBLE: if all moments vanish, then the mass at a  *)
(*     vanishes as soon as a can be approached in a Stolz angle through a    *)
(*     connected open set that contains no point p j and reaches outside     *)
(*     the disc of radius r                                                  *)
(*   EXPONENTIAL_SUMS_REAL_OUTSIDE_DISC: if all points outside the closed    *)
(*     disc of radius t are real, no point outside that disc has mass        *)
(*   EXPONENTIAL_SUMS_REMOVE: removing points without mass does not change   *)
(*     the moments                                                           *)
(*   EXPONENTIAL_SUMS_CIRCLE_REAL: the main theorem for the real axis and    *)
(*     moments of all orders                                                 *)
(*                                                                           *)
(* For coefficients that are the terms of an absolutely convergent series    *)
(* over a set of natural numbers, with infsum in place of family_sum:        *)
(* WOLFF_DENJOY_HOLOMORPHIC_SERIES, WOLFF_DENJOY_RESIDUE_SERIES (with        *)
(* WOLFF_DENJOY_SUMMABLE: the series converges absolutely at positive        *)
(* distance from the poles) and WIENER_POINT_MASS_SERIES.                    *)
(*                                                                           *)
(* Method. If all moments vanish, the Wolff-Denjoy series of the family      *)
(* vanishes outside the disc of radius r (expansion at infinity), hence on   *)
(* the connected open sets of EXPONENTIAL_SUMS_ACCESSIBLE (identity          *)
(* theorem), and the residue at an accessible point is 0. For points on a    *)
(* circle or on the real axis: a real point a outside the circle is          *)
(* approached along a + i d, d > 0, through the complement of the closed     *)
(* disc and of a real segment, which is connected                            *)
(* (CONNECTED_COMPLEMENT_CBALL_REAL_SEGMENT). After the removal of the       *)
(* points outside the circle, Wiener's lemma gives the masses on the circle. *)
(* After the removal of these, all points are real and the first step        *)
(* applies again. A line through 0 is turned into the real axis by a         *)
(* division, and moments from n0 on are moments of the masses                *)
(* c j * p j pow n0.                                                         *)
(*                                                                           *)
(* Separation of point masses by monomial moments                            *)
(* (MONOMIAL_MOMENTS_POINT_MASS, MONOMIAL_MOMENTS_POINT_MASS_SERIES). Here   *)
(* the points are functions t j on a set q of coordinates with               *)
(* norm(t j p) <= bd p and cnj(t j p) = uu p * t j p for p in q (a polydisc  *)
(* and a totally real subset of it), and the hypothesis is that              *)
(*                                                                           *)
(*      ((\j. c j * cproduct q0 (\p. t j p pow (w p))) family_sums Cx(&0)) s *)
(*                                                                           *)
(* for all finite subsets q0 of q and all exponents w. Then                  *)
(* (c family_sums Cx(&0)) {j | j IN s /\ !p. p IN q ==> t j p = z p} for     *)
(* every z. The proof uses FAMILY_SUM_PEAK_FUNCTIONS: the mass of a subset   *)
(* s0 of s vanishes if for every finite u in s outside s0 and every e > 0    *)
(* there is a function g, with vanishing sum of c j * g j, that is 1 on s0,  *)
(* of norm at most 1 on s and of norm at most e on u. Here g j is the        *)
(* product over finitely many coordinates p of a power of                    *)
(* 1 - norm(t j p - z p)^2 / (4 * bd p^2), which on the totally real set     *)
(* is the polynomial 1 - uu p / (4 * bd p^2) * (t j p - z p)^2 in t j p; no  *)
(* approximation theorem is needed.                                          *)
(* ========================================================================= *)

needs "Multivariate/cauchy.ml";;
needs "Multivariate/family_sums.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Auxiliary facts about sums of families.                                   *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUMMABLE_NORM_RMUL = prove
 (`!s (f:A->real^N) b.
        family_summable s f ==> family_summable s (\x. lift(norm(f x) * b))`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
  REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC FAMILY_SUMMABLE_CMUL THEN
  ASM_REWRITE_TAC[FAMILY_SUMMABLE_NORM]);;

let FAMILY_SUM_FIBRES_EQ_0 = prove
 (`!p:A->B s f:A->real^N.
        family_summable s f /\
        (!i. family_sum {x | x IN s /\ p x = i} f = vec 0)
        ==> family_sum s f = vec 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:A->B`; `s:A->bool`; `(:B)`; `f:A->real^N`]
    FAMILY_SUM_PARTITION) THEN
  ASM_REWRITE_TAC[IN_UNIV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC FAMILY_SUM_EQ_0 THEN ASM_REWRITE_TAC[]);;

let FAMILY_SUM_FIBRE = prove
 (`!p:A->B s f:A->real^N a.
        family_sum {x | x IN s /\ p x = a} f =
        family_sum s (\x. if p x = a then f x else vec 0)`,
  REPEAT GEN_TAC THEN
  TRANS_TAC EQ_TRANS
   `family_sum {x | x IN s /\ (p:A->B) x = a}
               (\x. if p x = a then (f:A->real^N) x else vec 0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FAMILY_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC FAMILY_SUM_SUPERSET THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
     [MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(p:A->B) x = a` THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Wolff-Denjoy series: sums of c j / (z - p j) over a family with summable  *)
(* coefficients c j and arbitrary poles p j. Such a series is holomorphic on *)
(* every open set that contains no pole.                                     *)
(* ------------------------------------------------------------------------- *)

let WOLFF_DENJOY_HOLOMORPHIC = prove
 (`!s (c:A->complex) p u.
        family_summable s c /\ open u /\ (!j. j IN s ==> ~(p j IN u))
        ==> (\z. family_sum s (\j. c j / (z - p j))) holomorphic_on u`,
  let lemma = prove
   (`!e. &0 < e ==> ?N. !n. N <= n ==> inv(&n + &1) < e`,
    GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [REAL_ARCH_INV] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN STRIP_TAC THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `inv(&N)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
    REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LT; REAL_OF_NUM_LE] THEN
    ASM_ARITH_TAC) in
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_OPEN; GSYM complex_differentiable] THEN
  X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `x:complex` o
    GEN_REWRITE_RULE I [OPEN_CONTAINS_BALL]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
  EXISTS_TAC `ball(x:complex,d / &2)` THEN
  ASM_REWRITE_TAC[OPEN_BALL; CENTRE_IN_BALL; REAL_HALF] THEN
  SUBGOAL_THEN
   `!y j. y IN ball(x:complex,d / &2) /\ j IN s
          ==> d / &2 <= norm(y - (p:A->complex) j)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~((p:A->complex) j IN ball(x,d))` MP_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `y IN ball(x:complex,d / &2)` THEN
    REWRITE_TAC[IN_BALL] THEN CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`s:A->bool`; `\(y:complex) (j:A). (c:A->complex) j / (y - p j)`;
    `\j:A. norm((c:A->complex) j) * inv(d / &2)`]
   FAMILY_SUM_COMPARISON_UNIFORM) THEN
  DISCH_THEN(fun th -> MP_TAC(GEN `n:num` (SPEC `inv(&n + &1)` th))) THEN
  ASM_SIMP_TAC[FAMILY_SUMMABLE_NORM_RMUL; REAL_LT_INV_EQ;
               REAL_ARITH `&0 < &n + &1`] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM; FORALL_AND_THM] THEN
  X_GEN_TAC `t:num->A->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC HOLOMORPHIC_UNIFORM_SEQUENCE THEN
  EXISTS_TAC
   `\n (y:complex).
        vsum ((t:num->A->bool) n) (\j. (c:A->complex) j / (y - p j))` THEN
  REWRITE_TAC[OPEN_BALL] THEN CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
    REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN
      REWRITE_TAC[HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID];
      ALL_TAC] THEN
    X_GEN_TAC `y:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `d / &2 <= norm(y - (p:A->complex) j)` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(j:A) IN (t:num->A->bool) n` THEN
      SPEC_TAC(`j:A`,`j:A`) THEN ASM_REWRITE_TAC[GSYM SUBSET];
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[TAUT `a ==> ~b <=> b ==> ~a`] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_NORM_0] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `y0:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPEC `ball(x:complex,d / &2)` OPEN_CONTAINS_CBALL) THEN
  REWRITE_TAC[OPEN_BALL] THEN DISCH_THEN(MP_TAC o SPEC `y0:complex`) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `r:real` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `e:real` lemma) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  X_GEN_TAC `y:complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `inv(&n + &1)` THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[GSYM dist] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[SUBSET_REFL] THEN
  X_GEN_TAC `j:A` THEN DISCH_TAC THEN
  REWRITE_TAC[complex_div; COMPLEX_NORM_MUL; COMPLEX_NORM_INV] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `y IN cball(y0:complex,r)` THEN
  SPEC_TAC(`y:complex`,`y:complex`) THEN ASM_REWRITE_TAC[GSYM SUBSET]);;

let WOLFF_DENJOY_HOLOMORPHIC_CLOSURE = prove
 (`!s (c:A->complex) p.
        family_summable s c
        ==> (\z. family_sum s (\j. c j / (z - p j))) holomorphic_on
            ((:complex) DIFF closure(IMAGE p s))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC WOLFF_DENJOY_HOLOMORPHIC THEN
  ASM_REWRITE_TAC[GSYM closed; CLOSED_CLOSURE; IN_DIFF; IN_UNIV] THEN
  X_GEN_TAC `j:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[SUBSET] CLOSURE_SUBSET) THEN
  MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The residue at a point approached in a Stolz angle: if z tends to a point *)
(* a through a set w on which the distance to each pole other than a is at   *)
(* least k times the distance to a, for a fixed k > 0, then (z - a) times    *)
(* the series tends to the sum of the coefficients of the poles equal to a.  *)
(* ------------------------------------------------------------------------- *)

let WOLFF_DENJOY_RESIDUE = prove
 (`!s (c:A->complex) p a w k.
        family_summable s c /\ &0 < k /\
        (!z j. z IN w /\ j IN s /\ ~(p j = a)
               ==> k * norm(z - a) <= norm(z - p j))
        ==> ((\z. (z - a) * family_sum s (\j. c j / (z - p j))) -->
             family_sum {j | j IN s /\ p j = a} c) (at a within w)`,
  let lemma = prove
   (`!x y m. &0 < m /\ &0 < x /\ m * x <= y ==> x * inv y <= inv m`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 < y` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `m * x:real` THEN
      ASM_SIMP_TAC[REAL_LT_MUL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ] THEN
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
    ASM_SIMP_TAC[GSYM real_div; REAL_LE_RDIV_EQ] THEN
    ASM_REAL_ARITH_TAC) in
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[FAMILY_SUM_FIBRE; COMPLEX_VEC_0] THEN
  ABBREV_TAC `m = min k (&1)` THEN
  SUBGOAL_THEN `&0 < m` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z j. z IN w /\ j IN s
          ==> m * norm(z - a:complex) <= norm(z - (p:A->complex) j)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`z:complex`; `j:A`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `(p:A->complex) j = a` THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `m * n <= &1 * n ==> m * n <= n`) THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      EXPAND_TAC "m" THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `k * norm(z - a:complex)` THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      EXPAND_TAC "m" THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC LIM_TRANSFORM_WITHIN THEN
  MAP_EVERY EXISTS_TAC
   [`\z. family_sum s (\j. (z - a) * (c:A->complex) j / (z - p j))`;
    `&1`] THEN
  REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    MATCH_MP_TAC FAMILY_SUM_COMPLEX_LMUL THEN
    MATCH_MP_TAC FAMILY_SUMMABLE_COMPARISON THEN
    EXISTS_TAC
     `\j. norm((c:A->complex) j) * inv(m * norm(z - a:complex))` THEN
    ASM_SIMP_TAC[FAMILY_SUMMABLE_NORM_RMUL] THEN
    X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    REWRITE_TAC[complex_div; COMPLEX_NORM_MUL; COMPLEX_NORM_INV] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[GSYM dist];
    ALL_TAC] THEN
  MATCH_MP_TAC FAMILY_SUM_DOMINATED_CONVERGENCE THEN
  EXISTS_TAC `\j. norm((c:A->complex) j) * inv m` THEN
  ASM_SIMP_TAC[FAMILY_SUMMABLE_NORM_RMUL] THEN CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_WITHIN] THEN EXISTS_TAC `&1` THEN
    REWRITE_TAC[REAL_LT_01] THEN X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    REWRITE_TAC[complex_div; COMPLEX_NORM_MUL; COMPLEX_NORM_INV] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `x * y * z:real = y * x * z`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    MATCH_MP_TAC lemma THEN ASM_SIMP_TAC[] THEN
    ASM_REWRITE_TAC[GSYM dist];
    ALL_TAC] THEN
  X_GEN_TAC `j:A` THEN DISCH_TAC THEN COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LIM_TRANSFORM_WITHIN THEN
    MAP_EVERY EXISTS_TAC [`\z:complex. (c:A->complex) j`; `&1`] THEN
    REWRITE_TAC[REAL_LT_01; LIM_CONST; GSYM DIST_NZ] THEN
    X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    UNDISCH_TAC `~(z:complex = a)` THEN CONV_TAC COMPLEX_FIELD;
    MATCH_MP_TAC LIM_AT_WITHIN THEN
    MP_TAC(ISPECL
     [`\z. (z - a) * (c:A->complex) j / (z - p j)`; `a:complex`]
     CONTINUOUS_AT) THEN
    REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC CONTINUOUS_COMPLEX_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_SUB THEN
      REWRITE_TAC[CONTINUOUS_AT_ID; CONTINUOUS_CONST];
      MATCH_MP_TAC CONTINUOUS_COMPLEX_DIV_AT THEN
      REWRITE_TAC[CONTINUOUS_CONST; COMPLEX_SUB_0] THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_SUB THEN
        REWRITE_TAC[CONTINUOUS_AT_ID; CONTINUOUS_CONST];
        GEN_REWRITE_TAC RAND_CONV [EQ_SYM_EQ] THEN ASM_REWRITE_TAC[]]]]);;

(* ------------------------------------------------------------------------- *)
(* The expansion at infinity: if all poles lie in the disc of radius r then  *)
(* for norm z > r the series is the sum of the moments of the poles divided  *)
(* by the powers of z. In particular it vanishes there if all moments do.    *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUMMABLE_COMPLEX_MUL_BOUNDED = prove
 (`!s (f:A->complex) g b.
        family_summable s f /\ (!x. x IN s ==> norm(g x) <= b)
        ==> family_summable s (\x. f x * g x)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMMABLE_COMPARISON THEN
  EXISTS_TAC `\x. norm((f:A->complex) x) * b` THEN
  ASM_SIMP_TAC[FAMILY_SUMMABLE_NORM_RMUL] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[NORM_POS_LE]);;

let FAMILY_SUMMABLE_COMPLEX_MUL_POW = prove
 (`!s (c:A->complex) p r n.
        family_summable s c /\ (!j. j IN s ==> norm(p j) <= r)
        ==> family_summable s (\j. c j * p j pow n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMMABLE_COMPLEX_MUL_BOUNDED THEN
  EXISTS_TAC `abs r pow n` THEN ASM_REWRITE_TAC[COMPLEX_NORM_POW] THEN
  X_GEN_TAC `j:A` THEN DISCH_TAC THEN MATCH_MP_TAC REAL_POW_LE2 THEN
  REWRITE_TAC[NORM_POS_LE] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= r ==> x <= abs r`) THEN ASM_SIMP_TAC[]);;

let WOLFF_DENJOY_SUMS_AT_INFINITY = prove
 (`!s (c:A->complex) p r z.
        family_summable s c /\ (!j. j IN s ==> norm(p j) <= r) /\ r < norm z
        ==> ((\n. family_sum s (\j. c j * p j pow n) / z pow (n + 1)) sums
             family_sum s (\j. c j / (z - p j))) (from 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!j. j IN s ==> norm((p:A->complex) j) < norm(z:complex)`
  ASSUME_TAC THENL [ASM_MESON_TAC[REAL_LET_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < norm(z:complex) - r` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!n. family_summable s (\j. (c:A->complex) j * p j pow n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC FAMILY_SUMMABLE_COMPLEX_MUL_POW THEN
    EXISTS_TAC `r:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j n. j IN s
          ==> vsum (0..n)
                (\i. ((c:A->complex) j * p j pow i) / z pow (i + 1)) =
              c j / (z - p j) - c j / (z - p j) * (p j / z) pow (SUC n)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(z = Cx(&0)) /\ ~(z = (p:A->complex) j)`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `norm((p:A->complex) j) < norm(z:complex)` MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN CONV_TAC NORM_ARITH;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `vsum (0..n) (\i. ((c:A->complex) j * p j pow i) / z pow (i + 1)) =
      c j / z * vsum (0..n) (\i. (p j / z) pow i)`
    SUBST1_TAC THENL
     [SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[GSYM ADD1; complex_pow; complex_div; COMPLEX_INV_MUL;
                  COMPLEX_POW_MUL; COMPLEX_POW_INV] THEN
      REWRITE_TAC[COMPLEX_MUL_AC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`(p:A->complex) j / z`; `n:num`] VSUM_GP_BASIC) THEN
    SPEC_TAC(`vsum (0..n) (\i. ((p:A->complex) j / z) pow i)`,
             `v:complex`) THEN
    SPEC_TAC(`((p:A->complex) j / z) pow (SUC n)`,`w:complex`) THEN
    MAP_EVERY UNDISCH_TAC
     [`~(z = (p:A->complex) j)`; `~(z = Cx(&0))`] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[sums; FROM_0; INTER_UNIV] THEN
  MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC
   `\n. family_sum s
         (\j. vsum (0..n)
                (\i. ((c:A->complex) j * p j pow i) / z pow (i + 1)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`s:A->bool`; `0..n`;
      `\(i:num) (j:A). ((c:A->complex) j * p j pow i) / z pow (i + 1)`]
     FAMILY_SUM_VSUM) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC FAMILY_SUMMABLE_COMPLEX_DIV THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC FAMILY_SUM_COMPLEX_DIV THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC FAMILY_SUM_DOMINATED_CONVERGENCE THEN
  EXISTS_TAC `\j. norm((c:A->complex) j) * &2 * inv(norm(z:complex) - r)` THEN
  ASM_SIMP_TAC[FAMILY_SUMMABLE_NORM_RMUL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[] THEN X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&2 * norm((c:A->complex) j / (z - p j))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC(NORM_ARITH
       `norm(y:complex) <= norm(x:complex)
        ==> norm(x - y) <= &2 * norm x`) THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW] THEN
      MATCH_MP_TAC(REAL_ARITH `x * y <= x * &1 ==> x * y <= x`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      MATCH_MP_TAC REAL_POW_1_LE THEN REWRITE_TAC[NORM_POS_LE] THEN
      REWRITE_TAC[COMPLEX_NORM_DIV] THEN
      SUBGOAL_THEN `&0 < norm(z:complex)` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LET_TRANS THEN
        EXISTS_TAC `norm((p:A->complex) j)` THEN
        ASM_SIMP_TAC[NORM_POS_LE];
        ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_SIMP_TAC[];
      REWRITE_TAC[complex_div; COMPLEX_NORM_MUL; COMPLEX_NORM_INV] THEN
      MATCH_MP_TAC(REAL_ARITH
       `x * y <= x * w ==> &2 * x * y <= x * &2 * w`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(NORM_ARITH
       `norm(q:complex) <= r ==> norm(z:complex) - r <= norm(z - q)`) THEN
      ASM_SIMP_TAC[]];
    X_GEN_TAC `j:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `((\n. (c:A->complex) j / (z - p j) -
            c j / (z - p j) * (p j / z) pow (SUC n)) -->
       c j / (z - p j) - c j / (z - p j) * Cx(&0)) sequentially`
    MP_TAC THENL
     [MATCH_MP_TAC LIM_SUB THEN REWRITE_TAC[LIM_CONST] THEN
      MATCH_MP_TAC LIM_COMPLEX_LMUL THEN REWRITE_TAC[complex_pow] THEN
      MATCH_MP_TAC LIM_NULL_COMPLEX_LMUL THEN MATCH_MP_TAC LIM_POWN THEN
      REWRITE_TAC[COMPLEX_NORM_DIV] THEN
      SUBGOAL_THEN `&0 < norm(z:complex)` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LET_TRANS THEN
        EXISTS_TAC `norm((p:A->complex) j)` THEN
        ASM_SIMP_TAC[NORM_POS_LE];
        ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_MUL_LID];
      REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO]]]);;

let WOLFF_DENJOY_EQ_0 = prove
 (`!s (c:A->complex) p r z.
        family_summable s c /\ (!j. j IN s ==> norm(p j) <= r) /\
        (!n. family_sum s (\j. c j * p j pow n) = Cx(&0)) /\ r < norm z
        ==> family_sum s (\j. c j / (z - p j)) = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`s:A->bool`; `c:A->complex`; `p:A->complex`; `r:real`; `z:complex`]
   WOLFF_DENJOY_SUMS_AT_INFINITY) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!n. Cx(&0) / z pow (n + 1) = Cx(&0)`
   (fun th -> REWRITE_TAC[th])
  THENL [REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO]; ALL_TAC] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN DISCH_TAC THEN
  MATCH_MP_TAC SERIES_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`\n:num. (vec 0:complex)`; `from 0`] THEN
  ASM_REWRITE_TAC[SERIES_0]);;

(* ------------------------------------------------------------------------- *)
(* The same for series: the coefficients c j are the terms of an absolutely  *)
(* convergent series over a set k of natural numbers, and the Wolff-Denjoy   *)
(* series is the sum of the series of the c j / (z - p j), which converges   *)
(* absolutely at every point at positive distance from the poles.            *)
(* ------------------------------------------------------------------------- *)

let WOLFF_DENJOY_SUMMABLE = prove
 (`!s (c:A->complex) p z d.
        family_summable s c /\ &0 < d /\ (!j. j IN s ==> d <= norm(z - p j))
        ==> family_summable s (\j. c j / (z - p j))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMMABLE_COMPARISON THEN
  EXISTS_TAC `\j. norm((c:A->complex) j) * inv d` THEN
  ASM_SIMP_TAC[FAMILY_SUMMABLE_NORM_RMUL] THEN
  X_GEN_TAC `j:A` THEN DISCH_TAC THEN
  REWRITE_TAC[complex_div; COMPLEX_NORM_MUL; COMPLEX_NORM_INV] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN ASM_SIMP_TAC[]);;

let WOLFF_DENJOY_HOLOMORPHIC_SERIES = prove
 (`!k (c:num->complex) p u.
        summable k (\j. lift(norm(c j))) /\ open u /\
        (!j. j IN k ==> ~(p j IN u))
        ==> (\z. infsum k (\j. c j / (z - p j))) holomorphic_on u`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `family_summable k (c:num->complex)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FAMILY_SUMMABLE_SERIES]; ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN
  EXISTS_TAC `\z. family_sum k (\j. (c:num->complex) j / (z - p j))` THEN
  ASM_SIMP_TAC[WOLFF_DENJOY_HOLOMORPHIC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC FAMILY_SUM_INFSUM THEN
  FIRST_ASSUM(MP_TAC o SPEC `z:complex` o
    GEN_REWRITE_RULE I [OPEN_CONTAINS_BALL]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC WOLFF_DENJOY_SUMMABLE THEN EXISTS_TAC `d:real` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~((p:num->complex) j IN ball(z,d))` MP_TAC THENL
   [ASM SET_TAC[]; REWRITE_TAC[IN_BALL; dist; REAL_NOT_LT]]);;

let WOLFF_DENJOY_RESIDUE_SERIES = prove
 (`!k (c:num->complex) p a w m.
        summable k (\j. lift(norm(c j))) /\ &0 < m /\
        (!z j. z IN w /\ j IN k /\ ~(p j = a)
               ==> m * norm(z - a) <= norm(z - p j))
        ==> ((\z. (z - a) * infsum k (\j. c j / (z - p j))) -->
             infsum {j | j IN k /\ p j = a} c) (at a within w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `family_summable k (c:num->complex)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FAMILY_SUMMABLE_SERIES]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:num->bool`; `c:num->complex`; `p:num->complex`; `a:complex`;
    `w:complex->bool`; `m:real`] WOLFF_DENJOY_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `family_sum {j | j IN k /\ (p:num->complex) j = a} (c:num->complex) =
    infsum {j | j IN k /\ p j = a} c`
  SUBST1_TAC THENL
   [MATCH_MP_TAC FAMILY_SUM_INFSUM THEN
    MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN EXISTS_TAC `k:num->bool` THEN
    ASM_REWRITE_TAC[SUBSET_RESTRICT];
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC LIM_TRANSFORM_WITHIN THEN
  MAP_EVERY EXISTS_TAC
   [`\z. (z - a) * family_sum k (\j. (c:num->complex) j / (z - p j))`;
    `&1`] THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN
  X_GEN_TAC `z:complex` THEN STRIP_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC FAMILY_SUM_INFSUM THEN
  MATCH_MP_TAC WOLFF_DENJOY_SUMMABLE THEN
  EXISTS_TAC `min m (&1) * norm(z - a:complex)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[GSYM dist] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(p:num->complex) j = a` THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `x * n <= &1 * n ==> x * n <= n`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `m * norm(z - a:complex)` THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Wiener's lemma for point masses. The Cesaro means of the powers of a      *)
(* point w of the closed unit disc are bounded by 1 and tend to 1 if w = 1   *)
(* and to 0 otherwise; hence for point masses c j at points p j in the disc  *)
(* of radius norm z about 0 the Cesaro means of the moments divided by the   *)
(* powers of z tend to the mass at z.                                        *)
(* ------------------------------------------------------------------------- *)

let NORM_CESARO_POW_LE = prove
 (`!w n. norm w <= &1
         ==> norm(vsum (0..n) (\i. w pow i) / Cx(&n + &1)) <= &1`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX] THEN
  REWRITE_TAC[REAL_ARITH `abs(&n + &1) = &n + &1`] THEN
  SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&0 < &n + &1`; REAL_MUL_LID] THEN
  MP_TAC(ISPECL [`0..n`; `\i. (w:complex) pow i`; `&1`] VSUM_NORM_BOUND) THEN
  REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG; SUB_0; REAL_MUL_RID;
              GSYM REAL_OF_NUM_ADD] THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_POW] THEN MATCH_MP_TAC REAL_POW_1_LE THEN
  ASM_REWRITE_TAC[NORM_POS_LE]);;

let LIM_CESARO_POW = prove
 (`!w. norm w <= &1
       ==> ((\n. vsum (0..n) (\i. w pow i) / Cx(&n + &1)) -->
            (if w = Cx(&1) then Cx(&1) else Cx(&0))) sequentially`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[VSUM_GP; CONJUNCT1 LT; SUB_0; CONJUNCT1 complex_pow] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    SUBGOAL_THEN `!n. Cx(&n + &1) / Cx(&n + &1) = Cx(&1)`
     (fun th -> REWRITE_TAC[th; LIM_CONST]) THEN
    GEN_TAC THEN MATCH_MP_TAC COMPLEX_DIV_REFL THEN
    REWRITE_TAC[CX_INJ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[complex_div] THEN
  MATCH_MP_TAC LIM_NULL_COMPLEX_LMUL_BOUNDED THEN
  EXISTS_TAC `&2 / norm(Cx(&1) - w)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[] THEN DISJ1_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_DIV; real_div] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[REAL_LE_INV_EQ; NORM_POS_LE] THEN
    MATCH_MP_TAC(NORM_ARITH
     `norm(x:complex) = &1 /\ norm(y:complex) <= &1
      ==> norm(x - y) <= &2`) THEN
    REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; COMPLEX_NORM_POW] THEN
    MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REWRITE_TAC[NORM_POS_LE];
    MP_TAC(ISPECL [`\n. inv(Cx(&n))`; `Cx(&0)`; `1`] SEQ_OFFSET) THEN
    REWRITE_TAC[LIM_INV_N; GSYM REAL_OF_NUM_ADD]]);;

let WIENER_POINT_MASS = prove
 (`!s (c:A->complex) p z.
        family_summable s c /\ ~(z = Cx(&0)) /\
        (!j. j IN s ==> norm(p j) <= norm z)
        ==> ((\n. vsum (0..n)
                    (\i. family_sum s (\j. c j * p j pow i) / z pow i) /
                  Cx(&n + &1)) -->
             family_sum {j | j IN s /\ p j = z} c) sequentially`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[FAMILY_SUM_FIBRE; COMPLEX_VEC_0] THEN
  SUBGOAL_THEN `&0 < norm(z:complex)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_NORM_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `!j. j IN s ==> norm((p:A->complex) j / z) <= &1`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[COMPLEX_NORM_DIV; REAL_LE_LDIV_EQ; REAL_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. family_summable s (\j. (c:A->complex) j * p j pow i)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC FAMILY_SUMMABLE_COMPLEX_MUL_POW THEN
    EXISTS_TAC `norm(z:complex)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. family_summable s (\j. ((c:A->complex) j * p j pow i) / z pow i)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC FAMILY_SUMMABLE_COMPLEX_DIV THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC
   `\n. family_sum s
         (\j. (c:A->complex) j *
              vsum (0..n) (\i. (p j / z) pow i) / Cx(&n + &1))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `family_sum s
        (\j. vsum (0..n) (\i. ((c:A->complex) j * p j pow i) / z pow i) /
             Cx(&n + &1))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FAMILY_SUM_EQ THEN X_GEN_TAC `j:A` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `vsum (0..n) (\i. ((c:A->complex) j * p j pow i) / z pow i) =
        c j * vsum (0..n) (\i. (p j / z) pow i)`
      SUBST1_TAC THENL
       [SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
        MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        REWRITE_TAC[complex_div; COMPLEX_POW_MUL; COMPLEX_POW_INV;
                    COMPLEX_MUL_ASSOC];
        REWRITE_TAC[complex_div; COMPLEX_MUL_ASSOC]];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) FAMILY_SUM_COMPLEX_DIV o
      lhand o snd) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC FAMILY_SUMMABLE_VSUM THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG];
      DISCH_THEN SUBST1_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) FAMILY_SUM_VSUM o lhand o snd) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC FAMILY_SUM_COMPLEX_DIV THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC FAMILY_SUM_DOMINATED_CONVERGENCE THEN
  EXISTS_TAC `\j. norm((c:A->complex) j) * &1` THEN
  ASM_SIMP_TAC[FAMILY_SUMMABLE_NORM_RMUL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[] THEN X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[NORM_POS_LE] THEN MATCH_MP_TAC NORM_CESARO_POW_LE THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    MP_TAC(SPEC `(p:A->complex) j / z` LIM_CESARO_POW) THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(p:A->complex) j / z = Cx(&1) <=> p j = z`
    SUBST1_TAC THENL
     [UNDISCH_TAC `~(z = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `(c:A->complex) j` o
      MATCH_MP LIM_COMPLEX_LMUL) THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The same for a series: the masses c j are the terms of an absolutely      *)
(* convergent series over a set k of natural numbers.                        *)
(* ------------------------------------------------------------------------- *)

let WIENER_POINT_MASS_SERIES = prove
 (`!k (c:num->complex) p z.
        summable k (\j. lift(norm(c j))) /\ ~(z = Cx(&0)) /\
        (!j. j IN k ==> norm(p j) <= norm z)
        ==> ((\n. vsum (0..n)
                    (\i. infsum k (\j. c j * p j pow i) / z pow i) /
                  Cx(&n + &1)) -->
             infsum {j | j IN k /\ p j = z} c) sequentially`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `family_summable k (c:num->complex)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FAMILY_SUMMABLE_SERIES]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:num->bool`; `c:num->complex`; `p:num->complex`; `z:complex`]
   WIENER_POINT_MASS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!i. family_sum k (\j. (c:num->complex) j * p j pow i) =
        infsum k (\j. c j * p j pow i)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN MATCH_MP_TAC FAMILY_SUM_INFSUM THEN
    MATCH_MP_TAC FAMILY_SUMMABLE_COMPLEX_MUL_POW THEN
    EXISTS_TAC `norm(z:complex)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `family_sum {j | j IN k /\ (p:num->complex) j = z} (c:num->complex) =
    infsum {j | j IN k /\ p j = z} c`
   (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC FAMILY_SUM_INFSUM THEN MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN
  EXISTS_TAC `k:num->bool` THEN ASM_REWRITE_TAC[SUBSET_RESTRICT]);;

(* ------------------------------------------------------------------------- *)
(* Exponential sums: point masses c j at points p j of a disc, all of whose  *)
(* moments, the sums of c j * p j pow n, vanish. The Wolff-Denjoy series of  *)
(* such a family vanishes on every connected open set that contains no point *)
(* p j and reaches outside the disc, so the mass at a point a vanishes as    *)
(* soon as a can be approached in a Stolz angle through such a set.          *)
(* ------------------------------------------------------------------------- *)

let EXPONENTIAL_SUMS_ACCESSIBLE = prove
 (`!s (c:A->complex) p r u w a k.
        family_summable s c /\
        (!j. j IN s ==> norm(p j) <= r) /\
        (!n. family_sum s (\j. c j * p j pow n) = Cx(&0)) /\
        open u /\ connected u /\ (!j. j IN s ==> ~(p j IN u)) /\
        (?z. z IN u /\ r < norm z) /\
        w SUBSET u /\ a limit_point_of w /\ &0 < k /\
        (!z j. z IN w /\ j IN s /\ ~(p j = a)
               ==> k * norm(z - a) <= norm(z - p j))
        ==> family_sum {j | j IN s /\ p j = a} c = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. y IN u ==> family_sum s (\j. (c:A->complex) j / (y - p j)) = Cx(&0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`\y. family_sum s (\j. (c:A->complex) j / (y - p j))`;
      `u:complex->bool`; `u DIFF cball(Cx(&0),r)`; `z:complex`]
     ANALYTIC_CONTINUATION) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[SUBSET_DIFF] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC WOLFF_DENJOY_HOLOMORPHIC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC INTERIOR_LIMIT_POINT THEN
      ASM_SIMP_TAC[INTERIOR_OPEN; OPEN_DIFF; CLOSED_CBALL] THEN
      ASM_REWRITE_TAC[IN_DIFF; COMPLEX_IN_CBALL_0; REAL_NOT_LE];
      REWRITE_TAC[IN_DIFF; COMPLEX_IN_CBALL_0; REAL_NOT_LE] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC WOLFF_DENJOY_EQ_0 THEN
      EXISTS_TAC `r:real` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`s:A->bool`; `c:A->complex`; `p:A->complex`; `a:complex`;
    `w:complex->bool`; `k:real`] WOLFF_DENJOY_RESIDUE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MATCH_MP_TAC(ISPEC `at (a:complex) within w` LIM_UNIQUE) THEN
  EXISTS_TAC
   `\x. (x - a) * family_sum s (\j. (c:A->complex) j / (x - p j))` THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_WITHIN] THEN
  MATCH_MP_TAC LIM_EVENTUALLY THEN REWRITE_TAC[EVENTUALLY_WITHIN] THEN
  EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN
  X_GEN_TAC `x:complex` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:complex) IN u` ASSUME_TAC THENL
   [UNDISCH_TAC `(x:complex) IN w` THEN SPEC_TAC(`x:complex`,`x:complex`) THEN
    ASM_REWRITE_TAC[GSYM SUBSET];
    ASM_SIMP_TAC[COMPLEX_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The complement of a closed disc about 0 and of a segment of the real      *)
(* axis reaching beyond it is connected.                                     *)
(* ------------------------------------------------------------------------- *)

let CONNECTED_COMPLEMENT_CBALL_REAL_SEGMENT = prove
 (`!r t. t < r /\ &0 <= r
         ==> connected((:complex) DIFF
                       (cball(Cx(&0),t) UNION {z | real z /\ norm z <= r}))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `u = (:complex) DIFF
        (cball(Cx(&0),t) UNION {z | real z /\ norm z <= r})` THEN
  SUBGOAL_THEN
   `!z. z IN u <=> t < norm z /\ ~(Im z = &0 /\ norm z <= r)`
  ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN
    REWRITE_TAC[IN_DIFF; IN_UNIV; IN_UNION; COMPLEX_IN_CBALL_0; IN_ELIM_THM;
                DE_MORGAN_THM; REAL_NOT_LE; real];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z b. z IN u /\ &1 <= b ==> Cx b * z IN u` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; IM_MUL_CX;
                REAL_ENTIRE] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_ARITH `&1 <= b ==> abs b = b /\ ~(b = &0)`] THEN
    SUBGOAL_THEN `norm(z:complex) <= b * norm z` MP_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[NORM_POS_LE];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `connected((:complex) DIFF cball(Cx(&0),r))` ASSUME_TAC THENL
   [MATCH_MP_TAC CONNECTED_COMPLEMENT_BOUNDED_CONVEX THEN
    REWRITE_TAC[BOUNDED_CBALL; CONVEX_CBALL; DIMINDEX_2; LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(:complex) DIFF cball(Cx(&0),r) SUBSET u` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; IN_DIFF; IN_UNIV; COMPLEX_IN_CBALL_0] THEN
    X_GEN_TAC `x:complex` THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN u ==> connected_component u z (Cx(r + &1))`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < norm(z:complex)` ASSUME_TAC THENL
     [REWRITE_TAC[COMPLEX_NORM_NZ] THEN DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `Cx(&0) IN u` THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_0; IM_CX] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `?b. &1 <= b /\ r < b * norm(z:complex)`
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `&1 + (r + &1) / norm(z:complex)` THEN
      ASM_SIMP_TAC[REAL_ADD_RDISTRIB; REAL_DIV_RMUL; REAL_LT_IMP_NZ] THEN
      SUBGOAL_THEN `&0 <= (r + &1) / norm(z:complex)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[connected_component] THEN
    EXISTS_TAC
     `segment[z,Cx b * z] UNION ((:complex) DIFF cball(Cx(&0),r))` THEN
    REWRITE_TAC[IN_UNION; ENDS_IN_SEGMENT] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONNECTED_UNION THEN
      ASM_REWRITE_TAC[CONNECTED_SEGMENT; GSYM MEMBER_NOT_EMPTY] THEN
      EXISTS_TAC `Cx b * z` THEN
      REWRITE_TAC[IN_INTER; ENDS_IN_SEGMENT; IN_DIFF; IN_UNIV;
                  COMPLEX_IN_CBALL_0; COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
      ASM_SIMP_TAC[REAL_ARITH `&1 <= b ==> abs b = b`; REAL_NOT_LE];
      ASM_REWRITE_TAC[UNION_SUBSET] THEN
      REWRITE_TAC[SUBSET; IN_SEGMENT; COMPLEX_CMUL] THEN
      X_GEN_TAC `y:complex` THEN
      DISCH_THEN(X_CHOOSE_THEN `v:real` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `y = Cx((&1 - v) + v * b) * z` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[CX_ADD; CX_MUL] THEN CONV_TAC COMPLEX_RING;
        ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH
       `&0 <= v * (b - &1) ==> &1 <= (&1 - v) + v * b`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      DISJ2_TAC THEN
      REWRITE_TAC[IN_DIFF; IN_UNIV; COMPLEX_IN_CBALL_0; COMPLEX_NORM_CX] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[CONNECTED_IFF_CONNECTED_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`x:complex`; `y:complex`] THEN STRIP_TAC THEN
  MATCH_MP_TAC CONNECTED_COMPONENT_TRANS THEN
  EXISTS_TAC `Cx(r + &1)` THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC CONNECTED_COMPONENT_SYM THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* If all points outside the closed disc of radius t are real, then there is *)
(* no mass at any point outside that disc: a real point a with norm a > t is *)
(* approached along the normal a + i d of the real axis through the          *)
(* complement of the disc and of the real segment of the points.             *)
(* ------------------------------------------------------------------------- *)

let EXPONENTIAL_SUMS_REAL_OUTSIDE_DISC = prove
 (`!s (c:A->complex) p r t.
        family_summable s c /\
        (!j. j IN s ==> norm(p j) <= r) /\
        (!j. j IN s ==> real(p j) \/ norm(p j) <= t) /\
        (!n. family_sum s (\j. c j * p j pow n) = Cx(&0))
        ==> !a. t < norm a ==> family_sum {j | j IN s /\ p j = a} c = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `?i:A. i IN s /\ p i = (a:complex)` THENL
   [ALL_TAC;
    SUBGOAL_THEN `{j:A | j IN s /\ p j = (a:complex)} = {}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN MESON_TAC[];
      REWRITE_TAC[FAMILY_SUM_TRIVIAL; COMPLEX_VEC_0]]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `i:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `real(a:complex) /\ norm a <= r` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `!j:A. j IN s ==> real((p:A->complex) j) \/ norm(p j) <= t` THEN
    DISCH_THEN(MP_TAC o SPEC `i:A`) THEN
    UNDISCH_TAC `!j:A. j IN s ==> norm((p:A->complex) j) <= r` THEN
    DISCH_THEN(MP_TAC o SPEC `i:A`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `Im(a:complex) = &0` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM real]; ALL_TAC] THEN
  SUBGOAL_THEN `!d. norm(a:complex) <= norm(a + Cx d * ii)`
   (LABEL_TAC "nrm") THENL
   [GEN_TAC THEN MP_TAC(SPEC `a + Cx d * ii` COMPLEX_NORM_GE_RE_IM) THEN
    REWRITE_TAC[RE_ADD; RE_MUL_II; IM_CX; REAL_NEG_0; REAL_ADD_RID] THEN
    ASM_SIMP_TAC[REAL_NORM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!d. Im(a + Cx d * ii) = d` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IM_ADD; IM_MUL_II; RE_CX; REAL_ADD_LID]; ALL_TAC] THEN
  MATCH_MP_TAC EXPONENTIAL_SUMS_ACCESSIBLE THEN
  MAP_EVERY EXISTS_TAC
   [`r:real`;
    `(:complex) DIFF (cball(Cx(&0),t) UNION {z | real z /\ norm z <= r})`;
    `{a + Cx d * ii | d | &0 < d /\ d < norm(a:complex) - t}`; `&1`] THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM closed] THEN MATCH_MP_TAC CLOSED_UNION THEN
    REWRITE_TAC[CLOSED_CBALL] THEN
    SUBGOAL_THEN
     `{z | real z /\ norm z <= r} = {z | real z} INTER cball(Cx(&0),r)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; COMPLEX_IN_CBALL_0];
      SIMP_TAC[CLOSED_INTER; CLOSED_REAL_SET; CLOSED_CBALL]];
    MATCH_MP_TAC CONNECTED_COMPLEMENT_CBALL_REAL_SEGMENT THEN
    MP_TAC(ISPEC `a:complex` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_DIFF; IN_UNIV; IN_UNION; COMPLEX_IN_CBALL_0;
                IN_ELIM_THM] THEN
    UNDISCH_TAC
     `!j:A. j IN s ==> real((p:A->complex) j) \/ norm(p j) <= t` THEN
    DISCH_THEN(MP_TAC o SPEC `j:A`) THEN
    UNDISCH_TAC `!j:A. j IN s ==> norm((p:A->complex) j) <= r` THEN
    DISCH_THEN(MP_TAC o SPEC `j:A`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC TAUT;
    EXISTS_TAC `Cx(abs r + abs t + &1)` THEN
    REWRITE_TAC[IN_DIFF; IN_UNIV; IN_UNION; COMPLEX_IN_CBALL_0; IN_ELIM_THM;
                COMPLEX_NORM_CX; REAL_CX] THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_DIFF; IN_UNIV; IN_UNION;
                COMPLEX_IN_CBALL_0; IN_ELIM_THM] THEN
    X_GEN_TAC `d:real` THEN STRIP_TAC THEN ASM_REWRITE_TAC[real] THEN
    USE_THEN "nrm" (MP_TAC o SPEC `d:real`) THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[LIMPT_APPROACHABLE] THEN X_GEN_TAC `e:real` THEN
    DISCH_TAC THEN
    EXISTS_TAC `a + Cx(min e (norm(a:complex) - t) / &2) * ii` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [EXISTS_TAC `min e (norm(a:complex) - t) / &2` THEN REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[COMPLEX_RING `a + x = a <=> x = Cx(&0)`; COMPLEX_ENTIRE;
                  II_NZ; CX_INJ] THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[dist; COMPLEX_RING `(a + x) - a = x`; COMPLEX_NORM_MUL;
                  COMPLEX_NORM_CX; COMPLEX_NORM_II] THEN
      ASM_REAL_ARITH_TAC];
    MAP_EVERY X_GEN_TAC [`z:complex`; `j:A`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[REAL_MUL_LID; COMPLEX_RING `(a + x) - a = x`;
                    COMPLEX_NORM_MUL; COMPLEX_NORM_CX; COMPLEX_NORM_II;
                    REAL_MUL_RID] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < d ==> abs d = d`] THEN
    SUBGOAL_THEN `real((p:A->complex) j) \/ norm(p j) <= t` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    STRIP_TAC THENL
     [MP_TAC(SPEC `(a + Cx d * ii) - (p:A->complex) j`
        COMPLEX_NORM_GE_RE_IM) THEN
      ASM_REWRITE_TAC[IM_SUB] THEN
      UNDISCH_TAC `real((p:A->complex) j)` THEN REWRITE_TAC[real] THEN
      DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC;
      MATCH_MP_TAC(NORM_ARITH
       `!n t. norm(q:complex) <= t /\ n <= norm(x:complex) /\ d < n - t
              ==> d <= norm(x - q)`) THEN
      MAP_EVERY EXISTS_TAC [`norm(a:complex)`; `t:real`] THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Removing the points of a set q of complex numbers without mass does not   *)
(* change the moments.                                                       *)
(* ------------------------------------------------------------------------- *)

let EXPONENTIAL_SUMS_REMOVE = prove
 (`!s (c:A->complex) p r q.
        family_summable s c /\
        (!j. j IN s ==> norm(p j) <= r) /\
        (!n. family_sum s (\j. c j * p j pow n) = Cx(&0)) /\
        (!a. a IN q ==> family_sum {j | j IN s /\ p j = a} c = Cx(&0))
        ==> !n. family_sum {j | j IN s /\ ~(p j IN q)}
                           (\j. c j * p j pow n) = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `family_summable s (\j. (c:A->complex) j * p j pow n)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FAMILY_SUMMABLE_COMPLEX_MUL_POW THEN
    EXISTS_TAC `r:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{j:A | j IN s /\ ~(p j IN (q:complex->bool))} =
    s DIFF {j | j IN s /\ p j IN q}`
  SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[FAMILY_SUM_DIFF; SUBSET_RESTRICT] THEN
  REWRITE_TAC[COMPLEX_SUB_LZERO; COMPLEX_NEG_EQ_0] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
  MATCH_MP_TAC(ISPEC `p:A->complex` FAMILY_SUM_FIBRES_EQ_0) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN EXISTS_TAC `s:A->bool` THEN
    ASM_REWRITE_TAC[SUBSET_RESTRICT];
    ALL_TAC] THEN
  X_GEN_TAC `a:complex` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_CASES_TAC `(a:complex) IN q` THENL
   [SUBGOAL_THEN
     `{x:A | (x IN s /\ p x IN q) /\ p x = (a:complex)} =
      {x | x IN s /\ p x = a}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
      ASM_CASES_TAC `(p:A->complex) x = a` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `family_sum {x:A | x IN s /\ p x = (a:complex)}
                 (\j. (c:A->complex) j * a pow n)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FAMILY_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) FAMILY_SUM_COMPLEX_RMUL o
      lhand o snd) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN EXISTS_TAC `s:A->bool` THEN
      ASM_REWRITE_TAC[SUBSET_RESTRICT];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
    SUBGOAL_THEN
     `{x:A | (x IN s /\ p x IN q) /\ p x = (a:complex)} = {}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
      X_GEN_TAC `x:A` THEN
      ASM_CASES_TAC `(p:A->complex) x = a` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[FAMILY_SUM_TRIVIAL]]]);;

(* ------------------------------------------------------------------------- *)
(* Points on a circle about 0 or on the real axis: vanishing moments imply   *)
(* that no point carries mass. The points outside the circle are real and    *)
(* carry no mass by the previous theorem; after their removal Wiener's lemma *)
(* applies to the points of the circle; after the removal of these all       *)
(* points are real, and the previous theorem applies again.                  *)
(* ------------------------------------------------------------------------- *)

let EXPONENTIAL_SUMS_CIRCLE_REAL = prove
 (`!s (c:A->complex) p r t.
        family_summable s c /\
        (!j. j IN s ==> norm(p j) <= r) /\
        (!j. j IN s ==> norm(p j) = t \/ real(p j)) /\
        (!n. family_sum s (\j. c j * p j pow n) = Cx(&0))
        ==> !a. family_sum {j | j IN s /\ p j = a} c = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!a. t < norm(a:complex)
        ==> family_sum {j:A | j IN s /\ p j = a} c = Cx(&0)`
   (LABEL_TAC "out") THENL
   [MATCH_MP_TAC EXPONENTIAL_SUMS_REAL_OUTSIDE_DISC THEN
    EXISTS_TAC `r:real` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    UNDISCH_TAC `!j:A. j IN s ==> norm((p:A->complex) j) = t \/ real(p j)` THEN
    DISCH_THEN(MP_TAC o SPEC `j:A`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. family_sum {j:A | j IN s /\ ~(p j IN {a | t < norm(a:complex)})}
                   (\j. c j * p j pow n) = Cx(&0)`
  MP_TAC THENL
   [MATCH_MP_TAC EXPONENTIAL_SUMS_REMOVE THEN EXISTS_TAC `r:real` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM; REAL_NOT_LT] THEN
  DISCH_THEN(LABEL_TAC "mom1") THEN
  SUBGOAL_THEN
   `!a. norm(a:complex) = t
        ==> family_sum {j:A | j IN s /\ p j = a} c = Cx(&0)`
   (LABEL_TAC "circ") THENL
   [X_GEN_TAC `a:complex` THEN DISCH_TAC THEN
    ASM_CASES_TAC `a = Cx(&0)` THENL
     [SUBGOAL_THEN
       `{j:A | j IN s /\ (p:A->complex) j = a} =
        {j | j IN s /\ norm(p j) <= t}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `j:A` THEN
        AP_TERM_TAC THEN UNDISCH_TAC `norm(a:complex) = t` THEN
        ASM_REWRITE_TAC[COMPLEX_NORM_0] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        REWRITE_TAC[NORM_LE_0; COMPLEX_VEC_0];
        USE_THEN "mom1" (MP_TAC o SPEC `0`) THEN
        REWRITE_TAC[complex_pow; COMPLEX_MUL_RID; ETA_AX]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`{j:A | j IN s /\ norm((p:A->complex) j) <= t}`; `c:A->complex`;
      `p:A->complex`; `a:complex`] WIENER_POINT_MASS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN EXISTS_TAC `s:A->bool` THEN
        ASM_REWRITE_TAC[SUBSET_RESTRICT];
        SIMP_TAC[]];
      ALL_TAC] THEN
    USE_THEN "mom1" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0] THEN
    REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_LZERO; LIM_CONST_EQ;
                TRIVIAL_LIMIT_SEQUENTIALLY] THEN
    SUBGOAL_THEN
     `{j:A | j IN {j | j IN s /\ norm((p:A->complex) j) <= t} /\ p j = a} =
      {j | j IN s /\ p j = a}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `j:A` THEN
      ASM_CASES_TAC `(p:A->complex) j = a` THEN
      ASM_REWRITE_TAC[REAL_LE_REFL];
      DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. family_sum {j:A | j IN s /\ ~(p j IN {a | t <= norm(a:complex)})}
                   (\j. c j * p j pow n) = Cx(&0)`
  MP_TAC THENL
   [MATCH_MP_TAC EXPONENTIAL_SUMS_REMOVE THEN EXISTS_TAC `r:real` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `a:complex` THEN
    REWRITE_TAC[REAL_LE_LT] THEN STRIP_TAC THENL
     [USE_THEN "out" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "circ" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM; REAL_NOT_LE] THEN
  DISCH_THEN(LABEL_TAC "mom2") THEN
  MP_TAC(ISPECL
   [`{j:A | j IN s /\ norm((p:A->complex) j) < t}`; `c:A->complex`;
    `p:A->complex`; `r:real`; `-- &1`]
   EXPONENTIAL_SUMS_REAL_OUTSIDE_DISC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN EXISTS_TAC `s:A->bool` THEN
      ASM_REWRITE_TAC[SUBSET_RESTRICT];
      ASM_SIMP_TAC[];
      X_GEN_TAC `j:A` THEN STRIP_TAC THEN DISJ1_TAC THEN
      UNDISCH_TAC
       `!j:A. j IN s ==> norm((p:A->complex) j) = t \/ real(p j)` THEN
      DISCH_THEN(MP_TAC o SPEC `j:A`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `norm((p:A->complex) j) < t` THEN
      ASM_REWRITE_TAC[REAL_LT_REFL]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(LABEL_TAC "in") THEN
  X_GEN_TAC `a:complex` THEN
  REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
   (REAL_ARITH `t < norm(a:complex) \/ norm a = t \/ norm a < t`)
  THENL
   [USE_THEN "out" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "circ" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{j:A | j IN s /\ (p:A->complex) j = a} =
    {j | (j IN s /\ norm(p j) < t) /\ p j = a}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `j:A` THEN
    ASM_CASES_TAC `(p:A->complex) j = a` THEN ASM_REWRITE_TAC[];
    USE_THEN "in" MATCH_MP_TAC THEN
    MP_TAC(ISPEC `a:complex` NORM_POS_LE) THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The main theorem: points in a disc, each on the circle of radius t about  *)
(* 0 or on the line through 0 spanned by e, with vanishing moments of all    *)
(* orders n >= n0. A point mass at 0 is seen by the moment of order 0 only,  *)
(* hence the exception for a = 0 when n0 > 0.                                *)
(* ------------------------------------------------------------------------- *)

let EXPONENTIAL_SUMS_CIRCLE_LINE = prove
 (`!s (c:A->complex) p r t e n0.
        (!j. j IN s ==> norm(p j) <= r) /\
        (!j. j IN s ==> norm(p j) = t \/ p j IN span {e}) /\
        (!n. n0 <= n ==> ((\j. c j * p j pow n) family_sums Cx(&0)) s)
        ==> !a. ~(a = Cx(&0)) \/ n0 = 0
                ==> (c family_sums Cx(&0)) {j | j IN s /\ p j = a}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `family_summable s (\j. (c:A->complex) j * p j pow n0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FAMILY_SUMS_SUMMABLE THEN EXISTS_TAC `Cx(&0)` THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ((\j. ((c:A->complex) j * p j pow n0) * p j pow n)
         family_sums Cx(&0)) s`
   (LABEL_TAC "mom") THENL
   [X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n0 + n:num`) THEN
    REWRITE_TAC[LE_ADD; COMPLEX_POW_ADD; COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. family_sum s (\j. ((c:A->complex) j * p j pow n0) * p j pow n) =
        Cx(&0)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. family_sum {j:A | j IN s /\ p j = a}
                   (\j. (c:A->complex) j * p j pow n0) = Cx(&0)`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `e = Cx(&0)` THENL
     [MATCH_MP_TAC EXPONENTIAL_SUMS_CIRCLE_REAL THEN
      MAP_EVERY EXISTS_TAC [`r:real`; `t:real`] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:A` THEN DISCH_TAC THEN
      UNDISCH_TAC
       `!j:A. j IN s ==> norm((p:A->complex) j) = t \/ p j IN span {e}` THEN
      DISCH_THEN(MP_TAC o SPEC `j:A`) THEN
      ASM_REWRITE_TAC[SPAN_SING; IN_ELIM_THM; IN_UNIV; COMPLEX_CMUL;
                      COMPLEX_MUL_RZERO] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[REAL_CX];
      ALL_TAC] THEN
    X_GEN_TAC `a:complex` THEN
    MP_TAC(ISPECL
     [`s:A->bool`; `\j. (c:A->complex) j * p j pow n0`;
      `\j. (p:A->complex) j / e`; `r / norm(e:complex)`;
      `t / norm(e:complex)`] EXPONENTIAL_SUMS_CIRCLE_REAL) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [X_GEN_TAC `j:A` THEN DISCH_TAC THEN
        REWRITE_TAC[COMPLEX_NORM_DIV] THEN
        ASM_SIMP_TAC[REAL_LE_DIV2_EQ; COMPLEX_NORM_NZ];
        X_GEN_TAC `j:A` THEN DISCH_TAC THEN
        UNDISCH_TAC
         `!j:A. j IN s
                ==> norm((p:A->complex) j) = t \/ p j IN span {e}` THEN
        DISCH_THEN(MP_TAC o SPEC `j:A`) THEN
        ASM_REWRITE_TAC[SPAN_SING; IN_ELIM_THM; IN_UNIV; COMPLEX_CMUL] THEN
        STRIP_TAC THENL
         [DISJ1_TAC THEN ASM_REWRITE_TAC[COMPLEX_NORM_DIV];
          DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN `(Cx u * e) / e = Cx u` SUBST1_TAC THENL
           [UNDISCH_TAC `~(e = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
            REWRITE_TAC[REAL_CX]]];
        X_GEN_TAC `n:num` THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
        USE_THEN "mom" (MP_TAC o SPEC `(e:complex) pow n` o
          MATCH_MP FAMILY_SUMS_COMPLEX_DIV o SPEC `n:num`) THEN
        REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO; COMPLEX_POW_MUL;
                    COMPLEX_POW_INV; COMPLEX_MUL_ASSOC]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `a / e:complex`) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `j:A` THEN
    AP_TERM_TAC THEN UNDISCH_TAC `~(e = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  X_GEN_TAC `a:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~((a:complex) pow n0 = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; DE_MORGAN_THM]; ALL_TAC] THEN
  MATCH_MP_TAC FAMILY_SUMS_EQ THEN
  EXISTS_TAC `\j. ((c:A->complex) j * p j pow n0) / a pow n0` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `j:A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~((a:complex) pow n0 = Cx(&0))` THEN
    SPEC_TAC(`(a:complex) pow n0`,`x:complex`) THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `Cx(&0) = Cx(&0) / a pow n0` SUBST1_TAC THENL
   [REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO]; ALL_TAC] THEN
  MATCH_MP_TAC FAMILY_SUMS_COMPLEX_DIV THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o SPEC `a:complex`) THEN
  REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM] THEN
  MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN EXISTS_TAC `s:A->bool` THEN
  ASM_REWRITE_TAC[SUBSET_RESTRICT]);;

(* ------------------------------------------------------------------------- *)
(* The main theorem for series: the index set is a set k of natural numbers, *)
(* the moments are sums of series, and the terms c j * p j pow n0 are        *)
(* absolutely summable (then so are those of the moments of higher order).   *)
(* ------------------------------------------------------------------------- *)

let EXPONENTIAL_SUMS_CIRCLE_LINE_SERIES = prove
 (`!k (c:num->complex) p r t e n0.
        (!j. j IN k ==> norm(p j) <= r) /\
        (!j. j IN k ==> norm(p j) = t \/ p j IN span {e}) /\
        summable k (\j. lift(norm(c j * p j pow n0))) /\
        (!n. n0 <= n ==> ((\j. c j * p j pow n) sums Cx(&0)) k)
        ==> !a. ~(a = Cx(&0)) \/ n0 = 0
                ==> (c sums Cx(&0)) {j | j IN k /\ p j = a}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:num->bool`; `c:num->complex`; `p:num->complex`; `r:real`; `t:real`;
    `e:complex`; `n0:num`] EXPONENTIAL_SUMS_CIRCLE_LINE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `family_summable k (\j. (c:num->complex) j * p j pow n)`
    MP_TAC THENL
     [MATCH_MP_TAC FAMILY_SUMMABLE_EQ THEN
      EXISTS_TAC
       `\j. ((c:num->complex) j * p j pow n0) * p j pow (n - n0)` THEN
      CONJ_TAC THENL
       [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC; GSYM COMPLEX_POW_ADD] THEN
        ASM_SIMP_TAC[ARITH_RULE `n0 <= n ==> n0 + n - n0 = (n:num)`];
        MATCH_MP_TAC FAMILY_SUMMABLE_COMPLEX_MUL_POW THEN
        EXISTS_TAC `r:real` THEN
        ASM_REWRITE_TAC[FAMILY_SUMMABLE_SERIES]];
      ALL_TAC] THEN
    REWRITE_TAC[FAMILY_SUMMABLE_SERIES] THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[MATCH_MP FAMILY_SUMS_SERIES_EQ th]) THEN
    ASM_SIMP_TAC[];
    DISCH_TAC THEN X_GEN_TAC `a:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC FAMILY_SUMS_SERIES THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Peak functions. Let c be summable over s and s0 a subset of s. If for     *)
(* each finite set u in s outside s0 and each e > 0 there is a function g    *)
(* with values of norm at most 1 on s, equal to 1 on s0 and of norm at most  *)
(* e on u, such that the sum of c j * g j over s vanishes, then the sum of   *)
(* c over s0 vanishes.                                                       *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUM_PEAK_FUNCTIONS = prove
 (`!s (c:A->complex) s0.
        family_summable s c /\ s0 SUBSET s /\
        (!u e. FINITE u /\ u SUBSET s /\ DISJOINT u s0 /\ &0 < e
               ==> ?g. ((\j. c j * g j) family_sums Cx(&0)) s /\
                       (!j. j IN s0 ==> g j = Cx(&1)) /\
                       (!j. j IN s ==> norm(g j) <= &1) /\
                       (!j. j IN u ==> norm(g j) <= e))
        ==> family_sum s0 c = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "peak"))) THEN
  REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ ~(&0 < x) ==> x = &0`) THEN
  REWRITE_TAC[NORM_POS_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?e. &0 < e /\ &2 * e < norm(family_sum s0 (c:A->complex))`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `norm(family_sum s0 (c:A->complex)) / &3` THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FAMILY_SUMMABLE_BOUNDED]) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real` (LABEL_TAC "bd")) THEN
  SUBGOAL_THEN `&0 <= b` ASSUME_TAC THENL
   [USE_THEN "bd" (MP_TAC o SPEC `{}:A->bool`) THEN
    REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; SUM_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:A->bool`; `\j. lift(norm((c:A->complex) j))`]
    FAMILY_SUMMABLE_CAUCHY) THEN
  ASM_REWRITE_TAC[FAMILY_SUMMABLE_NORM] THEN
  DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:A->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cau")))) THEN
  REMOVE_THEN "peak"
   (MP_TAC o SPECL [`t0 DIFF s0:A->bool`; `e / (b + &1)`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_DIFF; REAL_LT_DIV;
                 REAL_ARITH `&0 <= b ==> &0 < b + &1`] THEN
    MATCH_MP_TAC(SET_RULE
     `(t0:A->bool) SUBSET s
      ==> t0 DIFF s0 SUBSET s /\ DISJOINT (t0 DIFF s0) s0`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:A->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `family_sum s (\j. (c:A->complex) j * h j) = Cx(&0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `family_summable s (\j. (c:A->complex) j * h j)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FAMILY_SUMS_SUMMABLE THEN EXISTS_TAC `Cx(&0)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(family_sum s0 (c:A->complex)) <= &2 * e` MP_TAC THENL
   [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  SUBGOAL_THEN
   `family_sum s0 (c:A->complex) =
    --(family_sum (s DIFF s0) (\j. c j * h j))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`s:A->bool`; `s0:A->bool`; `\j. (c:A->complex) j * h j`]
     FAMILY_SUM_DIFF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_SUB_LZERO; COMPLEX_NEG_NEG] THEN
    MATCH_MP_TAC FAMILY_SUM_EQ THEN X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RID];
    ALL_TAC] THEN
  REWRITE_TAC[NORM_NEG] THEN MATCH_MP_TAC FAMILY_SUM_NORM_LE THEN
  X_GEN_TAC `t:A->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum t (\j:A. if j IN t0 then e / (b + &1) * norm((c:A->complex) j)
                 else norm(c j))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `j:A` THEN DISCH_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    SUBGOAL_THEN `(j:A) IN s /\ ~(j IN s0)` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(t:A->bool) SUBSET s DIFF s0` THEN
      REWRITE_TAC[SUBSET; IN_DIFF] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    COND_CASES_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_DIFF];
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[NORM_POS_LE]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_CASES] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= e /\ y <= e ==> x + y <= &2 * e`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUM_LMUL] THEN
    SUBGOAL_THEN `e = e / (b + &1) * (b + &1)`
     (fun th -> GEN_REWRITE_TAC RAND_CONV [th])
    THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_DIV_RMUL THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= b ==> x <= b + &1`) THEN
    USE_THEN "bd" MATCH_MP_TAC THEN ASM_SIMP_TAC[FINITE_RESTRICT] THEN
    MATCH_MP_TAC(SET_RULE
     `(t0:A->bool) SUBSET s ==> {j | j IN t /\ j IN t0} SUBSET s`) THEN
    ASM_REWRITE_TAC[];
    USE_THEN "cau" (MP_TAC o SPEC `{j:A | j IN t /\ ~(j IN t0)}`) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT] THEN
      MATCH_MP_TAC(SET_RULE
       `(t:A->bool) SUBSET s DIFF s0
        ==> {j | j IN t /\ ~(j IN t0)} SUBSET s /\
            DISJOINT t0 {j | j IN t /\ ~(j IN t0)}`) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[NORM_1; DROP_VSUM; o_DEF; LIFT_DROP] THEN
      MATCH_ACCEPT_TAC(REAL_ARITH `abs x < e ==> x <= e`)]]);;

(* ------------------------------------------------------------------------- *)
(* Separation of point masses by monomial moments. The points are the        *)
(* functions t j on a set q of coordinates, with values bounded by bd p in   *)
(* the coordinate p and "real up to a factor": cnj(t j p) = uu p * t j p.    *)
(* If all monomial moments, the sums of c j times a monomial in finitely     *)
(* many coordinates of t j, vanish, then no point carries mass. For a given  *)
(* point z and a finite set u of indices j with t j different from z on q,   *)
(* the product over finitely many coordinates p of the powers of             *)
(* 1 - norm(t j p - z p)^2 / (4 bd p^2), which is a polynomial in the        *)
(* coordinates of t j on the points in question, is a peak function.         *)
(* ------------------------------------------------------------------------- *)

let MONOMIAL_MOMENTS_POINT_MASS = prove
 (`!s (c:A->complex) (q:B->bool) (t:A->B->complex) bd uu.
        (!j p. j IN s /\ p IN q ==> norm(t j p) <= bd p) /\
        (!j p. j IN s /\ p IN q ==> cnj(t j p) = uu p * t j p) /\
        (!q0 w. FINITE q0 /\ q0 SUBSET q
                ==> ((\j. c j * cproduct q0 (\p. t j p pow (w p)))
                     family_sums Cx(&0)) s)
        ==> !z. (c family_sums Cx(&0))
                {j | j IN s /\ !p. p IN q ==> t j p = z p}`,
  let lemma_mon = prove
   (`!(q0:B->bool) (x:B->complex) w p.
        FINITE q0
        ==> x p * cproduct q0 (\i. x i pow (w i)) =
            cproduct (p INSERT q0)
              (\i. x i pow (if i = p then (if p IN q0 then w p else 0) + 1
                            else w i))`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CPRODUCT_CLAUSES] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN
       `cproduct q0
         (\i:B. (x:B->complex) i pow (if i = p then w p + 1 else w i)) =
        cproduct q0 (\i. (if i = p then x p else Cx(&1)) * x i pow (w i))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `i:B` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN COND_CASES_TAC THEN
        ASM_REWRITE_TAC[COMPLEX_POW_ADD; COMPLEX_POW_1; COMPLEX_MUL_LID;
                        COMPLEX_MUL_AC];
        ASM_SIMP_TAC[CPRODUCT_MUL; CPRODUCT_DELTA]];
      REWRITE_TAC[ADD_CLAUSES; COMPLEX_POW_1] THEN AP_TERM_TAC THEN
      MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `i:B` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[]]) in
  let lemma_alg = prove
   (`!(V:(A->complex)->bool) (t:A->B->complex) q.
        (!h h'. V h /\ V h' ==> V (\j. h j + h' j)) /\
        (!h a. V h ==> V (\j. a * h j)) /\
        (!h p. V h /\ p IN q ==> V (\j. h j * t j p))
        ==> !a b m q1.
              FINITE q1
              ==> q1 SUBSET q
                  ==> !h. V h
                          ==> V (\j. h j *
                                     cproduct q1
                                      (\p. (Cx(&1) -
                                            a p * (t j p - b p) pow 2)
                                           pow m))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "add")
     (CONJUNCTS_THEN2 (LABEL_TAC "smul") (LABEL_TAC "mul"))) THEN
    SUBGOAL_THEN
     `!h p a b. (V:(A->complex)->bool) h /\ (p:B) IN q
                ==> V (\j. h j * (Cx(&1) - a * (t j p - b) pow 2))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `(\j:A. h j * (Cx(&1) - a * ((t:A->B->complex) j p - b) pow 2)) =
        (\j. ((Cx(&1) - a * b pow 2) * h j +
              (Cx(&2) * a * b) * (h j * t j p)) +
             --a * ((h j * t j p) * t j p))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
        ALL_TAC] THEN
      USE_THEN "add" MATCH_MP_TAC THEN CONJ_TAC THENL
       [USE_THEN "add" MATCH_MP_TAC THEN CONJ_TAC THENL
         [USE_THEN "smul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          USE_THEN "smul" MATCH_MP_TAC THEN
          USE_THEN "mul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        USE_THEN "smul" MATCH_MP_TAC THEN
        USE_THEN "mul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "mul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!m h p a b. (V:(A->complex)->bool) h /\ (p:B) IN q
                  ==> V (\j. h j *
                             (Cx(&1) - a * (t j p - b) pow 2) pow m)`
    ASSUME_TAC THENL
     [INDUCT_TAC THEN REPEAT STRIP_TAC THENL
       [ASM_REWRITE_TAC[complex_pow; COMPLEX_MUL_RID; ETA_AX];
        REWRITE_TAC[complex_pow; COMPLEX_MUL_ASSOC] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:B->complex`; `b:B->complex`; `m:num`] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[CPRODUCT_CLAUSES; COMPLEX_MUL_RID; ETA_AX; EMPTY_SUBSET];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`p:B`; `q1:B->bool`] THEN
    REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN STRIP_TAC THEN
    X_GEN_TAC `h:A->complex` THEN DISCH_TAC THEN
    SIMP_TAC[CPRODUCT_CLAUSES; ASSUME `FINITE(q1:B->bool)`;
             ASSUME `~((p:B) IN q1)`; COMPLEX_MUL_ASSOC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) in
  let lemma_van = prove
   (`!s (c:A->complex) (q:B->bool) (t:A->B->complex).
        (!q0 w. FINITE q0 /\ q0 SUBSET q
                ==> ((\j. c j * cproduct q0 (\p. t j p pow (w p)))
                     family_sums Cx(&0)) s)
        ==> !a b m q1.
              FINITE q1 /\ q1 SUBSET q
              ==> ((\j. c j *
                        cproduct q1
                         (\p. (Cx(&1) - a p * (t j p - b p) pow 2) pow m))
                   family_sums Cx(&0)) s`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\h:A->complex.
          !q0 (w:B->num).
             FINITE q0 /\ q0 SUBSET q
             ==> ((\j. ((c:A->complex) j * h j) *
                       cproduct q0 (\p. (t:A->B->complex) j p pow (w p)))
                  family_sums Cx(&0)) s`;
      `t:A->B->complex`; `q:B->bool`] lemma_alg) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MAP_EVERY X_GEN_TAC [`h:A->complex`; `h':A->complex`] THEN
        DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "h1") (LABEL_TAC "h2")) THEN
        MAP_EVERY X_GEN_TAC [`q0:B->bool`; `w:B->num`] THEN STRIP_TAC THEN
        REMOVE_THEN "h2" (MP_TAC o SPECL [`q0:B->bool`; `w:B->num`]) THEN
        REMOVE_THEN "h1" (MP_TAC o SPECL [`q0:B->bool`; `w:B->num`]) THEN
        ASM_REWRITE_TAC[IMP_IMP] THEN
        DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_ADD) THEN
        REWRITE_TAC[COMPLEX_ADD_LID; COMPLEX_ADD_LDISTRIB;
                    COMPLEX_ADD_RDISTRIB];
        MAP_EVERY X_GEN_TAC [`h:A->complex`; `a0:complex`] THEN
        DISCH_THEN(LABEL_TAC "h1") THEN
        MAP_EVERY X_GEN_TAC [`q0:B->bool`; `w:B->num`] THEN STRIP_TAC THEN
        REMOVE_THEN "h1" (MP_TAC o SPECL [`q0:B->bool`; `w:B->num`]) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPEC `a0:complex` o
          MATCH_MP FAMILY_SUMS_COMPLEX_LMUL) THEN
        REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_MUL_AC];
        MAP_EVERY X_GEN_TAC [`h:A->complex`; `p:B`] THEN
        DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "h1") ASSUME_TAC) THEN
        MAP_EVERY X_GEN_TAC [`q0:B->bool`; `w:B->num`] THEN STRIP_TAC THEN
        REMOVE_THEN "h1" (MP_TAC o SPECL
         [`(p:B) INSERT q0`;
          `\i:B. if i = p then (if p IN q0 then (w:B->num) p else 0) + 1
                 else w i`]) THEN
        ASM_REWRITE_TAC[FINITE_INSERT; INSERT_SUBSET] THEN
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN
        AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:A` THEN
        REWRITE_TAC[] THEN
        MP_TAC(ISPECL
         [`q0:B->bool`; `(t:A->B->complex) j`; `w:B->num`; `p:B`]
         lemma_mon) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        REWRITE_TAC[COMPLEX_MUL_AC]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`a:B->complex`; `b:B->complex`; `m:num`; `q1:B->bool`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `(\j. Cx(&1)):A->complex`) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_LID] THEN
    DISCH_THEN(MP_TAC o SPECL [`{}:B->bool`; `(\p. 0):B->num`]) THEN
    REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; CPRODUCT_CLAUSES;
                COMPLEX_MUL_RID]) in
  let lemma_bump = prove
   (`!x y v b.
        cnj x = v * x /\ cnj y = v * y /\ norm x <= b /\ norm y <= b /\
        &0 < b
        ==> norm(Cx(&1) - v / Cx(&4 * b pow 2) * (x - y) pow 2) <= &1 /\
            (~(x = y)
             ==> norm(Cx(&1) - v / Cx(&4 * b pow 2) * (x - y) pow 2) < &1)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `v * (x - y) pow 2 = Cx(norm(x - y)) pow 2`
     (LABEL_TAC "sq") THENL
     [REWRITE_TAC[GSYM(CONJUNCT2(SPEC_ALL COMPLEX_MUL_CNJ)); CNJ_SUB] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `Cx(&1) - v / Cx(&4 * b pow 2) * (x - y) pow 2 =
      Cx(&1 - norm(x - y) pow 2 / (&4 * b pow 2))`
    SUBST1_TAC THENL
     [REWRITE_TAC[CX_SUB; CX_DIV; CX_POW] THEN
      REMOVE_THEN "sq" (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[complex_div; COMPLEX_MUL_AC];
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_NORM_CX] THEN
    SUBGOAL_THEN `&0 < &4 * b pow 2` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[REAL_POW_LT] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `norm(x - y:complex) pow 2 <= &4 * b pow 2`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `&4 * b pow 2 = (&2 * b) pow 2` SUBST1_TAC THENL
       [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[NORM_POS_LE] THEN
      MATCH_MP_TAC(NORM_ARITH
       `norm(x:complex) <= b /\ norm(y:complex) <= b
        ==> norm(x - y) <= &2 * b`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `norm(x - y:complex) pow 2 / (&4 * b pow 2) <= &1`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH
       `&0 <= d /\ d <= &1 ==> abs(&1 - d) <= &1`) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_DIV THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_POW_LE; NORM_POS_LE];
      DISCH_TAC THEN
      MATCH_MP_TAC(REAL_ARITH
       `&0 < d /\ d <= &1 ==> abs(&1 - d) < &1`) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_DIV THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LT THEN
      ASM_REWRITE_TAC[NORM_POS_LT; VECTOR_SUB_EQ]]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bd")
   (CONJUNCTS_THEN2 (LABEL_TAC "cnj") (LABEL_TAC "mom"))) THEN
  X_GEN_TAC `z:B->complex` THEN
  SUBGOAL_THEN `family_summable s (c:A->complex)` ASSUME_TAC THENL
   [USE_THEN "mom" (MP_TAC o SPECL [`{}:B->bool`; `(\p. 0):B->num`]) THEN
    REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; CPRODUCT_CLAUSES;
                COMPLEX_MUL_RID; ETA_AX] THEN
    REWRITE_TAC[family_summable] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `s0 = {j:A | j IN s /\ !p:B. p IN q ==> t j p = (z:B->complex) p}` THEN
  SUBGOAL_THEN `(s0:A->bool) SUBSET s` ASSUME_TAC THENL
   [EXPAND_TAC "s0" THEN REWRITE_TAC[SUBSET_RESTRICT]; ALL_TAC] THEN
  SUBGOAL_THEN `family_sum s0 (c:A->complex) = Cx(&0)` MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM] THEN
    MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN EXISTS_TAC `s:A->bool` THEN
    ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `s0:A->bool = {}` THENL
   [ASM_REWRITE_TAC[FAMILY_SUM_TRIVIAL; COMPLEX_VEC_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  DISCH_THEN(X_CHOOSE_TAC `j0:A`) THEN
  SUBGOAL_THEN
   `(j0:A) IN s /\ !p:B. p IN q ==> (t:A->B->complex) j0 p = z p`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(j0:A) IN s0` THEN EXPAND_TAC "s0" THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p:B. p IN q
          ==> norm((z:B->complex) p) <= bd p /\ cnj(z p) = uu p * z p`
   (LABEL_TAC "zz") THENL
   [X_GEN_TAC `p:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(z:B->complex) p = (t:A->B->complex) j0 p`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "bd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "cnj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC FAMILY_SUM_PEAK_FUNCTIONS THEN EXISTS_TAC `s:A->bool` THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`u:A->bool`; `e:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j:A. j IN u ==> ?p:B. p IN q /\ ~(t j p = (z:B->complex) p)`
  MP_TAC THENL
   [X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(j:A) IN s /\ ~(j IN s0)` MP_TAC THENL
     [MATCH_MP_TAC(SET_RULE
       `(u:A->bool) SUBSET s /\ DISJOINT u s0 /\ j IN u
        ==> j IN s /\ ~(j IN s0)`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "s0" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `pp:A->B` (LABEL_TAC "pp")) THEN
  SUBGOAL_THEN `!j:A. j IN u ==> j IN s` (LABEL_TAC "us") THENL
   [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p:B. p IN IMAGE (pp:A->B) u ==> p IN q /\ &0 < bd p`
   (LABEL_TAC "pos") THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    REMOVE_THEN "pp" (MP_TAC o SPEC `j:A`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(NORM_ARITH
     `!x y:complex. ~(x = y) /\ norm x <= b /\ norm y <= b ==> &0 < b`) THEN
    MAP_EVERY EXISTS_TAC
     [`(t:A->B->complex) j (pp j)`; `(z:B->complex) ((pp:A->B) j)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "bd" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(IMAGE (pp:A->B) u) /\ IMAGE pp u SUBSET q`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE] THEN REWRITE_TAC[SUBSET] THEN
    X_GEN_TAC `p:B` THEN DISCH_TAC THEN
    REMOVE_THEN "pos" (MP_TAC o SPEC `p:B`) THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `hh = \(j:A) (p:B).
           Cx(&1) - uu p / Cx(&4 * bd p pow 2) *
                    ((t:A->B->complex) j p - z p) pow 2` THEN
  SUBGOAL_THEN
   `!j p. j IN s /\ p IN IMAGE (pp:A->B) u
          ==> norm((hh:A->B->complex) j p) <= &1 /\
              (~((t:A->B->complex) j p = z p) ==> norm(hh j p) < &1)`
   (LABEL_TAC "hh") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN EXPAND_TAC "hh" THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC lemma_bump THEN
    REMOVE_THEN "pos" (MP_TAC o SPEC `p:B`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    REMOVE_THEN "zz" (MP_TAC o SPEC `p:B`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "cnj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "bd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j:A. j IN u ==> ?n. norm((hh:A->B->complex) j (pp j)) pow n < e`
  MP_TAC THENL
   [X_GEN_TAC `j:A` THEN DISCH_TAC THEN MATCH_MP_TAC REAL_ARCH_POW_INV THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "pp" (MP_TAC o SPEC `j:A`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    REMOVE_THEN "hh" (MP_TAC o SPECL [`j:A`; `(pp:A->B) j`]) THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `nn:A->num` (LABEL_TAC "nn")) THEN
  MP_TAC(ISPEC `IMAGE (nn:A->num) u` num_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (LABEL_TAC "m")) THEN
  EXISTS_TAC
   `\j:A. cproduct (IMAGE (pp:A->B) u)
                   (\p. (hh:A->B->complex) j p pow m)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [EXPAND_TAC "hh" THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`s:A->bool`; `c:A->complex`; `q:B->bool`; `t:A->B->complex`]
     lemma_van) THEN
    ANTS_TAC THENL [USE_THEN "mom" ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`\p:B. (uu:B->complex) p / Cx(&4 * bd p pow 2)`; `z:B->complex`;
      `m:num`; `IMAGE (pp:A->B) u`]) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC CPRODUCT_EQ_1 THEN X_GEN_TAC `p:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(t:A->B->complex) j p = z p` ASSUME_TAC THENL
     [UNDISCH_TAC `(j:A) IN s0` THEN EXPAND_TAC "s0" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      REMOVE_THEN "pos" (MP_TAC o SPEC `p:B`) THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "hh" THEN REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_POW_ZERO; ARITH;
                    COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO; COMPLEX_POW_ONE];
    X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[NORM_CPRODUCT] THEN MATCH_MP_TAC PRODUCT_LE_1 THEN
    ASM_REWRITE_TAC[NORM_POS_LE; COMPLEX_NORM_POW] THEN
    X_GEN_TAC `p:B` THEN DISCH_TAC THEN
    SIMP_TAC[REAL_POW_LE; NORM_POS_LE] THEN
    MATCH_MP_TAC REAL_POW_1_LE THEN REWRITE_TAC[NORM_POS_LE] THEN
    REMOVE_THEN "hh" (MP_TAC o SPECL [`j:A`; `p:B`]) THEN ASM_SIMP_TAC[];
    X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(j:A) IN s` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[NORM_CPRODUCT] THEN
    MP_TAC(ISPECL
     [`\p:B. norm((hh:A->B->complex) j p pow m)`; `IMAGE (pp:A->B) u`;
      `(pp:A->B) j`] PRODUCT_DELETE) THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[COMPLEX_NORM_POW] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `norm((hh:A->B->complex) j (pp j)) pow m * &1` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN
      SIMP_TAC[REAL_POW_LE; NORM_POS_LE] THEN
      MATCH_MP_TAC PRODUCT_LE_1 THEN
      ASM_REWRITE_TAC[FINITE_DELETE; IN_DELETE] THEN
      X_GEN_TAC `p:B` THEN STRIP_TAC THEN
      SIMP_TAC[REAL_POW_LE; NORM_POS_LE] THEN
      MATCH_MP_TAC REAL_POW_1_LE THEN REWRITE_TAC[NORM_POS_LE] THEN
      REMOVE_THEN "hh" (MP_TAC o SPECL [`j:A`; `p:B`]) THEN ASM_SIMP_TAC[];
      REWRITE_TAC[REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `norm((hh:A->B->complex) j (pp j)) pow (nn j)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_MONO_INV THEN
        ASM_SIMP_TAC[NORM_POS_LE] THEN
        REMOVE_THEN "hh" (MP_TAC o SPECL [`j:A`; `(pp:A->B) j`]) THEN
        ASM_SIMP_TAC[FUN_IN_IMAGE];
        MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_SIMP_TAC[]]]]);;

(* ------------------------------------------------------------------------- *)
(* The same for an absolutely convergent series of masses.                   *)
(* ------------------------------------------------------------------------- *)

let MONOMIAL_MOMENTS_POINT_MASS_SERIES = prove
 (`!k (c:num->complex) (q:B->bool) (t:num->B->complex) bd uu.
        summable k (\j. lift(norm(c j))) /\
        (!j p. j IN k /\ p IN q ==> norm(t j p) <= bd p) /\
        (!j p. j IN k /\ p IN q ==> cnj(t j p) = uu p * t j p) /\
        (!q0 w. FINITE q0 /\ q0 SUBSET q
                ==> ((\j. c j * cproduct q0 (\p. t j p pow (w p)))
                     sums Cx(&0)) k)
        ==> !z. (c sums Cx(&0))
                {j | j IN k /\ !p. p IN q ==> t j p = z p}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:num->bool`; `c:num->complex`; `q:B->bool`; `t:num->B->complex`;
    `bd:B->real`; `uu:B->complex`] MONOMIAL_MOMENTS_POINT_MASS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`q0:B->bool`; `w:B->num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `family_summable k
       (\j. (c:num->complex) j * cproduct q0 (\p:B. t j p pow (w p)))`
    MP_TAC THENL
     [MATCH_MP_TAC FAMILY_SUMMABLE_COMPLEX_MUL_BOUNDED THEN
      EXISTS_TAC `product q0 (\p:B. (bd:B->real) p pow (w p))` THEN
      ASM_REWRITE_TAC[FAMILY_SUMMABLE_SERIES] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[NORM_CPRODUCT] THEN
      MATCH_MP_TAC PRODUCT_LE THEN ASM_REWRITE_TAC[COMPLEX_NORM_POW] THEN
      X_GEN_TAC `p:B` THEN DISCH_TAC THEN
      SIMP_TAC[REAL_POW_LE; NORM_POS_LE] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[NORM_POS_LE] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(p:B) IN q0` THEN SPEC_TAC(`p:B`,`p:B`) THEN
      ASM_REWRITE_TAC[GSYM SUBSET];
      ALL_TAC] THEN
    REWRITE_TAC[FAMILY_SUMMABLE_SERIES] THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[MATCH_MP FAMILY_SUMS_SERIES_EQ th]) THEN
    ASM_SIMP_TAC[];
    DISCH_TAC THEN X_GEN_TAC `z:B->complex` THEN
    MATCH_MP_TAC FAMILY_SUMS_SERIES THEN ASM_REWRITE_TAC[]]);;
