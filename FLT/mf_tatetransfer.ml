(* ========================================================================= *)
(* The transfer from complex q-series to integer power series.               *)
(*                                                                           *)
(*   tmonos, tmonev, tevterm, tevals, tsupp, tevable and teval: a series     *)
(*   p : (num->num)->int in the variables 0, ..., k-1 is evaluated at        *)
(*   x : num->complex by the absolute sum of p(m) x^m over the monomials.    *)
(*                                                                           *)
(*   TEVALS_MUL, TEVALS_ADD, TEVALS_NEG, TEVALS_SUB, TEVALS_CONST,           *)
(*   TEVALS_VAR and the TEVAL_RING_* rules: evaluation respects the          *)
(*   operations of powser_ring integer_ring s.                               *)
(*                                                                           *)
(*   TEVALS_UNIQUE and TEVAL_IDENTITY: a series supported in the first k     *)
(*   variables whose value is 0 at every point of the punctured polydisc     *)
(*   0 < |x_j| < 1 with pairwise distinct coordinates is 0.                  *)
(*                                                                           *)
(*   TEVALS_FAMILY, TEVALS_LAMBERT2, LAMBERT_USUM_SUMS and                   *)
(*   LAMBERT_FIBRE_ISUM: Lambert families in u, t with q = u t, their values *)
(*   and their coefficients as sums over divisors.                           *)
(*                                                                           *)
(*   TEVALS_PUSHFORWARD, TEVALS_SWAP2, TEVALS_POINT_U3, TEVALS_POINT_V3 and  *)
(*   TEVALS_POINT_UV3: monomial substitutions (the swap u <-> t, and the     *)
(*   points u, v and u v in three variables with q = u v s).                 *)
(*                                                                           *)
(* Proofs. The product: the double family over pairs of monomials is         *)
(* absolutely summable and regroups over the fibres of monomial_mul.         *)
(* Uniqueness by induction on k: the slices in the last variable give a      *)
(* power series in x_k whose coefficients are the values of the slices; it   *)
(* vanishes on a punctured disc (POWER_SERIES_LIMIT_POINT_OF_ZEROS), so the  *)
(* values of the slices vanish on the smaller polydisc. Families regroup     *)
(* over their finite fibres (FAMILY_SUMS_PARTITION).                         *)
(* ========================================================================= *)
(* Pruned for this repository: 85 of the 92 theorems of this file are kept.  *)

needs "FLT/mf_tatecurve.ml";;
needs "Library/ringtheory.ml";;
needs "Library/isum.ml";;
let mf_tatetransfer_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Absolutely summable families: products over a cross product, sums over    *)
(* finite fibres, pointwise equality, singleton support, linear rules;       *)
(* integer and natural sums as complex sums.                                 *)
(* ------------------------------------------------------------------------- *)

let USUMMABLE_MUL_CROSS = prove
 (`!s t (f:A->complex) (g:B->complex).
        family_summable s f /\ family_summable t g
        ==> family_summable (s CROSS t) (\x. f(FST x) * g(SND x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `B:real`)
    (X_CHOOSE_TAC `C:real`)) THEN
  SUBGOAL_THEN `&0 <= C` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `{}:B->bool`) THEN
    REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; SUM_CLAUSES];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM FAMILY_SUMMABLE_BOUNDED] THEN
  MATCH_MP_TAC FAMILY_SUMMABLE_PRODUCT THEN
  MAP_EVERY EXISTS_TAC [`\i:A. norm((f:A->complex) i) * C`; `B * C:real`] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; SUM_LMUL; SUM_RMUL] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[NORM_POS_LE];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[]]);;

let USUM_MUL_CROSS = prove
 (`!s t (f:A->complex) (g:B->complex).
        family_summable s f /\ family_summable t g
        ==> family_sum (s CROSS t) (\x. f(FST x) * g(SND x)) =
            family_sum s f * family_sum t g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:A->bool`; `t:B->bool`;
                 `\x:A#B. (f:A->complex)(FST x) * (g:B->complex)(SND x)`]
    FAMILY_SUMS_FST) THEN
  ASM_SIMP_TAC[USUMMABLE_MUL_CROSS] THEN
  SUBGOAL_THEN
   `!i:A. family_sum t (\j:B. (f:A->complex) i * (g:B->complex) j) =
          f i * family_sum t g`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL THEN ASM_SIMP_TAC[USUMS_USUM];
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC FAMILY_SUMS_UNIQUE THEN
  EXISTS_TAC `s:A->bool` THEN
  EXISTS_TAC `\i:A. (f:A->complex) i * family_sum t (g:B->complex)` THEN
  ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
  MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL THEN ASM_SIMP_TAC[USUMS_USUM]);;

let USUMMABLE_FIBRE_SUMS = prove
 (`!p:A->B s k f:A->complex.
        family_summable s f /\ (!x. x IN s ==> p x IN k) /\
        (!i. i IN k ==> FINITE {x | x IN s /\ p x = i})
        ==> family_summable k (\i. vsum {x | x IN s /\ p x = i} f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `B:real`) STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `B:real` THEN X_GEN_TAC `J:B->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE {x | x IN s /\ (p:A->B) x IN J}` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `{x | x IN s /\ (p:A->B) x IN J} =
      UNIONS (IMAGE (\i. {x | x IN s /\ p x = i}) J)`
    SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[FINITE_UNIONS] THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `i:B` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `(J:B->bool) SUBSET k` THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum J (\i. sum {x | x IN s /\ (p:A->B) x = i}
                             (\x. norm((f:A->complex) x)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:B` THEN DISCH_TAC THEN MATCH_MP_TAC VSUM_NORM THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `(J:B->bool) SUBSET k` THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum J (\i. sum {x | x IN s /\ (p:A->B) x = i}
                   (\x. norm((f:A->complex) x))) =
    sum {x | x IN s /\ p x IN J} (\x. norm(f x))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`p:A->B`; `\x. norm((f:A->complex) x)`;
                   `{x | x IN s /\ (p:A->B) x IN J}`; `J:B->bool`]
      SUM_GROUP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN SET_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `i:B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM SET_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN SET_TAC[]]);;

let USUMMABLE_EQ_ON = prove
 (`!s f g:A->complex.
        family_summable s f /\ (!x. x IN s ==> f x = g x)
            ==> family_summable s g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `B:real`) ASSUME_TAC) THEN
  EXISTS_TAC `B:real` THEN X_GEN_TAC `t:A->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum t (\x. norm((f:A->complex) x))` THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN
  MATCH_MP_TAC SUM_EQ THEN ASM_MESON_TAC[SUBSET]);;

let USUMMABLE_USUM_SING_SUPPORT = prove
 (`!s a f:A->complex.
        a IN s /\ (!x. x IN s /\ ~(x = a) ==> f x = Cx(&0))
        ==> family_summable s f /\ family_sum s f = f a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `{a:A} SUBSET s /\
                (!x. x IN s /\ ~(x IN {a}) ==> (f:A->complex) x = vec 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SING_SUBSET; IN_SING; COMPLEX_VEC_0] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`s:A->bool`; `{a:A}`; `f:A->complex`]
      FAMILY_SUMMABLE_SUPERSET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC FAMILY_SUMMABLE_FINITE THEN REWRITE_TAC[FINITE_SING];
    MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    MP_TAC(ISPECL [`s:A->bool`; `{a:A}`; `f:A->complex`; `(f:A->complex) a`]
      FAMILY_SUMS_SUPERSET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`{a:A}`; `f:A->complex`] FAMILY_SUMS_FINITE) THEN
    REWRITE_TAC[FINITE_SING; VSUM_SING]]);;

let USUM_EQ_POINTWISE = prove
 (`!s f g:A->real^N. (!x. x IN s ==> f x = g x) ==> family_sum s f =
  family_sum s g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[family_sum] THEN AP_TERM_TAC THEN
  ABS_TAC THEN
  EQ_TAC THEN MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
  ASM_MESON_TAC[]);;

let USUM_COMPLEX_RMUL_USUMMABLE = prove
 (`!s f:A->complex c. family_summable s f ==> family_sum s (\x. f x * c) =
  family_sum s f * c`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
  MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL THEN ASM_SIMP_TAC[USUMS_USUM]);;

let USUMMABLE_SUB = prove
 (`!s f g:A->real^N.
        family_summable s f /\ family_summable s g
            ==> family_summable s (\x. f x - g x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `family_summable s (\x. (f:A->real^N) x + --(g x))` MP_TAC THENL
   [MATCH_MP_TAC USUMMABLE_ADD THEN ASM_REWRITE_TAC[ETA_AX] THEN
    UNDISCH_TAC `family_summable s (g:A->real^N)` THEN
    REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED; NORM_NEG];
    REWRITE_TAC[VECTOR_ARITH `x + --y:real^N = x - y`]]);;

let CX_REAL_OF_INT_ISUM = prove
 (`!f:A->int s. Cx(real_of_int(isum s f)) = vsum s (\x. Cx(real_of_int(f x)))`,
  REWRITE_TAC[int_isum; VSUM_CX]);;

let CX_REAL_OF_NUM_NSUM = prove
 (`!f:A->num s. FINITE s ==> Cx(&(nsum s f)) = vsum s (\x. Cx(&(f x)))`,
  SIMP_TAC[REAL_OF_NUM_SUM; VSUM_CX]);;

let RING_SUM_INTEGER_RING = prove
 (`!s f:A->int. ring_sum integer_ring s f = isum s f`,
  (* Library/ringtheory.ml *)
  ACCEPT_TAC INTEGER_RING_SUM);;

(* ------------------------------------------------------------------------- *)
(* Evaluation of integer power series in the variables 0, ..., k-1 at a      *)
(* complex point x: the absolute sum over the monomials of p(m) x^m.         *)
(* Evaluation is multiplicative (the Cauchy product regrouped over the       *)
(* fibres of monomial_mul).                                                  *)
(* ------------------------------------------------------------------------- *)

let tmonos = new_definition
 `tmonos k = {m:num->num | !j. k <= j ==> m j = 0}`;;

let tmonev = new_definition
 `tmonev k (x:num->complex) (m:num->num) =
    cproduct {j | j < k} (\j. x j pow m j)`;;

let tevterm = new_definition
 `tevterm k (p:(num->num)->int) (x:num->complex) m =
    Cx(real_of_int(p m)) * tmonev k x m`;;

let tevals = new_definition
 `tevals k (p:(num->num)->int) (x:num->complex) l <=>
    family_summable (tmonos k) (tevterm k p x) /\
    family_sum (tmonos k) (tevterm k p x) = l`;;

let tsupp = new_definition
 `tsupp k (p:(num->num)->int) <=> !m. ~(p m = &0) ==> m IN tmonos k`;;

let TMONEV_MUL = prove
 (`!k x m1 m2.
        tmonev k x (monomial_mul m1 m2) = tmonev k x m1 * tmonev k x m2`,
  REWRITE_TAC[tmonev; monomial_mul] THEN
  SIMP_TAC[GSYM CPRODUCT_MUL; FINITE_NUMSEG_LT; COMPLEX_POW_ADD]);;

let MONOMIAL_MUL_TMONOS = prove
 (`!k m1 m2. monomial_mul m1 m2 IN tmonos k <=>
             m1 IN tmonos k /\ m2 IN tmonos k`,
  REWRITE_TAC[tmonos; monomial_mul; IN_ELIM_THM; ADD_EQ_0] THEN
  MESON_TAC[]);;

let FINITE_MONOMIAL_PAIRS_TMONOS = prove
 (`!k m. m IN tmonos k ==> FINITE {(m1,m2) | monomial_mul m1 m2 = m}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MONOMIAL_FINITE_DIVISORPAIRS] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{j:num | j < k}` THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; monomial_vars; SUBSET; IN_ELIM_THM] THEN
  UNDISCH_TAC `(m:num->num) IN tmonos k` THEN
  REWRITE_TAC[tmonos; IN_ELIM_THM] THEN MESON_TAC[NOT_LE]);;

let TEVALS_MUL = prove
 (`!k p q x a b.
        tevals k p x a /\ tevals k q x b
        ==> tevals k (poly_mul integer_ring p q) x (a * b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tevals] THEN STRIP_TAC THEN
  ABBREV_TAC
   `h = \y:(num->num)#(num->num).
          tevterm k p x (FST y) * tevterm k q x (SND y)` THEN
  SUBGOAL_THEN
   `family_summable (tmonos k CROSS tmonos k)
              (h:(num->num)#(num->num)->complex) /\
    family_sum (tmonos k CROSS tmonos k) h = a * b`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN CONJ_TAC THENL
     [MATCH_MP_TAC USUMMABLE_MUL_CROSS THEN ASM_REWRITE_TAC[ETA_AX];
      MP_TAC(ISPECL [`tmonos k`; `tmonos k`; `tevterm k p x`;
                     `tevterm k q x`] USUM_MUL_CROSS) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. m IN tmonos k
        ==> {y | y IN tmonos k CROSS tmonos k /\
                 monomial_mul (FST y) (SND y) = m} =
            {(m1,m2) | monomial_mul m1 m2 = m}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_CROSS;
                IN_ELIM_THM] THEN
    ASM_SMT_TAC[MONOMIAL_MUL_TMONOS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. m IN tmonos k
        ==> vsum {y | y IN tmonos k CROSS tmonos k /\
                      monomial_mul (FST y) (SND y) = m} h =
            tevterm k (poly_mul integer_ring p q) x m`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `FINITE {(m1,m2) | monomial_mul m1 m2 = (m:num->num)}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_MONOMIAL_PAIRS_TMONOS THEN
      EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[tevterm; poly_mul; RING_SUM_INTEGER_RING; INTEGER_RING] THEN
    ASM_SIMP_TAC[CX_REAL_OF_INT_ISUM; GSYM VSUM_COMPLEX_RMUL] THEN
    MATCH_MP_TAC VSUM_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`m1:num->num`; `m2:num->num`] THEN DISCH_TAC THEN
    EXPAND_TAC "h" THEN REWRITE_TAC[tevterm] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[TMONEV_MUL] THEN
    REWRITE_TAC[int_mul_th; CX_MUL] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\y:(num->num)#(num->num). monomial_mul (FST y) (SND y)`;
                 `tmonos k CROSS tmonos k`; `tmonos k`;
                 `h:(num->num)#(num->num)->complex`] FAMILY_SUMS_PARTITION)
                 THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; MONOMIAL_MUL_TMONOS];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `((tevterm k (poly_mul integer_ring p q) x) family_sums (a * b)) (tmonos k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FAMILY_SUMS_EQ THEN
    EXISTS_TAC
     `\m. family_sum {y | y IN tmonos k CROSS tmonos k /\
                    monomial_mul (FST y) (SND y) = m}
               (h:(num->num)#(num->num)->complex)` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:num->num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `FINITE {(m1,m2) | monomial_mul m1 m2 = (m:num->num)}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_MONOMIAL_PAIRS_TMONOS THEN
      EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[FAMILY_SUM_FINITE]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC USUMMABLE_EQ_ON THEN
  EXISTS_TAC
   `\m. vsum {y | y IN tmonos k CROSS tmonos k /\
                  monomial_mul (FST y) (SND y) = m}
             (h:(num->num)#(num->num)->complex)` THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC USUMMABLE_FIBRE_SUMS THEN
  ASM_SIMP_TAC[FORALL_PAIR_THM; IN_CROSS; MONOMIAL_MUL_TMONOS] THEN
  X_GEN_TAC `m:num->num` THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_MONOMIAL_PAIRS_TMONOS THEN
  EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Evaluation respects sums, negatives, differences, constants and           *)
(* variables, and the supports in the first k variables are closed under the *)
(* ring operations.                                                          *)
(* ------------------------------------------------------------------------- *)

let TEVALS_ADD = prove
 (`!k p q x a b.
        tevals k p x a /\ tevals k q x b
        ==> tevals k (poly_add integer_ring p q) x (a + b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tevals] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `tevterm k (poly_add integer_ring p q) x =
    (\m. tevterm k p x m + tevterm k q x m)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:num->num` THEN
    REWRITE_TAC[tevterm; poly_add; INTEGER_RING; int_add_th; CX_ADD] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC USUMMABLE_ADD THEN ASM_REWRITE_TAC[ETA_AX];
    MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN MATCH_MP_TAC FAMILY_SUMS_ADD THEN
    REWRITE_TAC[ETA_AX] THEN ASM_MESON_TAC[USUMS_USUM]]);;

let TEVALS_NEG = prove
 (`!k p x a.
        tevals k p x a ==> tevals k (poly_neg integer_ring p) x (--a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tevals] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `tevterm k (poly_neg integer_ring p) x = (\m. --(tevterm k p x m))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:num->num` THEN
    REWRITE_TAC[tevterm; poly_neg; INTEGER_RING; int_neg_th; CX_NEG] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `family_summable (tmonos k) (tevterm k p x)` THEN
    REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED; NORM_NEG];
    MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN MATCH_MP_TAC FAMILY_SUMS_NEG THEN
    REWRITE_TAC[ETA_AX] THEN ASM_MESON_TAC[USUMS_USUM]]);;

let TEVALS_SUB = prove
 (`!k p q x a b.
        tevals k p x a /\ tevals k q x b
        ==> tevals k (poly_sub integer_ring p q) x (a - b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[POLY_SUB; complex_sub] THEN
  MATCH_MP_TAC TEVALS_ADD THEN ASM_SIMP_TAC[TEVALS_NEG]);;

let TMONOS_MONOMIAL_1 = prove
 (`!k. monomial_1 IN tmonos k`,
  REWRITE_TAC[tmonos; monomial_1; IN_ELIM_THM]);;

let TMONEV_MONOMIAL_1 = prove
 (`!k x. tmonev k x monomial_1 = Cx(&1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tmonev; monomial_1; complex_pow] THEN
  MATCH_MP_TAC CPRODUCT_EQ_1 THEN REWRITE_TAC[]);;

let TMONOS_MONOMIAL_VAR = prove
 (`!k j. j < k ==> monomial_var j IN tmonos k`,
  REWRITE_TAC[tmonos; monomial_var; IN_ELIM_THM] THEN
  MESON_TAC[NOT_LE]);;

let TMONEV_MONOMIAL_VAR = prove
 (`!k j x. j < k ==> tmonev k x (monomial_var j) = x j`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tmonev; monomial_var] THEN
  SUBGOAL_THEN
   `(\i. (x:num->complex) i pow (if i = j then 1 else 0)) =
    (\i. if i = j then x i else neutral(( * ):complex->complex->complex))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; NEUTRAL_COMPLEX_MUL] THEN GEN_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_POW_1; complex_pow];
    ALL_TAC] THEN
  REWRITE_TAC[cproduct] THEN
  SIMP_TAC[ITERATE_DELTA; MONOIDAL_COMPLEX_MUL] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]);;

let TEVALS_CONST = prove
 (`!k c x. tevals k (poly_const integer_ring c) x (Cx(real_of_int c))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tevals] THEN
  MP_TAC(ISPECL [`tmonos k`; `monomial_1:num->num`;
                 `tevterm k (poly_const integer_ring c) x`]
    USUMMABLE_USUM_SING_SUPPORT) THEN
  REWRITE_TAC[TMONOS_MONOMIAL_1; tevterm; poly_const; INTEGER_RING;
              TMONEV_MONOMIAL_1; COMPLEX_MUL_RID] THEN
  SIMP_TAC[int_of_num_th; COMPLEX_MUL_LZERO]);;

let TEVALS_VAR = prove
 (`!k j x. j < k ==> tevals k (poly_var integer_ring j) x (x j)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tevals] THEN
  MP_TAC(ISPECL [`tmonos k`; `monomial_var j:num->num`;
                 `tevterm k (poly_var integer_ring j) x`]
    USUMMABLE_USUM_SING_SUPPORT) THEN
  ASM_SIMP_TAC[TMONOS_MONOMIAL_VAR; tevterm; poly_var; INTEGER_RING;
               TMONEV_MONOMIAL_VAR] THEN
  SIMP_TAC[int_of_num_th; COMPLEX_MUL_LZERO; COMPLEX_MUL_LID]);;

let TSUPP_ADD = prove
 (`!k p q. tsupp k p /\ tsupp k q ==> tsupp k (poly_add integer_ring p q)`,
  REWRITE_TAC[tsupp; poly_add; INTEGER_RING] THEN
  SMT_TAC[INT_ADD_LID]);;

let TSUPP_NEG = prove
 (`!k p. tsupp k p ==> tsupp k (poly_neg integer_ring p)`,
  REWRITE_TAC[tsupp; poly_neg; INTEGER_RING] THEN
  MESON_TAC[INT_NEG_0]);;

let TSUPP_SUB = prove
 (`!k p q. tsupp k p /\ tsupp k q ==> tsupp k (poly_sub integer_ring p q)`,
  SIMP_TAC[POLY_SUB; TSUPP_ADD; TSUPP_NEG]);;

let TSUPP_CONST = prove
 (`!k c. tsupp k (poly_const integer_ring c)`,
  REWRITE_TAC[tsupp; poly_const; INTEGER_RING] THEN
  MESON_TAC[TMONOS_MONOMIAL_1]);;

let TSUPP_VAR = prove
 (`!k j. j < k ==> tsupp k (poly_var integer_ring j)`,
  REWRITE_TAC[tsupp; poly_var; INTEGER_RING] THEN
  MESON_TAC[TMONOS_MONOMIAL_VAR]);;

let TSUPP_MUL = prove
 (`!k p q. tsupp k p /\ tsupp k q ==> tsupp k (poly_mul integer_ring p q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tsupp] THEN STRIP_TAC THEN
  X_GEN_TAC `m:num->num` THEN
  REWRITE_TAC[poly_mul; RING_SUM_INTEGER_RING; INTEGER_RING] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN DISCH_TAC THEN
  REWRITE_TAC[isum; GSYM NEUTRAL_INT_ADD] THEN
  MATCH_MP_TAC(MATCH_MP ITERATE_EQ_NEUTRAL MONOIDAL_INT_ADD) THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; NEUTRAL_INT_ADD] THEN
  MAP_EVERY X_GEN_TAC [`m1:num->num`; `m2:num->num`] THEN DISCH_TAC THEN
  REWRITE_TAC[INT_ENTIRE] THEN
  ASM_MESON_TAC[MONOMIAL_MUL_TMONOS]);;

(* ------------------------------------------------------------------------- *)
(* The value teval k p x of an evaluable series (tevable k p x), and rules   *)
(* for it, for the operations of powser_ring integer_ring s too, to be used  *)
(* as conditional rewrites.                                                  *)
(* ------------------------------------------------------------------------- *)

let tevable = new_definition
 `tevable k (p:(num->num)->int) (x:num->complex) <=>
    family_summable (tmonos k) (tevterm k p x)`;;

let teval = new_definition
 `teval k (p:(num->num)->int) (x:num->complex) =
    family_sum (tmonos k) (tevterm k p x)`;;

let TEVALS_EQ_TEVAL = prove
 (`!k p x l. tevals k p x l <=> tevable k p x /\ teval k p x = l`,
  REWRITE_TAC[tevals; tevable; teval]);;

let TEVALS_TEVAL = prove
 (`!k p x. tevable k p x ==> tevals k p x (teval k p x)`,
  SIMP_TAC[TEVALS_EQ_TEVAL]);;

let TEVAL_POLY_MUL = prove
 (`!k p q x.
        tevable k p x /\ tevable k q x
        ==> tevable k (poly_mul integer_ring p q) x /\
            teval k (poly_mul integer_ring p q) x = teval k p x * teval k q x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM TEVALS_EQ_TEVAL] THEN
  MATCH_MP_TAC TEVALS_MUL THEN ASM_SIMP_TAC[TEVALS_TEVAL]);;

let TEVAL_POLY_CONST = prove
 (`!k c x. tevable k (poly_const integer_ring c) x /\
           teval k (poly_const integer_ring c) x = Cx(real_of_int c)`,
  REWRITE_TAC[GSYM TEVALS_EQ_TEVAL; TEVALS_CONST]);;

let TEVAL_RING_MUL = prove
 (`!k s p q x.
        tevable k p x /\ tevable k q x
        ==> tevable k (ring_mul (powser_ring integer_ring s) p q) x /\
            teval k (ring_mul (powser_ring integer_ring s) p q) x =
            teval k p x * teval k q x`,
  REWRITE_TAC[POWSER_RING; TEVAL_POLY_MUL]);;

let TEVAL_RING_1 = prove
 (`!k s x. tevable k (ring_1 (powser_ring integer_ring s)) x /\
           teval k (ring_1 (powser_ring integer_ring s)) x = Cx(&1)`,
  REWRITE_TAC[POWSER_RING; poly_1; INTEGER_RING; TEVAL_POLY_CONST;
              int_of_num_th]);;

let TEVAL_RING_POW = prove
 (`!k s p x n.
        tevable k p x
        ==> tevable k (ring_pow (powser_ring integer_ring s) p n) x /\
            teval k (ring_pow (powser_ring integer_ring s) p n) x =
            teval k p x pow n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN
  ASM_SIMP_TAC[ring_pow; TEVAL_RING_1; TEVAL_RING_MUL; complex_pow]);;

let TSUPP_RING_ADD = prove
 (`!k s p q. tsupp k p /\ tsupp k q
             ==> tsupp k (ring_add (powser_ring integer_ring s) p q)`,
  REWRITE_TAC[POWSER_RING; TSUPP_ADD]);;

let TSUPP_RING_SUB = prove
 (`!k s p q. tsupp k p /\ tsupp k q
             ==> tsupp k (ring_sub (powser_ring integer_ring s) p q)`,
  SIMP_TAC[ring_sub; POWSER_RING; TSUPP_ADD; TSUPP_NEG]);;

let TSUPP_RING_MUL = prove
 (`!k s p q. tsupp k p /\ tsupp k q
             ==> tsupp k (ring_mul (powser_ring integer_ring s) p q)`,
  REWRITE_TAC[POWSER_RING; TSUPP_MUL]);;

let TSUPP_RING_1 = prove
 (`!k s. tsupp k (ring_1 (powser_ring integer_ring s))`,
  REWRITE_TAC[POWSER_RING; poly_1; TSUPP_CONST]);;

let TSUPP_RING_POW = prove
 (`!k s p n. tsupp k p
             ==> tsupp k (ring_pow (powser_ring integer_ring s) p n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[ring_pow; TSUPP_RING_1; TSUPP_RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Slices in the last variable: the monomials in k+1 variables with a given  *)
(* last exponent n are the shifts of the monomials in k variables, and the   *)
(* evaluation regroups into a power series in x_k whose coefficients are the *)
(* evaluations of the slices.                                                *)
(* ------------------------------------------------------------------------- *)

let TMONOS_0 = prove
 (`tmonos 0 = {monomial_1}`,
  REWRITE_TAC[EXTENSION; tmonos; IN_ELIM_THM; IN_SING; monomial_1; LE_0] THEN
  REWRITE_TAC[FUN_EQ_THM]);;

let TMONEV_SUC = prove
 (`!k x m. tmonev (SUC k) x m = tmonev k x m * x k pow m k`,
  REWRITE_TAC[tmonev; cproduct] THEN
  SIMP_TAC[ITERATE_CLAUSES_NUMSEG_LT; MONOIDAL_COMPLEX_MUL]);;

let TMONEV_EQ = prove
 (`!k x y m n. (!j. j < k ==> x j = y j /\ m j = n j)
               ==> tmonev k x m = tmonev k y n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tmonev] THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM]);;

let TMONOS_SUC_FIBRE = prove
 (`!k n. {m | m IN tmonos(SUC k) /\ m k = n} =
         IMAGE (\m j. if j = k then n else m j) (tmonos k)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; tmonos] THEN
  X_GEN_TAC `m:num->num` THEN EQ_TAC THENL
   [STRIP_TAC THEN EXISTS_TAC `\j. if j = k then 0 else (m:num->num) j` THEN
    REWRITE_TAC[FUN_EQ_THM] THEN CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    DISCH_THEN(X_CHOOSE_THEN `m':num->num`
      (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let TMONOS_SUC_INJ = prove
 (`!k n m1 m2. m1 IN tmonos k /\ m2 IN tmonos k /\
               (\j. if j = k then n else m1 j) =
               (\j. if j = k then n else m2 j)
               ==> m1 = m2`,
  REWRITE_TAC[tmonos; IN_ELIM_THM; FUN_EQ_THM] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:num`) THEN ASM_CASES_TAC `x:num = k` THEN
  ASM_SIMP_TAC[LE_REFL]);;

let TMONOS_RADIUS_EXISTS = prove
 (`!k x:num->complex.
        (!j. j < k ==> ~(x j = Cx(&0)))
        ==> ?r. &0 < r /\ r <= &1 /\ !j. j < k ==> r <= norm(x j)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[LT] THEN MESON_TAC[REAL_LT_01; REAL_LE_REFL];
    ALL_TAC] THEN
  GEN_TAC THEN REWRITE_TAC[LT] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:num->complex`) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min r (norm((x:num->complex) k))` THEN
  SUBGOAL_THEN `&0 < norm((x:num->complex) k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[COMPLEX_NORM_NZ]; ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC]);;

let TEVTERM_SLICE = prove
 (`!k p x w n m.
        m IN tmonos k
        ==> tevterm (SUC k) p (\j. if j = k then w else x j)
              (\j. if j = k then n else m j) =
            tevterm k (\m. if m IN tmonos k
                           then p (\j. if j = k then n else m j) else &0) x m *
            w pow n`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[tevterm; TMONEV_SUC] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN MATCH_MP_TAC TMONEV_EQ THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_MESON_TAC[LT_REFL]);;

let POWER_SERIES_PUNCTURED_ZERO = prove
 (`!c r. &0 < r /\
         (!w. ~(w = Cx(&0)) /\ norm w < r
              ==> ((\i. c i * w pow i) sums Cx(&0)) (:num))
         ==> !i. c i = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\w. if w = Cx(&0) then (c:num->complex) 0 else Cx(&0)`;
                 `c:num->complex`; `Cx(&0)`; `(:num)`; `r:real`;
                 `ball(Cx(&0),r) DELETE Cx(&0)`]
    POWER_SERIES_LIMIT_POINT_OF_ZEROS) THEN
  REWRITE_TAC[IN_UNIV; COMPLEX_SUB_RZERO] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[LIMPT_DELETE; LIMPT_BALL; CENTRE_IN_CBALL] THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; IN_DELETE] THEN
  X_GEN_TAC `w:complex` THEN REWRITE_TAC[GSYM COMPLEX_VEC_0; DIST_0] THEN
  REWRITE_TAC[COMPLEX_VEC_0] THEN DISCH_TAC THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`\i. (c:num->complex) i * Cx(&0) pow i`; `{0}`; `(:num)`]
    SERIES_FINITE_SUPPORT) THEN
  REWRITE_TAC[INTER_UNIV; FINITE_SING; IN_UNIV; IN_SING; VSUM_SING] THEN
  REWRITE_TAC[COMPLEX_POW_ZERO; complex_pow; COMPLEX_MUL_RID] THEN
  SIMP_TAC[COMPLEX_MUL_RZERO; COMPLEX_VEC_0]);;

let TEVALS_SLICE_USUMS = prove
 (`!k p x w.
        ~(w = Cx(&0)) /\
        family_summable (tmonos(SUC k))
                  (tevterm (SUC k) p (\j. if j = k then w else x j))
        ==> (!n. family_summable (tmonos k)
                   (tevterm k (\m. if m IN tmonos k
                                   then p (\j. if j = k then n else m j)
                                   else &0) x)) /\
            ((\n. family_sum (tmonos k)
                    (tevterm k (\m. if m IN tmonos k
                                    then p (\j. if j = k then n else m j)
                                    else &0) x) * w pow n)
             family_sums (family_sum (tmonos(SUC k))
                            (tevterm (SUC k) p
                             (\j. if j = k then w else x j))))
             (:num)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. family_summable (tmonos k)
          (\m. tevterm k (\m. if m IN tmonos k
                              then p (\j. if j = k then n else m j)
                              else &0) x m * w pow n) /\
        family_sum {m | m IN tmonos(SUC k) /\ m k = n}
             (tevterm (SUC k) p (\j. if j = k then w else x j)) =
        family_sum (tmonos k)
          (\m. tevterm k (\m. if m IN tmonos k
                              then p (\j. if j = k then n else m j)
                              else &0) x m * w pow n)`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL
     [`\m j. if j = k then n else (m:num->num) j`; `tmonos k`;
      `tevterm (SUC k) p (\j. if j = k then w else (x:num->complex) j)`]
      FAMILY_SUM_REINDEX) THEN
    MP_TAC(ISPECL
     [`\m j. if j = k then n else (m:num->num) j`; `tmonos k`;
      `tevterm (SUC k) p (\j. if j = k then w else (x:num->complex) j)`]
      FAMILY_SUMMABLE_REINDEX) THEN
    MATCH_MP_TAC(TAUT
     `p /\ (q1 /\ q2 ==> r) ==> (p ==> q1) ==> (p ==> q2) ==> r`) THEN
    CONJ_TAC THENL [REWRITE_TAC[] THEN MESON_TAC[TMONOS_SUC_INJ]; ALL_TAC] THEN
    REWRITE_TAC[GSYM TMONOS_SUC_FIBRE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    SUBGOAL_THEN
     `family_summable (tmonos k)
        (tevterm (SUC k) p (\j. if j = k then w else (x:num->complex) j) o
         (\m j. if j = k then n else m j))`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
      MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN
      EXISTS_TAC `tmonos(SUC k)` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!m. m IN tmonos k
          ==> (tevterm (SUC k) p
                 (\j. if j = k then w else (x:num->complex) j) o
               (\m j. if j = k then n else m j)) m =
              tevterm k (\m. if m IN tmonos k
                             then p (\j. if j = k then n else m j)
                             else &0) x m * w pow n`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[o_THM] THEN
      MATCH_MP_TAC TEVTERM_SLICE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC USUMMABLE_EQ_ON THEN
      EXISTS_TAC
       `tevterm (SUC k) p (\j. if j = k then w else (x:num->complex) j) o
        (\m j. if j = k then n else m j)` THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC USUM_EQ_POINTWISE THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. family_summable (tmonos k)
          (tevterm k (\m. if m IN tmonos k
                          then p (\j. if j = k then n else m j)
                          else &0) x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN MATCH_MP_TAC USUMMABLE_EQ_ON THEN
    EXISTS_TAC
     `\m. inv(w pow n) *
          (tevterm k (\m. if m IN tmonos k
                          then p (\j. if j = k then n else m j)
                          else &0) x m * w pow n)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC USUMMABLE_COMPLEX_LMUL THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC(COMPLEX_FIELD `~(z = Cx(&0)) ==> inv z * (a * z) = a`) THEN
      ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`\m:num->num. m k`; `tmonos(SUC k)`; `(:num)`;
    `tevterm (SUC k) p (\j. if j = k then w else (x:num->complex) j)`]
    FAMILY_SUMS_PARTITION) THEN
  ASM_REWRITE_TAC[IN_UNIV] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC USUM_COMPLEX_RMUL_USUMMABLE THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Uniqueness: a series supported in the first k variables whose value is 0  *)
(* at every point of the punctured polydisc with pairwise distinct           *)
(* coordinates is 0 (induction on k). Hence two such series with equal       *)
(* values there are equal.                                                   *)
(* ------------------------------------------------------------------------- *)

let TEVALS_UNIQUE = prove
 (`!k p. tsupp k p /\
         (!x. (!j. j < k ==> ~(x j = Cx(&0)) /\ norm(x j) < &1) /\
              (!i j. i < j /\ j < k ==> ~(x i = x j))
              ==> tevals k p x (Cx(&0)))
         ==> !m. p m = &0`,
  INDUCT_TAC THENL
   [X_GEN_TAC `p:(num->num)->int` THEN
    REWRITE_TAC[LT; tsupp; TMONOS_0; IN_SING] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\j:num. Cx(&0)`) THEN
    SIMP_TAC[tevals; TMONOS_0; FAMILY_SUM_FINITE; FINITE_SING; VSUM_SING;
             tevterm; TMONEV_MONOMIAL_1; COMPLEX_MUL_RID; CX_INJ] THEN
    REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `p:(num->num)->int` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n m. m IN tmonos k
          ==> (p:(num->num)->int) (\j. if j = k then n else m j) = &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `\m. if m IN tmonos k
          then (p:(num->num)->int) (\j. if j = k then n else m j)
          else &0`) THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p ==> q) ==> r`) THEN
    CONJ_TAC THENL
     [ALL_TAC;
      DISCH_THEN(fun th -> X_GEN_TAC `m:num->num` THEN DISCH_TAC THEN
        MP_TAC(SPEC `m:num->num` th)) THEN
      ASM_REWRITE_TAC[]] THEN
    CONJ_TAC THENL [REWRITE_TAC[tsupp] THEN MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:num->complex` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:num`; `x:num->complex`] TMONOS_RADIUS_EXISTS) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!w. ~(w = Cx(&0)) /\ norm w < r
          ==> tevals (SUC k) p (\j. if j = k then w else x j) (Cx(&0))`
    ASSUME_TAC THENL
     [X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[LT] THEN CONJ_TAC THENL
       [X_GEN_TAC `j:num` THEN STRIP_TAC THENL
         [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
          SUBGOAL_THEN `~(j:num = k)` (fun th -> REWRITE_TAC[th]) THENL
           [ASM_ARITH_TAC; ASM_SIMP_TAC[]]];
        MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THENL
         [SUBGOAL_THEN `~(i:num = k)` (fun th -> REWRITE_TAC[th]) THENL
           [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
          DISCH_TAC THEN
          SUBGOAL_THEN `r <= norm((x:num->complex) i)` MP_TAC THENL
           [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
            ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
          SUBGOAL_THEN `~(i:num = k) /\ ~(j:num = k)`
            (fun th -> REWRITE_TAC[th]) THENL
           [ASM_ARITH_TAC; ASM_SIMP_TAC[]]]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. ~(w = Cx(&0)) /\ norm w < r
          ==> (!n. family_summable (tmonos k)
                     (tevterm k (\m. if m IN tmonos k
                                     then p (\j. if j = k then n else m j)
                                     else &0) x)) /\
              ((\n. family_sum (tmonos k)
                      (tevterm k (\m. if m IN tmonos k
                                      then p (\j. if j = k then n else m j)
                                      else &0) x) * w pow n)
               family_sums (Cx(&0))) (:num)`
    ASSUME_TAC THENL
     [X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w:complex`) THEN
      ASM_REWRITE_TAC[tevals] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`k:num`; `p:(num->num)->int`; `x:num->complex`;
                    `w:complex`] TEVALS_SLICE_USUMS) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(Cx(r / &2) = Cx(&0)) /\ norm(Cx(r / &2)) < r`
    ASSUME_TAC THENL
     [REWRITE_TAC[CX_INJ; COMPLEX_NORM_CX] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[tevals] THEN CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\n. family_sum (tmonos k)
             (tevterm k (\m. if m IN tmonos k
                             then (p:(num->num)->int)
                                    (\j. if j = k then n else m j)
                             else &0) x)`; `r:real`]
      POWER_SERIES_PUNCTURED_ZERO) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
      MATCH_MP_TAC FAMILY_SUMS_SERIES THEN ASM_SMT_TAC[];
      DISCH_THEN(MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `m:num->num` THEN
  ASM_CASES_TAC `(m:num->num) IN tmonos(SUC k)` THENL
   [ALL_TAC; ASM_SMT_TAC[tsupp]] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`(m:num->num) k`; `\j. if j = k then 0 else (m:num->num) j`]) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `(m:num->num) IN tmonos(SUC k)` THEN
    REWRITE_TAC[tmonos; IN_ELIM_THM] THEN
    DISCH_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let TEVAL_IDENTITY = prove
 (`!k p q.
        tsupp k p /\ tsupp k q /\
        (!x. (!j. j < k ==> ~(x j = Cx(&0)) /\ norm(x j) < &1) /\
             (!i j. i < j /\ j < k ==> ~(x i = x j))
             ==> tevable k p x /\ tevable k q x /\
                 teval k p x = teval k q x)
        ==> p = q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:num`; `poly_sub integer_ring (p:(num->num)->int) q`]
    TEVALS_UNIQUE) THEN
  ASM_SIMP_TAC[TSUPP_SUB] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:num->complex` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:num->complex`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `Cx(&0) = teval k p x - teval k q x` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_SUB_REFL]; ALL_TAC] THEN
    MATCH_MP_TAC TEVALS_SUB THEN ASM_SIMP_TAC[TEVALS_TEVAL];
    REWRITE_TAC[poly_sub; ring_sub; INTEGER_RING; FUN_EQ_THM] THEN
    MESON_TAC[INT_ARITH `x + --y = &0 <=> x:int = y`]]);;

(* ------------------------------------------------------------------------- *)
(* Families: the series m |-> sum of c(a) over {a in s | e a = m} evaluates  *)
(* to the absolute sum of c(a) x^(e a) over s, when the fibres are finite.   *)
(* ------------------------------------------------------------------------- *)

let TMONEV_0 = prove
 (`!x m. tmonev 0 x m = Cx(&1)`,
  REWRITE_TAC[tmonev; cproduct] THEN
  SIMP_TAC[ITERATE_CLAUSES_NUMSEG_LT; MONOIDAL_COMPLEX_MUL;
           NEUTRAL_COMPLEX_MUL]);;

let TMONEV_1 = prove
 (`!x m. tmonev 1 x m = x 0 pow m 0`,
  REWRITE_TAC[ONE; TMONEV_SUC] THEN REWRITE_TAC[TMONEV_0; COMPLEX_MUL_LID]);;

let TMONEV_2 = prove
 (`!x m. tmonev 2 x m = x 0 pow m 0 * x 1 pow m 1`,
  REWRITE_TAC[TWO; TMONEV_SUC] THEN REWRITE_TAC[TMONEV_1]);;

let TMONEV_3 = prove
 (`!x m. tmonev 3 x m = x 0 pow m 0 * x 1 pow m 1 * x 2 pow m 2`,
  REWRITE_TAC[ARITH_RULE `3 = SUC 2`; TMONEV_SUC] THEN
  REWRITE_TAC[TMONEV_2; COMPLEX_MUL_ASSOC]);;

let TEVALS_FAMILY = prove
 (`!k s (e:A->num->num) (c:A->int) x.
        (!a. a IN s ==> e a IN tmonos k) /\
        (!m. FINITE {a | a IN s /\ e a = m}) /\
        family_summable s (\a. Cx(real_of_int(c a)) * tmonev k x (e a))
        ==> tevals k (\m. isum {a | a IN s /\ e a = m} c) x
                (family_sum s (\a. Cx(real_of_int(c a)) * tmonev k x (e a)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tevals] THEN
  SUBGOAL_THEN
   `!m. m IN tmonos k
        ==> family_sum {a | a IN s /\ (e:A->num->num) a = m}
                 (\a. Cx(real_of_int(c a)) * tmonev k x (e a)) =
            tevterm k (\m. isum {a | a IN s /\ e a = m} c) x m`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[FAMILY_SUM_FINITE; tevterm; CX_REAL_OF_INT_ISUM] THEN
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL] THEN MATCH_MP_TAC VSUM_EQ THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`e:A->num->num`; `s:A->bool`; `tmonos k`;
                 `\a:A. Cx(real_of_int(c a)) * tmonev k x (e a)`]
    FAMILY_SUMS_PARTITION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `((tevterm k (\m. isum {a | a IN s /\ (e:A->num->num) a = m} c) x)
     family_sums (family_sum s (\a. Cx(real_of_int(c a)) * tmonev k x (e a))))
     (tmonos k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FAMILY_SUMS_EQ THEN
    EXISTS_TAC `\m. family_sum {a | a IN s /\ (e:A->num->num) a = m}
                         (\a. Cx(real_of_int(c a)) * tmonev k x (e a))` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC USUMMABLE_EQ_ON THEN
  EXISTS_TAC `\m. vsum {a | a IN s /\ (e:A->num->num) a = m}
                       (\a. Cx(real_of_int(c a)) * tmonev k x (e a))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC USUMMABLE_FIBRE_SUMS THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[GSYM FAMILY_SUM_FINITE]]);;

(* ------------------------------------------------------------------------- *)
(* Lambert families in two variables u = x_0, t = x_1 with q = u t: the      *)
(* monomials u^f(kj,j) t^(kj) over k, j >= 1 with coefficient c(j), their    *)
(* values sum_(k,j) c(j) v^j q^(kj), the regrouping by n = kj into sum_n     *)
(* dsiggen q^n, and the closed form of the coefficient at m as a sum over    *)
(* the divisors of m 1.                                                      *)
(* ------------------------------------------------------------------------- *)

let tmono2 = new_definition
 `tmono2 a b = \i. if i = 0 then a else if i = 1 then b else 0`;;

let TMONO2_EQ = prove
 (`!a b m. tmono2 a b = m <=>
           m 0 = a /\ m 1 = b /\ (!i. 2 <= i ==> m i = 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tmono2; FUN_EQ_THM] THEN EQ_TAC THENL
   [DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `0`) THEN FIRST_ASSUM(MP_TAC o SPEC `1`) THEN
    REWRITE_TAC[ARITH_EQ] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
    ASM_SIMP_TAC[ARITH_RULE `2 <= i ==> ~(i = 0) /\ ~(i = 1)`] THEN
    MESON_TAC[];
    STRIP_TAC THEN X_GEN_TAC `i:num` THEN
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let TMONO2_TMONOS = prove
 (`!a b. tmono2 a b IN tmonos 2`,
  REWRITE_TAC[tmonos; IN_ELIM_THM; tmono2] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `2 <= j ==> ~(j = 0) /\ ~(j = 1)`]);;

let TMONEV_TMONO2 = prove
 (`!x a b. tmonev 2 x (tmono2 a b) = x 0 pow a * x 1 pow b`,
  REWRITE_TAC[TMONEV_2; tmono2; ARITH_EQ]);;

let TEVALS_LAMBERT2 = prove
 (`!f (c:num->int) v x.
        (!k j. 1 <= k /\ 1 <= j
               ==> x 0 pow (f (k * j) j) * x 1 pow (k * j) =
                   v pow j * (x 0 * x 1) pow (k * j)) /\
        family_summable (from 1 CROSS from 1)
          (\y. Cx(real_of_int(c (SND y))) * v pow (SND y) *
               (x 0 * x 1) pow (FST y * SND y))
        ==> tevals 2
              (\m. isum {y | y IN from 1 CROSS from 1 /\
                             tmono2 (f (FST y * SND y) (SND y))
                                    (FST y * SND y) = m}
                        (\y. c (SND y)))
              x
              (family_sum (from 1 CROSS from 1)
                 (\y. Cx(real_of_int(c (SND y))) * v pow (SND y) *
                      (x 0 * x 1) pow (FST y * SND y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. y IN from 1 CROSS from 1
        ==> Cx(real_of_int(c (SND y))) *
            tmonev 2 x (tmono2 (f (FST y * SND y) (SND y)) (FST y * SND y)) =
            Cx(real_of_int(c (SND y))) * v pow (SND y) *
            (x 0 * x 1) pow (FST y * SND y)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_FROM; TMONEV_TMONO2] THEN
    REPEAT STRIP_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`2`; `from 1 CROSS from 1`;
    `\y. tmono2 ((f:num->num->num) (FST y * SND y) (SND y)) (FST y * SND y)`;
    `\y:num#num. (c:num->int) (SND y)`; `x:num->complex`] TEVALS_FAMILY) THEN
  REWRITE_TAC[TMONO2_TMONOS] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `m:num->num` THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{y:num#num | y IN from 1 CROSS from 1 /\ FST y * SND y = m 1}` THEN
      REWRITE_TAC[FINITE_LAMBERT_FIBRE; SUBSET; IN_ELIM_THM; TMONO2_EQ] THEN
      MESON_TAC[];
      MATCH_MP_TAC USUMMABLE_EQ_ON THEN
      EXISTS_TAC `\y. Cx(real_of_int(c (SND y))) * v pow (SND y) *
                      (x 0 * x 1) pow (FST y * SND y)` THEN
      ASM_SIMP_TAC[]];
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    MATCH_MP_TAC USUM_EQ_POINTWISE THEN ASM_SIMP_TAC[]]);;

let LAMBERT_USUM_SUMS = prove
 (`!c j q.
        family_summable (from 1 CROSS from 1)
          (\x:num#num. c (FST x) (SND x) * Cx(&(SND x)) pow j *
                       q pow (FST x * SND x))
        ==> ((\N. dsiggen c j N * q pow N) sums
             family_sum (from 1 CROSS from 1)
               (\x:num#num. c (FST x) (SND x) * Cx(&(SND x)) pow j *
                            q pow (FST x * SND x))) (from 1)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `ww = \x:num#num. c (FST x) (SND x) * Cx(&(SND x)) pow j *
                    q pow (FST x * SND x)` THEN
  MP_TAC(ISPECL
   [`\x:num#num. FST x * SND x`; `from 1 CROSS from 1`; `from 1`;
    `ww:num#num->complex`] FAMILY_SUMS_PARTITION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_FROM] THEN
    MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `b:num` THEN
    ASM_SIMP_TAC[NUM_LE_MULT_L];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_SERIES) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  X_GEN_TAC `N:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
  EXPAND_TAC "ww" THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC LAMBERT_FIBRE_GEN THEN ASM_ARITH_TAC);;

let LAMBERT_FIBRE_ISUM = prove
 (`!f (c:num->int) m.
        isum {y | y IN from 1 CROSS from 1 /\
                  tmono2 (f (FST y * SND y) (SND y)) (FST y * SND y) = m}
             (\y. c (SND y)) =
        if (!i. 2 <= i ==> m i = 0) /\ 1 <= m 1
        then isum {d | d divides m 1}
                  (\d. if m 0 = f (m 1) d then c d else &0)
        else &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TMONO2_EQ] THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    SUBGOAL_THEN
     `{y | y IN from 1 CROSS from 1 /\
           m 0 = (f:num->num->num) (FST y * SND y) (SND y) /\
           m 1 = FST y * SND y /\ (!i. 2 <= i ==> m i = 0)} =
      IMAGE (\d. (m 1 DIV d, d)) {d | d divides m 1 /\ m 0 = f (m 1) d}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; IN_IMAGE;
                  IN_CROSS; IN_FROM; PAIR_EQ] THEN
      MAP_EVERY X_GEN_TAC [`k:num`; `j:num`] THEN EQ_TAC THENL
       [STRIP_TAC THEN EXISTS_TAC `j:num` THEN REWRITE_TAC[] THEN
        SUBGOAL_THEN `~(j = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
         [ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[DIV_MULT];
          CONV_TAC NUMBER_RULE];
        DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC) THEN
        FIRST_X_ASSUM SUBST_ALL_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
        SUBGOAL_THEN `~(d = 0) /\ d <= m 1` STRIP_ASSUME_TAC THENL
         [CONJ_TAC THENL
           [DISCH_TAC THEN UNDISCH_TAC `d divides m 1` THEN
            ASM_REWRITE_TAC[DIVIDES_ZERO] THEN ASM_ARITH_TAC;
            MP_TAC(SPECL [`d:num`; `(m:num->num) 1`] DIVIDES_LE) THEN
            ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
          ALL_TAC] THEN
        SUBGOAL_THEN `m 1 DIV d * d = m 1` ASSUME_TAC THENL
         [ASM_MESON_TAC[DIVIDES_DIV_MULT]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN
          ASM_SIMP_TAC[DIV_EQ_0] THEN ASM_ARITH_TAC;
          ASM_ARITH_TAC]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\d. (m 1 DIV d, d)`; `\y:num#num. (c:num->int) (SND y)`;
                   `{d | d divides m 1 /\ m 0 = (f:num->num->num) (m 1) d}`]
      ISUM_IMAGE) THEN
    ANTS_TAC THENL [SIMP_TAC[IN_ELIM_THM; PAIR_EQ]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF] THEN
    SUBGOAL_THEN
     `{d | d divides m 1 /\ m 0 = (f:num->num->num) (m 1) d} =
      {d | d IN {d | d divides m 1} /\ m 0 = f (m 1) d}`
    SUBST1_TAC THENL [SET_TAC[]; REWRITE_TAC[ISUM_RESTRICT_SET]];
    MATCH_MP_TAC ISUM_EQ_0 THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS; IN_FROM] THEN
    MAP_EVERY X_GEN_TAC [`k:num`; `j:num`] THEN STRIP_TAC THEN
    UNDISCH_TAC `~((!i. 2 <= i ==> m i = 0) /\ 1 <= m 1)` THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; MULT_EQ_0] THEN
    ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The three shapes used for Tate's series: u^(kj+j) t^(kj) = u^j q^(kj),    *)
(* u^(kj-j) t^(kj) = u^-j q^(kj) and u^(kj) t^(kj) = q^(kj), with the        *)
(* summability of coefficients of polynomial growth.                         *)
(* ------------------------------------------------------------------------- *)

let LAMBERT_FAMILY_USUMMABLE = prove
 (`!(c:num->complex) (v:complex) (q:complex) e B.
        norm q < &1 /\ norm q * norm v < &1 /\
        (!j. 1 <= j ==> norm(c j) <= B * &j pow e)
        ==> family_summable (from 1 CROSS from 1)
              (\y. c (SND y) * v pow (SND y) * q pow (FST y * SND y))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC USUMMABLE_NORM_LE THEN
  EXISTS_TAC `\y:num#num. v pow (SND y) * Cx(&(SND y)) pow e *
                          q pow (FST y * SND y)` THEN
  EXISTS_TAC `B:real` THEN
  ASM_SIMP_TAC[LAMBERT_POW_USUMMABLE_GEN; FORALL_PAIR_THM; IN_CROSS;
               IN_FROM] THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `j:num`] THEN STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; COMPLEX_NORM_CX;
              REAL_ABS_NUM] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(B * &j pow e) * (norm(v:complex) pow j *
                                norm(q:complex) pow (k * j))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    SIMP_TAC[REAL_POW_LE; NORM_POS_LE] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_POW_LE; NORM_POS_LE];
    REWRITE_TAC[REAL_LE_REFL; REAL_MUL_AC]]);;

let LAMBERT2_SHIFT_UP = prove
 (`!(c:num->int) x.
        family_summable (from 1 CROSS from 1)
          (\y. Cx(real_of_int(c (SND y))) * x 0 pow (SND y) *
               (x 0 * x 1) pow (FST y * SND y))
        ==> tevals 2
              (\m. isum {y | y IN from 1 CROSS from 1 /\
                         tmono2 (FST y * SND y + SND y) (FST y * SND y) = m}
                        (\y. c (SND y)))
              x
              (family_sum (from 1 CROSS from 1)
                 (\y. Cx(real_of_int(c (SND y))) * x 0 pow (SND y) *
                      (x 0 * x 1) pow (FST y * SND y)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`\n:num d:num. n + d`; `c:num->int`;
                           `(x:num->complex) 0`; `x:num->complex`]
    TEVALS_LAMBERT2)) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[COMPLEX_POW_ADD; COMPLEX_POW_MUL] THEN
  REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING);;

let LAMBERT2_SHIFT_DOWN = prove
 (`!(c:num->int) x.
        ~(x 0 = Cx(&0)) /\
        family_summable (from 1 CROSS from 1)
          (\y. Cx(real_of_int(c (SND y))) * inv(x 0) pow (SND y) *
               (x 0 * x 1) pow (FST y * SND y))
        ==> tevals 2
              (\m. isum {y | y IN from 1 CROSS from 1 /\
                         tmono2 (FST y * SND y - SND y) (FST y * SND y) = m}
                        (\y. c (SND y)))
              x
              (family_sum (from 1 CROSS from 1)
                 (\y. Cx(real_of_int(c (SND y))) * inv(x 0) pow (SND y) *
                      (x 0 * x 1) pow (FST y * SND y)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`\n:num d:num. n - d`; `c:num->int`;
                           `inv((x:num->complex) 0)`; `x:num->complex`]
    TEVALS_LAMBERT2)) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `j:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?a. k * j = a + j:num` (X_CHOOSE_THEN `a:num` SUBST1_TAC)
  THENL
   [EXISTS_TAC `k * j - j:num` THEN
    MP_TAC(SPECL [`k:num`; `j:num`] NUM_LE_MULT_L) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ADD_SUB; COMPLEX_POW_ADD; COMPLEX_POW_MUL; COMPLEX_POW_INV] THEN
  MP_TAC(SPECL [`(x:num->complex) 0`; `j:num`] COMPLEX_POW_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`(x:num->complex) 0 pow j`,`p:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

let LAMBERT2_DIAGONAL = prove
 (`!(c:num->int) x.
        family_summable (from 1 CROSS from 1)
          (\y. Cx(real_of_int(c (SND y))) * Cx(&1) pow (SND y) *
               (x 0 * x 1) pow (FST y * SND y))
        ==> tevals 2
              (\m. isum {y | y IN from 1 CROSS from 1 /\
                             tmono2 (FST y * SND y) (FST y * SND y) = m}
                        (\y. c (SND y)))
              x
              (family_sum (from 1 CROSS from 1)
                 (\y. Cx(real_of_int(c (SND y))) * Cx(&1) pow (SND y) *
                      (x 0 * x 1) pow (FST y * SND y)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`\n:num d:num. n`; `c:num->int`;
                           `Cx(&1)`; `x:num->complex`]
    TEVALS_LAMBERT2)) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[COMPLEX_POW_ONE; COMPLEX_POW_MUL; COMPLEX_MUL_LID]);;

let LAMBERT_FAMILY_USUMMABLE_NUM = prove
 (`!v q:complex.
        norm q < &1 /\ norm q * norm v < &1
        ==> family_summable (from 1 CROSS from 1)
              (\y. Cx(real_of_int(&(SND y))) * v pow (SND y) *
                   q pow (FST y * SND y))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`\j:num. Cx(real_of_int(&j))`; `v:complex`;
                           `q:complex`; `1`; `&1`]
    LAMBERT_FAMILY_USUMMABLE)) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[int_of_num_th; COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_POW_1;
              REAL_MUL_LID; REAL_LE_REFL]);;

let TRIANGULAR_DIV2_LE = prove
 (`!d. (d * (d - 1)) DIV 2 <= 2 * d EXP 2 /\
       (d * (d + 1)) DIV 2 <= 2 * d EXP 2`,
  GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC LE_TRANS THENL
   [EXISTS_TAC `d * (d - 1)`; EXISTS_TAC `d * (d + 1)`] THEN
  SIMP_TAC[DIV_LE; ARITH_EQ] THEN
  MP_TAC(SPEC `d:num` LE_SQUARE_REFL) THEN
  REWRITE_TAC[EXP_2; LEFT_ADD_DISTRIB; LEFT_SUB_DISTRIB; MULT_CLAUSES] THEN
  ARITH_TAC);;

let LAMBERT_FAMILY_USUMMABLE_TRI_MINUS = prove
 (`!v q:complex.
        norm q < &1 /\ norm q * norm v < &1
        ==> family_summable (from 1 CROSS from 1)
              (\y. Cx(real_of_int(&((SND y * (SND y - 1)) DIV 2))) *
                   v pow (SND y) * q pow (FST y * SND y))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
    [`\j:num. Cx(real_of_int(&((j * (j - 1)) DIV 2)))`; `v:complex`;
     `q:complex`; `2`; `&2`] LAMBERT_FAMILY_USUMMABLE)) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[int_of_num_th; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN
  REWRITE_TAC[TRIANGULAR_DIV2_LE]);;

let LAMBERT_FAMILY_USUMMABLE_TRI_PLUS = prove
 (`!v q:complex.
        norm q < &1 /\ norm q * norm v < &1
        ==> family_summable (from 1 CROSS from 1)
              (\y. Cx(real_of_int(&((SND y * (SND y + 1)) DIV 2))) *
                   v pow (SND y) * q pow (FST y * SND y))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
    [`\j:num. Cx(real_of_int(&((j * (j + 1)) DIV 2)))`; `v:complex`;
     `q:complex`; `2`; `&2`] LAMBERT_FAMILY_USUMMABLE)) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[int_of_num_th; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN
  REWRITE_TAC[TRIANGULAR_DIV2_LE]);;

(* ------------------------------------------------------------------------- *)
(* Pushforward along a monomial map that is injective on the monomials: the  *)
(* series that takes the value p(m) at the image of m and 0 elsewhere        *)
(* evaluates at x to the value of p at the corresponding point.              *)
(* ------------------------------------------------------------------------- *)

let tmono3 = new_definition
 `tmono3 a b c =
    \i. if i = 0 then a else if i = 1 then b else if i = 2 then c else 0`;;

let TMONO3_TMONOS = prove
 (`!a b c. tmono3 a b c IN tmonos 3`,
  REWRITE_TAC[tmonos; IN_ELIM_THM; tmono3] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `3 <= j ==> ~(j = 0) /\ ~(j = 1) /\ ~(j = 2)`]);;

let TMONEV_TMONO3 = prove
 (`!x a b c. tmonev 3 x (tmono3 a b c) = x 0 pow a * x 1 pow b * x 2 pow c`,
  REWRITE_TAC[TMONEV_3; tmono3; ARITH_EQ]);;

let TMONO2_ETA = prove
 (`!m. m IN tmonos 2 ==> tmono2 (m 0) (m 1) = m`,
  REWRITE_TAC[tmonos; IN_ELIM_THM; TMONO2_EQ] THEN MESON_TAC[]);;

let TMONO3_ETA = prove
 (`!m. m IN tmonos 3 ==> tmono3 (m 0) (m 1) (m 2) = m`,
  REWRITE_TAC[tmonos; IN_ELIM_THM; tmono3; FUN_EQ_THM] THEN
  REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let TMONO2_APPLY = prove
 (`!a b. tmono2 a b 0 = a /\ tmono2 a b 1 = b`,
  REWRITE_TAC[tmono2; ARITH_EQ]);;

let TMONO3_APPLY = prove
 (`!a b c. tmono3 a b c 0 = a /\ tmono3 a b c 1 = b /\ tmono3 a b c 2 = c`,
  REWRITE_TAC[tmono3; ARITH_EQ]);;

let TMONO2_INJ = prove
 (`!a b c d. tmono2 a b = tmono2 c d <=> a = c /\ b = d`,
  REWRITE_TAC[TMONO2_EQ] THEN REWRITE_TAC[tmono2; ARITH_EQ] THEN
  REPEAT GEN_TAC THEN
  SIMP_TAC[ARITH_RULE `2 <= i ==> ~(i = 0) /\ ~(i = 1)`] THEN
  MESON_TAC[]);;

let TMONO3_INJ = prove
 (`!a b c a' b' c'. tmono3 a b c = tmono3 a' b' c' <=>
                    a = a' /\ b = b' /\ c = c'`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[tmono3; FUN_EQ_THM] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `0`) THEN FIRST_ASSUM(MP_TAC o SPEC `1`) THEN
    FIRST_ASSUM(MP_TAC o SPEC `2`) THEN REWRITE_TAC[ARITH_EQ] THEN
    MESON_TAC[];
    SIMP_TAC[]]);;

let TEVALS_PUSHFORWARD = prove
 (`!k k' sg p q x y l.
        (!m. m IN tmonos k'
             ==> sg m IN tmonos k /\ q (sg m) = p m /\
                 tmonev k x (sg m) = tmonev k' y m) /\
        (!m1 m2. m1 IN tmonos k' /\ m2 IN tmonos k' /\ sg m1 = sg m2
                 ==> m1 = m2) /\
        (!m. m IN tmonos k /\ ~(m IN IMAGE sg (tmonos k')) ==> q m = &0) /\
        tevals k' p y l
        ==> tevals k q x l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tevals] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!m. m IN tmonos k' ==> (tevterm k q x o sg) m = tevterm k' p y m`
  ASSUME_TAC THENL [ASM_SIMP_TAC[o_THM; tevterm]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (sg:(num->num)->(num->num)) (tmonos k') SUBSET tmonos k /\
    (!m. m IN tmonos k /\ ~(m IN IMAGE sg (tmonos k'))
         ==> tevterm k q x m = vec 0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[tevterm; int_of_num_th; COMPLEX_MUL_LZERO;
                   COMPLEX_VEC_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `family_summable (tmonos k) (tevterm k q x) <=>
    family_summable (tmonos k') (tevterm k q x o (sg:(num->num)->(num->num)))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`tmonos k`;
                   `IMAGE (sg:(num->num)->(num->num)) (tmonos k')`;
                   `tevterm k q x`] FAMILY_SUMMABLE_SUPERSET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC FAMILY_SUMMABLE_REINDEX THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((tevterm k q x) family_sums l) (tmonos k) <=>
    ((tevterm k q x o (sg:(num->num)->(num->num))) family_sums l) (tmonos k')`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`tmonos k`;
                   `IMAGE (sg:(num->num)->(num->num)) (tmonos k')`;
                   `tevterm k q x`; `l:complex`] FAMILY_SUMS_SUPERSET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC FAMILY_SUMS_REINDEX THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC USUMMABLE_EQ_ON THEN EXISTS_TAC `tevterm k' p y` THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FAMILY_SUMS_EQ THEN EXISTS_TAC `tevterm k' p y` THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[USUMS_USUM]]);;

(* ------------------------------------------------------------------------- *)
(* The instances for Tate's points: the swap u <-> t (the inversion u |->    *)
(* q/u under q = u t), and the points u, v and u v in three variables with q *)
(* = u v s.                                                                  *)
(* ------------------------------------------------------------------------- *)

let TEVALS_SWAP2 = prove
 (`!p x y l.
        y 0 = x 1 /\ y 1 = x 0 /\ tevals 2 p y l
        ==> tevals 2 (\m. if (!i. 2 <= i ==> m i = 0)
                          then p (tmono2 (m 1) (m 0)) else &0) x l`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TEVALS_PUSHFORWARD THEN
  MAP_EVERY EXISTS_TAC [`2`; `\m:num->num. tmono2 (m 1) (m 0)`;
                        `p:(num->num)->int`; `y:num->complex`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `m:num->num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`(m:num->num) 1`; `(m:num->num) 0`] TMONO2_TMONOS) THEN
    REWRITE_TAC[IN_ELIM_THM; tmonos] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[TMONO2_APPLY; TMONEV_TMONO2; TMONEV_2] THEN
    ASM_SIMP_TAC[TMONO2_ETA] THEN REWRITE_TAC[COMPLEX_MUL_SYM];
    REWRITE_TAC[TMONO2_INJ] THEN MESON_TAC[TMONO2_ETA];
    X_GEN_TAC `m:num->num` THEN REWRITE_TAC[IN_IMAGE; NOT_EXISTS_THM] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `tmono2 ((m:num->num) 1) (m 0)`) THEN
    REWRITE_TAC[TMONO2_APPLY; TMONO2_TMONOS] THEN
    ASM_SIMP_TAC[TMONO2_ETA]]);;

let TEVALS_POINT_U3 = prove
 (`!p x y l.
        y 0 = x 0 /\ y 1 = x 1 * x 2 /\ tevals 2 p y l
        ==> tevals 3 (\m. if (!i. 3 <= i ==> m i = 0) /\ m 1 = m 2
                          then p (tmono2 (m 0) (m 1)) else &0) x l`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TEVALS_PUSHFORWARD THEN
  MAP_EVERY EXISTS_TAC [`2`; `\m:num->num. tmono3 (m 0) (m 1) (m 1)`;
                        `p:(num->num)->int`; `y:num->complex`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `m:num->num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`(m:num->num) 0`; `(m:num->num) 1`; `(m:num->num) 1`]
      TMONO3_TMONOS) THEN
    REWRITE_TAC[IN_ELIM_THM; tmonos] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[TMONO3_APPLY; TMONEV_TMONO3; TMONEV_2] THEN
    ASM_SIMP_TAC[TMONO2_ETA] THEN
    REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_MUL_ASSOC];
    REWRITE_TAC[TMONO3_INJ] THEN MESON_TAC[TMONO2_ETA; TMONO2_INJ];
    X_GEN_TAC `m:num->num` THEN REWRITE_TAC[IN_IMAGE; NOT_EXISTS_THM] THEN
    STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `tmono2 ((m:num->num) 0) (m 1)`) THEN
    REWRITE_TAC[TMONO2_APPLY; TMONO2_TMONOS] THEN
    ASM_MESON_TAC[TMONO3_ETA]]);;

let TEVALS_POINT_V3 = prove
 (`!p x y l.
        y 0 = x 1 /\ y 1 = x 0 * x 2 /\ tevals 2 p y l
        ==> tevals 3 (\m. if (!i. 3 <= i ==> m i = 0) /\ m 0 = m 2
                          then p (tmono2 (m 1) (m 0)) else &0) x l`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TEVALS_PUSHFORWARD THEN
  MAP_EVERY EXISTS_TAC [`2`; `\m:num->num. tmono3 (m 1) (m 0) (m 1)`;
                        `p:(num->num)->int`; `y:num->complex`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `m:num->num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`(m:num->num) 1`; `(m:num->num) 0`; `(m:num->num) 1`]
      TMONO3_TMONOS) THEN
    REWRITE_TAC[IN_ELIM_THM; tmonos] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[TMONO3_APPLY; TMONEV_TMONO3; TMONEV_2] THEN
    ASM_SIMP_TAC[TMONO2_ETA] THEN
    REWRITE_TAC[COMPLEX_POW_MUL] THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[TMONO3_INJ] THEN MESON_TAC[TMONO2_ETA; TMONO2_INJ];
    X_GEN_TAC `m:num->num` THEN REWRITE_TAC[IN_IMAGE; NOT_EXISTS_THM] THEN
    STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `tmono2 ((m:num->num) 1) (m 0)`) THEN
    REWRITE_TAC[TMONO2_APPLY; TMONO2_TMONOS] THEN
    ASM_MESON_TAC[TMONO3_ETA]]);;

let TEVALS_POINT_UV3 = prove
 (`!p x y l.
        y 0 = x 0 * x 1 /\ y 1 = x 2 /\ tevals 2 p y l
        ==> tevals 3 (\m. if (!i. 3 <= i ==> m i = 0) /\ m 0 = m 1
                          then p (tmono2 (m 0) (m 2)) else &0) x l`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TEVALS_PUSHFORWARD THEN
  MAP_EVERY EXISTS_TAC [`2`; `\m:num->num. tmono3 (m 0) (m 0) (m 1)`;
                        `p:(num->num)->int`; `y:num->complex`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `m:num->num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`(m:num->num) 0`; `(m:num->num) 0`; `(m:num->num) 1`]
      TMONO3_TMONOS) THEN
    REWRITE_TAC[IN_ELIM_THM; tmonos] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[TMONO3_APPLY; TMONEV_TMONO3; TMONEV_2] THEN
    ASM_SIMP_TAC[TMONO2_ETA] THEN
    REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_MUL_ASSOC];
    REWRITE_TAC[TMONO3_INJ] THEN MESON_TAC[TMONO2_ETA; TMONO2_INJ];
    X_GEN_TAC `m:num->num` THEN REWRITE_TAC[IN_IMAGE; NOT_EXISTS_THM] THEN
    STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `tmono2 ((m:num->num) 0) (m 2)`) THEN
    REWRITE_TAC[TMONO2_APPLY; TMONO2_TMONOS] THEN
    ASM_MESON_TAC[TMONO3_ETA]]);;
the_interface := mf_tatetransfer_saved_interface;;
