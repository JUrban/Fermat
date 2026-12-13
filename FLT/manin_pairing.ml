(* ========================================================================= *)
(* The intersection form on the parabolic classes of a subgroup of finite    *)
(* index of the modular group as a cusp sum, and what follows from that:     *)
(* invariance under conjugation, and the form over torsion-free rings.       *)
(*                                                                           *)
(* Let gm be a subgroup of finite index of SL2(Z) containing -I and l a      *)
(* commutative ring. FLT/manin_form.ml defines the form                      *)
(*                                                                           *)
(*      manin_form l gm x y = <c, w>     (x = iota c, y = u_w)               *)
(*                                                                           *)
(* on the parabolic homomorphisms gm -> l (period_parabolic_homs gm          *)
(* (ring_module l)) through Manin symbols c and coset functions w, and       *)
(* proves that it is bilinear and antisymmetric when l has no elements of    *)
(* additive order 2 or 3, unimodular over principal ideal domains, and that  *)
(* the transfer is adjoint to the restriction. That model of the form is     *)
(* tied to the generators S, U of PSL2(Z); conjugation by a matrix that      *)
(* does not normalize SL2(Z) (as in the Hecke operators) does not respect    *)
(* it. This file gives the description that does: the form is the cup        *)
(* product evaluated on the fundamental class, computed at the cusps.        *)
(*                                                                           *)
(*   sl2_cusp_width, sl2_cusp_generator, sl2_cusp_generators,                *)
(*   SL2_CUSP_WIDTH, IN_SL2_CUSP_GENERATORS                                  *)
(*       for r in SL2(Z) the least m > 0 with r T^m r^-1 in gm (the width    *)
(*       of the cusp r(oo)) and the element r T^m r^-1; r T^j r^-1 lies in   *)
(*       gm exactly for the multiples j of m. The set of these generators    *)
(*       is described without r: the elements p of gm of trace 2 with        *)
(*       p$2$1 < p$1$2 (the positive unipotent elements: conjugates of T^n   *)
(*       with n > 0, SL2_POSITIVE_UNIPOTENT_FRAME) that are not proper       *)
(*       powers of such elements of gm.                                      *)
(*   sl2_cusp_sum, SL2_CUSP_SUM_COSET_SUM, SL2_CUSP_SUM_INTERTWINE           *)
(*       the cusp sum of a function kappa on gm with values in l: the sum    *)
(*       of kappa over the cusp generators, one from each class of           *)
(*       conjugates by gm (a choice; for the functions below the value does  *)
(*       not depend on it). If kappa(r T^m r^-1) is the sum over j < m of    *)
(*       f(r T^j) for a function f on gm\SL2(Z), the cusp sum of kappa is    *)
(*       the sum of f over gm\SL2(Z) (the cusps are the orbits of T on the   *)
(*       cosets). An integer matrix a of POSITIVE determinant with           *)
(*       a s = s' a for corresponding s in gm2, s' in gm carries the cusp    *)
(*       generators of gm2 to those of gm (the sign of the determinant       *)
(*       decides between p and p^-1), so cusp sums correspond.               *)
(*   sl2_cup_twist, SL2_CUP_PRIMITIVE, SL2_CUP_PRIMITIVE_CLAUSES             *)
(*       for crossed homomorphisms z, z' of SL2(Z) in the coset functions    *)
(*       that vanish at -I there is k with                                   *)
(*           k (a b) x = k a x + k b (x a) + 6 z a x z' b (x a),             *)
(*       a primitive of 6 times the cup product, by the presentation of      *)
(*       PSL2(Z) (SL2_CROSSED_HOM): the pairs (z', k) are the crossed        *)
(*       homomorphisms for a module twisted by z, and the relations at S     *)
(*       and U hold for explicit values of k (the factor 6 avoids the        *)
(*       denominators 2 and 3). Its values at conjugates and at the powers   *)
(*       of T.                                                               *)
(*   SL2_CUSP_SUM_HOMOMORPHISM                                               *)
(*       the cusp sum of a homomorphism gm -> l is 0 (l without elements of  *)
(*       additive order 2 or 3).                                             *)
(*   MANIN_FORM_PRIMITIVE, MANIN_FORM_CUSP_SUM_SIX, MANIN_FORM_CUSP_SUM      *)
(*       THE CHARACTERIZATION: for parabolic x, y and every function kappa   *)
(*       on gm with kappa(s t) = kappa(s) + kappa(t) + x(s) y(t),            *)
(*           manin_form l gm x y = sl2_cusp_sum l gm kappa;                  *)
(*       the same with the factor 6 on both sides, and then such a kappa     *)
(*       exists over every ring.                                             *)
(*   MANIN_FORM_CONJUGATION                                                  *)
(*       invariance: if a s = s' a is a correspondence between gm2 and gm    *)
(*       for an integer matrix a of positive determinant, and x2 s = x s',   *)
(*       y2 s = y s' along it, then manin_form l gm2 x2 y2 =                 *)
(*       manin_form l gm x y.                                                *)
(*   MANIN_FORM_CAST, MANIN_FORM_TORSION_FREE_INJECTIVE,                     *)
(*   MANIN_FORM_TORSION_FREE_REPRESENTATION, MANIN_FORM_TORSION_FREE         *)
(*       base change: the form over l of the casts of integral parabolic     *)
(*       homomorphisms is the cast of the form over the integers, and over   *)
(*       a ring l that is torsion-free as an abelian group the form is       *)
(*       perfect: injective in the first argument and onto the linear        *)
(*       forms. With bilinearity, antisymmetry, the adjointness of the       *)
(*       transfer and the invariance this is collected in                    *)
(*       MANIN_FORM_TORSION_FREE.                                            *)
(*   ML_MANIN_FORM                                                           *)
(*       the same for the integers as one existence statement.               *)
(*                                                                           *)
(* The first sections (powers of an element in a subgroup, unipotent         *)
(* matrices, sums over cosets with values in a ring, primitives and          *)
(* conjugation) are general.                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 55 of the 71 theorems of this file are kept.  *)

let manin_pairing_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cohparabolic.ml";;
needs "FLT/cohparanorm.ml";;
needs "FLT/cohparabolicbasis.ml";;
needs "FLT/cohperiodbasis.ml";;
needs "FLT/manin_symbols.ml";;
needs "FLT/manin_form.ml";;
type_invention_error := true;;

let manin_pairing_saved_interface = !the_interface;;
prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* Powers of an element in a subgroup: if w is the least positive exponent   *)
(* with x^w in h, then x^j lies in h exactly for the multiples j of w        *)
(* (compare GROUP_POW_IN_SUBGROUP_FINITE_INDEX for the existence of w);      *)
(* conjugation by an element of h preserves h in both directions.            *)
(* ------------------------------------------------------------------------- *)

let GROUP_ZPOW_IN_SUBGROUP_MINIMAL_DIVIDES = prove
 (`!G h (x:A) w.
        h subgroup_of G /\ x IN group_carrier G /\ 0 < w /\
        group_pow G x w IN h /\
        (!m. 0 < m /\ m < w ==> ~(group_pow G x m IN h))
        ==> !j. group_zpow G x j IN h <=> &w divides j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!k. group_zpow G (x:A) (&w * k) IN h` ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[GROUP_ZPOW_MUL] THEN
    MATCH_MP_TAC IN_SUBGROUP_ZPOW THEN ASM_REWRITE_TAC[GROUP_ZPOW_POW];
    ALL_TAC] THEN
  X_GEN_TAC `j:int` THEN EQ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:int` SUBST1_TAC) THEN ASM_REWRITE_TAC[]] THEN
  DISCH_TAC THEN MP_TAC(SPECL [`j:int`; `&w:int`] INT_DIVISION) THEN
  ASM_SIMP_TAC[INT_OF_NUM_EQ; ARITH_RULE `0 < w ==> ~(w = 0)`;
               INT_ABS_NUM] THEN
  MAP_EVERY ABBREV_TAC [`q = j div &w`; `s = j rem &w`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `group_zpow G (x:A) s IN h` ASSUME_TAC THENL
   [SUBGOAL_THEN `s:int = (q * &w + s) - &w * q` SUBST1_TAC THENL
     [INT_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_ZPOW_SUB; group_div] THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?m. s:int = &m` (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[INT_OF_NUM_OF_INT]; ALL_TAC] THEN
  ASM_CASES_TAC `m = 0` THENL
   [ASM_REWRITE_TAC[INT_ADD_RID] THEN CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  UNDISCH_TAC `group_zpow G (x:A) (&m) IN h` THEN
  REWRITE_TAC[GROUP_ZPOW_POW] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_LT]) THEN
  ASM_MESON_TAC[LT_NZ]);;

let GROUP_CONJUGATION_IN_SUBGROUP_EQ = prove
 (`!G h (y:A) x.
        h subgroup_of G /\ y IN h /\ x IN group_carrier G
        ==> (group_conjugation G y x IN h <=> x IN h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!y x:A. y IN h /\ x IN h ==> group_conjugation G y x IN h`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[group_conjugation] THEN
    ASM_MESON_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN
     `x:A = group_conjugation G (group_inv G y) (group_conjugation G y x)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_CONJUGATION_LINV THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[IN_SUBGROUP_INV]];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let GROUP_CONJUGATION_EQ_CONJUGATION = prove
 (`!G (a:A) b x y.
        a IN group_carrier G /\ b IN group_carrier G /\
        x IN group_carrier G /\ y IN group_carrier G
        ==> (group_conjugation G a x = group_conjugation G b y <=>
             group_mul G (group_mul G (group_inv G b) a) x =
             group_mul G y (group_mul G (group_inv G b) a))`,
  REWRITE_TAC[group_conjugation] THEN GROUP_TAC);;

(* ------------------------------------------------------------------------- *)
(* Unipotent elements of SL2(Z). The powers of T are the upper unipotent     *)
(* matrices (SL2_T_POW, SL2_T_ZPOW of FLT/cohparanorm.ml); r T^j r^-1        *)
(* is 1 + j v (J v)^t for the first column v of r; an element q with         *)
(* q T^m = T^m' q, m' > 0, is T^k or -T^k and m' = m; an element of trace 2  *)
(* whose lower left entry is less than its upper right entry is r T^n r^-1   *)
(* with n > 0 (a "positive unipotent" element; from SL2_TRACE_TWO_CONJ_T),   *)
(* and conversely.                                                           *)
(* ------------------------------------------------------------------------- *)

let SL2_CONJUGATION_UPPER_UNIPOTENT = prove
 (`!a b c d j.
        a * d - b * c = &1
        ==> group_conjugation (special_linear_group integer_ring)
              (ring_mat2 a b c d) (ring_mat2 (&1) j (&0) (&1)) =
            ring_mat2 (&1 - j * a * c) (j * a * a)
                      (--(j * c * c)) (&1 + j * a * c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_conjugation] THEN
  ASM_SIMP_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_EQ] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INT_RING);;

let SL2_T_POW_INTERTWINE = prove
 (`!q m m'.
        q IN group_carrier(special_linear_group integer_ring) /\ 0 < m' /\
        group_mul (special_linear_group integer_ring) q
          (group_pow (special_linear_group integer_ring) sl2_t m) =
        group_mul (special_linear_group integer_ring)
          (group_pow (special_linear_group integer_ring) sl2_t m') q
        ==> m' = m /\
            (!n. group_conjugation (special_linear_group integer_ring) q
                  (group_pow (special_linear_group integer_ring) sl2_t n) =
                 group_pow (special_linear_group integer_ring) sl2_t n) /\
            ?k. q = group_zpow (special_linear_group integer_ring) sl2_t k \/
                q = group_mul (special_linear_group integer_ring)
                      (ring_mat2 (-- &1) (&0) (&0) (-- &1))
                      (group_zpow (special_linear_group integer_ring)
                                  sl2_t k)`,
  REWRITE_TAC[FORALL_RING_MAT2; SL2_T_POW; SL2_T_ZPOW;
              IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
              SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_EQ] THEN
  MAP_EVERY X_GEN_TAC
   [`a:int`; `b:int`; `c:int`; `d:int`; `m:num`; `m':num`] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_LT] THEN
  SPEC_TAC(`&m':int`,`j':int`) THEN SPEC_TAC(`&m:int`,`j:int`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `c:int = &0` SUBST_ALL_TAC THENL
   [SUBGOAL_THEN `j' * c:int = &0` MP_TAC THENL
     [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[INT_ENTIRE] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `a = &1 /\ d = &1 \/ a = -- &1 /\ d = -- &1` MP_TAC THENL
   [REWRITE_TAC[GSYM INT_MUL_EQ_1] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN (CONJUNCTS_THEN SUBST_ALL_TAC)) THEN
  (CONJ_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC]) THEN
  (CONJ_TAC THENL
    [GEN_TAC THEN
     SIMP_TAC[SL2_CONJUGATION_UPPER_UNIPOTENT; RING_MAT2_EQ;
              INT_ARITH `!b:int. &1 * &1 - b * &0 = &1`;
              INT_ARITH `!b:int. -- &1 * -- &1 - b * &0 = &1`] THEN
     INT_ARITH_TAC;
     ALL_TAC]) THENL
   [EXISTS_TAC `b:int`; EXISTS_TAC `--b:int`] THEN
  INT_ARITH_TAC);;

let SL2_POSITIVE_UNIPOTENT_ENTRIES = prove
 (`!a b c d.
        a * d - b * c = &1 /\ a + d = &2 /\ c < b
        ==> ?p q r s n.
                p * s - r * q = &1 /\ 0 < n /\
                a = &1 - &n * p * q /\ b = &n * p * p /\
                c = --(&n * q * q) /\ d = &1 + &n * p * q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `d:int`] SL2_TRACE_TWO_CONJ_T) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `r:int`; `s:int`; `h:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_EQ] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 < h * (p * p + q * q)` ASSUME_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < h` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`--h:int`; `p * p + q * q:int`] INT_LE_MUL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_INT_ARITH_TAC;
        MATCH_MP_TAC INT_LE_ADD THEN REWRITE_TAC[INT_LE_SQUARE]];
      ASM_INT_ARITH_TAC];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`p:int`; `q:int`; `r:int`; `s:int`; `num_of_int h`] THEN
  SUBGOAL_THEN `&(num_of_int h):int = h` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[GSYM INT_OF_NUM_LT]; ASM_INT_ARITH_TAC]);;

let SL2_POSITIVE_UNIPOTENT_FRAME = prove
 (`!p. p IN group_carrier(special_linear_group integer_ring) /\
       ring_matrix_trace integer_ring p = &2 /\ p$2$1 < p$1$2
       ==> ?r n. r IN group_carrier(special_linear_group integer_ring) /\
                 0 < n /\
                 p = group_conjugation (special_linear_group integer_ring) r
                      (group_pow (special_linear_group integer_ring)
                                 sl2_t n)`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
              RING_MATRIX_TRACE_INTEGER_MAT2; RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SL2_POSITIVE_UNIPOTENT_ENTRIES) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `r:int`; `s:int`; `n:num`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`ring_mat2 p r q s:int^2^2`; `n:num`] THEN
  ASM_SIMP_TAC[IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2; SL2_T_POW;
               SL2_CONJUGATION_UPPER_UNIPOTENT; RING_MAT2_EQ]);;

let SL2_CONJUGATION_T_POW = prove
 (`!r n. r IN group_carrier(special_linear_group integer_ring) /\ 0 < n
         ==> ring_matrix_trace integer_ring
              (group_conjugation (special_linear_group integer_ring) r
                (group_pow (special_linear_group integer_ring) sl2_t n)) =
             &2 /\
             (group_conjugation (special_linear_group integer_ring) r
               (group_pow (special_linear_group integer_ring) sl2_t n))$2$1 <
             (group_conjugation (special_linear_group integer_ring) r
               (group_pow (special_linear_group integer_ring) sl2_t n))$1$2`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
              SL2_T_POW] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`; `n:num`] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[SL2_CONJUGATION_UPPER_UNIPOTENT;
               RING_MATRIX_TRACE_INTEGER_MAT2; RING_MAT2_COMPONENT] THEN
  CONJ_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &n * (a * a + c * c)` MP_TAC THENL
   [MATCH_MP_TAC INT_LT_MUL THEN ASM_REWRITE_TAC[INT_OF_NUM_LT] THEN
    MATCH_MP_TAC(INT_ARITH
     `&0 <= x /\ &0 <= y /\ ~(x = &0 /\ y = &0) ==> &0 < x + y`) THEN
    REWRITE_TAC[INT_LE_SQUARE; INT_ENTIRE] THEN STRIP_TAC THEN
    UNDISCH_TAC `a * d - b * c:int = &1` THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC;
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Integer matrices a of nonzero determinant and the relation a s = s' a     *)
(* between elements s, s' of SL2(Z) (s' is the conjugate of s by a): the     *)
(* relation is multiplicative, each side determines the other, and for a of  *)
(* positive determinant it preserves the positive unipotent elements (for    *)
(* s = 1 + n v (J v)^t the matrix det(a) s' is det(a) + n (a v) (J a v)^t).  *)
(* ------------------------------------------------------------------------- *)

let SL2_POSITIVE_UNIPOTENT_INTERTWINE_ENTRIES = prove
 (`!a11 a12 a21 a22 p q n t11 t12 t21 t22.
        &0 < a11 * a22 - a12 * a21 /\ &0 < n /\ ~(p = &0 /\ q = &0) /\
        a11 * (&1 - n * p * q) + a12 * --(n * q * q) =
        t11 * a11 + t12 * a21 /\
        a11 * (n * p * p) + a12 * (&1 + n * p * q) =
        t11 * a12 + t12 * a22 /\
        a21 * (&1 - n * p * q) + a22 * --(n * q * q) =
        t21 * a11 + t22 * a21 /\
        a21 * (n * p * p) + a22 * (&1 + n * p * q) =
        t21 * a12 + t22 * a22
        ==> t11 + t22 = &2 /\ t21 < t12`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `dt = a11 * a22 - a12 * a21:int` THEN
  SUBGOAL_THEN
   `dt * (t11 + t22) = dt * &2 /\
    dt * t12 = n * (a11 * p + a12 * q) * (a11 * p + a12 * q) /\
    dt * t21 = --(n * (a21 * p + a22 * q) * (a21 * p + a22 * q))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "dt" THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `dt * (t11 + t22):int = dt * &2` THEN
    REWRITE_TAC[INT_EQ_MUL_LCANCEL] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < dt * (t12 - t21)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `&0 < n * ((a11 * p + a12 * q) * (a11 * p + a12 * q) +
                (a21 * p + a22 * q) * (a21 * p + a22 * q))`
    MP_TAC THENL
     [MATCH_MP_TAC INT_LT_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(INT_ARITH
       `&0 <= x /\ &0 <= y /\ ~(x = &0 /\ y = &0) ==> &0 < x + y`) THEN
      REWRITE_TAC[INT_LE_SQUARE; INT_ENTIRE] THEN STRIP_TAC THEN
      UNDISCH_TAC `~(p:int = &0 /\ q = &0)` THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `dt * p:int = &0 /\ dt * q = &0` MP_TAC THENL
       [EXPAND_TAC "dt" THEN
        MAP_EVERY UNDISCH_TAC
         [`a11 * p + a12 * q:int = &0`; `a21 * p + a22 * q:int = &0`] THEN
        CONV_TAC INT_RING;
        REWRITE_TAC[INT_ENTIRE] THEN ASM_INT_ARITH_TAC];
      ASM_REWRITE_TAC[INT_SUB_LDISTRIB] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&0:int`; `t12 - t21:int`; `dt:int`] INT_LT_LMUL_EQ) THEN
  ASM_REWRITE_TAC[INT_MUL_RZERO] THEN INT_ARITH_TAC);;

let SL2_POSITIVE_UNIPOTENT_INTERTWINE = prove
 (`!(a:int^2^2) (s:int^2^2) (s':int^2^2).
        &0 < ring_matrix_det integer_ring a /\
        s IN group_carrier(special_linear_group integer_ring) /\
        ring_matrix_mul integer_ring a s = ring_matrix_mul integer_ring s' a /\
        ring_matrix_trace integer_ring s = &2 /\ s$2$1 < s$1$2
        ==> ring_matrix_trace integer_ring s' = &2 /\ s'$2$1 < s'$1$2`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
              RING_MATRIX_TRACE_INTEGER_MAT2; RING_MAT2_COMPONENT] THEN
  SIMP_TAC[RING_MATRIX_DET_MAT2; RING_MATRIX_MUL_MAT2; INTEGER_RING;
           IN_UNIV; RING_MAT2_EQ; ring_sub; GSYM INT_SUB] THEN
  MAP_EVERY X_GEN_TAC
   [`a11:int`; `a12:int`; `a21:int`; `a22:int`;
    `s11:int`; `s12:int`; `s21:int`; `s22:int`;
    `t11:int`; `t12:int`; `t21:int`; `t22:int`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`s11:int`; `s12:int`; `s21:int`; `s22:int`]
        SL2_POSITIVE_UNIPOTENT_ENTRIES) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `r:int`; `s:int`; `n:num`] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhand(concl th))))) THEN
  MATCH_MP_TAC SL2_POSITIVE_UNIPOTENT_INTERTWINE_ENTRIES THEN
  MAP_EVERY EXISTS_TAC
   [`a11:int`; `a12:int`; `a21:int`; `a22:int`; `p:int`; `q:int`;
    `&n:int`] THEN
  ASM_REWRITE_TAC[INT_OF_NUM_LT] THEN STRIP_TAC THEN
  UNDISCH_TAC `p * s - r * q:int = &1` THEN ASM_REWRITE_TAC[] THEN
  INT_ARITH_TAC);;

let INT_MATRIX_MUL_RCANCEL = prove
 (`!(a:int^2^2) (m:int^2^2) (m':int^2^2).
        ~(ring_matrix_det integer_ring a = &0) /\
        ring_matrix_mul integer_ring m a = ring_matrix_mul integer_ring m' a
        ==> m = m'`,
  REWRITE_TAC[FORALL_RING_MAT2] THEN
  SIMP_TAC[RING_MATRIX_DET_MAT2; RING_MATRIX_MUL_MAT2; INTEGER_RING;
           IN_UNIV; RING_MAT2_EQ; ring_sub; GSYM INT_SUB] THEN
  CONV_TAC INT_RING);;

let INT_MATRIX_MUL_LCANCEL = prove
 (`!(a:int^2^2) (m:int^2^2) (m':int^2^2).
        ~(ring_matrix_det integer_ring a = &0) /\
        ring_matrix_mul integer_ring a m = ring_matrix_mul integer_ring a m'
        ==> m = m'`,
  REWRITE_TAC[FORALL_RING_MAT2] THEN
  SIMP_TAC[RING_MATRIX_DET_MAT2; RING_MATRIX_MUL_MAT2; INTEGER_RING;
           IN_UNIV; RING_MAT2_EQ; ring_sub; GSYM INT_SUB] THEN
  CONV_TAC INT_RING);;

let SL2_INTERTWINE_MUL = prove
 (`!(a:int^2^2) (s:int^2^2) (s':int^2^2) (t:int^2^2) (t':int^2^2).
        ring_matrix_mul integer_ring a s = ring_matrix_mul integer_ring s' a /\
        ring_matrix_mul integer_ring a t = ring_matrix_mul integer_ring t' a
        ==> ring_matrix_mul integer_ring a
              (group_mul (special_linear_group integer_ring) s t) =
            ring_matrix_mul integer_ring
              (group_mul (special_linear_group integer_ring) s' t') a`,
  let th = prove
   (`!(m1:int^2^2) (m2:int^2^2) (m3:int^2^2).
        ring_matrix_mul integer_ring m1 (ring_matrix_mul integer_ring m2 m3) =
        ring_matrix_mul integer_ring (ring_matrix_mul integer_ring m1 m2) m3`,
    REPEAT GEN_TAC THEN MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
    REWRITE_TAC[ring_matrix; INTEGER_RING; IN_UNIV]) in
  REWRITE_TAC[SPECIAL_LINEAR_GROUP] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[th] THEN REWRITE_TAC[GSYM th] THEN ASM_REWRITE_TAC[]);;

let SL2_INTERTWINE_POW = prove
 (`!(a:int^2^2) (s:int^2^2) (s':int^2^2) n.
        ring_matrix_mul integer_ring a s = ring_matrix_mul integer_ring s' a
        ==> ring_matrix_mul integer_ring a
              (group_pow (special_linear_group integer_ring) s n) =
            ring_matrix_mul integer_ring
              (group_pow (special_linear_group integer_ring) s' n) a`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[group_pow] THENL
   [REWRITE_TAC[SPECIAL_LINEAR_GROUP] THEN
    SIMP_TAC[RING_MATRIX_MUL_LID; RING_MATRIX_MUL_RID; ring_matrix;
             INTEGER_RING; IN_UNIV];
    MATCH_MP_TAC SL2_INTERTWINE_MUL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Cusps of a subgroup gm of finite index of SL2(Z). The cusp r(oo), r in    *)
(* SL2(Z), has the width w = sl2_cusp_width gm r: the least w > 0 with       *)
(* r T^w r^-1 in gm; r T^j r^-1 lies in gm exactly for the multiples j of w  *)
(* (SL2_CUSP_WIDTH). The elements sl2_cusp_generator gm r = r T^w r^-1 are   *)
(* the cusp generators of gm: the positive generators of the stabilizers of  *)
(* the cusps in gm, intrinsically the positive unipotent elements of gm      *)
(* that are no proper powers of such elements (IN_SL2_CUSP_GENERATORS).      *)
(* ------------------------------------------------------------------------- *)

let sl2_cusp_width = new_definition
 `sl2_cusp_width gm (r:int^2^2) =
        minimal m. 0 < m /\
                   group_conjugation (special_linear_group integer_ring) r
                     (group_pow (special_linear_group integer_ring) sl2_t m)
                   IN gm`;;

let sl2_cusp_generator = new_definition
 `sl2_cusp_generator gm (r:int^2^2) =
        group_conjugation (special_linear_group integer_ring) r
          (group_pow (special_linear_group integer_ring) sl2_t
                     (sl2_cusp_width gm r))`;;

let sl2_cusp_generators = new_definition
 `sl2_cusp_generators gm =
        IMAGE (sl2_cusp_generator gm)
              (group_carrier(special_linear_group integer_ring))`;;

let SL2_CUSP_WIDTH = prove
 (`!gm r.
        gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        r IN group_carrier(special_linear_group integer_ring)
        ==> 0 < sl2_cusp_width gm r /\
            group_conjugation (special_linear_group integer_ring) r
              (group_pow (special_linear_group integer_ring) sl2_t
                         (sl2_cusp_width gm r)) IN gm /\
            (!m. 0 < m /\ m < sl2_cusp_width gm r
                 ==> ~(group_conjugation (special_linear_group integer_ring)
                         r (group_pow (special_linear_group integer_ring)
                                      sl2_t m) IN gm)) /\
            (!j. group_conjugation (special_linear_group integer_ring) r
                   (group_zpow (special_linear_group integer_ring) sl2_t j)
                 IN gm <=>
                 &(sl2_cusp_width gm r) divides j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_conjugation (special_linear_group integer_ring) r sl2_t IN
    group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_CONJUGATION; SL2_S_T]; ALL_TAC] THEN
  MP_TAC(ISPECL [`special_linear_group integer_ring:(int^2^2)group`;
                 `r:int^2^2`] GROUP_HOMOMORPHISM_CONJUGATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MP_TAC(CONJ
    (MATCH_MP (MATCH_MP GROUP_HOMOMORPHISM_POW th) (CONJUNCT2 SL2_S_T))
    (MATCH_MP (MATCH_MP GROUP_HOMOMORPHISM_ZPOW th) (CONJUNCT2 SL2_S_T)))) THEN
  ABBREV_TAC
   `u = group_conjugation (special_linear_group integer_ring) r sl2_t` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`special_linear_group integer_ring:(int^2^2)group`;
                 `gm:int^2^2->bool`; `u:int^2^2`]
        GROUP_POW_IN_SUBGROUP_FINITE_INDEX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[group_cosets] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP CARD_FINITE_CONG o
      MATCH_MP CARD_EQ_LEFT_RIGHT_COSETS) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `n0:num` STRIP_ASSUME_TAC)] THEN
  MP_TAC(SPEC
   `\m. 0 < m /\
        group_pow (special_linear_group integer_ring) (u:int^2^2) m IN gm`
   MINIMAL) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> ((p <=> q) ==> r)`) THEN
  CONJ_TAC THENL
   [EXISTS_TAC `n0:num` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(minimal m. 0 < m /\
                group_pow (special_linear_group integer_ring) (u:int^2^2) m
                IN gm) =
    sl2_cusp_width gm r`
  SUBST1_TAC THENL
   [REWRITE_TAC[sl2_cusp_width] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC GROUP_ZPOW_IN_SUBGROUP_MINIMAL_DIVIDES THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let SL2_CUSP_WIDTH_TRANSLATE = prove
 (`!gm y r k.
        gm subgroup_of special_linear_group integer_ring /\ y IN gm /\
        r IN group_carrier(special_linear_group integer_ring)
        ==> sl2_cusp_width gm
              (group_mul (special_linear_group integer_ring) y
                (group_mul (special_linear_group integer_ring) r
                  (group_zpow (special_linear_group integer_ring) sl2_t k))) =
            sl2_cusp_width gm r /\
            (!m. group_conjugation (special_linear_group integer_ring)
                  (group_mul (special_linear_group integer_ring) y
                    (group_mul (special_linear_group integer_ring) r
                      (group_zpow (special_linear_group integer_ring)
                                  sl2_t k)))
                  (group_pow (special_linear_group integer_ring) sl2_t m) =
                 group_conjugation (special_linear_group integer_ring) y
                  (group_conjugation (special_linear_group integer_ring) r
                    (group_pow (special_linear_group integer_ring)
                               sl2_t m)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(y:int^2^2) IN group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [GEN_TAC THEN
    ASM_SIMP_TAC[GSYM GROUP_CONJUGATION_CONJUGATION; GROUP_MUL; GROUP_ZPOW;
                 GROUP_POW; SL2_S_T; GROUP_CONJUGATION] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[SL2_T_ZPOW; SL2_T_POW] THEN
    SIMP_TAC[SL2_CONJUGATION_UPPER_UNIPOTENT; RING_MAT2_EQ;
             INT_ARITH `!b:int. &1 * &1 - b * &0 = &1`] THEN
    INT_ARITH_TAC;
    DISCH_TAC THEN ASM_REWRITE_TAC[sl2_cusp_width] THEN
    AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC GROUP_CONJUGATION_IN_SUBGROUP_EQ THEN
    ASM_SIMP_TAC[GROUP_CONJUGATION; GROUP_POW; SL2_S_T]]);;

let SL2_CUSP_GENERATORS_PRIMITIVE = prove
 (`!gm r q k.
        gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        r IN group_carrier(special_linear_group integer_ring) /\
        q IN gm /\ ring_matrix_trace integer_ring q = &2 /\ q$2$1 < q$1$2 /\
        group_pow (special_linear_group integer_ring) q k =
        group_conjugation (special_linear_group integer_ring) r
          (group_pow (special_linear_group integer_ring) sl2_t
                     (sl2_cusp_width gm r))
        ==> k = 1`,
  let lemma = prove
   (`!n k. 0 < n * k /\ (n * k <= n \/ n = 0) ==> k = 1`,
    REPEAT GEN_TAC THEN ASM_CASES_TAC `n = 0` THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; LT_REFL] THEN
    ASM_CASES_TAC `k = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES; LT_REFL] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ARITH_RULE `n = n * 1`] THEN
    ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(q:int^2^2) IN group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `r:int^2^2`] SL2_CUSP_WIDTH) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `w = sl2_cusp_width gm r` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "dv")))) THEN
  MP_TAC(SPEC `q:int^2^2` SL2_POSITIVE_UNIPOTENT_FRAME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r':int^2^2` (X_CHOOSE_THEN `n:num`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "qf"))))) THEN
  SUBGOAL_THEN
   `group_pow (special_linear_group integer_ring) q k =
    group_conjugation (special_linear_group integer_ring) r'
      (group_pow (special_linear_group integer_ring) sl2_t (n * k))`
  ASSUME_TAC THENL
   [USE_THEN "qf" SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`special_linear_group integer_ring:(int^2^2)group`;
      `special_linear_group integer_ring:(int^2^2)group`;
      `group_conjugation (special_linear_group integer_ring) (r':int^2^2)`]
     GROUP_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_CONJUGATION] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`group_pow (special_linear_group integer_ring) sl2_t n`; `k:num`]) THEN
    SIMP_TAC[GROUP_POW; SL2_S_T; GSYM GROUP_POW_MUL] THEN
    DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (special_linear_group integer_ring)
     (group_inv (special_linear_group integer_ring) r) (r':int^2^2) IN
    group_carrier(special_linear_group integer_ring) /\
    group_mul (special_linear_group integer_ring)
     (group_mul (special_linear_group integer_ring)
       (group_inv (special_linear_group integer_ring) r) r')
     (group_pow (special_linear_group integer_ring) sl2_t (n * k)) =
    group_mul (special_linear_group integer_ring)
     (group_pow (special_linear_group integer_ring) sl2_t w)
     (group_mul (special_linear_group integer_ring)
       (group_inv (special_linear_group integer_ring) r) r') /\
    group_mul (special_linear_group integer_ring) r
     (group_mul (special_linear_group integer_ring)
       (group_inv (special_linear_group integer_ring) r) r') = r'`
  MP_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `q /\ p ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                   GROUP_MUL_LID];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (rand o rand) GROUP_CONJUGATION_EQ_CONJUGATION o
      snd) THEN
    ASM_SIMP_TAC[GROUP_POW; SL2_S_T] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `u = group_mul (special_linear_group integer_ring)
         (group_inv (special_linear_group integer_ring) r) (r':int^2^2)` THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`u:int^2^2`; `n * k:num`; `w:num`] SL2_T_POW_INTERTWINE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "com") (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `group_conjugation (special_linear_group integer_ring) r
      (group_pow (special_linear_group integer_ring) sl2_t n) IN gm`
  MP_TAC THENL
   [REMOVE_THEN "com" (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) THEN
    ASM_SIMP_TAC[GROUP_CONJUGATION_CONJUGATION; GROUP_POW; SL2_S_T] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "dv" (MP_TAC o SPEC `&n:int`) THEN
  REWRITE_TAC[GROUP_ZPOW_POW] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM num_divides] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
  UNDISCH_TAC `0 < w` THEN ASM_REWRITE_TAC[] THEN MESON_TAC[lemma]);;

let IN_SL2_CUSP_GENERATORS = prove
 (`!gm p.
        gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)}
        ==> (p IN sl2_cusp_generators gm <=>
             p IN gm /\
             ring_matrix_trace integer_ring p = &2 /\ p$2$1 < p$1$2 /\
             !q k. q IN gm /\ ring_matrix_trace integer_ring q = &2 /\
                   q$2$1 < q$1$2 /\
                   group_pow (special_linear_group integer_ring) q k = p
                   ==> k = 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[sl2_cusp_generators; sl2_cusp_generator; IN_IMAGE] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `r:int^2^2`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`gm:int^2^2->bool`; `r:int^2^2`] SL2_CUSP_WIDTH) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[SL2_CONJUGATION_T_POW] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SL2_CUSP_GENERATORS_PRIMITIVE THEN
    MAP_EVERY EXISTS_TAC [`gm:int^2^2->bool`; `r:int^2^2`; `q:int^2^2`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(p:int^2^2) IN group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(SPEC `p:int^2^2` SL2_POSITIVE_UNIPOTENT_FRAME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int^2^2` (X_CHOOSE_THEN `n:num`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "pf"))))) THEN
  EXISTS_TAC `r:int^2^2` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `r:int^2^2`] SL2_CUSP_WIDTH) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `w = sl2_cusp_width gm r` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (MP_TAC o SPEC `&n:int`)))) THEN
  REWRITE_TAC[GROUP_ZPOW_POW; GSYM num_divides] THEN
  SUBGOAL_THEN
   `group_conjugation (special_linear_group integer_ring) r
     (group_pow (special_linear_group integer_ring) sl2_t n) IN gm`
   (fun th -> REWRITE_TAC[th])
  THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num` SUBST_ALL_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`group_conjugation (special_linear_group integer_ring) r
      (group_pow (special_linear_group integer_ring) sl2_t w)`; `t:num`]) THEN
  ASM_SIMP_TAC[SL2_CONJUGATION_T_POW] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL
     [`special_linear_group integer_ring:(int^2^2)group`;
      `special_linear_group integer_ring:(int^2^2)group`;
      `group_conjugation (special_linear_group integer_ring) (r:int^2^2)`]
     GROUP_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_CONJUGATION] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`group_pow (special_linear_group integer_ring) sl2_t w`; `t:num`]) THEN
    SIMP_TAC[GROUP_POW; SL2_S_T; GSYM GROUP_POW_MUL] THEN
    DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    DISCH_THEN SUBST_ALL_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES]]);;

(* ------------------------------------------------------------------------- *)
(* The cusp sum of a function f on gm: the sum of f over a set of            *)
(* representatives of the cusp generators of gm modulo conjugation by gm     *)
(* (one generator for each cusp of gm; the chosen element of each class).    *)
(* For a function f that is invariant under conjugation by gm on the cusp    *)
(* generators it is the sum of the f(gamma_a) over the cusps a of gm.        *)
(* ------------------------------------------------------------------------- *)

let sl2_cusp_sum = new_definition
 `sl2_cusp_sum (l:A ring) gm (f:int^2^2->A) =
        ring_sum l
         (IMAGE (\p. IMAGE (\y. group_conjugation
                                 (special_linear_group integer_ring) y p) gm)
                (sl2_cusp_generators gm))
         (\c. f(@p. p IN c))`;;

(* ------------------------------------------------------------------------- *)
(* The chosen element of a left coset x h has the inverse k x^-1 with k      *)
(* in h; the conjugates by h of a conjugate by h; the chosen element of a    *)
(* class of conjugates by h.                                                 *)
(* ------------------------------------------------------------------------- *)

let LEFT_COSET_REPRESENTATIVE_INV = prove
 (`!G h (x:A).
        h subgroup_of G /\ x IN group_carrier G
        ==> ?k. k IN h /\
                group_inv G (@y. y IN left_coset G x h) =
                group_mul G k (group_inv G x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `x:A`]
        LEFT_COSET_REPRESENTATIVE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `p = @y:A. y IN left_coset G x h` THEN STRIP_TAC THEN
  EXISTS_TAC `group_inv G (group_mul G (group_inv G x) (p:A))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(p:A) IN left_coset G x h` THEN
    ASM_SIMP_TAC[IN_LEFT_COSET; SUBGROUP_OF_IMP_SUBSET];
    GROUP_TAC]);;

let GROUP_CONJUGATION_CLASS_EQ = prove
 (`!G h (y:A) p.
        h subgroup_of G /\ y IN h /\ p IN group_carrier G
        ==> IMAGE (\z. group_conjugation G z (group_conjugation G y p)) h =
            IMAGE (\z. group_conjugation G z p) h`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!z:A. z IN h ==> z IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `q:A` THEN
  EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
  (SUBGOAL_THEN `(z:A) IN group_carrier G` ASSUME_TAC THENL
    [ASM_SIMP_TAC[]; ALL_TAC]) THENL
   [EXISTS_TAC `group_mul G z (y:A)` THEN
    ASM_SIMP_TAC[IN_SUBGROUP_MUL; GROUP_CONJUGATION_CONJUGATION];
    EXISTS_TAC `group_mul G z (group_inv G (y:A))` THEN
    ASM_SIMP_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV;
                 GROUP_CONJUGATION_CONJUGATION; GROUP_MUL; GROUP_INV] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                 GROUP_MUL_RID]]);;

let GROUP_CONJUGATION_CLASS_CHOICE = prove
 (`!G h (p:A).
        h subgroup_of G /\ p IN group_carrier G
        ==> ?y. y IN h /\
                (@q. q IN IMAGE (\z. group_conjugation G z p) h) =
                group_conjugation G y p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\q:A. q IN IMAGE (\z. group_conjugation G z p) h`; `p:A`]
        SELECT_AX) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `group_id G:A` THEN
    ASM_SIMP_TAC[IN_SUBGROUP_ID; GROUP_CONJUGATION_BY_ID];
    ALL_TAC] THEN
  SPEC_TAC(`@q:A. q IN IMAGE (\z. group_conjugation G z p) h`,`q0:A`) THEN
  REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The cusp generator at y r T^j (y in gm) is the conjugate by y of the one  *)
(* at r; conversely two frames r, r' whose cusp generators are conjugate     *)
(* under gm differ by r' = y r T^j with y in gm and 0 <= j < width (gm       *)
(* contains -1), and the cosets gm r T^j, 0 <= j < width, are distinct.      *)
(* ------------------------------------------------------------------------- *)

let SL2_CUSP_GENERATOR_TRANSLATE = prove
 (`!gm y r j.
        gm subgroup_of special_linear_group integer_ring /\ y IN gm /\
        r IN group_carrier(special_linear_group integer_ring)
        ==> sl2_cusp_generator gm
              (group_mul (special_linear_group integer_ring) y
                (group_mul (special_linear_group integer_ring) r
                  (group_pow (special_linear_group integer_ring) sl2_t j))) =
            group_conjugation (special_linear_group integer_ring) y
              (sl2_cusp_generator gm r)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sl2_cusp_generator] THEN
  MP_TAC(SPECL [`gm:int^2^2->bool`; `y:int^2^2`; `r:int^2^2`; `&j:int`]
        SL2_CUSP_WIDTH_TRANSLATE) THEN
  ASM_REWRITE_TAC[GROUP_ZPOW_POW] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (fun th -> REWRITE_TAC[th])));;

let SL2_CUSP_GENERATOR_FIBRE = prove
 (`!gm r r'.
        gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        ring_mat2 (-- &1) (&0) (&0) (-- &1) IN gm /\
        r IN group_carrier(special_linear_group integer_ring) /\
        r' IN group_carrier(special_linear_group integer_ring) /\
        sl2_cusp_generator gm r' IN
        IMAGE (\y. group_conjugation (special_linear_group integer_ring) y
                     (sl2_cusp_generator gm r)) gm
        ==> ?y j. y IN gm /\ j < sl2_cusp_width gm r /\
                  r' = group_mul (special_linear_group integer_ring) y
                        (group_mul (special_linear_group integer_ring) r
                          (group_pow (special_linear_group integer_ring)
                                     sl2_t j))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sl2_cusp_generator; IN_IMAGE] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!z:int^2^2. z IN gm
                ==> z IN group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
    ring_mat2 (-- &1) (&0) (&0) (-- &1) IN
    group_carrier(special_linear_group integer_ring)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `r:int^2^2`] SL2_CUSP_WIDTH) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `w = sl2_cusp_width gm r` THEN
  ABBREV_TAC `w' = sl2_cusp_width gm r'` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "dv")))) THEN
  SUBGOAL_THEN
   `group_mul (special_linear_group integer_ring)
     (group_inv (special_linear_group integer_ring)
       (group_mul (special_linear_group integer_ring) x r)) (r':int^2^2) IN
    group_carrier(special_linear_group integer_ring) /\
    group_mul (special_linear_group integer_ring)
     (group_mul (special_linear_group integer_ring)
       (group_inv (special_linear_group integer_ring)
         (group_mul (special_linear_group integer_ring) x r)) r')
     (group_pow (special_linear_group integer_ring) sl2_t w') =
    group_mul (special_linear_group integer_ring)
     (group_pow (special_linear_group integer_ring) sl2_t w)
     (group_mul (special_linear_group integer_ring)
       (group_inv (special_linear_group integer_ring)
         (group_mul (special_linear_group integer_ring) x r)) r') /\
    group_mul (special_linear_group integer_ring)
     (group_mul (special_linear_group integer_ring) x r)
     (group_mul (special_linear_group integer_ring)
       (group_inv (special_linear_group integer_ring)
         (group_mul (special_linear_group integer_ring) x r)) r') = r'`
  MP_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `q /\ p ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL; GROUP_MUL_RINV;
                   GROUP_MUL_LID];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (rand o rand) GROUP_CONJUGATION_EQ_CONJUGATION o
      snd) THEN
    ASM_SIMP_TAC[GROUP_POW; SL2_S_T; GROUP_MUL] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GSYM GROUP_CONJUGATION_CONJUGATION; GROUP_POW; SL2_S_T];
    ALL_TAC] THEN
  ABBREV_TAC
   `u = group_mul (special_linear_group integer_ring)
         (group_inv (special_linear_group integer_ring)
           (group_mul (special_linear_group integer_ring) x r))
         (r':int^2^2)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rr"))) THEN
  MP_TAC(SPECL [`u:int^2^2`; `w':num`; `w:num`] SL2_T_POW_INTERTWINE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int` (LABEL_TAC "uk") o
    CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `?y1. y1 IN gm /\
         r' = group_mul (special_linear_group integer_ring)
               (group_mul (special_linear_group integer_ring) y1 r)
               (group_zpow (special_linear_group integer_ring) sl2_t k)`
  MP_TAC THENL
   [REMOVE_THEN "uk" (DISJ_CASES_THEN SUBST_ALL_TAC) THENL
     [EXISTS_TAC `x:int^2^2` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC
       `group_mul (special_linear_group integer_ring)
          (ring_mat2 (-- &1) (&0) (&0) (-- &1)) (x:int^2^2)` THEN
      ASM_SIMP_TAC[IN_SUBGROUP_MUL] THEN
      REMOVE_THEN "rr" (SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_ZPOW; SL2_S_T] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      MP_TAC(SPEC `group_mul (special_linear_group integer_ring) x
                     (r:int^2^2)`
        (CONJUNCT1(CONJUNCT2 SL2_INTEGER_NEG_CENTRAL))) THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC]];
    REMOVE_THEN "rr" (K ALL_TAC) THEN REMOVE_THEN "uk" (K ALL_TAC)] THEN
  DISCH_THEN(X_CHOOSE_THEN `y1:int^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(y1:int^2^2) IN group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:int`; `&w:int`] INT_DIVISION) THEN
  ASM_SIMP_TAC[INT_OF_NUM_EQ; ARITH_RULE `0 < w ==> ~(w = 0)`;
               INT_ABS_NUM] THEN
  MAP_EVERY ABBREV_TAC [`q = k div &w`; `s = k rem &w`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?j. s:int = &j` (X_CHOOSE_THEN `j:num` SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[INT_OF_NUM_OF_INT]; ALL_TAC] THEN
  USE_THEN "dv" (MP_TAC o SPEC `&w * q:int`) THEN
  REWRITE_TAC[INTEGER_RULE `!w q:int. w divides w * q`] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`group_mul (special_linear_group integer_ring) y1
      (group_conjugation (special_linear_group integer_ring) r
        (group_zpow (special_linear_group integer_ring) sl2_t (&w * q)))`;
    `j:num`] THEN
  ASM_SIMP_TAC[IN_SUBGROUP_MUL] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[GSYM INT_OF_NUM_LT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_zpow (special_linear_group integer_ring) sl2_t (q * &w + &j) =
    group_mul (special_linear_group integer_ring)
     (group_zpow (special_linear_group integer_ring) sl2_t (&w * q))
     (group_pow (special_linear_group integer_ring) sl2_t j)`
  SUBST1_TAC THENL
   [SIMP_TAC[GROUP_ZPOW_ADD; SL2_S_T; GROUP_ZPOW_POW; INT_MUL_SYM];
    ALL_TAC] THEN
  REWRITE_TAC[group_conjugation] THEN
  SUBGOAL_THEN
   `group_zpow (special_linear_group integer_ring) sl2_t (&w * q) IN
    group_carrier(special_linear_group integer_ring) /\
    group_pow (special_linear_group integer_ring) sl2_t j IN
    group_carrier(special_linear_group integer_ring)`
  MP_TAC THENL [SIMP_TAC[GROUP_ZPOW; GROUP_POW; SL2_S_T]; ALL_TAC] THEN
  ABBREV_TAC
   `zq = group_zpow (special_linear_group integer_ring) sl2_t (&w * q)` THEN
  ABBREV_TAC
   `tj = group_pow (special_linear_group integer_ring) sl2_t j` THEN
  STRIP_TAC THEN GROUP_TAC);;

let SL2_CUSP_COSET_INJECTIVE = prove
 (`!gm r i j.
        gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        r IN group_carrier(special_linear_group integer_ring) /\
        i < sl2_cusp_width gm r /\ j < sl2_cusp_width gm r /\
        left_coset (special_linear_group integer_ring)
         (group_inv (special_linear_group integer_ring)
           (group_mul (special_linear_group integer_ring) r
             (group_pow (special_linear_group integer_ring) sl2_t i))) gm =
        left_coset (special_linear_group integer_ring)
         (group_inv (special_linear_group integer_ring)
           (group_mul (special_linear_group integer_ring) r
             (group_pow (special_linear_group integer_ring) sl2_t j))) gm
        ==> i = j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_pow (special_linear_group integer_ring) sl2_t i IN
    group_carrier(special_linear_group integer_ring) /\
    group_pow (special_linear_group integer_ring) sl2_t j IN
    group_carrier(special_linear_group integer_ring)`
  STRIP_ASSUME_TAC THENL [SIMP_TAC[GROUP_POW; SL2_S_T]; ALL_TAC] THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `r:int^2^2`] SL2_CUSP_WIDTH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `&i - &j:int` o last o CONJUNCTS) THEN
  SUBGOAL_THEN
   `group_conjugation (special_linear_group integer_ring) r
     (group_zpow (special_linear_group integer_ring) sl2_t (&i - &j)) IN gm`
   (fun th -> REWRITE_TAC[th])
  THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[LEFT_COSET_EQ; GROUP_INV; GROUP_MUL] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    SIMP_TAC[GROUP_ZPOW_SUB; SL2_S_T; GROUP_ZPOW_POW; group_div;
             group_conjugation] THEN
    ABBREV_TAC
     `ti = group_pow (special_linear_group integer_ring) sl2_t i` THEN
    ABBREV_TAC
     `tj = group_pow (special_linear_group integer_ring) sl2_t j` THEN
    GROUP_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN
  REWRITE_TAC[INT_ABS_NUM; GSYM INT_OF_NUM_EQ] THEN
  MAP_EVERY (MP_TAC o C SPEC INT_POS) [`i:num`; `j:num`] THEN
  MAP_EVERY UNDISCH_TAC
   [`i < sl2_cusp_width gm r`; `j < sl2_cusp_width gm r`] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The classes of cusp generators are the images of the cosets gm r: the     *)
(* coset c (a left coset x gm, read as the right coset gm x^-1 as in         *)
(* group_coset_sum) goes to the class of the cusp generator at the inverse   *)
(* of its chosen element; the fibre over the class at r is the T-orbit       *)
(* {gm r T^j | j < width}. So there are finitely many classes.               *)
(* ------------------------------------------------------------------------- *)

let SL2_CUSP_CLASSES_AS_IMAGE = prove
 (`!gm. gm subgroup_of special_linear_group integer_ring
        ==> IMAGE (\p. IMAGE (\y. group_conjugation
                                    (special_linear_group integer_ring) y p)
                             gm)
                  (sl2_cusp_generators gm) =
            IMAGE (\c. IMAGE (\y. group_conjugation
                                   (special_linear_group integer_ring) y
                                   (sl2_cusp_generator gm
                                     (group_inv
                                       (special_linear_group integer_ring)
                                       (@z. z IN c)))) gm)
                  {left_coset (special_linear_group integer_ring) x gm | x |
                   x IN group_carrier(special_linear_group integer_ring)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; sl2_cusp_generators] THEN
    X_GEN_TAC `r:int^2^2` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC
     `left_coset (special_linear_group integer_ring)
        (group_inv (special_linear_group integer_ring) (r:int^2^2)) gm` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `group_inv (special_linear_group integer_ring)
                            (r:int^2^2)` THEN
      ASM_SIMP_TAC[GROUP_INV]] THEN
    MP_TAC(ISPECL
     [`special_linear_group integer_ring:(int^2^2)group`;
      `gm:int^2^2->bool`;
      `group_inv (special_linear_group integer_ring) (r:int^2^2)`]
     LEFT_COSET_REPRESENTATIVE_INV) THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:int^2^2`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    MP_TAC(SPECL [`gm:int^2^2->bool`; `k:int^2^2`; `r:int^2^2`; `0`]
          SL2_CUSP_GENERATOR_TRANSLATE) THEN
    ASM_SIMP_TAC[group_pow; GROUP_MUL_RID] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_CONJUGATION_CLASS_EQ THEN
    ASM_REWRITE_TAC[sl2_cusp_generator] THEN
    ASM_SIMP_TAC[GROUP_CONJUGATION; GROUP_POW; SL2_S_T];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC
     `sl2_cusp_generator gm
       (group_inv (special_linear_group integer_ring)
         (@z. z IN left_coset (special_linear_group integer_ring)
                               (x:int^2^2) gm))` THEN
    REWRITE_TAC[sl2_cusp_generators] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    MATCH_MP_TAC GROUP_INV THEN
    MP_TAC(ISPECL
     [`special_linear_group integer_ring:(int^2^2)group`;
      `gm:int^2^2->bool`; `x:int^2^2`] LEFT_COSET_REPRESENTATIVE) THEN
    ASM_SIMP_TAC[]]);;

let FINITE_SL2_CUSP_CLASSES = prove
 (`!gm. gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)}
        ==> FINITE(IMAGE (\p. IMAGE (\y. group_conjugation
                                    (special_linear_group integer_ring) y p)
                                    gm)
                         (sl2_cusp_generators gm))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SL2_CUSP_CLASSES_AS_IMAGE; FINITE_IMAGE]);;

let SL2_CUSP_CLASS_FIBRE = prove
 (`!gm r0.
        gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        ring_mat2 (-- &1) (&0) (&0) (-- &1) IN gm /\
        r0 IN group_carrier(special_linear_group integer_ring)
        ==> {c | c IN {left_coset (special_linear_group integer_ring) x gm |
                       x | x IN group_carrier
                                 (special_linear_group integer_ring)} /\
                 IMAGE (\y. group_conjugation
                              (special_linear_group integer_ring) y
                              (sl2_cusp_generator gm
                                (group_inv (special_linear_group integer_ring)
                                           (@z. z IN c)))) gm =
                 IMAGE (\y. group_conjugation
                              (special_linear_group integer_ring) y
                              (sl2_cusp_generator gm r0)) gm} =
            IMAGE (\j. left_coset (special_linear_group integer_ring)
                        (group_inv (special_linear_group integer_ring)
                          (group_mul (special_linear_group integer_ring) r0
                            (group_pow (special_linear_group integer_ring)
                                       sl2_t j))) gm)
                  {j | j < sl2_cusp_width gm r0}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!z:int^2^2. z IN gm
                ==> z IN group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `c:int^2^2->bool` THEN
    DISCH_THEN(fun th -> MP_TAC(CONJUNCT2 th) THEN MP_TAC(CONJUNCT1 th)) THEN
    DISCH_THEN(X_CHOOSE_THEN `x:int^2^2`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    MP_TAC(ISPECL
     [`special_linear_group integer_ring:(int^2^2)group`;
      `gm:int^2^2->bool`; `x:int^2^2`] LEFT_COSET_REPRESENTATIVE) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `z0 = @z:int^2^2.
              z IN left_coset (special_linear_group integer_ring) x gm` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
    DISCH_THEN(LABEL_TAC "ceq") THEN
    MP_TAC(ISPECL
     [`gm:int^2^2->bool`; `r0:int^2^2`;
      `group_inv (special_linear_group integer_ring) (z0:int^2^2)`]
     SL2_CUSP_GENERATOR_FIBRE) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN ANTS_TAC THENL
     [USE_THEN "ceq" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC
       `group_id (special_linear_group integer_ring):int^2^2` THEN
      ASM_SIMP_TAC[IN_SUBGROUP_ID] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC GROUP_CONJUGATION_BY_ID THEN
      REWRITE_TAC[sl2_cusp_generator] THEN
      ASM_SIMP_TAC[GROUP_CONJUGATION; GROUP_POW; SL2_S_T; GROUP_INV];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:int^2^2` (X_CHOOSE_THEN `j:num`
      STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `group_mul (special_linear_group integer_ring) r0
        (group_pow (special_linear_group integer_ring) sl2_t j) IN
      group_carrier(special_linear_group integer_ring) /\
      (y:int^2^2) IN group_carrier(special_linear_group integer_ring)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL; GROUP_POW; SL2_S_T]; ALL_TAC] THEN
    ASM_SIMP_TAC[LEFT_COSET_EQ; GROUP_INV] THEN
    ABBREV_TAC
     `a = group_mul (special_linear_group integer_ring) r0
           (group_pow (special_linear_group integer_ring) sl2_t j)` THEN
    SUBGOAL_THEN
     `group_mul (special_linear_group integer_ring)
       (group_mul (special_linear_group integer_ring) y a)
       (group_inv (special_linear_group integer_ring) a) = (y:int^2^2)`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    GROUP_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_mul (special_linear_group integer_ring) r0
      (group_pow (special_linear_group integer_ring) sl2_t j) IN
    group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL; GROUP_POW; SL2_S_T]; ALL_TAC] THEN
  CONJ_TAC THENL
   [EXISTS_TAC
     `group_inv (special_linear_group integer_ring)
       (group_mul (special_linear_group integer_ring) r0
         (group_pow (special_linear_group integer_ring) sl2_t j))` THEN
    ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`special_linear_group integer_ring:(int^2^2)group`;
    `gm:int^2^2->bool`;
    `group_inv (special_linear_group integer_ring)
      (group_mul (special_linear_group integer_ring) r0
        (group_pow (special_linear_group integer_ring) sl2_t j))`]
   LEFT_COSET_REPRESENTATIVE_INV) THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  ASM_SIMP_TAC[SL2_CUSP_GENERATOR_TRANSLATE] THEN
  MATCH_MP_TAC GROUP_CONJUGATION_CLASS_EQ THEN
  ASM_REWRITE_TAC[sl2_cusp_generator] THEN
  ASM_SIMP_TAC[GROUP_CONJUGATION; GROUP_POW; SL2_S_T]);;

(* ------------------------------------------------------------------------- *)
(* The bridge between cusp sums and sums over the cosets: if kappa, at       *)
(* r T^m r^-1 in gm, is the sum of the function f on gm\SL2(Z) over the      *)
(* m points gm r T^j, then the cusp sum of kappa is the sum of f over all    *)
(* of gm\SL2(Z) (the T-orbits partition the cosets).                         *)
(* ------------------------------------------------------------------------- *)

let SL2_CUSP_SUM_COSET_SUM = prove
 (`!(l:A ring) gm (f:int^2^2->A) kappa.
        gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        ring_mat2 (-- &1) (&0) (&0) (-- &1) IN gm /\
        (!y x. y IN gm /\
               x IN group_carrier(special_linear_group integer_ring)
               ==> f(group_mul (special_linear_group integer_ring) y x) =
                   f x) /\
        (!r m. r IN group_carrier(special_linear_group integer_ring) /\
               0 < m /\
               group_conjugation (special_linear_group integer_ring) r
                (group_pow (special_linear_group integer_ring) sl2_t m) IN gm
               ==> kappa(group_conjugation (special_linear_group integer_ring)
                          r (group_pow (special_linear_group integer_ring)
                                       sl2_t m)) =
                   ring_sum l {j | j < m}
                    (\j. f(group_mul (special_linear_group integer_ring) r
                            (group_pow (special_linear_group integer_ring)
                                       sl2_t j))))
        ==> sl2_cusp_sum l gm kappa =
            group_coset_sum (special_linear_group integer_ring) gm
                            (ring_additive_group l) f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!z:int^2^2. z IN gm
                ==> z IN group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[sl2_cusp_sum; group_coset_sum; GROUP_SUM_RING_ADDITIVE_GROUP;
               SL2_CUSP_CLASSES_AS_IMAGE] THEN
  MP_TAC(ISPECL
   [`l:A ring`;
    `\c:int^2^2->bool.
        IMAGE (\y. group_conjugation (special_linear_group integer_ring) y
                    (sl2_cusp_generator gm
                      (group_inv (special_linear_group integer_ring)
                                 (@z. z IN c)))) gm`;
    `\c:int^2^2->bool.
        (f:int^2^2->A)(group_inv (special_linear_group integer_ring)
                                 (@y. y IN c))`;
    `{left_coset (special_linear_group integer_ring) x (gm:int^2^2->bool) |
      x | x IN group_carrier(special_linear_group integer_ring)}`]
   RING_SUM_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN
  REWRITE_TAC[FORALL_IN_IMAGE; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `x0:int^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_inv (special_linear_group integer_ring)
     (@z. z IN left_coset (special_linear_group integer_ring)
                          (x0:int^2^2) gm) IN
    group_carrier(special_linear_group integer_ring)`
  MP_TAC THENL
   [MATCH_MP_TAC GROUP_INV THEN
    MP_TAC(ISPECL
     [`special_linear_group integer_ring:(int^2^2)group`;
      `gm:int^2^2->bool`; `x0:int^2^2`] LEFT_COSET_REPRESENTATIVE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `r0 = group_inv (special_linear_group integer_ring)
          (@z. z IN left_coset (special_linear_group integer_ring)
                               (x0:int^2^2) gm)` THEN
  DISCH_TAC THEN ASM_SIMP_TAC[SL2_CUSP_CLASS_FIBRE] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SL2_CUSP_COSET_INJECTIVE THEN
    MAP_EVERY EXISTS_TAC [`gm:int^2^2->bool`; `r0:int^2^2`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF] THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `r0:int^2^2`] SL2_CUSP_WIDTH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  MP_TAC(ISPECL
   [`special_linear_group integer_ring:(int^2^2)group`;
    `gm:int^2^2->bool`; `sl2_cusp_generator gm r0`]
   GROUP_CONJUGATION_CLASS_CHOICE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[sl2_cusp_generator] THEN
    ASM_SIMP_TAC[GROUP_CONJUGATION; GROUP_POW; SL2_S_T];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:int^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN
   `(y0:int^2^2) IN group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[sl2_cusp_generator] THEN
  ASM_SIMP_TAC[GROUP_CONJUGATION_CONJUGATION; GROUP_POW; SL2_S_T] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`group_mul (special_linear_group integer_ring) y0 (r0:int^2^2)`;
    `sl2_cusp_width gm r0`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL] THEN
    ASM_SIMP_TAC[GSYM GROUP_CONJUGATION_CONJUGATION; GROUP_POW; SL2_S_T] THEN
    ASM_SIMP_TAC[GROUP_CONJUGATION_IN_SUBGROUP_EQ; GROUP_CONJUGATION;
                 GROUP_POW; SL2_S_T];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_pow (special_linear_group integer_ring) sl2_t j IN
    group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL [SIMP_TAC[GROUP_POW; SL2_S_T]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (special_linear_group integer_ring) r0
      (group_pow (special_linear_group integer_ring) sl2_t j) IN
    group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`special_linear_group integer_ring:(int^2^2)group`;
    `gm:int^2^2->bool`;
    `group_inv (special_linear_group integer_ring)
      (group_mul (special_linear_group integer_ring) r0
        (group_pow (special_linear_group integer_ring) sl2_t j))`]
   LEFT_COSET_REPRESENTATIVE_INV) THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC] THEN
  TRANS_TAC EQ_TRANS
   `(f:int^2^2->A)
     (group_mul (special_linear_group integer_ring) r0
       (group_pow (special_linear_group integer_ring) sl2_t j))` THEN
  CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN
  FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Conjugation by an integer matrix a of positive determinant: for           *)
(* subgroups gm2, gm of SL2(Z) with a gm2 = gm a (every s in gm2 has an s'   *)
(* in gm with a s = s' a, and conversely) the relation a s = s' a is an      *)
(* isomorphism of gm2 onto gm that carries the cusp generators of gm2 onto   *)
(* those of gm (they are characterized intrinsically, and the relation       *)
(* preserves positivity) and the classes onto the classes; so the cusp sum   *)
(* of a function on gm that is invariant under conjugation on the cusp       *)
(* generators equals the cusp sum of the transported function.               *)
(* ------------------------------------------------------------------------- *)

let SL2_INTERTWINE_INV = prove
 (`!(a:int^2^2) (s:int^2^2) (s':int^2^2).
        s IN group_carrier(special_linear_group integer_ring) /\
        s' IN group_carrier(special_linear_group integer_ring) /\
        ring_matrix_mul integer_ring a s = ring_matrix_mul integer_ring s' a
        ==> ring_matrix_mul integer_ring a
              (group_inv (special_linear_group integer_ring) s) =
            ring_matrix_mul integer_ring
              (group_inv (special_linear_group integer_ring) s') a`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
  POP_ASSUM MP_TAC THEN
  SIMP_TAC[RING_MATRIX_MUL_MAT2; INTEGER_RING; IN_UNIV; RING_MAT2_EQ] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING);;

let SL2_INTERTWINE_CONJUGATION = prove
 (`!(a:int^2^2) (x2:int^2^2) (x:int^2^2) (p2:int^2^2) (p:int^2^2).
        x2 IN group_carrier(special_linear_group integer_ring) /\
        x IN group_carrier(special_linear_group integer_ring) /\
        ring_matrix_mul integer_ring a x2 = ring_matrix_mul integer_ring x a /\
        ring_matrix_mul integer_ring a p2 = ring_matrix_mul integer_ring p a
        ==> ring_matrix_mul integer_ring a
              (group_conjugation (special_linear_group integer_ring) x2 p2) =
            ring_matrix_mul integer_ring
              (group_conjugation (special_linear_group integer_ring) x p) a`,
  REWRITE_TAC[group_conjugation] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SL2_INTERTWINE_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SL2_INTERTWINE_MUL THEN ASM_SIMP_TAC[SL2_INTERTWINE_INV]);;

let SL2_POSITIVE_UNIPOTENT_INTERTWINE_EQ = prove
 (`!(a:int^2^2) (s:int^2^2) (s':int^2^2).
        &0 < ring_matrix_det integer_ring a /\
        s IN group_carrier(special_linear_group integer_ring) /\
        s' IN group_carrier(special_linear_group integer_ring) /\
        ring_matrix_mul integer_ring a s = ring_matrix_mul integer_ring s' a
        ==> (ring_matrix_trace integer_ring s = &2 /\ s$2$1 < s$1$2 <=>
             ring_matrix_trace integer_ring s' = &2 /\ s'$2$1 < s'$1$2)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC SL2_POSITIVE_UNIPOTENT_INTERTWINE THEN
    MAP_EVERY EXISTS_TAC [`a:int^2^2`; `s:int^2^2`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SL2_POSITIVE_UNIPOTENT_INTERTWINE THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mat2 ((a:int^2^2)$2$2) (--(a$1$2)) (--(a$2$1)) (a$1$1):int^2^2`;
    `s':int^2^2`] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC
   [`ring_matrix_mul integer_ring (a:int^2^2) s =
     ring_matrix_mul integer_ring s' a`;
    `&0 < ring_matrix_det integer_ring (a:int^2^2)`] THEN
  MAP_EVERY (fun v -> SPEC_TAC(v,v))
   [`s':int^2^2`; `s:int^2^2`; `a:int^2^2`] THEN
  REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT] THEN
  SIMP_TAC[RING_MATRIX_DET_MAT2; RING_MATRIX_MUL_MAT2; INTEGER_RING;
           IN_UNIV; RING_MAT2_EQ; ring_sub; GSYM INT_SUB] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC) THEN
  CONJ_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (INT_ARITH `&0 < x ==> ~(x = &0)`)) THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING);;

let SL2_CUSP_GENERATORS_INTERTWINE = prove
 (`!(a:int^2^2) gm gm2 p2 p.
        gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        gm2 subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm2 | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        &0 < ring_matrix_det integer_ring a /\
        (!s. s IN gm2
             ==> ?s'. s' IN gm /\
                      ring_matrix_mul integer_ring a s =
                      ring_matrix_mul integer_ring s' a) /\
        (!s'. s' IN gm
              ==> ?s. s IN gm2 /\
                      ring_matrix_mul integer_ring a s =
                      ring_matrix_mul integer_ring s' a) /\
        p2 IN gm2 /\ p IN gm /\
        ring_matrix_mul integer_ring a p2 = ring_matrix_mul integer_ring p a
        ==> (p2 IN sl2_cusp_generators gm2 <=> p IN sl2_cusp_generators gm)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "s21")
       (CONJUNCTS_THEN2 (LABEL_TAC "s12") STRIP_ASSUME_TAC))))))) THEN
  SUBGOAL_THEN
   `(!z:int^2^2. z IN gm
         ==> z IN group_carrier(special_linear_group integer_ring)) /\
    (!z:int^2^2. z IN gm2
         ==> z IN group_carrier(special_linear_group integer_ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_matrix_det integer_ring (a:int^2^2) = &0)`
  ASSUME_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[IN_SL2_CUSP_GENERATORS] THEN
  MP_TAC(SPECL [`a:int^2^2`; `p2:int^2^2`; `p:int^2^2`]
        SL2_POSITIVE_UNIPOTENT_INTERTWINE_EQ) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC
   `ring_matrix_trace integer_ring (p:int^2^2) = &2 /\ p$2$1 < p$1$2` THEN
  ASM_REWRITE_TAC[CONJ_ASSOC] THEN
  EQ_TAC THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`q:int^2^2`; `k:num`] THEN STRIP_TAC THENL
   [REMOVE_THEN "s12" (MP_TAC o SPEC `q:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `q2:int^2^2` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`q2:int^2^2`; `k:num`]) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`a:int^2^2`; `q2:int^2^2`; `q:int^2^2`]
          SL2_POSITIVE_UNIPOTENT_INTERTWINE_EQ) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INT_MATRIX_MUL_LCANCEL THEN EXISTS_TAC `a:int^2^2` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`a:int^2^2`; `q2:int^2^2`; `q:int^2^2`; `k:num`]
          SL2_INTERTWINE_POW) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    REMOVE_THEN "s21" (MP_TAC o SPEC `q:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `q':int^2^2` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`q':int^2^2`; `k:num`]) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`a:int^2^2`; `q:int^2^2`; `q':int^2^2`]
          SL2_POSITIVE_UNIPOTENT_INTERTWINE_EQ) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INT_MATRIX_MUL_RCANCEL THEN EXISTS_TAC `a:int^2^2` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`a:int^2^2`; `q:int^2^2`; `q':int^2^2`; `k:num`]
          SL2_INTERTWINE_POW) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

let SL2_CUSP_GENERATORS_SUBSET = prove
 (`!gm p.
        gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        p IN sl2_cusp_generators gm
        ==> p IN gm /\
            p IN group_carrier(special_linear_group integer_ring)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`gm:int^2^2->bool`; `p:int^2^2`] IN_SL2_CUSP_GENERATORS) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]);;

let SL2_CUSP_CLASS_INTERTWINE = prove
 (`!(a:int^2^2) gm gm2 p2 p.
        gm subgroup_of special_linear_group integer_ring /\
        gm2 subgroup_of special_linear_group integer_ring /\
        ~(ring_matrix_det integer_ring a = &0) /\
        (!s. s IN gm2
             ==> ?s'. s' IN gm /\
                      ring_matrix_mul integer_ring a s =
                      ring_matrix_mul integer_ring s' a) /\
        (!s'. s' IN gm
              ==> ?s. s IN gm2 /\
                      ring_matrix_mul integer_ring a s =
                      ring_matrix_mul integer_ring s' a) /\
        p IN gm /\
        ring_matrix_mul integer_ring a p2 = ring_matrix_mul integer_ring p a
        ==> {q | q IN gm /\
                 ?q2. q2 IN IMAGE (\y. group_conjugation
                                   (special_linear_group integer_ring) y p2)
                                  gm2 /\
                      ring_matrix_mul integer_ring a q2 =
                      ring_matrix_mul integer_ring q a} =
            IMAGE (\y. group_conjugation
                         (special_linear_group integer_ring) y p) gm`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "s21")
     (CONJUNCTS_THEN2 (LABEL_TAC "s12") STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN
   `(!z:int^2^2. z IN gm
         ==> z IN group_carrier(special_linear_group integer_ring)) /\
    (!z:int^2^2. z IN gm2
         ==> z IN group_carrier(special_linear_group integer_ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(p:int^2^2) IN group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
  X_GEN_TAC `q:int^2^2` THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `q2:int^2^2`
     (fun th -> MP_TAC(CONJUNCT2 th) THEN MP_TAC(CONJUNCT1 th)))) THEN
    DISCH_THEN(X_CHOOSE_THEN `x2:int^2^2`
     (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
    DISCH_TAC THEN
    REMOVE_THEN "s21" (MP_TAC o SPEC `x2:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:int^2^2` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `x:int^2^2` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INT_MATRIX_MUL_RCANCEL THEN EXISTS_TAC `a:int^2^2` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`a:int^2^2`; `x2:int^2^2`; `x:int^2^2`; `p2:int^2^2`;
                  `p:int^2^2`] SL2_INTERTWINE_CONJUGATION) THEN
    ASM_SIMP_TAC[] THEN MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `x:int^2^2`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    REMOVE_THEN "s12" (MP_TAC o SPEC `x:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x2:int^2^2` STRIP_ASSUME_TAC) THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_CONJUGATION_IN_SUBGROUP_EQ]; ALL_TAC] THEN
    EXISTS_TAC
     `group_conjugation (special_linear_group integer_ring)
        (x2:int^2^2) p2` THEN
    CONJ_TAC THENL
     [EXISTS_TAC `x2:int^2^2` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SL2_INTERTWINE_CONJUGATION THEN ASM_SIMP_TAC[]]]);;

let SL2_CUSP_GENERATORS_CORRESPONDENCE = prove
 (`!(a:int^2^2) gm gm2.
        gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        gm2 subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm2 | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        &0 < ring_matrix_det integer_ring a /\
        (!s. s IN gm2
             ==> ?s'. s' IN gm /\
                      ring_matrix_mul integer_ring a s =
                      ring_matrix_mul integer_ring s' a) /\
        (!s'. s' IN gm
              ==> ?s. s IN gm2 /\
                      ring_matrix_mul integer_ring a s =
                      ring_matrix_mul integer_ring s' a)
        ==> (!p2. p2 IN sl2_cusp_generators gm2
                  ==> ?p. p IN sl2_cusp_generators gm /\
                          ring_matrix_mul integer_ring a p2 =
                          ring_matrix_mul integer_ring p a /\
                          {q | q IN gm /\
                               ?q2. q2 IN IMAGE (\y. group_conjugation
                                     (special_linear_group integer_ring)
                                     y p2) gm2 /\
                                    ring_matrix_mul integer_ring a q2 =
                                    ring_matrix_mul integer_ring q a} =
                          IMAGE (\y. group_conjugation
                                  (special_linear_group integer_ring) y p)
                                gm) /\
            (!p. p IN sl2_cusp_generators gm
                 ==> ?p2. p2 IN sl2_cusp_generators gm2 /\
                          ring_matrix_mul integer_ring a p2 =
                          ring_matrix_mul integer_ring p a /\
                          {q | q IN gm /\
                               ?q2. q2 IN IMAGE (\y. group_conjugation
                                     (special_linear_group integer_ring)
                                     y p2) gm2 /\
                                    ring_matrix_mul integer_ring a q2 =
                                    ring_matrix_mul integer_ring q a} =
                          IMAGE (\y. group_conjugation
                                  (special_linear_group integer_ring) y p)
                                gm)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "s21")
       (LABEL_TAC "s12"))))))) THEN
  SUBGOAL_THEN `~(ring_matrix_det integer_ring (a:int^2^2) = &0)`
  ASSUME_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `p2:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`gm2:int^2^2->bool`; `p2:int^2^2`]
          SL2_CUSP_GENERATORS_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "s21" (MP_TAC o SPEC `p2:int^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:int^2^2` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `p:int^2^2` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`a:int^2^2`; `gm:int^2^2->bool`; `gm2:int^2^2->bool`;
                    `p2:int^2^2`; `p:int^2^2`]
            SL2_CUSP_GENERATORS_INTERTWINE) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC SL2_CUSP_CLASS_INTERTWINE THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `p:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`gm:int^2^2->bool`; `p:int^2^2`]
          SL2_CUSP_GENERATORS_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "s12" (MP_TAC o SPEC `p:int^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `p2:int^2^2` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `p2:int^2^2` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`a:int^2^2`; `gm:int^2^2->bool`; `gm2:int^2^2->bool`;
                    `p2:int^2^2`; `p:int^2^2`]
            SL2_CUSP_GENERATORS_INTERTWINE) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC SL2_CUSP_CLASS_INTERTWINE THEN ASM_REWRITE_TAC[]]]);;

let SL2_CUSP_SUM_INTERTWINE = prove
 (`!(l:A ring) (a:int^2^2) gm gm2 kappa kappa2.
        gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        gm2 subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm2 | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        &0 < ring_matrix_det integer_ring a /\
        (!s. s IN gm2
             ==> ?s'. s' IN gm /\
                      ring_matrix_mul integer_ring a s =
                      ring_matrix_mul integer_ring s' a) /\
        (!s'. s' IN gm
              ==> ?s. s IN gm2 /\
                      ring_matrix_mul integer_ring a s =
                      ring_matrix_mul integer_ring s' a) /\
        (!p y. p IN sl2_cusp_generators gm /\ y IN gm
               ==> kappa(group_conjugation
                          (special_linear_group integer_ring) y p) =
                   kappa p) /\
        (!s s'. s IN gm2 /\ s' IN gm /\
                ring_matrix_mul integer_ring a s =
                ring_matrix_mul integer_ring s' a
                ==> kappa2 s = kappa s')
        ==> sl2_cusp_sum l gm2 kappa2 = sl2_cusp_sum l gm kappa`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "s21")
       (CONJUNCTS_THEN2 (LABEL_TAC "s12")
         (CONJUNCTS_THEN2 (LABEL_TAC "kinv") (LABEL_TAC "k2"))))))))) THEN
  SUBGOAL_THEN
   `(!z:int^2^2. z IN gm
         ==> z IN group_carrier(special_linear_group integer_ring)) /\
    (!z:int^2^2. z IN gm2
         ==> z IN group_carrier(special_linear_group integer_ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_matrix_det integer_ring (a:int^2^2) = &0)`
  ASSUME_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`a:int^2^2`; `gm:int^2^2->bool`; `gm2:int^2^2->bool`]
        SL2_CUSP_GENERATORS_CORRESPONDENCE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c21") (LABEL_TAC "c12")) THEN
  REWRITE_TAC[sl2_cusp_sum] THEN
  SUBGOAL_THEN
   `IMAGE (\p. IMAGE (\y. group_conjugation
                           (special_linear_group integer_ring) y p) gm)
          (sl2_cusp_generators gm) =
    IMAGE (\c2. {q | q IN gm /\
                     ?q2. q2 IN c2 /\
                          ring_matrix_mul integer_ring (a:int^2^2) q2 =
                          ring_matrix_mul integer_ring q a})
          (IMAGE (\p2. IMAGE (\y. group_conjugation
                              (special_linear_group integer_ring) y p2) gm2)
                 (sl2_cusp_generators gm2))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
     [X_GEN_TAC `p:int^2^2` THEN DISCH_TAC THEN
      GEN_REWRITE_TAC I [IN_IMAGE] THEN BETA_TAC THEN
      USE_THEN "c12" (MP_TAC o SPEC `p:int^2^2`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `p2:int^2^2` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `p2:int^2^2` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `p2:int^2^2` THEN DISCH_TAC THEN
      GEN_REWRITE_TAC I [IN_IMAGE] THEN BETA_TAC THEN
      USE_THEN "c21" (MP_TAC o SPEC `p2:int^2^2`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `p:int^2^2` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `p:int^2^2` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `p2:int^2^2` THEN DISCH_TAC THEN
    X_GEN_TAC `q2:int^2^2` THEN DISCH_TAC THEN
    USE_THEN "c21" (MP_TAC o SPEC `p2:int^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:int^2^2` STRIP_ASSUME_TAC) THEN
    USE_THEN "c21" (MP_TAC o SPEC `q2:int^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:int^2^2` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`gm:int^2^2->bool`; `q:int^2^2`]
          SL2_CUSP_GENERATORS_SUBSET) THEN
    MP_TAC(SPECL [`gm2:int^2^2->bool`; `p2:int^2^2`]
          SL2_CUSP_GENERATORS_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(q:int^2^2) IN
      IMAGE (\y. group_conjugation
                  (special_linear_group integer_ring) y p) gm`
    MP_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `group_id (special_linear_group integer_ring):int^2^2` THEN
      ASM_SIMP_TAC[IN_SUBGROUP_ID; GROUP_CONJUGATION_BY_ID];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:int^2^2` STRIP_ASSUME_TAC) THEN
    USE_THEN "s12" (MP_TAC o SPEC `x:int^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x2:int^2^2` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `q2 = group_conjugation (special_linear_group integer_ring)
            (x2:int^2^2) p2`
    SUBST1_TAC THENL
     [MATCH_MP_TAC INT_MATRIX_MUL_LCANCEL THEN EXISTS_TAC `a:int^2^2` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`a:int^2^2`; `x2:int^2^2`; `x:int^2^2`; `p2:int^2^2`;
                    `p:int^2^2`] SL2_INTERTWINE_CONJUGATION) THEN
      ASM_SIMP_TAC[] THEN MESON_TAC[];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_CONJUGATION_CLASS_EQ THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_IN_IMAGE; o_THM] THEN
  X_GEN_TAC `p2:int^2^2` THEN DISCH_TAC THEN
  USE_THEN "c21" (MP_TAC o SPEC `p2:int^2^2`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int^2^2` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`gm:int^2^2->bool`; `p:int^2^2`]
        SL2_CUSP_GENERATORS_SUBSET) THEN
  MP_TAC(SPECL [`gm2:int^2^2->bool`; `p2:int^2^2`]
        SL2_CUSP_GENERATORS_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`special_linear_group integer_ring:(int^2^2)group`;
    `gm2:int^2^2->bool`; `p2:int^2^2`] GROUP_CONJUGATION_CLASS_CHOICE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y2:int^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL
   [`special_linear_group integer_ring:(int^2^2)group`;
    `gm:int^2^2->bool`; `p:int^2^2`] GROUP_CONJUGATION_CLASS_CHOICE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:int^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  USE_THEN "s21" (MP_TAC o SPEC `y2:int^2^2`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:int^2^2` STRIP_ASSUME_TAC) THEN
  TRANS_TAC EQ_TRANS
   `(kappa:int^2^2->A)
     (group_conjugation (special_linear_group integer_ring) z p)` THEN
  CONJ_TAC THENL
   [USE_THEN "k2" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_CONJUGATION_IN_SUBGROUP_EQ] THEN
    MATCH_MP_TAC SL2_INTERTWINE_CONJUGATION THEN ASM_SIMP_TAC[];
    USE_THEN "kinv" (fun th -> ASM_SIMP_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* The primitive of the cup product of two crossed homomorphisms z, z' of    *)
(* SL2(Z) in the functions on gm\SL2(Z) with values in a ring l: a function  *)
(* k of two arguments with                                                   *)
(*                                                                           *)
(*      k (a b) x = k a x + k b (x a) + 6 z a x z' b (x a).                  *)
(*                                                                           *)
(* It exists by the presentation of PSL2(Z) (SL2_CROSSED_HOM of              *)
(* FLT/manin_symbols.ml): the pairs (z', k) are the crossed                  *)
(* homomorphisms into the functions with values in pairs, for the action     *)
(* (a f)(x) = (f1 (x a), f2 (x a) + 6 z a x f1 (x a)) twisted by z           *)
(* (sl2_cup_twist), and the relations at S and U = S T hold for              *)
(*      k S = 3 z S . z' S,                                                  *)
(*      k U = 2 (z U . z' U + U z U . z' U + U z U . U z' U)                 *)
(* (the factor 6 makes these values integral: no division by 2 or 3).        *)
(* ------------------------------------------------------------------------- *)

let sl2_cup_twist = new_definition
 `sl2_cup_twist (l:A ring) (z:int^2^2->int^2^2->A) (a:int^2^2)
                (f:int^2^2->A#A) =
        RESTRICTION (group_carrier(special_linear_group integer_ring))
         (\x. FST(f(group_mul (special_linear_group integer_ring) x a)),
              ring_add l
               (SND(f(group_mul (special_linear_group integer_ring) x a)))
               (ring_mul l (ring_of_num l 6)
                 (ring_mul l (z a x)
                   (FST(f(group_mul (special_linear_group integer_ring)
                                    x a))))))`;;

let SL2_COSET_MODULE_PAIRS = prove
 (`!(l:A ring) gm.
        gm subgroup_of special_linear_group integer_ring
        ==> module integer_ring
             (sl2_coset_module gm
               (zmodule(prod_group (ring_additive_group l)
                                   (ring_additive_group l)))) /\
            (!f. f IN group_carrier(FST(sl2_coset_module gm
                   (zmodule(prod_group (ring_additive_group l)
                                       (ring_additive_group l))))) <=>
                 EXTENSIONAL
                  (group_carrier(special_linear_group integer_ring)) f /\
                 (!x. x IN group_carrier(special_linear_group integer_ring)
                      ==> FST(f x) IN ring_carrier l /\
                          SND(f x) IN ring_carrier l) /\
                 (!y x. y IN gm /\
                        x IN group_carrier(special_linear_group integer_ring)
                        ==> f(group_mul (special_linear_group integer_ring)
                                        y x) = f x)) /\
            group_id(FST(sl2_coset_module gm
               (zmodule(prod_group (ring_additive_group l)
                                   (ring_additive_group l))))) =
            RESTRICTION (group_carrier(special_linear_group integer_ring))
                        (\x. ring_0 l,ring_0 l) /\
            (!f f'. group_mul(FST(sl2_coset_module gm
                      (zmodule(prod_group (ring_additive_group l)
                                          (ring_additive_group l))))) f f' =
                    RESTRICTION
                     (group_carrier(special_linear_group integer_ring))
                     (\x. ring_add l (FST(f x)) (FST(f' x)),
                          ring_add l (SND(f x)) (SND(f' x))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`integer_ring`; `gm:int^2^2->bool`;
    `zmodule(prod_group (ring_additive_group (l:A ring))
                        (ring_additive_group l))`] SL2_COSET_MODULE) THEN
  ASM_REWRITE_TAC[MODULE_ZMODULE; ABELIAN_PROD_GROUP;
                  ABELIAN_RING_ADDITIVE_GROUP] THEN
  REWRITE_TAC[ZMODULE; PROD_GROUP; RING_ADDITIVE_GROUP; IN_CROSS_FST_SND] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
  SPEC_TAC(`(f':int^2^2->A#A) x`,`q:A#A`) THEN
  SPEC_TAC(`(f:int^2^2->A#A) x`,`p:A#A`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND]);;

let SL2_COSET_CROSSED_HOM_RING = prove
 (`!(l:A ring) gm z.
        gm subgroup_of special_linear_group integer_ring /\
        z IN crossed_homomorphisms (special_linear_group integer_ring)
              (sl2_coset_module gm (ring_module l))
              (group_coinduced_action (special_linear_group integer_ring))
        ==> (!a x. a IN group_carrier(special_linear_group integer_ring) /\
                   x IN group_carrier(special_linear_group integer_ring)
                   ==> z a x IN ring_carrier l) /\
            (!a y x. a IN group_carrier(special_linear_group integer_ring) /\
                     y IN gm /\
                     x IN group_carrier(special_linear_group integer_ring)
                     ==> z a (group_mul (special_linear_group integer_ring)
                                        y x) = z a x) /\
            (!a b x. a IN group_carrier(special_linear_group integer_ring) /\
                     b IN group_carrier(special_linear_group integer_ring) /\
                     x IN group_carrier(special_linear_group integer_ring)
                     ==> z (group_mul (special_linear_group integer_ring) a b)
                           x =
                         ring_add l (z a x)
                          (z b (group_mul (special_linear_group integer_ring)
                                          x a))) /\
            (!x. x IN group_carrier(special_linear_group integer_ring)
                 ==> z (group_id (special_linear_group integer_ring)) x =
                     ring_0 l) /\
            (!a. a IN group_carrier(special_linear_group integer_ring) /\
                 z a = group_id(FST(sl2_coset_module gm (ring_module l)))
                 ==> !x. x IN group_carrier(special_linear_group integer_ring)
                         ==> z a x = ring_0 l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A ring`; `gm:int^2^2->bool`; `ring_module (l:A ring)`]
        SL2_COSET_MODULE) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE (RAND_CONV o LAND_CONV)
   [sl2_coset_module]) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`l:A ring`; `special_linear_group integer_ring:(int^2^2)group`;
    `gm:int^2^2->bool`; `ring_module (l:A ring)`;
    `z:int^2^2->int^2^2->A`] IN_CROSSED_HOMOMORPHISMS_COINDUCED) THEN
  MP_TAC(ISPECL
   [`l:A ring`; `special_linear_group integer_ring:(int^2^2)group`;
    `gm:int^2^2->bool`; `ring_module (l:A ring)`;
    `z:int^2^2->int^2^2->A`] CROSSED_HOMOMORPHISM_COINDUCED_PRIMITIVE) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                  RING_ADDITIVE_GROUP] THEN
  STRIP_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION]);;

let SL2_CUP_TWIST_MODULE = prove
 (`!(l:A ring) gm z.
        gm subgroup_of special_linear_group integer_ring /\
        ring_mat2 (-- &1) (&0) (&0) (-- &1) IN gm /\
        z IN crossed_homomorphisms (special_linear_group integer_ring)
              (sl2_coset_module gm (ring_module l))
              (group_coinduced_action (special_linear_group integer_ring)) /\
        z (ring_mat2 (-- &1) (&0) (&0) (-- &1)) =
        group_id(FST(sl2_coset_module gm (ring_module l)))
        ==> group_module integer_ring (special_linear_group integer_ring)
             (sl2_coset_module gm
               (zmodule(prod_group (ring_additive_group l)
                                   (ring_additive_group l))))
             (sl2_cup_twist l z) /\
            (!f. f IN group_carrier(FST(sl2_coset_module gm
                   (zmodule(prod_group (ring_additive_group l)
                                       (ring_additive_group l)))))
                 ==> sl2_cup_twist l z (ring_mat2 (-- &1) (&0) (&0) (-- &1))
                                   f = f)`,
  let pair_eq = prove
   (`!p q:A#B. p = q <=> FST p = FST q /\ SND p = SND q`,
    REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ; FST; SND])
  and RING_ID_TAC =
    W(fun (asl,w) -> MATCH_MP_TAC(RING_RULE w)) THEN ASM_REWRITE_TAC[]
  and MEMB_TAC tms =
    MAP_EVERY (fun t -> SUBGOAL_THEN t STRIP_ASSUME_TAC THENL
                 [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC]) tms in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A ring`; `gm:int^2^2->bool`; `z:int^2^2->int^2^2->A`]
        SL2_COSET_CROSSED_HOM_RING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zc") (CONJUNCTS_THEN2
   (LABEL_TAC "zi") (CONJUNCTS_THEN2 (LABEL_TAC "zm") (CONJUNCTS_THEN2
     (LABEL_TAC "z1")
     (MP_TAC o SPEC `ring_mat2 (-- &1) (&0) (&0) (-- &1):int^2^2`))))) THEN
  ASM_REWRITE_TAC[SL2_INTEGER_NEG_CENTRAL] THEN DISCH_THEN(LABEL_TAC "zn") THEN
  MP_TAC(ISPECL [`l:A ring`; `gm:int^2^2->bool`] SL2_COSET_MODULE_PAIRS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `w2 = sl2_coset_module gm
          (zmodule(prod_group (ring_additive_group (l:A ring))
                              (ring_additive_group l)))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (LABEL_TAC "wc") (CONJUNCTS_THEN2 (LABEL_TAC "wi") (LABEL_TAC "wm")))) THEN
  SUBGOAL_THEN
   `!a (f:int^2^2->A#A) x.
        x IN group_carrier(special_linear_group integer_ring)
        ==> sl2_cup_twist l z a f x =
            (FST(f(group_mul (special_linear_group integer_ring) x a)),
             ring_add l
              (SND(f(group_mul (special_linear_group integer_ring) x a)))
              (ring_mul l (ring_of_num l 6)
                (ring_mul l (z a x)
                  (FST(f(group_mul (special_linear_group integer_ring)
                                   x a))))))`
  (LABEL_TAC "tw") THENL [SIMP_TAC[sl2_cup_twist; RESTRICTION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:int^2^2. y IN gm
                ==> y IN group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a (f:int^2^2->A#A).
        a IN group_carrier(special_linear_group integer_ring) /\
        f IN group_carrier(FST(w2:(int^2^2->A#A)group#
                                  (int->(int^2^2->A#A)->int^2^2->A#A)))
        ==> sl2_cup_twist l z a f IN group_carrier(FST w2)`
  (LABEL_TAC "cl") THENL
   [REPEAT GEN_TAC THEN USE_THEN "wc" (fun th -> REWRITE_TAC[th]) THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[sl2_cup_twist; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
      X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
      MEMB_TAC
       [`group_mul (special_linear_group integer_ring) x (a:int^2^2) IN
         group_carrier(special_linear_group integer_ring) /\
         (z:int^2^2->int^2^2->A) a x IN ring_carrier l`] THEN
      MEMB_TAC
       [`FST((f:int^2^2->A#A)
              (group_mul (special_linear_group integer_ring) x a)) IN
         ring_carrier l /\
         SND(f(group_mul (special_linear_group integer_ring) x a)) IN
         ring_carrier (l:A ring)`] THEN
      ASM_SIMP_TAC[FST; SND] THEN RING_CARRIER_TAC;
      MAP_EVERY X_GEN_TAC [`y:int^2^2`; `x:int^2^2`] THEN STRIP_TAC THEN
      MEMB_TAC
       [`(y:int^2^2) IN group_carrier(special_linear_group integer_ring)`] THEN
      MEMB_TAC
       [`group_mul (special_linear_group integer_ring) y (x:int^2^2) IN
         group_carrier(special_linear_group integer_ring) /\
         group_mul (special_linear_group integer_ring) x (a:int^2^2) IN
         group_carrier(special_linear_group integer_ring)`] THEN
      ASM_SIMP_TAC[PAIR_EQ] THEN ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC]];
    ALL_TAC] THEN
  REWRITE_TAC[group_module; group_action] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `f:int^2^2->A#A` THEN
    USE_THEN "wc" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    REWRITE_TAC[sl2_cup_twist; RESTRICTION_UNIQUE] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    MEMB_TAC
     [`FST((f:int^2^2->A#A) x) IN ring_carrier l /\
       SND(f x) IN ring_carrier (l:A ring)`] THEN
    ASM_SIMP_TAC[GROUP_MUL_RID] THEN REWRITE_TAC[pair_eq; FST; SND] THEN
    RING_ID_TAC;
    MAP_EVERY X_GEN_TAC [`a:int^2^2`; `b:int^2^2`; `f:int^2^2->A#A`] THEN
    USE_THEN "wc" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    GEN_REWRITE_TAC BINOP_CONV [sl2_cup_twist] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    MEMB_TAC
     [`group_mul (special_linear_group integer_ring) x (a:int^2^2) IN
       group_carrier(special_linear_group integer_ring)`] THEN
    MEMB_TAC
     [`group_mul (special_linear_group integer_ring)
        (group_mul (special_linear_group integer_ring) x a) (b:int^2^2) IN
       group_carrier(special_linear_group integer_ring) /\
       (z:int^2^2->int^2^2->A) a x IN ring_carrier l /\
       z b (group_mul (special_linear_group integer_ring) x a) IN
       ring_carrier l`] THEN
    MEMB_TAC
     [`FST((f:int^2^2->A#A)
        (group_mul (special_linear_group integer_ring)
          (group_mul (special_linear_group integer_ring) x a) b)) IN
       ring_carrier l /\
       SND(f(group_mul (special_linear_group integer_ring)
          (group_mul (special_linear_group integer_ring) x a) b)) IN
       ring_carrier (l:A ring)`] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; FST; SND; PAIR_EQ] THEN RING_ID_TAC;
    X_GEN_TAC `a:int^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`f:int^2^2->A#A`; `f':int^2^2->A#A`] THEN
    USE_THEN "wc" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    USE_THEN "wm" (fun th -> REWRITE_TAC[th]) THEN
    GEN_REWRITE_TAC LAND_CONV [sl2_cup_twist] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    MEMB_TAC
     [`group_mul (special_linear_group integer_ring) x (a:int^2^2) IN
       group_carrier(special_linear_group integer_ring) /\
       (z:int^2^2->int^2^2->A) a x IN ring_carrier l`] THEN
    MEMB_TAC
     [`FST((f:int^2^2->A#A)
            (group_mul (special_linear_group integer_ring) x a)) IN
       ring_carrier l /\
       SND(f(group_mul (special_linear_group integer_ring) x a)) IN
       ring_carrier (l:A ring) /\
       FST((f':int^2^2->A#A)
            (group_mul (special_linear_group integer_ring) x a)) IN
       ring_carrier l /\
       SND(f'(group_mul (special_linear_group integer_ring) x a)) IN
       ring_carrier l`] THEN
    ASM_SIMP_TAC[RESTRICTION; FST; SND; PAIR_EQ] THEN RING_ID_TAC;
    X_GEN_TAC `f:int^2^2->A#A` THEN
    USE_THEN "wc" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    REWRITE_TAC[sl2_cup_twist; RESTRICTION_UNIQUE] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_mul (special_linear_group integer_ring) x
       (ring_mat2 (-- &1) (&0) (&0) (-- &1)) =
      group_mul (special_linear_group integer_ring)
       (ring_mat2 (-- &1) (&0) (&0) (-- &1)) x`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[SL2_INTEGER_NEG_CENTRAL];
      ALL_TAC] THEN
    MEMB_TAC
     [`FST((f:int^2^2->A#A) x) IN ring_carrier l /\
       SND(f x) IN ring_carrier (l:A ring)`] THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[pair_eq; FST; SND] THEN RING_ID_TAC]);;

let SL2_CUP_PRIMITIVE = prove
 (`!(l:A ring) gm z z'.
        gm subgroup_of special_linear_group integer_ring /\
        ring_mat2 (-- &1) (&0) (&0) (-- &1) IN gm /\
        z IN crossed_homomorphisms (special_linear_group integer_ring)
              (sl2_coset_module gm (ring_module l))
              (group_coinduced_action (special_linear_group integer_ring)) /\
        z' IN crossed_homomorphisms (special_linear_group integer_ring)
              (sl2_coset_module gm (ring_module l))
              (group_coinduced_action (special_linear_group integer_ring)) /\
        z (ring_mat2 (-- &1) (&0) (&0) (-- &1)) =
        group_id(FST(sl2_coset_module gm (ring_module l))) /\
        z' (ring_mat2 (-- &1) (&0) (&0) (-- &1)) =
        group_id(FST(sl2_coset_module gm (ring_module l)))
        ==> ?k. (!a x. a IN group_carrier(special_linear_group integer_ring) /\
                       x IN group_carrier(special_linear_group integer_ring)
                       ==> k a x IN ring_carrier l) /\
                (!a y x.
                     a IN group_carrier(special_linear_group integer_ring) /\
                         y IN gm /\
                         x IN group_carrier(special_linear_group integer_ring)
                         ==> k a (group_mul (special_linear_group integer_ring)
                                            y x) = k a x) /\
                (!a b x.
                     a IN group_carrier(special_linear_group integer_ring) /\
                     b IN group_carrier(special_linear_group integer_ring) /\
                     x IN group_carrier(special_linear_group integer_ring)
                     ==> k (group_mul (special_linear_group integer_ring) a b)
                           x =
                         ring_add l
                          (ring_add l (k a x)
                            (k b (group_mul (special_linear_group integer_ring)
                                            x a)))
                          (ring_mul l (ring_of_num l 6)
                            (ring_mul l (z a x)
                              (z' b (group_mul
                                      (special_linear_group integer_ring)
                                      x a))))) /\
                (!x. x IN group_carrier(special_linear_group integer_ring)
                     ==> k sl2_s x =
                         ring_mul l (ring_of_num l 3)
                          (ring_mul l (z sl2_s x) (z' sl2_s x))) /\
                (!x. x IN group_carrier(special_linear_group integer_ring)
                     ==> k (group_mul (special_linear_group integer_ring)
                                      sl2_s sl2_t) x =
                         ring_mul l (ring_of_num l 2)
                          (ring_add l
                            (ring_mul l
                              (z (group_mul (special_linear_group integer_ring)
                                            sl2_s sl2_t) x)
                              (z' (group_mul
                                    (special_linear_group integer_ring)
                                    sl2_s sl2_t) x))
                            (ring_add l
                              (ring_mul l
                                (z (group_mul
                                     (special_linear_group integer_ring)
                                     sl2_s sl2_t)
                                   (group_mul
                                     (special_linear_group integer_ring) x
                                     (group_mul
                                       (special_linear_group integer_ring)
                                       sl2_s sl2_t)))
                                (z' (group_mul
                                      (special_linear_group integer_ring)
                                      sl2_s sl2_t) x))
                              (ring_mul l
                                (z (group_mul
                                     (special_linear_group integer_ring)
                                     sl2_s sl2_t)
                                   (group_mul
                                     (special_linear_group integer_ring) x
                                     (group_mul
                                       (special_linear_group integer_ring)
                                       sl2_s sl2_t)))
                                (z' (group_mul
                                      (special_linear_group integer_ring)
                                      sl2_s sl2_t)
                                    (group_mul
                                      (special_linear_group integer_ring) x
                                      (group_mul
                                        (special_linear_group integer_ring)
                                        sl2_s sl2_t)))))))`,
  let RING_ID_TAC =
    W(fun (asl,w) -> MATCH_MP_TAC(RING_RULE w)) THEN ASM_REWRITE_TAC[]
  and MEMB_TAC tms =
    MAP_EVERY (fun t -> SUBGOAL_THEN t STRIP_ASSUME_TAC THENL
                 [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC]) tms in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A ring`; `gm:int^2^2->bool`; `z:int^2^2->int^2^2->A`]
        SL2_COSET_CROSSED_HOM_RING) THEN
  MP_TAC(ISPECL [`l:A ring`; `gm:int^2^2->bool`; `z':int^2^2->int^2^2->A`]
        SL2_COSET_CROSSED_HOM_RING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "yc") (CONJUNCTS_THEN2
   (LABEL_TAC "yi") (CONJUNCTS_THEN2 (LABEL_TAC "ym") (CONJUNCTS_THEN2
     (LABEL_TAC "y1")
     (MP_TAC o SPEC `ring_mat2 (-- &1) (&0) (&0) (-- &1):int^2^2`))))) THEN
  ASM_REWRITE_TAC[SL2_INTEGER_NEG_CENTRAL] THEN DISCH_THEN(LABEL_TAC "yn") THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zc") (CONJUNCTS_THEN2
   (LABEL_TAC "zi") (CONJUNCTS_THEN2 (LABEL_TAC "zm") (CONJUNCTS_THEN2
     (LABEL_TAC "z1") (K ALL_TAC))))) THEN
  MP_TAC(ISPECL [`l:A ring`; `gm:int^2^2->bool`; `z:int^2^2->int^2^2->A`]
        SL2_CUP_TWIST_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:A ring`; `gm:int^2^2->bool`] SL2_COSET_MODULE_PAIRS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `w2 = sl2_coset_module gm
          (zmodule(prod_group (ring_additive_group (l:A ring))
                              (ring_additive_group l)))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (LABEL_TAC "wc") (CONJUNCTS_THEN2 (LABEL_TAC "wi") (LABEL_TAC "wm")))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gmod") (LABEL_TAC "tneg")) THEN
  SUBGOAL_THEN
   `!a (f:int^2^2->A#A) x.
        x IN group_carrier(special_linear_group integer_ring)
        ==> sl2_cup_twist l z a f x =
            (FST(f(group_mul (special_linear_group integer_ring) x a)),
             ring_add l
              (SND(f(group_mul (special_linear_group integer_ring) x a)))
              (ring_mul l (ring_of_num l 6)
                (ring_mul l (z a x)
                  (FST(f(group_mul (special_linear_group integer_ring)
                                   x a))))))`
  (LABEL_TAC "tw") THENL [SIMP_TAC[sl2_cup_twist; RESTRICTION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:int^2^2. y IN gm
                ==> y IN group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC SL2_S_ST_PRODUCTS THEN
  ABBREV_TAC
   `u = group_mul (special_linear_group integer_ring) sl2_s sl2_t` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ss") (LABEL_TAC "uuu")))) THEN
  ABBREV_TAC
   `a0 = RESTRICTION (group_carrier(special_linear_group integer_ring))
          (\x. (z':int^2^2->int^2^2->A) sl2_s x,
               ring_mul l (ring_of_num l 3)
                (ring_mul l (z sl2_s x) (z' sl2_s x)))` THEN
  ABBREV_TAC
   `b0 = RESTRICTION (group_carrier(special_linear_group integer_ring))
          (\x. (z':int^2^2->int^2^2->A) u x,
               ring_mul l (ring_of_num l 2)
                (ring_add l (ring_mul l (z u x) (z' u x))
                  (ring_add l
                    (ring_mul l
                      (z u (group_mul (special_linear_group integer_ring)
                                      x u))
                      (z' u x))
                    (ring_mul l
                      (z u (group_mul (special_linear_group integer_ring)
                                      x u))
                      (z' u (group_mul (special_linear_group integer_ring)
                                       x u))))))` THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(special_linear_group integer_ring)
         ==> (a0:int^2^2->A#A) x =
             (z' sl2_s x,
              ring_mul l (ring_of_num l 3)
               (ring_mul l (z sl2_s x) (z' sl2_s x)))) /\
    (!x. x IN group_carrier(special_linear_group integer_ring)
         ==> (b0:int^2^2->A#A) x =
             (z' u x,
              ring_mul l (ring_of_num l 2)
               (ring_add l (ring_mul l (z u x) (z' u x))
                 (ring_add l
                   (ring_mul l
                     (z u (group_mul (special_linear_group integer_ring)
                                     x u))
                     (z' u x))
                   (ring_mul l
                     (z u (group_mul (special_linear_group integer_ring)
                                     x u))
                     (z' u (group_mul (special_linear_group integer_ring)
                                      x u)))))))`
  (CONJUNCTS_THEN2 (LABEL_TAC "a0x") (LABEL_TAC "b0x")) THENL
   [MAP_EVERY EXPAND_TAC ["a0"; "b0"] THEN SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(a0:int^2^2->A#A) IN
    group_carrier(FST(w2:(int^2^2->A#A)group#
                         (int->(int^2^2->A#A)->int^2^2->A#A))) /\
    (b0:int^2^2->A#A) IN group_carrier(FST w2)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "wc" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THEN
    (CONJ_TAC THENL
      [MAP_EVERY EXPAND_TAC ["a0"; "b0"] THEN
       REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
       ALL_TAC]) THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
      MEMB_TAC
       [`(z:int^2^2->int^2^2->A) sl2_s x IN ring_carrier l /\
         (z':int^2^2->int^2^2->A) sl2_s x IN ring_carrier l`] THEN
      ASM_SIMP_TAC[FST; SND] THEN RING_CARRIER_TAC;
      MAP_EVERY X_GEN_TAC [`y:int^2^2`; `x:int^2^2`] THEN STRIP_TAC THEN
      MEMB_TAC
       [`(y:int^2^2) IN group_carrier(special_linear_group integer_ring)`] THEN
      MEMB_TAC
       [`group_mul (special_linear_group integer_ring) y (x:int^2^2) IN
         group_carrier(special_linear_group integer_ring)`] THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
      MEMB_TAC
       [`group_mul (special_linear_group integer_ring) x (u:int^2^2) IN
         group_carrier(special_linear_group integer_ring)`] THEN
      MEMB_TAC
       [`(z:int^2^2->int^2^2->A) u x IN ring_carrier l /\
         (z':int^2^2->int^2^2->A) u x IN ring_carrier l /\
         z u (group_mul (special_linear_group integer_ring) x u) IN
         ring_carrier l /\
         z' u (group_mul (special_linear_group integer_ring) x u) IN
         ring_carrier l`] THEN
      ASM_SIMP_TAC[FST; SND] THEN RING_CARRIER_TAC;
      MAP_EVERY X_GEN_TAC [`y:int^2^2`; `x:int^2^2`] THEN STRIP_TAC THEN
      MEMB_TAC
       [`(y:int^2^2) IN group_carrier(special_linear_group integer_ring)`] THEN
      MEMB_TAC
       [`group_mul (special_linear_group integer_ring) y (x:int^2^2) IN
         group_carrier(special_linear_group integer_ring) /\
         group_mul (special_linear_group integer_ring) x (u:int^2^2) IN
         group_carrier(special_linear_group integer_ring)`] THEN
      ASM_SIMP_TAC[] THEN ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (FST(w2:(int^2^2->A#A)group#
                      (int->(int^2^2->A#A)->int^2^2->A#A)))
              a0 (sl2_cup_twist l z sl2_s a0) = group_id (FST w2)`
  ASSUME_TAC THENL
   [USE_THEN "wm" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "wi" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    MEMB_TAC
     [`group_mul (special_linear_group integer_ring) x sl2_s IN
       group_carrier(special_linear_group integer_ring)`] THEN
    MEMB_TAC
     [`(z:int^2^2->int^2^2->A) sl2_s x IN ring_carrier l /\
       (z':int^2^2->int^2^2->A) sl2_s x IN ring_carrier l /\
       z sl2_s (group_mul (special_linear_group integer_ring) x sl2_s) IN
       ring_carrier l /\
       z' sl2_s (group_mul (special_linear_group integer_ring) x sl2_s) IN
       ring_carrier l`] THEN
    SUBGOAL_THEN
     `ring_add l ((z:int^2^2->int^2^2->A) sl2_s x)
       (z sl2_s (group_mul (special_linear_group integer_ring) x sl2_s)) =
      ring_0 l /\
      ring_add l ((z':int^2^2->int^2^2->A) sl2_s x)
       (z' sl2_s (group_mul (special_linear_group integer_ring) x sl2_s)) =
      ring_0 l`
    (CONJUNCTS_THEN2 (LABEL_TAC "f1") (LABEL_TAC "f2")) THENL
     [CONJ_TAC THENL
       [TRANS_TAC EQ_TRANS
         `(z:int^2^2->int^2^2->A) (ring_mat2 (-- &1) (&0) (&0) (-- &1)) x`;
        TRANS_TAC EQ_TRANS
         `(z':int^2^2->int^2^2->A)
            (ring_mat2 (-- &1) (&0) (&0) (-- &1)) x`] THEN
      (CONJ_TAC THENL
        [USE_THEN "ss" (SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
         FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
         ASM_SIMP_TAC[]]);
      ALL_TAC] THEN
    ASM_SIMP_TAC[FST; SND; PAIR_EQ] THEN
    USE_THEN "f1" MP_TAC THEN USE_THEN "f2" MP_TAC THEN RING_ID_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (FST(w2:(int^2^2->A#A)group#
                      (int->(int^2^2->A#A)->int^2^2->A#A)))
              b0
              (group_mul (FST w2) (sl2_cup_twist l z u b0)
                (sl2_cup_twist l z u (sl2_cup_twist l z u b0))) =
    group_id (FST w2)`
  ASSUME_TAC THENL
   [USE_THEN "wm" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "wi" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    MEMB_TAC
     [`group_mul (special_linear_group integer_ring) x (u:int^2^2) IN
       group_carrier(special_linear_group integer_ring)`] THEN
    MEMB_TAC
     [`group_mul (special_linear_group integer_ring)
        (group_mul (special_linear_group integer_ring) x u) (u:int^2^2) IN
       group_carrier(special_linear_group integer_ring)`] THEN
    SUBGOAL_THEN
     `group_mul (special_linear_group integer_ring)
       (group_mul (special_linear_group integer_ring)
         (group_mul (special_linear_group integer_ring) x u) u) u =
      group_mul (special_linear_group integer_ring)
       (ring_mat2 (-- &1) (&0) (&0) (-- &1)) (x:int^2^2)`
    (LABEL_TAC "u3") THENL
     [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL] THEN
      CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[SL2_INTEGER_NEG_CENTRAL];
      ALL_TAC] THEN
    MEMB_TAC
     [`(z:int^2^2->int^2^2->A) u x IN ring_carrier l /\
       (z':int^2^2->int^2^2->A) u x IN ring_carrier l /\
       z u (group_mul (special_linear_group integer_ring) x u) IN
       ring_carrier l /\
       z' u (group_mul (special_linear_group integer_ring) x u) IN
       ring_carrier l /\
       z u (group_mul (special_linear_group integer_ring)
             (group_mul (special_linear_group integer_ring) x u) u) IN
       ring_carrier l /\
       z' u (group_mul (special_linear_group integer_ring)
              (group_mul (special_linear_group integer_ring) x u) u) IN
       ring_carrier l`] THEN
    SUBGOAL_THEN
     `ring_add l ((z:int^2^2->int^2^2->A) u x)
       (ring_add l (z u (group_mul (special_linear_group integer_ring) x u))
         (z u (group_mul (special_linear_group integer_ring)
                (group_mul (special_linear_group integer_ring) x u) u))) =
      ring_0 l /\
      ring_add l ((z':int^2^2->int^2^2->A) u x)
       (ring_add l (z' u (group_mul (special_linear_group integer_ring) x u))
         (z' u (group_mul (special_linear_group integer_ring)
                 (group_mul (special_linear_group integer_ring) x u) u))) =
      ring_0 l`
    (CONJUNCTS_THEN2 (LABEL_TAC "g1") (LABEL_TAC "g2")) THENL
     [CONJ_TAC THENL
       [TRANS_TAC EQ_TRANS
         `(z:int^2^2->int^2^2->A) (ring_mat2 (-- &1) (&0) (&0) (-- &1)) x`;
        TRANS_TAC EQ_TRANS
         `(z':int^2^2->int^2^2->A)
            (ring_mat2 (-- &1) (&0) (&0) (-- &1)) x`] THEN
      (CONJ_TAC THENL
        [REMOVE_THEN "uuu" (SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
         REMOVE_THEN "u3" (K ALL_TAC) THEN ASM_SIMP_TAC[GROUP_MUL];
         ASM_SIMP_TAC[]]);
      ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION; FST; SND; PAIR_EQ] THEN
    USE_THEN "g1" MP_TAC THEN USE_THEN "g2" MP_TAC THEN RING_ID_TAC;
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE
   [ASSUME `group_mul (special_linear_group integer_ring) sl2_s sl2_t =
            (u:int^2^2)`]
   (ISPECL
     [`integer_ring`;
      `w2:(int^2^2->A#A)group#(int->(int^2^2->A#A)->int^2^2->A#A)`;
      `sl2_cup_twist (l:A ring) z`; `a0:int^2^2->A#A`; `b0:int^2^2->A#A`]
     SL2_CROSSED_HOM)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `fh = sl2_crossed_hom
          (w2:(int^2^2->A#A)group#(int->(int^2^2->A#A)->int^2^2->A#A))
          (sl2_cup_twist (l:A ring) z) a0 b0` THEN
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "fc") (LABEL_TAC "fm")))
   (CONJUNCTS_THEN2 (LABEL_TAC "fs") (LABEL_TAC "fu"))) THEN
  SUBGOAL_THEN
   `(!a x. a IN group_carrier(special_linear_group integer_ring) /\
           x IN group_carrier(special_linear_group integer_ring)
           ==> FST((fh:int^2^2->int^2^2->A#A) a x) IN ring_carrier l /\
               SND(fh a x) IN ring_carrier l) /\
    (!a y x. a IN group_carrier(special_linear_group integer_ring) /\
             y IN gm /\
             x IN group_carrier(special_linear_group integer_ring)
             ==> (fh:int^2^2->int^2^2->A#A) a
                   (group_mul (special_linear_group integer_ring) y x) =
                 fh a x)`
  (CONJUNCTS_THEN2 (LABEL_TAC "fcx") (LABEL_TAC "fix")) THENL
   [USE_THEN "fc" MP_TAC THEN
    USE_THEN "wc" (fun th -> REWRITE_TAC[th]) THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b x. a IN group_carrier(special_linear_group integer_ring) /\
            b IN group_carrier(special_linear_group integer_ring) /\
            x IN group_carrier(special_linear_group integer_ring)
            ==> (fh:int^2^2->int^2^2->A#A)
                  (group_mul (special_linear_group integer_ring) a b) x =
                (ring_add l (FST(fh a x))
                  (FST(fh b (group_mul (special_linear_group integer_ring)
                                       x a))),
                 ring_add l (SND(fh a x))
                  (ring_add l
                    (SND(fh b (group_mul (special_linear_group integer_ring)
                                         x a)))
                    (ring_mul l (ring_of_num l 6)
                      (ring_mul l (z a x)
                        (FST(fh b (group_mul
                                    (special_linear_group integer_ring)
                                    x a)))))))`
  (LABEL_TAC "fmx") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "fm" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "wm" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[RESTRICTION; FST; SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN group_carrier(special_linear_group integer_ring)
        ==> EXTENSIONAL (group_carrier(special_linear_group integer_ring))
                        ((z':int^2^2->int^2^2->A) a)`
  (LABEL_TAC "ye") THENL
   [MP_TAC(ISPECL
     [`l:A ring`; `special_linear_group integer_ring:(int^2^2)group`;
      `gm:int^2^2->bool`; `ring_module (l:A ring)`;
      `z':int^2^2->int^2^2->A`] IN_CROSSED_HOMOMORPHISMS_COINDUCED) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; GSYM sl2_coset_module] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a x. a IN group_carrier(special_linear_group integer_ring) /\
          x IN group_carrier(special_linear_group integer_ring)
          ==> FST((fh:int^2^2->int^2^2->A#A) a x) = z' a x`
  (LABEL_TAC "f1x") THENL
   [SUBGOAL_THEN
     `RESTRICTION (group_carrier(special_linear_group integer_ring))
       (\a. RESTRICTION (group_carrier(special_linear_group integer_ring))
             (\x. FST((fh:int^2^2->int^2^2->A#A) a x))) = z'`
     (fun th -> SUBST1_TAC(SYM th) THEN SIMP_TAC[RESTRICTION]) THEN
    MATCH_MP_TAC CROSSED_HOMOMORPHISMS_EQ_GENERATED THEN
    MAP_EVERY EXISTS_TAC
     [`l:A ring`; `special_linear_group integer_ring:(int^2^2)group`;
      `sl2_coset_module gm (ring_module (l:A ring))`;
      `group_coinduced_action (special_linear_group integer_ring):
       int^2^2->(int^2^2->A)->(int^2^2->A)`;
      `{sl2_s, u:int^2^2}`] THEN
    ASM_REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[SL2_COSET_MODULE; MODULE_RING_MODULE];
      MP_TAC(ISPECL
       [`l:A ring`; `special_linear_group integer_ring:(int^2^2)group`;
        `gm:int^2^2->bool`; `ring_module (l:A ring)`;
        `RESTRICTION (group_carrier(special_linear_group integer_ring))
          (\a. RESTRICTION (group_carrier(special_linear_group integer_ring))
                (\x. FST((fh:int^2^2->int^2^2->A#A) a x)))`]
       IN_CROSSED_HOMOMORPHISMS_COINDUCED) THEN
      ASM_REWRITE_TAC[MODULE_RING_MODULE; GSYM sl2_coset_module] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP;
                  REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      REPEAT CONJ_TAC THENL
       [SIMP_TAC[RESTRICTION; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
        ASM_SIMP_TAC[RESTRICTION];
        REPEAT STRIP_TAC THEN
        MEMB_TAC
         [`(y:int^2^2) IN
           group_carrier(special_linear_group integer_ring)`] THEN
        MEMB_TAC
         [`group_mul (special_linear_group integer_ring) y (x:int^2^2) IN
           group_carrier(special_linear_group integer_ring)`] THEN
        ASM_SIMP_TAC[RESTRICTION];
        REPEAT STRIP_TAC THEN
        MEMB_TAC
         [`group_mul (special_linear_group integer_ring) a (b:int^2^2) IN
           group_carrier(special_linear_group integer_ring) /\
           group_mul (special_linear_group integer_ring) x (a:int^2^2) IN
           group_carrier(special_linear_group integer_ring)`] THEN
        ASM_SIMP_TAC[RESTRICTION; FST]];
      EXPAND_TAC "u" THEN REWRITE_TAC[SL2_INTEGER_GENERATED_S_ST];
      ASM_SIMP_TAC[RESTRICTION] THEN REWRITE_TAC[RESTRICTION_UNIQUE] THEN
      ASM_SIMP_TAC[FST];
      ASM_SIMP_TAC[RESTRICTION] THEN REWRITE_TAC[RESTRICTION_UNIQUE] THEN
      ASM_SIMP_TAC[FST]];
    ALL_TAC] THEN
  EXISTS_TAC `\a x. SND((fh:int^2^2->int^2^2->A#A) a x)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`a:int^2^2`; `b:int^2^2`; `x:int^2^2`] THEN
    STRIP_TAC THEN
    MEMB_TAC
     [`group_mul (special_linear_group integer_ring) x (a:int^2^2) IN
       group_carrier(special_linear_group integer_ring)`] THEN
    MEMB_TAC
     [`SND((fh:int^2^2->int^2^2->A#A) a x) IN ring_carrier l /\
       SND(fh b (group_mul (special_linear_group integer_ring) x a)) IN
       ring_carrier l /\
       (z:int^2^2->int^2^2->A) a x IN ring_carrier l /\
       (z':int^2^2->int^2^2->A) b
         (group_mul (special_linear_group integer_ring) x a) IN
       ring_carrier l`] THEN
    ASM_SIMP_TAC[SND] THEN RING_ID_TAC;
    ASM_SIMP_TAC[SND];
    ASM_SIMP_TAC[SND]]);;

(* ------------------------------------------------------------------------- *)
(* Sums over the cosets of a subgroup of finite index with values in a       *)
(* ring: additive, compatible with scalars and invariant under               *)
(* translation, so the sum of x |-> f'(x a) - f'(x) is 0.                    *)
(* ------------------------------------------------------------------------- *)

let GROUP_COSET_SUM_RING = prove
 (`!(G:K group) h (l:A ring).
        h subgroup_of G /\
        FINITE {left_coset G x h | x | x IN group_carrier G}
        ==> (!f. group_coset_sum G h (ring_additive_group l) f IN
                 ring_carrier l) /\
            (!f f'. (!x. x IN group_carrier G
                         ==> f x IN ring_carrier l /\ f' x IN ring_carrier l)
                    ==> group_coset_sum G h (ring_additive_group l)
                          (\x. ring_add l (f x) (f' x)) =
                        ring_add l
                         (group_coset_sum G h (ring_additive_group l) f)
                         (group_coset_sum G h (ring_additive_group l) f')) /\
            (!f f'. (!x. x IN group_carrier G
                         ==> f x IN ring_carrier l /\ f' x IN ring_carrier l)
                    ==> group_coset_sum G h (ring_additive_group l)
                          (\x. ring_sub l (f x) (f' x)) =
                        ring_sub l
                         (group_coset_sum G h (ring_additive_group l) f)
                         (group_coset_sum G h (ring_additive_group l) f')) /\
            (!a f. a IN ring_carrier l /\
                   (!x. x IN group_carrier G ==> f x IN ring_carrier l)
                   ==> group_coset_sum G h (ring_additive_group l)
                         (\x. ring_mul l a (f x)) =
                       ring_mul l a
                        (group_coset_sum G h (ring_additive_group l) f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[group_coset_sum; GROUP_SUM_RING_ADDITIVE_GROUP; RING_SUM] THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`] GROUP_COSET_REPRESENTATIVE_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REPEAT STRIP_TAC THEN
  (MATCH_MP_TAC RING_SUM_ADD ORELSE MATCH_MP_TAC RING_SUM_SUB ORELSE
   MATCH_MP_TAC RING_SUM_LMUL) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:K->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:K->bool`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

let GROUP_COSET_SUM_TRANSLATE = prove
 (`!(G:K group) h (H:B group) f a.
        h subgroup_of G /\ abelian_group H /\ a IN group_carrier G /\
        (!y x. y IN h /\ x IN group_carrier G
               ==> f(group_mul G y x) = f x)
        ==> group_coset_sum G h H (\x. f(group_mul G x a)) =
            group_coset_sum G h H f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `H:B group`; `f:K->B`; `a:K`]
        GROUP_COSET_SUM_ACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC GROUP_COSET_SUM_EQ THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[group_coinduced_action; RESTRICTION]);;

let GROUP_COSET_SUM_COBOUNDARY = prove
 (`!(G:K group) h (l:A ring) f f' a.
        h subgroup_of G /\
        FINITE {left_coset G x h | x | x IN group_carrier G} /\
        a IN group_carrier G /\
        (!x. x IN group_carrier G
             ==> f x IN ring_carrier l /\ f' x IN ring_carrier l) /\
        (!y x. y IN h /\ x IN group_carrier G
               ==> f'(group_mul G y x) = f' x)
        ==> group_coset_sum G h (ring_additive_group l)
              (\x. ring_add l (f x)
                    (ring_sub l (f'(group_mul G x a)) (f' x))) =
            group_coset_sum G h (ring_additive_group l) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `l:A ring`]
        GROUP_COSET_SUM_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:K group`; `h:K->bool`; `ring_additive_group (l:A ring)`;
    `f':K->A`; `a:K`] GROUP_COSET_SUM_TRANSLATE) THEN
  ASM_REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x:K. x IN group_carrier G
          ==> (f':K->A)(group_mul G x a) IN ring_carrier l`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_REFL; RING_ADD_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* Two tactics for the pointwise computations below: memberships that the    *)
(* simplifier does not chain are added as assumptions one by one, and a      *)
(* ring identity between values is proved by RING_RULE, which leaves the     *)
(* memberships of its atoms to the assumptions; an instance of a labelled    *)
(* assumption is put in front of the goal with its antecedent discharged     *)
(* (rewriting with the assumptions would turn the instance into T). The      *)
(* hypotheses "no element of additive order 2 (3)" have the form             *)
(* `!v. .. ==> v = ring_0 l`: as assumptions they are conditional rewrites   *)
(* of every term for the simplifier (a proof below took 90 seconds for       *)
(* that reason); MPAIR_TORSION_TAC turns them into `(!v. ..) <=> T`, which   *)
(* still discharges the same hypothesis of a cited theorem by rewriting.     *)
(* ------------------------------------------------------------------------- *)

let MPAIR_MEMB_TAC tms =
  MAP_EVERY (fun t -> SUBGOAL_THEN t STRIP_ASSUME_TAC THENL
               [ASM_SIMP_TAC[GROUP_MUL; GROUP_POW; GROUP_INV; GROUP_ID;
                             GROUP_MUL_LID; GROUP_MUL_RID;
                             IN_SUBGROUP_MUL; IN_SUBGROUP_INV] THEN NO_TAC;
                ALL_TAC]) tms;;

let MPAIR_RING_TAC =
  W(fun (asl,w) -> MATCH_MP_TAC(RING_RULE w)) THEN ASM_REWRITE_TAC[];;

let MPAIR_INST_TAC lab tms =
  USE_THEN lab (MP_TAC o SPECL tms) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GROUP_ID] THEN NO_TAC; ALL_TAC];;

let MPAIR_TORSION_TAC =
  RULE_ASSUM_TAC(fun th ->
    let bod = snd(strip_forall(concl th)) in
    if is_imp bod && is_eq(rand bod) && is_var(lhand(rand bod))
    then EQT_INTRO th else th);;

(* ------------------------------------------------------------------------- *)
(* The values at the powers of T. A crossed homomorphism z of SL2(Z) in the  *)
(* coset functions has z(T^m)(x) = the sum of z(T)(x T^j) over j < m, and    *)
(* so has a primitive k of the cup product of z and z' when z vanishes at    *)
(* the powers of T. The value of k at a conjugate r a r^-1 in gm, at the     *)
(* coset of 1, is k(a)(r) when z(a) and z'(a) vanish at r (Lemma C2).        *)
(* ------------------------------------------------------------------------- *)

let SL2_COSET_CROSSED_HOM_T_POW = prove
 (`!(l:A ring) gm z.
        gm subgroup_of special_linear_group integer_ring /\
        z IN crossed_homomorphisms (special_linear_group integer_ring)
              (sl2_coset_module gm (ring_module l))
              (group_coinduced_action (special_linear_group integer_ring))
        ==> !m x. x IN group_carrier(special_linear_group integer_ring)
                  ==> z (group_pow (special_linear_group integer_ring)
                                   sl2_t m) x =
                      ring_sum l {j | j < m}
                       (\j. z sl2_t
                             (group_mul (special_linear_group integer_ring) x
                               (group_pow (special_linear_group integer_ring)
                                          sl2_t j)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A ring`; `gm:int^2^2->bool`; `z:int^2^2->int^2^2->A`]
        SL2_COSET_CROSSED_HOM_RING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zc") (CONJUNCTS_THEN2
   (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "zm") (CONJUNCTS_THEN2
     (LABEL_TAC "z1") (K ALL_TAC))))) THEN
  STRIP_ASSUME_TAC SL2_S_T THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[group_pow; CONJUNCT1 RING_SUM_CLAUSES_NUMSEG_LT];
    ALL_TAC] THEN
  X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
  MPAIR_MEMB_TAC
   [`group_pow (special_linear_group integer_ring) sl2_t m IN
     group_carrier(special_linear_group integer_ring)`;
    `group_mul (special_linear_group integer_ring) x
      (group_pow (special_linear_group integer_ring) sl2_t m) IN
     group_carrier(special_linear_group integer_ring)`;
    `(z:int^2^2->int^2^2->A) sl2_t
      (group_mul (special_linear_group integer_ring) x
        (group_pow (special_linear_group integer_ring) sl2_t m)) IN
     ring_carrier l`] THEN
  ASM_REWRITE_TAC[CONJUNCT2 RING_SUM_CLAUSES_NUMSEG_LT] THEN
  REWRITE_TAC[ADD1] THEN ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW_1]);;

let SL2_CUP_PRIMITIVE_CLAUSES = prove
 (`!(l:A ring) gm z z' k.
        gm subgroup_of special_linear_group integer_ring /\
        z IN crossed_homomorphisms (special_linear_group integer_ring)
              (sl2_coset_module gm (ring_module l))
              (group_coinduced_action (special_linear_group integer_ring)) /\
        z' IN crossed_homomorphisms (special_linear_group integer_ring)
              (sl2_coset_module gm (ring_module l))
              (group_coinduced_action (special_linear_group integer_ring)) /\
        (!a x. a IN group_carrier(special_linear_group integer_ring) /\
               x IN group_carrier(special_linear_group integer_ring)
               ==> k a x IN ring_carrier l) /\
        (!a y x. a IN group_carrier(special_linear_group integer_ring) /\
                 y IN gm /\
                 x IN group_carrier(special_linear_group integer_ring)
                 ==> k a (group_mul (special_linear_group integer_ring) y x) =
                     k a x) /\
        (!a b x.
             a IN group_carrier(special_linear_group integer_ring) /\
             b IN group_carrier(special_linear_group integer_ring) /\
             x IN group_carrier(special_linear_group integer_ring)
             ==> k (group_mul (special_linear_group integer_ring) a b) x =
                 ring_add l
                  (ring_add l (k a x)
                    (k b (group_mul (special_linear_group integer_ring) x a)))
                  (ring_mul l (ring_of_num l 6)
                    (ring_mul l (z a x)
                      (z' b (group_mul (special_linear_group integer_ring)
                                       x a)))))
        ==> (!x. x IN group_carrier(special_linear_group integer_ring)
                 ==> k (group_id (special_linear_group integer_ring)) x =
                     ring_0 l) /\
            (!r a. r IN group_carrier(special_linear_group integer_ring) /\
                   a IN group_carrier(special_linear_group integer_ring) /\
                   group_conjugation (special_linear_group integer_ring) r a
                   IN gm /\
                   z a r = ring_0 l /\ z' a r = ring_0 l
                   ==> k (group_conjugation
                           (special_linear_group integer_ring) r a)
                         (group_id (special_linear_group integer_ring)) =
                       k a r) /\
            ((!j x. x IN group_carrier(special_linear_group integer_ring)
                    ==> z (group_pow (special_linear_group integer_ring)
                                     sl2_t j) x = ring_0 l)
             ==> !m x. x IN group_carrier(special_linear_group integer_ring)
                       ==> k (group_pow (special_linear_group integer_ring)
                                        sl2_t m) x =
                           ring_sum l {j | j < m}
                            (\j. k sl2_t
                                  (group_mul
                                    (special_linear_group integer_ring) x
                                    (group_pow
                                      (special_linear_group integer_ring)
                                      sl2_t j))))`,
  let lemma = prove
   (`!G (r:A) a.
        r IN group_carrier G /\ a IN group_carrier G
        ==> group_mul G r a = group_mul G (group_conjugation G r a) r`,
    REWRITE_TAC[group_conjugation] THEN GROUP_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "kc")
     (CONJUNCTS_THEN2 (LABEL_TAC "ki") (LABEL_TAC "km")))))) THEN
  MP_TAC(ISPECL [`l:A ring`; `gm:int^2^2->bool`; `z:int^2^2->int^2^2->A`]
        SL2_COSET_CROSSED_HOM_RING) THEN
  MP_TAC(ISPECL [`l:A ring`; `gm:int^2^2->bool`; `z':int^2^2->int^2^2->A`]
        SL2_COSET_CROSSED_HOM_RING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "yc") (CONJUNCTS_THEN2
   (LABEL_TAC "yi") (CONJUNCTS_THEN2 (LABEL_TAC "ym") (K ALL_TAC)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zc") (CONJUNCTS_THEN2
   (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
     (LABEL_TAC "z1") (K ALL_TAC))))) THEN
  STRIP_ASSUME_TAC SL2_S_T THEN
  SUBGOAL_THEN
   `!y:int^2^2. y IN gm
                ==> y IN group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN CONJ_TAC THENL
   [X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_mul (special_linear_group integer_ring)
        (group_id (special_linear_group integer_ring))
        (group_id (special_linear_group integer_ring)) =
      (group_id (special_linear_group integer_ring):int^2^2) /\
      group_mul (special_linear_group integer_ring) x
        (group_id (special_linear_group integer_ring)) = (x:int^2^2) /\
      (z:int^2^2->int^2^2->A)
        (group_id (special_linear_group integer_ring)) x = ring_0 l`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID; GROUP_MUL_RID]; ALL_TAC] THEN
    MPAIR_MEMB_TAC
     [`(k:int^2^2->int^2^2->A)
         (group_id (special_linear_group integer_ring)) x IN
       ring_carrier l /\
       (z':int^2^2->int^2^2->A)
         (group_id (special_linear_group integer_ring)) x IN
       ring_carrier l`] THEN
    MPAIR_INST_TAC "km"
     [`group_id (special_linear_group integer_ring):int^2^2`;
      `group_id (special_linear_group integer_ring):int^2^2`;
      `x:int^2^2`] THEN
    ASM_REWRITE_TAC[] THEN MPAIR_RING_TAC;
    DISCH_THEN(LABEL_TAC "k1")] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    DISCH_THEN(LABEL_TAC "zt") THEN INDUCT_TAC THENL
     [ASM_SIMP_TAC[group_pow; CONJUNCT1 RING_SUM_CLAUSES_NUMSEG_LT];
      ALL_TAC] THEN
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    MPAIR_MEMB_TAC
     [`group_pow (special_linear_group integer_ring) sl2_t m IN
       group_carrier(special_linear_group integer_ring)`;
      `group_mul (special_linear_group integer_ring) x
        (group_pow (special_linear_group integer_ring) sl2_t m) IN
       group_carrier(special_linear_group integer_ring)`;
      `(k:int^2^2->int^2^2->A) sl2_t
        (group_mul (special_linear_group integer_ring) x
          (group_pow (special_linear_group integer_ring) sl2_t m)) IN
       ring_carrier l /\
       (z':int^2^2->int^2^2->A) sl2_t
        (group_mul (special_linear_group integer_ring) x
          (group_pow (special_linear_group integer_ring) sl2_t m)) IN
       ring_carrier l`] THEN
    ASM_REWRITE_TAC[CONJUNCT2 RING_SUM_CLAUSES_NUMSEG_LT] THEN
    REWRITE_TAC[ADD1] THEN ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW_1] THEN
    MP_TAC(ISPECL
     [`l:A ring`; `{j:num | j < m}`;
      `\j. (k:int^2^2->int^2^2->A) sl2_t
            (group_mul (special_linear_group integer_ring) x
              (group_pow (special_linear_group integer_ring) sl2_t j))`]
     RING_SUM) THEN
    SPEC_TAC
     (`ring_sum l {j:num | j < m}
        (\j. (k:int^2^2->int^2^2->A) sl2_t
              (group_mul (special_linear_group integer_ring) x
                (group_pow (special_linear_group integer_ring) sl2_t j)))`,
      `sm:A`) THEN
    GEN_TAC THEN DISCH_TAC THEN MPAIR_RING_TAC] THEN
  MAP_EVERY X_GEN_TAC [`r:int^2^2`; `a:int^2^2`] THEN STRIP_TAC THEN
  MPAIR_MEMB_TAC
   [`group_inv (special_linear_group integer_ring) (r:int^2^2) IN
     group_carrier(special_linear_group integer_ring)`] THEN
  SUBGOAL_THEN
   `group_mul (special_linear_group integer_ring) r
      (group_inv (special_linear_group integer_ring) r) =
    group_id (special_linear_group integer_ring) /\
    group_mul (special_linear_group integer_ring)
      (group_id (special_linear_group integer_ring)) r = (r:int^2^2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_RINV; GROUP_MUL_LID]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (special_linear_group integer_ring) r (a:int^2^2) =
    group_mul (special_linear_group integer_ring)
     (group_conjugation (special_linear_group integer_ring) r a) r`
  ASSUME_TAC THENL
   [MATCH_MP_TAC lemma THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[group_conjugation] THEN
  ABBREV_TAC
   `q = group_inv (special_linear_group integer_ring) (r:int^2^2)` THEN
  MPAIR_MEMB_TAC
   [`group_mul (special_linear_group integer_ring) a (q:int^2^2) IN
     group_carrier(special_linear_group integer_ring)`;
    `group_mul (special_linear_group integer_ring) r
      (group_mul (special_linear_group integer_ring) a (q:int^2^2)) IN
     group_carrier(special_linear_group integer_ring)`] THEN
  SUBGOAL_THEN
   `(k:int^2^2->int^2^2->A) q
      (group_mul (special_linear_group integer_ring)
        (group_conjugation (special_linear_group integer_ring) r a) r) =
    k q r /\
    (z':int^2^2->int^2^2->A) q
      (group_mul (special_linear_group integer_ring)
        (group_conjugation (special_linear_group integer_ring) r a) r) =
    z' q r /\
    k (group_id (special_linear_group integer_ring))
      (group_id (special_linear_group integer_ring)) = ring_0 l`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_ID]; ALL_TAC] THEN
  MPAIR_MEMB_TAC
   [`(k:int^2^2->int^2^2->A) r
       (group_id (special_linear_group integer_ring)) IN ring_carrier l /\
     k q r IN ring_carrier l /\ k a r IN ring_carrier l /\
     k (group_mul (special_linear_group integer_ring) a q) r IN
     ring_carrier l /\
     k (group_mul (special_linear_group integer_ring) r
         (group_mul (special_linear_group integer_ring) a q))
       (group_id (special_linear_group integer_ring)) IN ring_carrier l /\
     (z:int^2^2->int^2^2->A) r
       (group_id (special_linear_group integer_ring)) IN ring_carrier l /\
     (z':int^2^2->int^2^2->A) q r IN ring_carrier l /\
     z' (group_mul (special_linear_group integer_ring) a q) r IN
     ring_carrier l`] THEN
  MPAIR_INST_TAC "km"
   [`r:int^2^2`;
    `group_mul (special_linear_group integer_ring) a (q:int^2^2)`;
    `group_id (special_linear_group integer_ring):int^2^2`] THEN
  MPAIR_INST_TAC "km" [`a:int^2^2`; `q:int^2^2`; `r:int^2^2`] THEN
  MPAIR_INST_TAC "km"
   [`r:int^2^2`; `q:int^2^2`;
    `group_id (special_linear_group integer_ring):int^2^2`] THEN
  MPAIR_INST_TAC "ym" [`a:int^2^2`; `q:int^2^2`; `r:int^2^2`] THEN
  ASM_REWRITE_TAC[] THEN MPAIR_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Rules for the cusp sums: the chosen element of each class lies in gm, so  *)
(* the sum depends on the values on gm only; it is additive and compatible   *)
(* with scalars.                                                             *)
(* ------------------------------------------------------------------------- *)

let SL2_CUSP_SUM_CHOICE = prove
 (`!gm p.
        gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        p IN sl2_cusp_generators gm
        ==> (@q. q IN IMAGE (\y. group_conjugation
                                  (special_linear_group integer_ring) y p)
                            gm) IN gm`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`gm:int^2^2->bool`; `p:int^2^2`]
        SL2_CUSP_GENERATORS_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`special_linear_group integer_ring:(int^2^2)group`;
    `gm:int^2^2->bool`; `p:int^2^2`] GROUP_CONJUGATION_CLASS_CHOICE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:int^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  ASM_SIMP_TAC[GROUP_CONJUGATION_IN_SUBGROUP_EQ]);;

let SL2_CUSP_SUM_CLAUSES = prove
 (`!(l:A ring) gm.
        gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)}
        ==> (!f. sl2_cusp_sum l gm f IN ring_carrier l) /\
            (!f f'. (!s. s IN gm ==> f s = f' s)
                    ==> sl2_cusp_sum l gm f = sl2_cusp_sum l gm f') /\
            (!f f'. (!s. s IN gm
                         ==> f s IN ring_carrier l /\ f' s IN ring_carrier l)
                    ==> sl2_cusp_sum l gm (\s. ring_add l (f s) (f' s)) =
                        ring_add l (sl2_cusp_sum l gm f)
                                   (sl2_cusp_sum l gm f')) /\
            (!a f. a IN ring_carrier l /\
                   (!s. s IN gm ==> f s IN ring_carrier l)
                   ==> sl2_cusp_sum l gm (\s. ring_mul l a (f s)) =
                       ring_mul l a (sl2_cusp_sum l gm f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[sl2_cusp_sum; RING_SUM] THEN
  REPEAT STRIP_TAC THEN
  (MATCH_MP_TAC RING_SUM_EQ ORELSE MATCH_MP_TAC RING_SUM_ADD ORELSE
   MATCH_MP_TAC RING_SUM_LMUL) THEN
  ASM_SIMP_TAC[FINITE_SL2_CUSP_CLASSES; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `p:int^2^2` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC SL2_CUSP_SUM_CHOICE THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lemma C3: the cusp sum of a homomorphism d of gm into a ring without      *)
(* elements of additive order 2 or 3 is 0. For d = u_w and a cusp generator  *)
(* r T^m r^-1 the value is z_w(T^m)(r), the sum of z_w(T) over the orbit of  *)
(* the coset of r under T; so the cusp sum is the sum of z_w(T) over all     *)
(* cosets, and z_w(T)(x S) = z_w(U)(x) = w(x U) - w(x) has sum 0.            *)
(* ------------------------------------------------------------------------- *)

let SL2_CUSP_SUM_HOMOMORPHISM = prove
 (`!(l:A ring) gm d.
        gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        ring_mat2 (-- &1) (&0) (&0) (-- &1) IN gm /\
        (!v. v IN ring_carrier l /\ ring_add l v v = ring_0 l
             ==> v = ring_0 l) /\
        (!v. v IN ring_carrier l /\
             ring_add l v (ring_add l v v) = ring_0 l
             ==> v = ring_0 l) /\
        d IN crossed_homomorphisms
              (subgroup_generated (special_linear_group integer_ring) gm)
              (ring_module l) (\y:int^2^2 x:A. x)
        ==> sl2_cusp_sum l gm d = ring_0 l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MPAIR_TORSION_TAC THEN
  SUBGOAL_THEN
   `!y:int^2^2. y IN gm
                ==> y IN group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:A ring`; `gm:int^2^2->bool`; `ring_module (l:A ring)`;
    `d:int^2^2->A`] SL2_COSET_HOM_SURJECTIVE) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                  RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:int^2^2->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
  MP_TAC(ISPECL
   [`l:A ring`; `gm:int^2^2->bool`; `ring_module (l:A ring)`;
    `w:int^2^2->A`] SL2_COSET_COCYCLE) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN REWRITE_TAC[sl2_coset_hom] THEN
  ABBREV_TAC `z = sl2_coset_cocycle gm (ring_module (l:A ring)) w` THEN
  MP_TAC SL2_S_ST_PRODUCTS THEN
  ABBREV_TAC
   `u = group_mul (special_linear_group integer_ring) sl2_s sl2_t` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  ASSUME_TAC(CONJUNCT2 SL2_S_T) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "zs")
   (CONJUNCTS_THEN2 (LABEL_TAC "zu") (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`l:A ring`; `gm:int^2^2->bool`; `z:int^2^2->int^2^2->A`]
        SL2_COSET_CROSSED_HOM_RING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zc") (CONJUNCTS_THEN2
   (LABEL_TAC "zi") (CONJUNCTS_THEN2 (LABEL_TAC "zm") (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `w:int^2^2->A`]
        IN_SL2_COSET_RING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "wc") (LABEL_TAC "wi"))) THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`]
        SL2_COSET_RING_OPERATIONS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ops") THEN
  REMOVE_THEN "zs" (fun zs -> REMOVE_THEN "zu" (fun zu ->
    SUBGOAL_THEN
     `(!x. x IN group_carrier(special_linear_group integer_ring)
           ==> (z:int^2^2->int^2^2->A) sl2_s x = ring_0 l) /\
      (!x. x IN group_carrier(special_linear_group integer_ring)
           ==> (z:int^2^2->int^2^2->A) u x =
               ring_sub l
                (w(group_mul (special_linear_group integer_ring) x u))
                (w x))`
    (CONJUNCTS_THEN2 (LABEL_TAC "zsx") (LABEL_TAC "zux")) THENL
     [REWRITE_TAC[zs; zu] THEN
      USE_THEN "ops" (fun th -> REWRITE_TAC[th]) THEN
      CONJ_TAC THEN X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
      MPAIR_MEMB_TAC
       [`group_mul (special_linear_group integer_ring) x (u:int^2^2) IN
         group_carrier(special_linear_group integer_ring)`] THEN
      ASM_SIMP_TAC[RESTRICTION; group_coinduced_action; ring_sub];
      ALL_TAC])) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(special_linear_group integer_ring)
        ==> (z:int^2^2->int^2^2->A) sl2_t
              (group_mul (special_linear_group integer_ring) x sl2_s) =
            ring_sub l
             (w(group_mul (special_linear_group integer_ring) x u))
             (w x)`
  (LABEL_TAC "ztx") THENL
   [X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    MPAIR_MEMB_TAC
     [`group_mul (special_linear_group integer_ring) x sl2_s IN
       group_carrier(special_linear_group integer_ring) /\
       group_mul (special_linear_group integer_ring) x (u:int^2^2) IN
       group_carrier(special_linear_group integer_ring)`;
      `(z:int^2^2->int^2^2->A) sl2_t
        (group_mul (special_linear_group integer_ring) x sl2_s) IN
       ring_carrier l /\
       (w:int^2^2->A)
        (group_mul (special_linear_group integer_ring) x u) IN
       ring_carrier l /\
       w x IN ring_carrier l`;
      `(z:int^2^2->int^2^2->A) sl2_s x = ring_0 l /\
       z u x =
       ring_sub l (w(group_mul (special_linear_group integer_ring) x u))
                  (w x)`] THEN
    MPAIR_INST_TAC "zm" [`sl2_s`; `sl2_t`; `x:int^2^2`] THEN
    ASM_REWRITE_TAC[] THEN MPAIR_RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:A ring`; `gm:int^2^2->bool`; `(z:int^2^2->int^2^2->A) sl2_t`;
    `RESTRICTION gm
      (\x. (z:int^2^2->int^2^2->A) x
            (group_id (special_linear_group integer_ring)))`]
   SL2_CUSP_SUM_COSET_SUM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "zi" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`r:int^2^2`; `m:num`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    MPAIR_MEMB_TAC
     [`group_pow (special_linear_group integer_ring) sl2_t m IN
       group_carrier(special_linear_group integer_ring)`] THEN
    TRANS_TAC EQ_TRANS
     `(z:int^2^2->int^2^2->A)
        (group_pow (special_linear_group integer_ring) sl2_t m) r` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SHAPIRO_CROSSED_CONJUGATE THEN
      MAP_EVERY EXISTS_TAC
       [`l:A ring`; `gm:int^2^2->bool`; `ring_module (l:A ring)`] THEN
      ASM_REWRITE_TAC[MODULE_RING_MODULE; GSYM sl2_coset_module];
      MP_TAC(ISPECL
       [`l:A ring`; `gm:int^2^2->bool`; `z:int^2^2->int^2^2->A`]
       SL2_COSET_CROSSED_HOM_T_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`special_linear_group integer_ring:(int^2^2)group`; `gm:int^2^2->bool`;
    `ring_additive_group (l:A ring)`; `(z:int^2^2->int^2^2->A) sl2_t`;
    `sl2_s`] GROUP_COSET_SUM_TRANSLATE) THEN
  ASM_REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP; SL2_S_T] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "zi" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  TRANS_TAC EQ_TRANS
   `group_coset_sum (special_linear_group integer_ring) gm
     (ring_additive_group l)
     (\x. ring_sub l
           ((w:int^2^2->A)
              (group_mul (special_linear_group integer_ring) x u))
           (w x))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_COSET_SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`special_linear_group integer_ring:(int^2^2)group`; `gm:int^2^2->bool`;
    `l:A ring`] GROUP_COSET_SUM_RING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPECL
     [`\x. (w:int^2^2->A)
            (group_mul (special_linear_group integer_ring) x u)`;
      `w:int^2^2->A`] o CONJUNCT1 o CONJUNCT2)) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`special_linear_group integer_ring:(int^2^2)group`; `gm:int^2^2->bool`;
    `ring_additive_group (l:A ring)`; `w:int^2^2->A`; `u:int^2^2`]
   GROUP_COSET_SUM_TRANSLATE) THEN
  ASM_REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_SUB_REFL THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lemma D3 (b), (c) for one primitive. For parabolic homomorphisms x, y of  *)
(* gm into l write x = iota(c) with a Manin symbol c and y = u_w with a      *)
(* coset function w, let z = z^c and z' = z_w be their cocycles and k the    *)
(* primitive of SL2_CUP_PRIMITIVE. Then kappa(s) = k(s)(1) is a primitive    *)
(* of 6 x(s) y(t) on gm, its value at a cusp generator r T^m r^-1 is the     *)
(* sum of k(T) over the orbit of the coset of r under T, so its cusp sum is  *)
(* the sum of k(T) over all cosets; and                                      *)
(*                                                                           *)
(*      k(T)(x S) = k(U)(x) - 6 c(x) (w(x U) - w(x))                         *)
(*                = 6 c(x) w(x) + ph(x U) - ph(x),                           *)
(*      ph(x) = 2 (c(x) w(x) + c(x) w(x U) + c(x U) w(x)),                   *)
(*                                                                           *)
(* by c(x) + c(x U) + c(x U U) = 0. Hence the cusp sum is 6 <c,w>, which is  *)
(* 6 b(x,y) by MANIN_FORM of FLT/manin_form.ml.                              *)
(* ------------------------------------------------------------------------- *)

let MANIN_FORM_PRIMITIVE = prove
 (`!(l:A ring) gm x y.
        gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        ring_mat2 (-- &1) (&0) (&0) (-- &1) IN gm /\
        (!v. v IN ring_carrier l /\ ring_add l v v = ring_0 l
             ==> v = ring_0 l) /\
        (!v. v IN ring_carrier l /\
             ring_add l v (ring_add l v v) = ring_0 l
             ==> v = ring_0 l) /\
        x IN period_parabolic_homs gm (ring_module l) /\
        y IN period_parabolic_homs gm (ring_module l)
        ==> ?kappa.
                (!s. s IN gm ==> kappa s IN ring_carrier l) /\
                (!s t. s IN gm /\ t IN gm
                       ==> kappa(group_mul (special_linear_group integer_ring)
                                           s t) =
                           ring_add l (ring_add l (kappa s) (kappa t))
                            (ring_mul l (ring_of_num l 6)
                              (ring_mul l (x s) (y t)))) /\
                sl2_cusp_sum l gm kappa =
                ring_mul l (ring_of_num l 6) (manin_form l gm x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MPAIR_TORSION_TAC THEN
  SUBGOAL_THEN
   `!y:int^2^2. y IN gm
                ==> y IN group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:A ring`; `gm:int^2^2->bool`; `ring_module (l:A ring)`;
    `x:int^2^2->A`] MANIN_SYMBOL_HOM_SURJECTIVE) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:int^2^2->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  SUBGOAL_THEN
   `(y:int^2^2->A) IN
    crossed_homomorphisms
     (subgroup_generated (special_linear_group integer_ring) gm)
     (ring_module l) (\y:int^2^2 x:A. x) /\
    (!s. s IN gm /\ ring_matrix_trace integer_ring s pow 2 = &4
         ==> y s = ring_0 l)`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "yp")) THENL
   [UNDISCH_TAC
     `(y:int^2^2->A) IN period_parabolic_homs gm (ring_module l)` THEN
    ASM_SIMP_TAC[PERIOD_PARABOLIC_HOMS_CROSSED; IN_ELIM_THM;
                 RING_MODULE_FST_SND; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:A ring`; `gm:int^2^2->bool`; `ring_module (l:A ring)`;
    `y:int^2^2->A`] SL2_COSET_HOM_SURJECTIVE) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                  RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:int^2^2->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  MP_TAC(ISPECL
   [`gm:int^2^2->bool`; `l:A ring`; `c:int^2^2->A`; `w:int^2^2->A`]
   MANIN_FORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`l:A ring`; `gm:int^2^2->bool`; `ring_module (l:A ring)`;
    `c:int^2^2->A`] MANIN_SYMBOL_COCYCLE) THEN
  MP_TAC(ISPECL
   [`l:A ring`; `gm:int^2^2->bool`; `ring_module (l:A ring)`;
    `w:int^2^2->A`] SL2_COSET_COCYCLE) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  REWRITE_TAC[manin_symbol_hom; sl2_coset_hom] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[manin_symbol_hom; sl2_coset_hom]) THEN
  MPAIR_TORSION_TAC THEN
  ABBREV_TAC `z = manin_symbol_cocycle gm (ring_module (l:A ring)) c` THEN
  ABBREV_TAC `z' = sl2_coset_cocycle gm (ring_module (l:A ring)) w` THEN
  MP_TAC SL2_S_ST_PRODUCTS THEN
  ABBREV_TAC
   `u = group_mul (special_linear_group integer_ring) sl2_s sl2_t` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  ASSUME_TAC(CONJUNCT2 SL2_S_T) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ys")
   (CONJUNCTS_THEN2 (LABEL_TAC "yu") ASSUME_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "zt0"))))) THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`]
        SL2_COSET_RING_OPERATIONS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ops") THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `w:int^2^2->A`]
        IN_SL2_COSET_RING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "wc") (LABEL_TAC "wi"))) THEN
  MP_TAC(ISPECL
   [`l:A ring`; `gm:int^2^2->bool`; `ring_module (l:A ring)`;
    `c:int^2^2->A`] IN_MANIN_SYMBOLS) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                  RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "cm"))) THEN
  ASM_SIMP_TAC[IN_SL2_COSET_RING] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "cc") (LABEL_TAC "ci"))) THEN
  REMOVE_THEN "ys" (fun ys -> REMOVE_THEN "yu" (fun yu ->
    SUBGOAL_THEN
     `(!x. x IN group_carrier(special_linear_group integer_ring)
           ==> (z':int^2^2->int^2^2->A) sl2_s x = ring_0 l) /\
      (!x. x IN group_carrier(special_linear_group integer_ring)
           ==> (z':int^2^2->int^2^2->A) u x =
               ring_sub l
                (w(group_mul (special_linear_group integer_ring) x u))
                (w x))`
    (CONJUNCTS_THEN2 (LABEL_TAC "ysx") (LABEL_TAC "yux")) THENL
     [REWRITE_TAC[ys; yu] THEN
      USE_THEN "ops" (fun th -> REWRITE_TAC[th]) THEN
      CONJ_TAC THEN X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
      MPAIR_MEMB_TAC
       [`group_mul (special_linear_group integer_ring) x (u:int^2^2) IN
         group_carrier(special_linear_group integer_ring)`] THEN
      ASM_SIMP_TAC[RESTRICTION; group_coinduced_action; ring_sub];
      ALL_TAC])) THEN
  SUBGOAL_THEN
   `!j x. x IN group_carrier(special_linear_group integer_ring)
          ==> (z:int^2^2->int^2^2->A)
                (group_pow (special_linear_group integer_ring) sl2_t j) x =
              ring_0 l`
  (LABEL_TAC "zt") THENL
   [REPEAT STRIP_TAC THEN
    REMOVE_THEN "zt0" (MP_TAC o SPEC `&j:int`) THEN
    REWRITE_TAC[GROUP_ZPOW_POW] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "ops" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[RESTRICTION];
    REMOVE_THEN "zt0" (K ALL_TAC)] THEN
  MP_TAC(ISPECL [`l:A ring`; `gm:int^2^2->bool`; `z':int^2^2->int^2^2->A`]
        SL2_COSET_CROSSED_HOM_RING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "yc") (CONJUNCTS_THEN2
   (LABEL_TAC "yi") (CONJUNCTS_THEN2 (LABEL_TAC "ym") (K ALL_TAC)))) THEN
  MP_TAC(ISPECL
   [`l:A ring`; `gm:int^2^2->bool`; `z:int^2^2->int^2^2->A`;
    `z':int^2^2->int^2^2->A`] SL2_CUP_PRIMITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int^2^2->int^2^2->A`
   (CONJUNCTS_THEN2 (LABEL_TAC "kc") (CONJUNCTS_THEN2 (LABEL_TAC "ki")
     (CONJUNCTS_THEN2 (LABEL_TAC "km") (CONJUNCTS_THEN2 (LABEL_TAC "ks")
       (LABEL_TAC "ku")))))) THEN
  MP_TAC(ISPECL
   [`l:A ring`; `gm:int^2^2->bool`; `z:int^2^2->int^2^2->A`;
    `z':int^2^2->int^2^2->A`; `k:int^2^2->int^2^2->A`]
   SL2_CUP_PRIMITIVE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "kcj") (LABEL_TAC "ktp"))) THEN
  EXISTS_TAC
   `\s. (k:int^2^2->int^2^2->A) s
          (group_id (special_linear_group integer_ring))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
    MPAIR_MEMB_TAC
     [`(s:int^2^2) IN group_carrier(special_linear_group integer_ring)`] THEN
    ASM_SIMP_TAC[GROUP_ID];
    MAP_EVERY X_GEN_TAC [`s:int^2^2`; `t:int^2^2`] THEN STRIP_TAC THEN
    MPAIR_MEMB_TAC
     [`(s:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
       (t:int^2^2) IN group_carrier(special_linear_group integer_ring)`;
      `group_mul (special_linear_group integer_ring) s
         (group_id (special_linear_group integer_ring)) = (s:int^2^2) /\
       group_mul (special_linear_group integer_ring)
         (group_id (special_linear_group integer_ring)) s = s`] THEN
    MPAIR_INST_TAC "ki"
     [`t:int^2^2`; `s:int^2^2`;
      `group_id (special_linear_group integer_ring):int^2^2`] THEN
    MPAIR_INST_TAC "yi"
     [`t:int^2^2`; `s:int^2^2`;
      `group_id (special_linear_group integer_ring):int^2^2`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    MPAIR_INST_TAC "km"
     [`s:int^2^2`; `t:int^2^2`;
      `group_id (special_linear_group integer_ring):int^2^2`] THEN
    ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:A ring`; `gm:int^2^2->bool`; `(k:int^2^2->int^2^2->A) sl2_t`;
    `\s. (k:int^2^2->int^2^2->A) s
           (group_id (special_linear_group integer_ring))`]
   SL2_CUSP_SUM_COSET_SUM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "ki" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`r:int^2^2`; `m:num`] THEN STRIP_TAC THEN
    MPAIR_MEMB_TAC
     [`group_pow (special_linear_group integer_ring) sl2_t m IN
       group_carrier(special_linear_group integer_ring)`] THEN
    TRANS_TAC EQ_TRANS
     `(k:int^2^2->int^2^2->A)
        (group_pow (special_linear_group integer_ring) sl2_t m) r` THEN
    CONJ_TAC THENL
     [ALL_TAC; USE_THEN "ktp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
    USE_THEN "kcj" MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `(z':int^2^2->int^2^2->A)
        (group_conjugation (special_linear_group integer_ring) r
          (group_pow (special_linear_group integer_ring) sl2_t m))
        (group_id (special_linear_group integer_ring))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC GROUP_SHAPIRO_CROSSED_CONJUGATE THEN
      MAP_EVERY EXISTS_TAC
       [`l:A ring`; `gm:int^2^2->bool`; `ring_module (l:A ring)`] THEN
      ASM_REWRITE_TAC[MODULE_RING_MODULE; GSYM sl2_coset_module];
      USE_THEN "yp" (MP_TAC o SPEC
       `group_conjugation (special_linear_group integer_ring) r
         (group_pow (special_linear_group integer_ring) sl2_t m)`) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[SL2_CONJUGATION_T_POW] THEN CONV_TAC INT_REDUCE_CONV;
        ASM_REWRITE_TAC[RESTRICTION]]];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(special_linear_group integer_ring)
        ==> (k:int^2^2->int^2^2->A) sl2_t
              (group_mul (special_linear_group integer_ring) x sl2_s) =
            ring_add l
             (ring_mul l (ring_of_num l 6) (ring_mul l (c x) (w x)))
             (ring_sub l
               (ring_mul l (ring_of_num l 2)
                 (ring_add l
                   (ring_mul l
                     (c(group_mul (special_linear_group integer_ring) x u))
                     (w(group_mul (special_linear_group integer_ring) x u)))
                   (ring_add l
                     (ring_mul l
                       (c(group_mul (special_linear_group integer_ring) x u))
                       (w(group_mul (special_linear_group integer_ring)
                           (group_mul (special_linear_group integer_ring)
                              x u) u)))
                     (ring_mul l
                       (c(group_mul (special_linear_group integer_ring)
                           (group_mul (special_linear_group integer_ring)
                              x u) u))
                       (w(group_mul (special_linear_group integer_ring)
                            x u))))))
               (ring_mul l (ring_of_num l 2)
                 (ring_add l (ring_mul l (c x) (w x))
                   (ring_add l
                     (ring_mul l (c x)
                       (w(group_mul (special_linear_group integer_ring)
                            x u)))
                     (ring_mul l
                       (c(group_mul (special_linear_group integer_ring) x u))
                       (w x))))))`
  (LABEL_TAC "ktx") THENL
   [X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    MPAIR_MEMB_TAC
     [`group_mul (special_linear_group integer_ring) x sl2_s IN
       group_carrier(special_linear_group integer_ring) /\
       group_mul (special_linear_group integer_ring) x (u:int^2^2) IN
       group_carrier(special_linear_group integer_ring)`;
      `group_mul (special_linear_group integer_ring)
        (group_mul (special_linear_group integer_ring) x u) (u:int^2^2) IN
       group_carrier(special_linear_group integer_ring)`;
      `(c:int^2^2->A) x IN ring_carrier l /\
       c (group_mul (special_linear_group integer_ring) x u) IN
       ring_carrier l /\
       c (group_mul (special_linear_group integer_ring)
           (group_mul (special_linear_group integer_ring) x u) u) IN
       ring_carrier l /\
       (w:int^2^2->A) x IN ring_carrier l /\
       w (group_mul (special_linear_group integer_ring) x u) IN
       ring_carrier l /\
       w (group_mul (special_linear_group integer_ring)
           (group_mul (special_linear_group integer_ring) x u) u) IN
       ring_carrier l`;
      `(k:int^2^2->int^2^2->A) sl2_t
        (group_mul (special_linear_group integer_ring) x sl2_s) IN
       ring_carrier l /\
       k sl2_s x IN ring_carrier l /\ k u x IN ring_carrier l /\
       (z':int^2^2->int^2^2->A) sl2_t
        (group_mul (special_linear_group integer_ring) x sl2_s) IN
       ring_carrier l`;
      `(z':int^2^2->int^2^2->A) sl2_s x = ring_0 l /\
       z' u x =
       ring_sub l (w(group_mul (special_linear_group integer_ring) x u))
                  (w x) /\
       z' u (group_mul (special_linear_group integer_ring) x u) =
       ring_sub l
        (w(group_mul (special_linear_group integer_ring)
            (group_mul (special_linear_group integer_ring) x u) u))
        (w(group_mul (special_linear_group integer_ring) x u))`] THEN
    MPAIR_INST_TAC "ks" [`x:int^2^2`] THEN
    MPAIR_INST_TAC "ku" [`x:int^2^2`] THEN
    MPAIR_INST_TAC "km" [`sl2_s`; `sl2_t`; `x:int^2^2`] THEN
    MPAIR_INST_TAC "ym" [`sl2_s`; `sl2_t`; `x:int^2^2`] THEN
    MPAIR_INST_TAC "cm" [`x:int^2^2`] THEN
    ASM_REWRITE_TAC[] THEN MPAIR_RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`special_linear_group integer_ring:(int^2^2)group`; `gm:int^2^2->bool`;
    `ring_additive_group (l:A ring)`; `(k:int^2^2->int^2^2->A) sl2_t`;
    `sl2_s`] GROUP_COSET_SUM_TRANSLATE) THEN
  ASM_REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP; SL2_S_T] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "ki" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL
   [`special_linear_group integer_ring:(int^2^2)group`; `gm:int^2^2->bool`;
    `l:A ring`;
    `\x. ring_mul l (ring_of_num l 6)
          (ring_mul l ((c:int^2^2->A) x) (w x))`;
    `\x. ring_mul l (ring_of_num l 2)
          (ring_add l (ring_mul l ((c:int^2^2->A) x) (w x))
            (ring_add l
              (ring_mul l (c x)
                (w(group_mul (special_linear_group integer_ring) x u)))
              (ring_mul l
                (c(group_mul (special_linear_group integer_ring) x u))
                (w x))))`;
    `u:int^2^2`] GROUP_COSET_SUM_COBOUNDARY) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
      MPAIR_MEMB_TAC
       [`group_mul (special_linear_group integer_ring) x (u:int^2^2) IN
         group_carrier(special_linear_group integer_ring)`;
        `(c:int^2^2->A) x IN ring_carrier l /\
         c (group_mul (special_linear_group integer_ring) x u) IN
         ring_carrier l /\
         (w:int^2^2->A) x IN ring_carrier l /\
         w (group_mul (special_linear_group integer_ring) x u) IN
         ring_carrier l`] THEN
      CONJ_TAC THEN RING_CARRIER_TAC;
      MAP_EVERY X_GEN_TAC [`y:int^2^2`; `x:int^2^2`] THEN STRIP_TAC THEN
      MPAIR_MEMB_TAC
       [`(y:int^2^2) IN group_carrier(special_linear_group integer_ring)`;
        `group_mul (special_linear_group integer_ring) x (u:int^2^2) IN
         group_carrier(special_linear_group integer_ring)`] THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`special_linear_group integer_ring:(int^2^2)group`; `gm:int^2^2->bool`;
    `l:A ring`] GROUP_COSET_SUM_RING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`ring_of_num (l:A ring) 6`;
    `\x. ring_mul l ((c:int^2^2->A) x) (w x)`] o last o CONJUNCTS) THEN
  REWRITE_TAC[RING_OF_NUM] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  REWRITE_TAC[group_coset_pairing] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC GROUP_COSET_SUM_EQ THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The parabolic homomorphisms of gm into a ring, pointwise.                 *)
(* ------------------------------------------------------------------------- *)

let IN_PERIOD_PARABOLIC_HOMS_RING = prove
 (`!gm (l:A ring) x.
        gm subgroup_of special_linear_group integer_ring
        ==> (x IN period_parabolic_homs gm (ring_module l) <=>
             EXTENSIONAL gm x /\
             (!s. s IN gm ==> x s IN ring_carrier l) /\
             (!s t. s IN gm /\ t IN gm
                    ==> x(group_mul (special_linear_group integer_ring) s t) =
                        ring_add l (x s) (x t)) /\
             (!s. s IN gm /\ ring_matrix_trace integer_ring s pow 2 = &4
                  ==> x s = ring_0 l))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[PERIOD_PARABOLIC_HOMS_CROSSED; IN_ELIM_THM;
               crossed_homomorphisms; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED; RING_MODULE_FST_SND;
               RING_ADDITIVE_GROUP] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC; IN]);;

(* ------------------------------------------------------------------------- *)
(* A ring without elements of additive order 2 or 3 has none of order 6.     *)
(* ------------------------------------------------------------------------- *)

let RING_MUL_6_CANCEL = prove
 (`!(l:A ring) v v'.
        (!v. v IN ring_carrier l /\ ring_add l v v = ring_0 l
             ==> v = ring_0 l) /\
        (!v. v IN ring_carrier l /\
             ring_add l v (ring_add l v v) = ring_0 l
             ==> v = ring_0 l) /\
        v IN ring_carrier l /\ v' IN ring_carrier l /\
        ring_mul l (ring_of_num l 6) v = ring_mul l (ring_of_num l 6) v'
        ==> v = v'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_sub l v v':A = ring_0 l` MP_TAC THENL
   [ALL_TAC; MPAIR_RING_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SUB] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SUB; RING_ADD] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN MPAIR_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma D3 (c), the characterization (A4) of the form: for parabolic x, y   *)
(* and EVERY function kappa on gm with                                       *)
(*                                                                           *)
(*      kappa(s t) = kappa(s) + kappa(t) + x(s) y(t)                         *)
(*                                                                           *)
(* the form b(x,y) is the cusp sum of kappa. (With the generators and the    *)
(* cocycles of FLT/manin_symbols.ml the sign is +.) The difference of        *)
(* two primitives is a homomorphism, whose cusp sum is 0. The first form     *)
(* has the factor 6, for which a primitive exists over every ring            *)
(* (MANIN_FORM_PRIMITIVE).                                                   *)
(* ------------------------------------------------------------------------- *)

let MANIN_FORM_CUSP_SUM_SIX = prove
 (`!(l:A ring) gm x y kappa.
        gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        ring_mat2 (-- &1) (&0) (&0) (-- &1) IN gm /\
        (!v. v IN ring_carrier l /\ ring_add l v v = ring_0 l
             ==> v = ring_0 l) /\
        (!v. v IN ring_carrier l /\
             ring_add l v (ring_add l v v) = ring_0 l
             ==> v = ring_0 l) /\
        x IN period_parabolic_homs gm (ring_module l) /\
        y IN period_parabolic_homs gm (ring_module l) /\
        (!s. s IN gm ==> kappa s IN ring_carrier l) /\
        (!s t. s IN gm /\ t IN gm
               ==> kappa(group_mul (special_linear_group integer_ring) s t) =
                   ring_add l (ring_add l (kappa s) (kappa t))
                    (ring_mul l (ring_of_num l 6) (ring_mul l (x s) (y t))))
        ==> sl2_cusp_sum l gm kappa =
            ring_mul l (ring_of_num l 6) (manin_form l gm x y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MPAIR_TORSION_TAC THEN
  MP_TAC(ISPECL
   [`l:A ring`; `gm:int^2^2->bool`; `x:int^2^2->A`; `y:int^2^2->A`]
   MANIN_FORM_PRIMITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `kappa0:int^2^2->A`
   (CONJUNCTS_THEN2 (LABEL_TAC "k0c") (CONJUNCTS_THEN2 (LABEL_TAC "k0m")
     (SUBST1_TAC o SYM)))) THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `x:int^2^2->A`]
        IN_PERIOD_PARABOLIC_HOMS_RING) THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `y:int^2^2->A`]
        IN_PERIOD_PARABOLIC_HOMS_RING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "yc") (K ALL_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "xc") (K ALL_TAC))) THEN
  MP_TAC(ISPECL
   [`l:A ring`; `gm:int^2^2->bool`;
    `RESTRICTION gm
      (\s. ring_sub l ((kappa:int^2^2->A) s) (kappa0 s))`]
   SL2_CUSP_SUM_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED; RESTRICTION_IN_EXTENSIONAL;
                 RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RESTRICTION; RING_SUB]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`s:int^2^2`; `t:int^2^2`] THEN STRIP_TAC THEN
    MPAIR_MEMB_TAC
     [`group_mul (special_linear_group integer_ring) s (t:int^2^2) IN gm`;
      `(kappa:int^2^2->A) s IN ring_carrier l /\
       kappa t IN ring_carrier l /\
       (kappa0:int^2^2->A) s IN ring_carrier l /\
       kappa0 t IN ring_carrier l /\
       (x:int^2^2->A) s IN ring_carrier l /\
       (y:int^2^2->A) t IN ring_carrier l`] THEN
    ASM_SIMP_TAC[RESTRICTION] THEN MPAIR_RING_TAC;
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`l:A ring`; `gm:int^2^2->bool`] SL2_CUSP_SUM_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sc") (CONJUNCTS_THEN2
   (LABEL_TAC "se") (CONJUNCTS_THEN2 (LABEL_TAC "sa") (K ALL_TAC)))) THEN
  TRANS_TAC EQ_TRANS
   `sl2_cusp_sum l gm
     (\s. ring_add l ((kappa0:int^2^2->A) s)
           (RESTRICTION gm (\s. ring_sub l (kappa s) (kappa0 s)) s))` THEN
  CONJ_TAC THENL
   [USE_THEN "se" MATCH_MP_TAC THEN X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
    MPAIR_MEMB_TAC
     [`(kappa:int^2^2->A) s IN ring_carrier l /\
       (kappa0:int^2^2->A) s IN ring_carrier l`] THEN
    ASM_SIMP_TAC[RESTRICTION] THEN MPAIR_RING_TAC;
    ALL_TAC] THEN
  USE_THEN "sa" (MP_TAC o SPECL
   [`kappa0:int^2^2->A`;
    `RESTRICTION gm
      (\s. ring_sub l ((kappa:int^2^2->A) s) (kappa0 s))`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RESTRICTION; RING_SUB]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RING_ADD_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* Lemma D3 (a): a primitive kappa of a product a x(s) y(t) on a subgroup h, *)
(* with y additive, takes the same value at p and at its conjugates by h     *)
(* whenever x and y vanish at p.                                             *)
(* ------------------------------------------------------------------------- *)

let GROUP_CUP_PRIMITIVE_CONJUGATION = prove
 (`!(G:K group) h (l:A ring) a x y kappa.
        h subgroup_of G /\ a IN ring_carrier l /\
        (!s. s IN h
             ==> x s IN ring_carrier l /\ y s IN ring_carrier l /\
                 kappa s IN ring_carrier l) /\
        (!s t. s IN h /\ t IN h
               ==> y(group_mul G s t) = ring_add l (y s) (y t)) /\
        (!s t. s IN h /\ t IN h
               ==> kappa(group_mul G s t) =
                   ring_add l (ring_add l (kappa s) (kappa t))
                              (ring_mul l a (ring_mul l (x s) (y t))))
        ==> !d p. d IN h /\ p IN h /\ x p = ring_0 l /\ y p = ring_0 l
                  ==> kappa(group_conjugation G d p) = kappa p`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "vc") (CONJUNCTS_THEN2 (LABEL_TAC "ym")
     (LABEL_TAC "km"))))) THEN
  MAP_EVERY X_GEN_TAC [`d:K`; `p:K`] THEN STRIP_TAC THEN
  REWRITE_TAC[group_conjugation] THEN
  SUBGOAL_THEN `!s:K. s IN h ==> s IN group_carrier G` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_id G IN (h:K->bool) /\ group_inv G (d:K) IN h` STRIP_ASSUME_TAC
  THENL [ASM_SIMP_TAC[IN_SUBGROUP_ID; IN_SUBGROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (group_id G) (group_id G) = (group_id G:K) /\
    group_mul G d (group_inv G d) = group_id G`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ID; GROUP_MUL_RINV]; ALL_TAC] THEN
  ABBREV_TAC `q = group_inv G (d:K)` THEN
  SUBGOAL_THEN
   `group_mul G (p:K) q IN h /\ group_mul G d (group_mul G p q) IN h`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBGROUP_MUL]; ALL_TAC] THEN
  MAP_EVERY (fun t ->
     USE_THEN "vc" (MP_TAC o SPEC t) THEN
     ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC])
   [`group_id G:K`; `d:K`; `q:K`; `p:K`; `group_mul G (p:K) q`;
    `group_mul G (d:K) (group_mul G p q)`] THEN
  MAP_EVERY (fun (lab,tms) ->
     USE_THEN lab (MP_TAC o SPECL tms) THEN
     ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC])
   ["ym",[`group_id G:K`; `group_id G:K`];
    "km",[`group_id G:K`; `group_id G:K`];
    "ym",[`d:K`; `q:K`]; "km",[`d:K`; `q:K`];
    "ym",[`p:K`; `q:K`]; "km",[`p:K`; `q:K`];
    "km",[`d:K`; `group_mul G (p:K) q`]] THEN
  ASM_REWRITE_TAC[] THEN MPAIR_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma D4, the invariance (A3) of the form under conjugation by an         *)
(* integer matrix a of positive determinant: if a s = s' a sets up a         *)
(* correspondence between gm2 and gm, and x2 s = x s', y2 s = y s' along     *)
(* it, then b_gm2(x2,y2) = b_gm(x,y). A primitive kappa of 6 x(s) y(t) on    *)
(* gm goes over to a primitive kappa2 of 6 x2(s) y2(t) on gm2, the cusp      *)
(* generators correspond (SL2_CUSP_SUM_INTERTWINE: here det a > 0 is used),  *)
(* and kappa is constant on the classes of the cusp generators.              *)
(* ------------------------------------------------------------------------- *)

let MANIN_FORM_CONJUGATION = prove
 (`!(l:A ring) gm gm2 (a:int^2^2) x y x2 y2.
        (gm subgroup_of special_linear_group integer_ring /\
         FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                 x IN group_carrier(special_linear_group integer_ring)} /\
         ring_mat2 (-- &1) (&0) (&0) (-- &1) IN gm) /\
        (gm2 subgroup_of special_linear_group integer_ring /\
         FINITE {left_coset (special_linear_group integer_ring) x gm2 | x |
                 x IN group_carrier(special_linear_group integer_ring)} /\
         ring_mat2 (-- &1) (&0) (&0) (-- &1) IN gm2) /\
        (!v. v IN ring_carrier l /\ ring_add l v v = ring_0 l
             ==> v = ring_0 l) /\
        (!v. v IN ring_carrier l /\
             ring_add l v (ring_add l v v) = ring_0 l
             ==> v = ring_0 l) /\
        &0 < ring_matrix_det integer_ring a /\
        (!s. s IN gm2
             ==> ?s'. s' IN gm /\
                      ring_matrix_mul integer_ring a s =
                      ring_matrix_mul integer_ring s' a) /\
        (!s'. s' IN gm
              ==> ?s. s IN gm2 /\
                      ring_matrix_mul integer_ring a s =
                      ring_matrix_mul integer_ring s' a) /\
        x IN period_parabolic_homs gm (ring_module l) /\
        y IN period_parabolic_homs gm (ring_module l) /\
        x2 IN period_parabolic_homs gm2 (ring_module l) /\
        y2 IN period_parabolic_homs gm2 (ring_module l) /\
        (!s s'. s IN gm2 /\ s' IN gm /\
                ring_matrix_mul integer_ring a s =
                ring_matrix_mul integer_ring s' a
                ==> x2 s = x s' /\ y2 s = y s')
        ==> manin_form l gm2 x2 y2 = manin_form l gm x y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2
   STRIP_ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "s21")
     (CONJUNCTS_THEN2 (LABEL_TAC "s12") (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xy")))))))))))) THEN
  MATCH_MP_TAC RING_MUL_6_CANCEL THEN EXISTS_TAC `l:A ring` THEN
  ASM_REWRITE_TAC[MANIN_FORM_IN_CARRIER] THEN MPAIR_TORSION_TAC THEN
  MP_TAC(ISPECL
   [`l:A ring`; `gm:int^2^2->bool`; `x:int^2^2->A`; `y:int^2^2->A`]
   MANIN_FORM_PRIMITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `kappa:int^2^2->A`
   (CONJUNCTS_THEN2 (LABEL_TAC "kc") (CONJUNCTS_THEN2 (LABEL_TAC "km")
     (SUBST1_TAC o SYM)))) THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `x:int^2^2->A`]
        IN_PERIOD_PARABOLIC_HOMS_RING) THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `y:int^2^2->A`]
        IN_PERIOD_PARABOLIC_HOMS_RING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "yc")
   (CONJUNCTS_THEN2 (LABEL_TAC "ya") (LABEL_TAC "yp")))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "xc")
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "xp")))) THEN
  ABBREV_TAC
   `corr = \s:int^2^2. @s':int^2^2.
            s' IN gm /\
            ring_matrix_mul integer_ring a s =
            ring_matrix_mul integer_ring s' a` THEN
  SUBGOAL_THEN
   `!s. s IN gm2
        ==> (corr:int^2^2->int^2^2) s IN gm /\
            ring_matrix_mul integer_ring a s =
            ring_matrix_mul integer_ring (corr s) a`
  (LABEL_TAC "ch") THENL
   [X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN EXPAND_TAC "corr" THEN
    CONV_TAC SELECT_CONV THEN USE_THEN "s21" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s s'. s IN gm2 /\ s' IN gm /\
           ring_matrix_mul integer_ring a s =
           ring_matrix_mul integer_ring s' a
           ==> (corr:int^2^2->int^2^2) s = s'`
  (LABEL_TAC "un") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC INT_MATRIX_MUL_RCANCEL THEN
    EXISTS_TAC `a:int^2^2` THEN
    CONJ_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "ch" (MP_TAC o SPEC `s:int^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `sl2_cusp_sum l gm2 (\s. (kappa:int^2^2->A) (corr s))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC MANIN_FORM_CUSP_SUM_SIX THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
      USE_THEN "kc" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`s:int^2^2`; `t:int^2^2`] THEN STRIP_TAC THEN
    USE_THEN "ch" (MP_TAC o SPEC `s:int^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "ch" (MP_TAC o SPEC `t:int^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN
     `(corr:int^2^2->int^2^2)
        (group_mul (special_linear_group integer_ring) s t) =
      group_mul (special_linear_group integer_ring) (corr s) (corr t)`
    SUBST1_TAC THENL
     [USE_THEN "un" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC SL2_INTERTWINE_MUL THEN CONJ_TAC THEN
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    USE_THEN "xy" (MP_TAC o SPECL
     [`s:int^2^2`; `(corr:int^2^2->int^2^2) s`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
    USE_THEN "xy" (MP_TAC o SPECL
     [`t:int^2^2`; `(corr:int^2^2->int^2^2) t`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    USE_THEN "km" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC SL2_CUSP_SUM_INTERTWINE THEN EXISTS_TAC `a:int^2^2` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`p:int^2^2`; `d:int^2^2`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`special_linear_group integer_ring:(int^2^2)group`;
      `gm:int^2^2->bool`; `l:A ring`; `ring_of_num (l:A ring) 6`;
      `x:int^2^2->A`; `y:int^2^2->A`; `kappa:int^2^2->A`]
     GROUP_CUP_PRIMITIVE_CONJUGATION) THEN
    ASM_SIMP_TAC[RING_OF_NUM] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(SPECL [`gm:int^2^2->bool`; `p:int^2^2`]
          IN_SL2_CUSP_GENERATORS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [USE_THEN "xp" MATCH_MP_TAC; USE_THEN "yp" MATCH_MP_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV;
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
    USE_THEN "un" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Theorem A for the integers as one existence statement: there is a form    *)
(* b_gm on the parabolic homomorphisms gm -> Z, for every subgroup gm of     *)
(* finite index of SL2(Z) containing -I, that is (A1) bilinear,              *)
(* antisymmetric and unimodular, with (A2) the transfer adjoint to the       *)
(* restriction and (A3) invariant under conjugation by integer matrices of   *)
(* positive determinant.                                                     *)
(* The form is manin_form integer_ring; (A1) and (A2) are                    *)
(* MANIN_FORM_INTEGER_UNIMODULAR and MANIN_FORM_INTEGER_TRANSFER of          *)
(* FLT/manin_form.ml, (A3) is MANIN_FORM_CONJUGATION.                        *)
(* ------------------------------------------------------------------------- *)

let ML_MANIN_FORM = prove
 (`?b:(int^2^2->bool)->(int^2^2->int)->(int^2^2->int)->int.
    (!gm. gm subgroup_of special_linear_group integer_ring /\
          FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                  x IN group_carrier(special_linear_group integer_ring)} /\
          ring_mat2 (-- &1) (&0) (&0) (-- &1) IN gm
          ==> (!x. x IN period_parabolic_homs gm (ring_module integer_ring)
                   ==> module_homomorphism integer_ring
                        ((subgroup_generated
                           (FST(product_module gm
                                 (\s:int^2^2. ring_module integer_ring)))
                           (period_parabolic_homs gm
                             (ring_module integer_ring)),
                          SND(product_module gm
                               (\s:int^2^2. ring_module integer_ring))),
                         ring_module integer_ring) (b gm x)) /\
              (!x y. x IN period_parabolic_homs gm
                            (ring_module integer_ring) /\
                     y IN period_parabolic_homs gm (ring_module integer_ring)
                     ==> b gm y x = --(b gm x y)) /\
              (!x x'. x IN period_parabolic_homs gm
                             (ring_module integer_ring) /\
                      x' IN period_parabolic_homs gm
                              (ring_module integer_ring) /\
                      (!y. y IN period_parabolic_homs gm
                                 (ring_module integer_ring)
                           ==> b gm x y = b gm x' y)
                      ==> x = x') /\
              (!f. module_homomorphism integer_ring
                    ((subgroup_generated
                       (FST(product_module gm
                             (\s:int^2^2. ring_module integer_ring)))
                       (period_parabolic_homs gm (ring_module integer_ring)),
                      SND(product_module gm
                           (\s:int^2^2. ring_module integer_ring))),
                     ring_module integer_ring) f
                   ==> ?x. x IN period_parabolic_homs gm
                                 (ring_module integer_ring) /\
                           !y. y IN period_parabolic_homs gm
                                     (ring_module integer_ring)
                               ==> f y = b gm x y)) /\
    (!gm gm' x' y.
          (gm subgroup_of special_linear_group integer_ring /\
           FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                   x IN group_carrier(special_linear_group integer_ring)} /\
           ring_mat2 (-- &1) (&0) (&0) (-- &1) IN gm) /\
          (gm' subgroup_of special_linear_group integer_ring /\
           FINITE {left_coset (special_linear_group integer_ring) x gm' | x |
                   x IN group_carrier(special_linear_group integer_ring)} /\
           ring_mat2 (-- &1) (&0) (&0) (-- &1) IN gm') /\
          gm' SUBSET gm /\
          x' IN period_parabolic_homs gm' (ring_module integer_ring) /\
          y IN period_parabolic_homs gm (ring_module integer_ring)
          ==> RESTRICTION gm
               (\s. group_sum (FST(ring_module integer_ring))
                     {left_coset (subgroup_generated
                                   (special_linear_group integer_ring) gm)
                                 u gm' |
                      u | u IN gm}
                     (\q. x'(group_transfer_element
                              (subgroup_generated
                                (special_linear_group integer_ring) gm)
                              s q))) IN
              period_parabolic_homs gm (ring_module integer_ring) /\
              b gm
               (RESTRICTION gm
                 (\s. group_sum (FST(ring_module integer_ring))
                       {left_coset (subgroup_generated
                                     (special_linear_group integer_ring) gm)
                                   u gm' |
                        u | u IN gm}
                       (\q. x'(group_transfer_element
                                (subgroup_generated
                                  (special_linear_group integer_ring) gm)
                                s q))))
               y =
              b gm' x' (RESTRICTION gm' y)) /\
    (!gm gm2 (a:int^2^2) x y x2 y2.
          (gm subgroup_of special_linear_group integer_ring /\
           FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                   x IN group_carrier(special_linear_group integer_ring)} /\
           ring_mat2 (-- &1) (&0) (&0) (-- &1) IN gm) /\
          (gm2 subgroup_of special_linear_group integer_ring /\
           FINITE {left_coset (special_linear_group integer_ring) x gm2 | x |
                   x IN group_carrier(special_linear_group integer_ring)} /\
           ring_mat2 (-- &1) (&0) (&0) (-- &1) IN gm2) /\
          &0 < ring_matrix_det integer_ring a /\
          (!s. s IN gm2
               ==> ?s'. s' IN gm /\
                        ring_matrix_mul integer_ring a s =
                        ring_matrix_mul integer_ring s' a) /\
          (!s'. s' IN gm
                ==> ?s. s IN gm2 /\
                        ring_matrix_mul integer_ring a s =
                        ring_matrix_mul integer_ring s' a) /\
          x IN period_parabolic_homs gm (ring_module integer_ring) /\
          y IN period_parabolic_homs gm (ring_module integer_ring) /\
          x2 IN period_parabolic_homs gm2 (ring_module integer_ring) /\
          y2 IN period_parabolic_homs gm2 (ring_module integer_ring) /\
          (!s s'. s IN gm2 /\ s' IN gm /\
                  ring_matrix_mul integer_ring a s =
                  ring_matrix_mul integer_ring s' a
                  ==> x2 s = x s' /\ y2 s = y s')
          ==> b gm2 x2 y2 = b gm x y)`,
  EXISTS_TAC `manin_form integer_ring` THEN REPEAT CONJ_TAC THENL
   [MATCH_ACCEPT_TAC MANIN_FORM_INTEGER_UNIMODULAR;
    MATCH_ACCEPT_TAC MANIN_FORM_INTEGER_TRANSFER;
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC MANIN_FORM_CONJUGATION THEN EXISTS_TAC `a:int^2^2` THEN
    ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN
    CONJ_TAC THEN INT_ARITH_TAC]);;

the_interface := manin_pairing_saved_interface;;
type_invention_error := manin_pairing_saved_tie;;
