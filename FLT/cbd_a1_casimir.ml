(* ========================================================================= *)
(* Langlands-Tunnell: the weak Casimir equation with the eigenvalue 1/4 for  *)
(* the theta lift at every infinite place.                                   *)
(*                                                                           *)
(* Interface theorem.                                                        *)
(* THETA_WEIL_LIFT_CASIMIR_WEAK                                              *)
(*     For the level lift F of the concrete theta kernel datum, g in GL2 of  *)
(*     the adeles of k, an infinite place w and a test factor fa on GL2 of   *)
(*     the infinite adeles:                                                  *)
(*       the integral of F(g * emb y) * (L fa)(y) over the Haar measure      *)
(*       arch_haar_gl2 k is 1/4 times the integral of F(g * emb y) * fa(y),  *)
(*     L fa = arch_left_casimir k w fa cut off outside GL2.                  *)
(*                                                                           *)
(* The exchange of the integral over y with the sum over the transversal,    *)
(* the average over the classes and the theta sum is the theorem             *)
(* A1C_EXCHANGE of this file.                                                *)
(*                                                                           *)
(* Route. Write Phi y = F(g * emb y)                                         *)
(* and jf c for the matrix c put at the place w (arch_inf_gl_incl_at k w c). *)
(* (1) The left derivatives of a test factor are transposed to a function q  *)
(*     of a class of smooth functions by the left invariance of the Haar     *)
(*     measure: the integral of q against L fa is the integral of            *)
(*     local_casimir_hol of the slices c |-> q(jf c y) at 1 against fa       *)
(*     (A1C_CASIMIR_TRANSPOSE; both sides differentiate first in the second  *)
(*     flow parameter and then in the first, no symmetry of second           *)
(*     derivatives is used). The core is A1C_FAMILY_CURVE_DERIVATIVE: the    *)
(*     derivative of a member of a class along a curve of the left action.   *)
(* (2) Phi is a finite sum over the transversal, a class average and a sum   *)
(*     over the field of terms that are explicit smooth functions of the     *)
(*     matrix of y (a1c_gterm, A1C_PAIR_TERM). For a term the operator of    *)
(*     the slices at 1 is (1/4) Z term - (1/16) Z Z term, Z the derivative   *)
(*     the centre at w (A1C_GTERM_IDENTITY, from WEIL_ARCH_GAUSS_CASIMIR_HOL *)
(*     and WEIL_ARCH_GAUSS_TORUS_DERIVATIVE of FLT/cbd_a1_weilcasimir.ml).   *)
(*     So the                                                                *)
(*     integral of a term against q0 = L fa - (1/4) Z fa + (1/16) Z Z fa     *)
(*     is 0 (A1C_GTERM_INTEGRAL).                                            *)
(* (3) The integral of Phi against q0 is 0 (A1C_EXCHANGE).                   *)
(* (4) Phi(jf(e^r) y) = e^(2r) Phi y (A1C_LIFT_CENTRAL, from                 *)
(*     THETA_WEIL_LIFT_ARCH and THETA_WEIL_LIFT_PAIRS_TORUS of               *)
(*     FLT/cbd_a1_lift.ml), so the integral of                               *)
(*     Phi against Z fa is twice and against Z Z fa four times the one       *)
(*     against fa, and (3) gives 2/4 - 4/16 = 1/4.                           *)
(*                                                                           *)
(* Fourteen auxiliary definitions (the first four are the notions inside     *)
(* is_arch_test_factor): a1c_line, a1c_dd, a1c_family, a1c_dir, a1c_comb,    *)
(* a1c_ld, a1c_ld2, a1c_flow, a1c_cs, a1c_j1, a1c_j2, a1c_smooth, a1c_gfac,  *)
(* a1c_gterm.                                                                *)
(*                                                                           *)
(* The first section has the general lemmas. Loading: the first three needs  *)
(* lines, then FLT/cbd_a1_weilcasimir.ml (for its rules of vector            *)
(* derivatives and its matrix lemmas) and FLT/cbd_a1_lift.ml (for its        *)
(* general lemmas on the pairs). The file uses                               *)
(* THETA_WEIL_CENTRAL_CHARACTER_HECKE,                                       *)
(* THETA_WEIL_CENTRAL_CHARACTER_IDELE_NORM, THETA_WEIL_LIFT_ARCH,            *)
(* THETA_WEIL_LIFT_SLICE, THETA_WEIL_LIFT_UNITARY_INVARIANT,                 *)
(* THETA_WEIL_LIFT_PAIRS_TORUS (FLT/cbd_a1_lift.ml);                         *)
(* WEIL_ARCH_GAUSS_CASIMIR_HOL, WEIL_ARCH_GAUSS_TORUS_DERIVATIVE             *)
(* (FLT/cbd_a1_weilcasimir.ml).                                              *)
(* The file sets type_invention_error off before every needs line and on for *)
(* its own text, pins the numeral priorities after them and restores the     *)
(* interface at its end.                                                     *)
(* ========================================================================= *)

let cbd_a1_casimir_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetadihedral.ml";;
type_invention_error := false;;
needs "FLT/archgl2.ml";;
type_invention_error := false;;
needs "FLT/spectralleaves.ml";;
type_invention_error := false;;
needs "FLT/cbd_a1_weilcasimir.ml";;
type_invention_error := false;;
needs "FLT/cbd_a1_lift.ml";;
(* The proved forms of the statements of FLT/cbd_a1_lift.ml and              *)
(* FLT/cbd_a1_weilcasimir.ml.                                                *)
let cbd_a1_casimir_proved =
  ["THETA_WEIL_CENTRAL_CHARACTER_HECKE",THETA_WEIL_CENTRAL_CHARACTER_HECKE;
   "THETA_WEIL_CENTRAL_CHARACTER_IDELE_NORM",
   THETA_WEIL_CENTRAL_CHARACTER_IDELE_NORM;
   "THETA_WEIL_LIFT_ARCH",THETA_WEIL_LIFT_ARCH;
   "THETA_WEIL_LIFT_SLICE",THETA_WEIL_LIFT_SLICE;
   "THETA_WEIL_LIFT_UNITARY_INVARIANT",THETA_WEIL_LIFT_UNITARY_INVARIANT;
   "THETA_WEIL_LIFT_PAIRS_TORUS",THETA_WEIL_LIFT_PAIRS_TORUS;
   "WEIL_ARCH_GAUSS_CASIMIR_HOL",WEIL_ARCH_GAUSS_CASIMIR_HOL;
   "WEIL_ARCH_GAUSS_TORUS_DERIVATIVE",WEIL_ARCH_GAUSS_TORUS_DERIVATIVE];;
type_invention_error := true;;

let cbd_a1_casimir_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* Abbreviations, for this file only (removed at the end), of the types of   *)
(* the adeles and of the matrices over the infinite adeles of a field on A.  *)

new_type_abbrev("a1c_adele",
 `:((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
new_type_abbrev("a1c_gi",`:((A->complex)->complex)^2^2`);;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The vector derivative of a translate (Multivariate/derivatives.ml).       *)
(* ------------------------------------------------------------------------- *)

let HAS_VECTOR_DERIVATIVE_AT_SHIFT = prove
 (`!(f:real^1->real^N) f' a b.
        (f has_vector_derivative f') (at (b - a))
        ==> ((\t. f(t - a)) has_vector_derivative f') (at b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\t:real^1. t - a`; `f:real^1->real^N`; `vec 1:real^1`;
                 `f':real^N`; `b:real^1`] VECTOR_DIFF_CHAIN_AT) THEN
  ASM_REWRITE_TAC[o_DEF; DROP_VEC; VECTOR_MUL_LID] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM VECTOR_SUB_RZERO] THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB THEN
  REWRITE_TAC[HAS_VECTOR_DERIVATIVE_ID; HAS_VECTOR_DERIVATIVE_CONST]);;

(* ------------------------------------------------------------------------- *)
(* A continuous map into a euclidean space is bounded on a compact set       *)
(* (Multivariate/metric.ml).                                                 *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_NORM_BOUNDED_ON_COMPACT = prove
 (`!(top:A topology) (f:A->real^N) c.
        compact_in top c /\ continuous_map (top,euclidean) f
        ==> ?b. &0 < b /\ !x. x IN c ==> norm(f x) <= b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`top:A topology`; `euclidean:(real^N)topology`;
                 `f:A->real^N`; `c:A->bool`] IMAGE_COMPACT_IN) THEN
  ASM_REWRITE_TAC[COMPACT_IN_EUCLIDEAN] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* The integral for a Haar measure of a left translate (the lemma HAAR_      *)
(* MEASURE_INTEGRAL_LEFT_TRANSLATE of FLT/cbd_real_twistedorb.ml, which      *)
(* is outside the needs of this file).                                       *)
(* ------------------------------------------------------------------------- *)

let A1C_HAAR_INTEGRAL_LEFT_TRANSLATE = prove
 (`!(G:A group) top nu (f:A->real^N) a.
        haar_measure G top nu /\ a IN group_carrier G
        ==> measure_integral nu (\x. f(group_mul G a x)) =
            measure_integral nu f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
             CONJUNCT2) THEN
  REWRITE_TAC[left_invariant_measure] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`group_mul (G:A group) a`; `group_carrier (G:A group)`;
                 `nu:A measure_space`; `f:A->real^N`]
    MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ASM_SIMP_TAC[GROUP_MUL; o_DEF] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Differentiation under the integral for a Haar measure: a family of        *)
(* continuous functions that vanish off one compact set, with a Lipschitz    *)
(* constant on it (FLT/measureconv.ml; the form for one real variable        *)
(* of HAS_VECTOR_DERIVATIVE_MEASURE_INTEGRAL with compact support).          *)
(* ------------------------------------------------------------------------- *)

let HAS_VECTOR_DERIVATIVE_HAAR_INTEGRAL_COMPACT_SUPPORT = prove
 (`!(G:A group) top (nu:A measure_space) (f:real^1->A->complex) f' t0 r c b.
        haar_measure G top nu /\ &0 < r /\ compact_in top c /\
        (!t. dist(t,t0) < r ==> continuous_map (top,euclidean) (f t)) /\
        continuous_map (top,euclidean) f' /\
        (!t x. dist(t,t0) < r /\ x IN topspace top /\ ~(x IN c)
               ==> f t x = Cx(&0)) /\
        (!t x. dist(t,t0) < r /\ x IN c
               ==> norm(f t x - f t0 x) <= b * norm(t - t0)) /\
        (!x. x IN topspace top
             ==> ((\t. f t x) has_vector_derivative f' x) (at t0))
        ==> ((\t. measure_integral nu (f t)) has_vector_derivative
             measure_integral nu f') (at t0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  SUBGOAL_THEN
   `!x:A. x IN topspace top /\ ~(x IN c) ==> f' x = Cx(&0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    MATCH_MP_TAC VECTOR_DERIVATIVE_UNIQUE_AT THEN
    MAP_EVERY EXISTS_TAC
     [`\t:real^1. (f:real^1->A->complex) t x`; `t0:real^1`] THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_AT THEN
    MAP_EVERY EXISTS_TAC [`\t:real^1. Cx(&0)`; `r:real`] THEN
    ASM_SIMP_TAC[HAS_VECTOR_DERIVATIVE_CONST];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_MEASURE_INTEGRAL THEN
  MAP_EVERY EXISTS_TAC [`\x:A. if x IN c then abs b else &0`; `r:real`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAAR_MEASURE_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT THEN
    MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`; `c:A->bool`] THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC HAAR_MEASURE_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT THEN
    MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`; `c:A->bool`] THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`nu:A measure_space`; `c:A->bool`; `abs b`]
      MEASURE_REAL_INTEGRAL_INDICATOR_CONST) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN X_GEN_TAC `t:real^1` THEN
    DISCH_TAC THEN COND_CASES_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `b * norm(t - t0:real^1)` THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      REWRITE_TAC[NORM_POS_LE] THEN REAL_ARITH_TAC;
      ASM_SIMP_TAC[DIST_REFL; COMPLEX_SUB_REFL; COMPLEX_NORM_0;
                   REAL_MUL_LZERO; REAL_LE_REFL]];
    MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* One-parameter groups P : real -> G in a topological group and a Haar      *)
(* measure (FLT/haarmeasure.ml). First: the derivative along the flow        *)
(* of a function that vanishes off a compact set vanishes off that set.      *)
(* ------------------------------------------------------------------------- *)

let GROUP_FLOW_DERIVATIVE_SUPPORT = prove
 (`!(G:A group) top (P:real->A) (q:A->complex) q1 c x.
        topological_group G top /\ hausdorff_space top /\
        (!t. P t IN group_carrier G) /\ P(&0) = group_id G /\
        continuous_map (euclideanreal,top) P /\ compact_in top c /\
        (!y. y IN group_carrier G /\ ~(y IN c) ==> q y = Cx(&0)) /\
        x IN group_carrier G /\ ~(x IN c) /\
        ((\t. q(group_mul G (P(--drop t)) x)) has_vector_derivative q1)
        (at (lift(&0)))
        ==> q1 = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
  SUBGOAL_THEN
   `open_in euclideanreal
      {t | t IN topspace euclideanreal /\
           group_mul G ((P:real->A)(--t)) x IN topspace top DIFF c}`
  MP_TAC THENL
   [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `top:A topology` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN
      SUBGOAL_THEN `(\t:real. (P:real->A)(--t)) = P o (\t. --t)`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `euclideanreal` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_NEG THEN
      REWRITE_TAC[CONTINUOUS_MAP_ID];
      MP_TAC(ISPECL [`top:A topology`; `c:A->bool`]
        COMPACT_IN_IMP_CLOSED_IN) THEN
      ASM_SIMP_TAC[closed_in]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OPEN_IN; real_open; IN_ELIM_THM;
              TOPSPACE_EUCLIDEANREAL; IN_UNIV; IN_DIFF] THEN
  DISCH_THEN(MP_TAC o SPEC `&0`) THEN
  ASM_SIMP_TAC[REAL_NEG_0; GROUP_MUL_LID; REAL_SUB_RZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
  MATCH_MP_TAC VECTOR_DERIVATIVE_UNIQUE_AT THEN
  MAP_EVERY EXISTS_TAC
   [`\t:real^1. (q:A->complex)(group_mul G (P(--drop t)) x)`;
    `lift(&0)`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_AT THEN
  MAP_EVERY EXISTS_TAC [`\t:real^1. Cx(&0)`; `e:real`] THEN
  ASM_REWRITE_TAC[HAS_VECTOR_DERIVATIVE_CONST] THEN
  X_GEN_TAC `t:real^1` THEN
  REWRITE_TAC[dist; NORM_REAL; GSYM drop; DROP_SUB; LIFT_DROP;
              REAL_SUB_RZERO] THEN
  DISCH_TAC THEN CONV_TAC SYM_CONV THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The derivative at 0 of t |-> integral of ef(P t x) * q x falls on q: it  *)
(* is the integral of ef x * q1 x, q1 the derivative of q along t |-> P(-t) *)
(* x (left invariance, and differentiation under the integral over the      *)
(* compact set of the translates P s y, |s| <= 1, y in the support).         *)
(* ------------------------------------------------------------------------- *)

let HAS_VECTOR_DERIVATIVE_HAAR_INTEGRAL_FLOW = prove
 (`!(G:A group) top nu (P:real->A) (q:A->complex) q1 c (ef:A->complex).
        haar_measure G top nu /\
        (!t. P t IN group_carrier G) /\
        (!s t. group_mul G (P s) (P t) = P(s + t)) /\
        P(&0) = group_id G /\
        continuous_map (euclideanreal,top) P /\
        continuous_map (top,euclidean) q /\
        continuous_map (top,euclidean) q1 /\
        compact_in top c /\
        (!x. x IN group_carrier G /\ ~(x IN c) ==> q x = Cx(&0)) /\
        (!x. x IN group_carrier G /\ ~(x IN c) ==> q1 x = Cx(&0)) /\
        (!x. x IN group_carrier G
             ==> ((\t. q(group_mul G (P(--drop t)) x)) has_vector_derivative
                  q1 x) (at (lift(&0)))) /\
        continuous_map (top,euclidean) ef
        ==> ((\t. measure_integral nu
                    (\x. ef(group_mul G (P(drop t)) x) * q x))
             has_vector_derivative
             measure_integral nu (\x. ef x * q1 x)) (at (lift(&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [radon_measure]) THEN
  SUBGOAL_THEN
   `!t x:A. x IN group_carrier G
            ==> group_mul G (P t) (group_mul G (P(--t)) x) = x`
  (LABEL_TAC "inv") THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; REAL_ADD_RINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. measure_integral nu (\x:A. ef(group_mul G (P t) x) * q x) =
        measure_integral nu
          (\x. (ef:A->complex) x * q(group_mul G (P(--t)) x))`
  (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `t:real` THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `nu:A measure_space`;
                   `\x:A. (ef:A->complex)(group_mul G (P(t:real)) x) * q x`;
                   `(P:real->A)(--t)`]
      A1C_HAAR_INTEGRAL_LEFT_TRANSLATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`nu:A measure_space`;
      `\x:A. (ef:A->complex)(group_mul G (P(t:real))
                 (group_mul G (P(--t)) x)) * q(group_mul G (P(--t)) x)`;
      `\x:A. (ef:A->complex) x * q(group_mul G (P(--(t:real))) x)`]
     MEASURE_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      USE_THEN "inv" (fun th -> ASM_SIMP_TAC[th]);
      SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `c' = IMAGE (\z:real#A. group_mul G (P(FST z)) (SND z))
               (real_interval[-- &1,&1] CROSS c)` THEN
  SUBGOAL_THEN `compact_in top (c':A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "c'" THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `prod_topology euclideanreal (top:A topology)` THEN
    ASM_REWRITE_TAC[COMPACT_IN_CROSS; COMPACT_IN_EUCLIDEANREAL_INTERVAL] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_OF_FST; ETA_AX; CONTINUOUS_MAP_SND];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`top:A topology`; `ef:A->complex`; `c':A->bool`]
    CONTINUOUS_MAP_NORM_BOUNDED_ON_COMPACT) THEN
  MP_TAC(ISPECL [`top:A topology`; `q1:A->complex`; `c:A->bool`]
    CONTINUOUS_MAP_NORM_BOUNDED_ON_COMPACT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bq:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `be:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier G ==> norm((q1:A->complex) x) <= bq`
  (LABEL_TAC "bq") THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN ASM_CASES_TAC `(x:A) IN c` THEN
    ASM_SIMP_TAC[COMPLEX_NORM_0; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A t. x IN group_carrier G
            ==> norm(q(group_mul G (P(--drop t)) x) - q x) <=
                bq * norm(t:real^1)`
  (LABEL_TAC "lip") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\t:real^1. (q:A->complex)(group_mul G (P(--drop t)) x)`;
      `\t:real^1. (q1:A->complex)(group_mul G (P(--drop t)) x)`;
      `(:real^1)`; `bq:real`] VECTOR_DIFFERENTIABLE_BOUND) THEN
    REWRITE_TAC[CONVEX_UNIV; IN_UNIV; WITHIN_UNIV] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `t1:real^1` THEN
        MP_TAC(ISPECL
         [`\t:real^1. (q:A->complex)
              (group_mul G (P(--drop t)) (group_mul G (P(--drop t1)) x))`;
          `(q1:A->complex)(group_mul G (P(--drop t1)) x)`;
          `t1:real^1`; `t1:real^1`] HAS_VECTOR_DERIVATIVE_AT_SHIFT) THEN
        REWRITE_TAC[VECTOR_SUB_REFL; GSYM LIFT_NUM] THEN ANTS_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL];
          ALL_TAC] THEN
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN
        AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
        X_GEN_TAC `t:real^1` THEN AP_TERM_TAC THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; DROP_SUB] THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
        GEN_TAC THEN USE_THEN "bq" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[GROUP_MUL]];
      DISCH_THEN(MP_TAC o SPECL [`t:real^1`; `vec 0:real^1`]) THEN
      ASM_SIMP_TAC[DROP_VEC; REAL_NEG_0; GROUP_MUL_LID; VECTOR_SUB_RZERO]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `nu:A measure_space`;
    `\(t:real^1) (x:A). (ef:A->complex) x * q(group_mul G (P(--drop t)) x)`;
    `\x:A. (ef:A->complex) x * q1 x`; `lift(&0)`; `&1`; `c':A->bool`;
    `be * bq:real`] HAS_VECTOR_DERIVATIVE_HAAR_INTEGRAL_COMPACT_SUPPORT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
    SUBGOAL_THEN
     `(\x:A. (q:A->complex)(group_mul G (P(--drop t)) x)) =
      q o (\x. group_mul G (P(--drop(t:real^1))) x)`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST];
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN ASM_REWRITE_TAC[ETA_AX];
    MAP_EVERY X_GEN_TAC [`t:real^1`; `x:A`] THEN STRIP_TAC THEN
    REWRITE_TAC[COMPLEX_ENTIRE] THEN DISJ2_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL] THEN
    DISCH_TAC THEN UNDISCH_TAC `~((x:A) IN c')` THEN EXPAND_TAC "c'" THEN
    REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; IN_REAL_INTERVAL] THEN
    MAP_EVERY EXISTS_TAC
     [`drop t`; `group_mul G (P(--drop t)) (x:A)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "inv" (fun th -> ASM_SIMP_TAC[th]);
      UNDISCH_TAC `dist(t:real^1,lift(&0)) < &1` THEN
      REWRITE_TAC[dist; NORM_REAL; GSYM drop; DROP_SUB; LIFT_DROP] THEN
      REAL_ARITH_TAC];
    MAP_EVERY X_GEN_TAC [`t:real^1`; `x:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[COMPACT_IN_SUBSET_TOPSPACE; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[LIFT_DROP; REAL_NEG_0; GROUP_MUL_LID; LIFT_NUM;
                 VECTOR_SUB_RZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_SUB_LDISTRIB; COMPLEX_NORM_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A Lipschitz bound along a one-parameter group from a bound for the        *)
(* derivative on the orbit, and the compactness of the orbits of a compact   *)
(* set over [-1,1].                                                          *)
(* ------------------------------------------------------------------------- *)

let GROUP_FLOW_LIPSCHITZ = prove
 (`!(G:A group) (P:real->A) (ef:A->complex) ef1 b x.
        (!t. P t IN group_carrier G) /\
        (!s t. group_mul G (P s) (P t) = P(s + t)) /\
        P(&0) = group_id G /\ x IN group_carrier G /\
        (!y. y IN group_carrier G
             ==> ((\t. ef(group_mul G (P(drop t)) y)) has_vector_derivative
                  ef1 y) (at (lift(&0)))) /\
        (!s. abs s < &1 ==> norm(ef1(group_mul G (P s) x)) <= b)
        ==> !t. norm(t:real^1) < &1
                ==> norm(ef(group_mul G (P(drop t)) x) - ef x) <= b * norm t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\t:real^1. (ef:A->complex)(group_mul G (P(drop t)) x)`;
    `\t:real^1. (ef1:A->complex)(group_mul G (P(drop t)) x)`;
    `ball(vec 0:real^1,&1)`; `b:real`] VECTOR_DIFFERENTIABLE_BOUND) THEN
  REWRITE_TAC[CONVEX_BALL; IN_BALL; DIST_0] THEN ANTS_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `t1:real^1` THEN DISCH_TAC THENL
     [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
      MP_TAC(ISPECL
       [`\t:real^1. (ef:A->complex)
            (group_mul G (P(drop t)) (group_mul G (P(drop t1)) x))`;
        `(ef1:A->complex)(group_mul G (P(drop t1)) x)`;
        `t1:real^1`; `t1:real^1`] HAS_VECTOR_DERIVATIVE_AT_SHIFT) THEN
      REWRITE_TAC[VECTOR_SUB_REFL; GSYM LIFT_NUM] THEN ANTS_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN
      AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
      X_GEN_TAC `t2:real^1` THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; DROP_SUB] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `norm(t1:real^1) < &1` THEN
      REWRITE_TAC[NORM_REAL; GSYM drop]];
    DISCH_THEN(MP_TAC o SPECL [`t:real^1`; `vec 0:real^1`]) THEN
    ASM_SIMP_TAC[NORM_0; REAL_LT_01; DROP_VEC; GROUP_MUL_LID;
                 VECTOR_SUB_RZERO]]);;

let GROUP_FLOW_ORBIT_COMPACT = prove
 (`!(G:A group) top (P:real->A) c.
        topological_group G top /\ continuous_map (euclideanreal,top) P /\
        compact_in top c
        ==> compact_in top
             (IMAGE (\z. group_mul G (P(FST z)) (SND z))
                    (real_interval[-- &1,&1] CROSS c))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
  EXISTS_TAC `prod_topology euclideanreal (top:A topology)` THEN
  ASM_REWRITE_TAC[COMPACT_IN_CROSS; COMPACT_IN_EUCLIDEANREAL_INTERVAL] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_OF_FST; ETA_AX; CONTINUOUS_MAP_SND]);;

(* ------------------------------------------------------------------------- *)
(* Transposition of a flow derivative, first order: the integral of ef       *)
(* against the derivative of q along t |-> P(-t) x is the integral of the    *)
(* derivative of ef along t |-> P t x against q.                             *)
(* ------------------------------------------------------------------------- *)

let HAAR_INTEGRAL_FLOW_TRANSPOSE = prove
 (`!(G:A group) top nu (P:real->A) (q:A->complex) q1 c (ef:A->complex) ef1.
        haar_measure G top nu /\
        (!t. P t IN group_carrier G) /\
        (!s t. group_mul G (P s) (P t) = P(s + t)) /\
        P(&0) = group_id G /\
        continuous_map (euclideanreal,top) P /\
        continuous_map (top,euclidean) q /\
        continuous_map (top,euclidean) q1 /\
        compact_in top c /\
        (!x. x IN group_carrier G /\ ~(x IN c) ==> q x = Cx(&0)) /\
        (!x. x IN group_carrier G
             ==> ((\t. q(group_mul G (P(--drop t)) x)) has_vector_derivative
                  q1 x) (at (lift(&0)))) /\
        continuous_map (top,euclidean) ef /\
        continuous_map (top,euclidean) ef1 /\
        (!x. x IN group_carrier G
             ==> ((\t. ef(group_mul G (P(drop t)) x)) has_vector_derivative
                  ef1 x) (at (lift(&0))))
        ==> measure_integral nu (\x. ef x * q1 x) =
            measure_integral nu (\x. ef1 x * q x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier G /\ ~(x IN c) ==> q1 x = Cx(&0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_FLOW_DERIVATIVE_SUPPORT THEN
    MAP_EVERY EXISTS_TAC
     [`G:A group`; `top:A topology`; `P:real->A`; `q:A->complex`;
      `c:A->bool`; `x:A`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC VECTOR_DERIVATIVE_UNIQUE_AT THEN
  MAP_EVERY EXISTS_TAC
   [`\t:real^1. measure_integral nu
       (\x:A. (ef:A->complex)(group_mul G (P(drop t)) x) * q x)`;
    `lift(&0)`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_HAAR_INTEGRAL_FLOW THEN
    MAP_EVERY EXISTS_TAC [`top:A topology`; `c:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `c' = IMAGE (\z:real#A. group_mul G (P(FST z)) (SND z))
               (real_interval[-- &1,&1] CROSS c)` THEN
  SUBGOAL_THEN `compact_in top (c':A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "c'" THEN MATCH_MP_TAC GROUP_FLOW_ORBIT_COMPACT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`top:A topology`; `ef1:A->complex`; `c':A->bool`]
    CONTINUOUS_MAP_NORM_BOUNDED_ON_COMPACT) THEN
  MP_TAC(ISPECL [`top:A topology`; `q:A->complex`; `c:A->bool`]
    CONTINUOUS_MAP_NORM_BOUNDED_ON_COMPACT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bq:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `be:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "be"))) THEN
  SUBGOAL_THEN `(c:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPACT_IN_SUBSET_TOPSPACE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A t. x IN c /\ norm(t:real^1) < &1
            ==> norm(ef(group_mul G (P(drop t)) x) - ef x) <= be * norm t`
  (LABEL_TAC "lip") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`G:A group`; `P:real->A`; `ef:A->complex`; `ef1:A->complex`;
      `be:real`; `x:A`] GROUP_FLOW_LIPSCHITZ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      X_GEN_TAC `s:real` THEN DISCH_TAC THEN
      USE_THEN "be" MATCH_MP_TAC THEN EXPAND_TAC "c'" THEN
      REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; IN_REAL_INTERVAL] THEN
      MAP_EVERY EXISTS_TAC [`s:real`; `x:A`] THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC;
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `nu:A measure_space`;
    `\(t:real^1) (x:A). (ef:A->complex)(group_mul G (P(drop t)) x) * q x`;
    `\x:A. (ef1:A->complex) x * q x`; `lift(&0)`; `&1`; `c:A->bool`;
    `be * bq:real`] HAS_VECTOR_DERIVATIVE_HAAR_INTEGRAL_COMPACT_SUPPORT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MP_TAC(ISPECL
     [`G:A group`; `top:A topology`; `euclidean:complex topology`;
      `ef:A->complex`; `(P:real->A)(drop t)`]
     CONTINUOUS_MAP_GROUP_TRANSLATES_COMPOSE) THEN
    ASM_REWRITE_TAC[topological_group] THEN SIMP_TAC[];
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN ASM_REWRITE_TAC[ETA_AX];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_RZERO];
    MAP_EVERY X_GEN_TAC [`t:real^1`; `x:A`] THEN
    REWRITE_TAC[LIFT_NUM; DIST_0; DROP_VEC; VECTOR_SUB_RZERO] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_LID] THEN
    REWRITE_TAC[GSYM COMPLEX_SUB_RDISTRIB; COMPLEX_NORM_MUL] THEN
    ONCE_REWRITE_TAC[REAL_ARITH
     `(be * bq) * n:real = (be * n) * bq`] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Transposition of two flow derivatives. For one-parameter groups P, R the  *)
(* function (a,b) |-> integral of ef(P a R b x) * q x is differentiated at   *)
(* b = 0 and then at a = 0, once with the derivatives falling on q (first    *)
(* along R, then along P) and once on ef (ef1 a x the derivative in b at 0,  *)
(* ef2 a x the derivative of ef1 at a): the same order on both sides.        *)
(* ------------------------------------------------------------------------- *)

let HAAR_INTEGRAL_FLOW_TRANSPOSE_2 = prove
 (`!(G:A group) top nu (P:real->A) (R:real->A) (q:A->complex) qr qpr c
    (ef:A->complex) (ef1:real->A->complex) (ef2:real->A->complex) b.
        haar_measure G top nu /\
        (!t. P t IN group_carrier G) /\
        (!s t. group_mul G (P s) (P t) = P(s + t)) /\
        P(&0) = group_id G /\
        continuous_map (euclideanreal,top) P /\
        (!t. R t IN group_carrier G) /\
        (!s t. group_mul G (R s) (R t) = R(s + t)) /\
        R(&0) = group_id G /\
        continuous_map (euclideanreal,top) R /\
        continuous_map (top,euclidean) q /\
        continuous_map (top,euclidean) qr /\
        continuous_map (top,euclidean) qpr /\
        compact_in top c /\
        (!x. x IN group_carrier G /\ ~(x IN c) ==> q x = Cx(&0)) /\
        (!x. x IN group_carrier G
             ==> ((\t. q(group_mul G (R(--drop t)) x)) has_vector_derivative
                  qr x) (at (lift(&0)))) /\
        (!x. x IN group_carrier G
             ==> ((\t. qr(group_mul G (P(--drop t)) x)) has_vector_derivative
                  qpr x) (at (lift(&0)))) /\
        continuous_map (top,euclidean) ef /\
        (!a. continuous_map (top,euclidean) (ef1 a)) /\
        (!a x. x IN group_carrier G
               ==> ((\t. ef(group_mul G (group_mul G (P a) (R(drop t))) x))
                    has_vector_derivative ef1 a x) (at (lift(&0)))) /\
        (!a x. x IN group_carrier G
               ==> ((\t. ef1 (drop t) x) has_vector_derivative ef2 a x)
                   (at (lift a))) /\
        continuous_map (top,euclidean) (ef2 (&0)) /\
        (!a x. abs a < &1 /\ x IN c ==> norm(ef2 a x) <= b)
        ==> measure_integral nu (\x. ef x * qpr x) =
            measure_integral nu (\x. ef2 (&0) x * q x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier G /\ ~(x IN c) ==> qr x = Cx(&0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_FLOW_DERIVATIVE_SUPPORT THEN
    MAP_EVERY EXISTS_TAC
     [`G:A group`; `top:A topology`; `R:real->A`; `q:A->complex`;
      `c:A->bool`; `x:A`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier G /\ ~(x IN c) ==> qpr x = Cx(&0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_FLOW_DERIVATIVE_SUPPORT THEN
    MAP_EVERY EXISTS_TAC
     [`G:A group`; `top:A topology`; `P:real->A`; `qr:A->complex`;
      `c:A->bool`; `x:A`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. measure_integral nu
          (\x:A. (ef:A->complex)(group_mul G (P a) x) * qr x) =
        measure_integral nu (\x. (ef1:real->A->complex) a x * q x)`
  (LABEL_TAC "one") THENL
   [X_GEN_TAC `a:real` THEN
    MP_TAC(ISPECL
     [`G:A group`; `top:A topology`; `nu:A measure_space`; `R:real->A`;
      `q:A->complex`; `qr:A->complex`; `c:A->bool`;
      `\x:A. (ef:A->complex)(group_mul G (P(a:real)) x)`;
      `(ef1:real->A->complex) a`] HAAR_INTEGRAL_FLOW_TRANSPOSE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`G:A group`; `top:A topology`; `euclidean:complex topology`;
        `ef:A->complex`; `(P:real->A) a`]
       CONTINUOUS_MAP_GROUP_TRANSLATES_COMPOSE) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC]];
    ALL_TAC] THEN
  MATCH_MP_TAC VECTOR_DERIVATIVE_UNIQUE_AT THEN
  MAP_EVERY EXISTS_TAC
   [`\t:real^1. measure_integral nu
       (\x:A. (ef:A->complex)(group_mul G (P(drop t)) x) * qr x)`;
    `lift(&0)`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_HAAR_INTEGRAL_FLOW THEN
    MAP_EVERY EXISTS_TAC [`top:A topology`; `c:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "one" (fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`top:A topology`; `q:A->complex`; `c:A->bool`]
    CONTINUOUS_MAP_NORM_BOUNDED_ON_COMPACT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bq:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(c:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPACT_IN_SUBSET_TOPSPACE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A t. x IN c /\ norm(t:real^1) < &1
            ==> norm((ef1:real->A->complex) (drop t) x - ef1 (&0) x) <=
                b * norm t`
  (LABEL_TAC "lip") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\t:real^1. (ef1:real->A->complex) (drop t) x`;
      `\t:real^1. (ef2:real->A->complex) (drop t) x`;
      `ball(vec 0:real^1,&1)`; `b:real`] VECTOR_DIFFERENTIABLE_BOUND) THEN
    REWRITE_TAC[CONVEX_BALL; IN_BALL; DIST_0] THEN ANTS_TAC THENL
     [CONJ_TAC THEN X_GEN_TAC `t1:real^1` THEN DISCH_TAC THENL
       [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`drop t1`; `x:A`] o check
         (fun th -> can (find_term (fun u -> u = `ef2:real->A->complex`))
                        (concl th) &&
                    can (find_term (fun u -> u = `ef1:real->A->complex`))
                        (concl th))) THEN
        ASM_REWRITE_TAC[LIFT_DROP];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `norm(t1:real^1) < &1` THEN
        REWRITE_TAC[NORM_REAL; GSYM drop]];
      DISCH_THEN(MP_TAC o SPECL [`t:real^1`; `vec 0:real^1`]) THEN
      ASM_SIMP_TAC[NORM_0; REAL_LT_01; DROP_VEC; VECTOR_SUB_RZERO]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `nu:A measure_space`;
    `\(t:real^1) (x:A). (ef1:real->A->complex) (drop t) x * q x`;
    `\x:A. (ef2:real->A->complex) (&0) x * q x`; `lift(&0)`; `&1`;
    `c:A->bool`; `b * bq:real`]
    HAS_VECTOR_DERIVATIVE_HAAR_INTEGRAL_COMPACT_SUPPORT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN ASM_REWRITE_TAC[ETA_AX];
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN ASM_REWRITE_TAC[ETA_AX];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_RZERO];
    MAP_EVERY X_GEN_TAC [`t:real^1`; `x:A`] THEN
    REWRITE_TAC[LIFT_NUM; DIST_0; DROP_VEC; VECTOR_SUB_RZERO] THEN
    STRIP_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_SUB_RDISTRIB; COMPLEX_NORM_MUL] THEN
    ONCE_REWRITE_TAC[REAL_ARITH
     `(b * bq) * n:real = (b * n) * bq`] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`&0`; `x:A`] o check
     (fun th -> can (find_term (fun u -> u = `ef2:real->A->complex`))
                    (concl th) &&
                can (find_term (fun u -> u = `ef1:real->A->complex`))
                    (concl th))) THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* GL2 of the infinite adeles of a number field without real embedding: the  *)
(* Haar measure, the inclusion of GL2(C) at a place (arch_inf_gl_incl_at),   *)
(* its flows.                                                                *)
(* ========================================================================= *)

(* The chosen measure is a Haar measure (CR_ARCH_HAAR_GL2 of FLT/            *)
(* cbd_real_adelic.ml, which is outside the needs of this file).             *)

let A1C_ARCH_HAAR_GL2 = prove
 (`!k:A ring.
        number_field k
        ==> haar_measure (general_linear_group(infinite_adele_ring k))
              (general_linear_topology (infinite_adele_ring k)
                 (infinite_adele_topology k))
              (arch_haar_gl2 k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[arch_haar_gl2] THEN
  CONV_TAC SELECT_CONV THEN
  MATCH_MP_TAC EXISTS_HAAR_MEASURE_GL2_INFINITE_ADELE_NUMBER_FIELD THEN
  ASM_REWRITE_TAC[]);;

(* The embedding of a place of a field without real embedding and its        *)
(* conjugate.                                                                *)

let A1C_PLACE_EMBEDDING = prove
 (`!(k:A ring) w.
        w IN infinite_places k /\ real_embeddings k = {}
        ==> infinite_place_embedding k w IN complex_embeddings k /\
            RESTRICTION (ring_carrier k) (cnj o infinite_place_embedding k w)
            IN complex_embeddings k /\
            ~(RESTRICTION (ring_carrier k)
                (cnj o infinite_place_embedding k w) =
              infinite_place_embedding k w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`] INFINITE_PLACE_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `infinite_place_embedding (k:A ring) w`]
    REAL_EMBEDDINGS_CNJ) THEN
  ASM_REWRITE_TAC[NOT_IN_EMPTY]);;

(* The inclusion is a matrix over the infinite adeles, and invertible if the *)
(* complex matrix is (after ARCH_ROW_ISOMETRY0_INCL_IN_GL, FLT/              *)
(* convantiinvol.ml).                                                        *)

let A1C_INCL_MATRIX = prove
 (`!(k:A ring) w (c:complex^2^2).
        w IN infinite_places k /\ real_embeddings k = {}
        ==> ring_matrix (infinite_adele_ring k) (arch_inf_gl_incl_at k w c)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP A1C_PLACE_EMBEDDING) THEN
  ABBREV_TAC `e = infinite_place_embedding (k:A ring) w` THEN
  REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[arch_inf_gl_incl_at; arch_gl_incl_at; LAMBDA_BETA;
               DIMINDEX_2; RESTRICTION_IN_INFINITE_ADELES] THEN
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->complex`] COMPLEX_EMBEDDINGS_CNJ_CNJ) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:A->complex`] COMPLEX_EMBEDDINGS_CNJ_CNJ) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[CNJ_CNJ; CNJ_CX] THEN ASM_SMT_TAC[]);;

let A1C_INCL_IN_GL = prove
 (`!(k:A ring) w (c:complex^2^2).
        w IN infinite_places k /\ real_embeddings k = {} /\
        ~(ring_matrix_det complex_ring c = Cx(&0))
        ==> arch_inf_gl_incl_at k w c IN
            group_carrier(general_linear_group(infinite_adele_ring k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE; A1C_INCL_MATRIX] THEN
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ARCH_INF_GL_INCL_AT_COMPONENT] THEN
  UNDISCH_TAC `~(ring_matrix_det complex_ring (c:complex^2^2) = Cx(&0))` THEN
  REPEAT COND_CASES_TAC THEN REWRITE_TAC[WCAS_MATRIX_DET] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; ring_matrix_1;
           COMPLEX_RING_CLAUSES] THEN
  REWRITE_TAC[GSYM CNJ_MUL; GSYM CNJ_SUB; CNJ_EQ_0] THEN
  CONV_TAC COMPLEX_RING);;

(* Equality of complex 2x2 matrices by entries; the operations of the group  *)
(* GL without its carrier (rewrite rules).                                   *)

let A1C_MAT2_EQ = prove
 (`!x y:complex^2^2.
        x = y <=>
        x$1$1 = y$1$1 /\ x$1$2 = y$1$2 /\ x$2$1 = y$2$1 /\ x$2$2 = y$2$2`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [CART_EQ] THEN
  REWRITE_TAC[DIMINDEX_2; FORALL_2] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [CART_EQ] THEN
  REWRITE_TAC[DIMINDEX_2; FORALL_2; CONJ_ASSOC]);;

let A1C_GL_OPS = CONJUNCT2 GENERAL_LINEAR_GROUP;;

(* The matrix at an embedding of a product.                                  *)

let A1C_EVAL_MUL = prove
 (`!(k:A ring) (x:a1c_gi) (y:a1c_gi) s.
        s IN complex_embeddings k /\
        ring_matrix (infinite_adele_ring k) x /\
        ring_matrix (infinite_adele_ring k) y
        ==> ring_matrix_map (\a. a s)
              (ring_matrix_mul (infinite_adele_ring k) x y) =
            ring_matrix_mul complex_ring
              (ring_matrix_map (\a. a s) x) (ring_matrix_map (\a. a s) y)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP_MUL THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_EVAL]);;

(* The inclusion is multiplicative and maps 1 to 1.                          *)

let A1C_INCL_MUL = prove
 (`!(k:A ring) w (c:complex^2^2) c'.
        w IN infinite_places k /\ real_embeddings k = {}
        ==> ring_matrix_mul (infinite_adele_ring k)
              (arch_inf_gl_incl_at k w c) (arch_inf_gl_incl_at k w c') =
            arch_inf_gl_incl_at k w (ring_matrix_mul complex_ring c c')`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INFINITE_ADELE_MATRIX_EQ THEN
  EXISTS_TAC `k:A ring` THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL; A1C_INCL_MATRIX] THEN
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[A1C_EVAL_MUL; A1C_INCL_MATRIX;
               ARCH_INF_GL_INCL_AT_COMPONENT] THEN
  ASM_CASES_TAC `s:A->complex = infinite_place_embedding k w` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `s:A->complex =
    RESTRICTION (ring_carrier k) (cnj o infinite_place_embedding k w)` THEN
  ASM_REWRITE_TAC[WCAS_MATRIX_MUL_RID] THEN
  GEN_REWRITE_TAC I [A1C_MAT2_EQ] THEN
  SIMP_TAC[WCAS_MATRIX_MUL_COMPONENT; LAMBDA_BETA; DIMINDEX_2; ARITH;
           CNJ_ADD; CNJ_MUL]);;

let A1C_INCL_ONE = prove
 (`!(k:A ring) w.
        w IN infinite_places k /\ real_embeddings k = {}
        ==> arch_inf_gl_incl_at k w (ring_matrix_1 complex_ring) =
            ring_matrix_1 (infinite_adele_ring k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INFINITE_ADELE_MATRIX_EQ THEN
  EXISTS_TAC `k:A ring` THEN
  ASM_SIMP_TAC[RING_MATRIX_1; A1C_INCL_MATRIX] THEN
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ARCH_INF_GL_INCL_AT_COMPONENT;
               ISPECL [`infinite_adele_ring (k:A ring)`; `complex_ring`]
                 RING_MATRIX_MAP_1;
               RING_HOMOMORPHISM_INFINITE_ADELE_EVAL] THEN
  REPEAT COND_CASES_TAC THEN REWRITE_TAC[] THEN
  GEN_REWRITE_TAC I [A1C_MAT2_EQ] THEN
  SIMP_TAC[ring_matrix_1; LAMBDA_BETA; DIMINDEX_2; ARITH;
           COMPLEX_RING_CLAUSES; CNJ_CX]);;

(* Continuity of the entries of the inclusion of a continuous curve.         *)

let A1C_INCL_ENTRY_CONTINUOUS = prove
 (`!(k:A ring) w (tp:B topology) (mm:B->complex^2^2) i j.
        w IN infinite_places k /\ real_embeddings k = {} /\
        (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
               ==> continuous_map (tp,euclidean) (\t. (mm t)$i$j)) /\
        1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
        ==> continuous_map (tp,infinite_adele_topology k)
              (\t. (arch_inf_gl_incl_at k w (mm t))$i$j)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[CONTINUOUS_MAP_INTO_INFINITE_ADELES] THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `(mm:B->complex^2^2) x`]
      A1C_INCL_MATRIX) THEN
    ASM_REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!t:B. ((arch_inf_gl_incl_at (k:A ring) w (mm t))$i$j) s =
          (ring_matrix_map (\a:(A->complex)->complex. a s)
             (arch_inf_gl_incl_at k w (mm t)):complex^2^2)$i$j`
   (fun th -> REWRITE_TAC[th])
  THENL [ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2]; ALL_TAC] THEN
  ASM_SIMP_TAC[ARCH_INF_GL_INCL_AT_COMPONENT] THEN
  ASM_CASES_TAC `s:A->complex = infinite_place_embedding k w` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `s:A->complex =
    RESTRICTION (ring_carrier k) (cnj o infinite_place_embedding k w)` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; CONTINUOUS_MAP_CNJ;
               CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV]);;

(* A one-parameter group m of complex matrices with continuous entries gives *)
(* a continuous one-parameter group in GL2 of the infinite adeles.           *)

let A1C_INCL_FLOW = prove
 (`!(k:A ring) w (m:real->complex^2^2).
        w IN infinite_places k /\ real_embeddings k = {} /\
        (!t. ~(ring_matrix_det complex_ring (m t) = Cx(&0))) /\
        (!s t. ring_matrix_mul complex_ring (m s) (m t) = m(s + t)) /\
        m(&0) = ring_matrix_1 complex_ring /\
        (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
               ==> continuous_map (euclideanreal,euclidean) (\t. (m t)$i$j))
        ==> (!t. arch_inf_gl_incl_at k w (m t) IN
                 group_carrier(general_linear_group(infinite_adele_ring k))) /\
            (!s t. group_mul (general_linear_group(infinite_adele_ring k))
                     (arch_inf_gl_incl_at k w (m s))
                     (arch_inf_gl_incl_at k w (m t)) =
                   arch_inf_gl_incl_at k w (m(s + t))) /\
            arch_inf_gl_incl_at k w (m(&0)) =
            group_id (general_linear_group(infinite_adele_ring k)) /\
            continuous_map
             (euclideanreal,
              general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k))
             (\t. arch_inf_gl_incl_at k w (m t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[A1C_INCL_IN_GL; A1C_GL_OPS; A1C_INCL_MUL; A1C_INCL_ONE] THEN
  SUBGOAL_THEN
   `!t. ring_matrix_inv (infinite_adele_ring (k:A ring))
          (arch_inf_gl_incl_at k w ((m:real->complex^2^2) t)) =
        arch_inf_gl_incl_at k w (m(--t))`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN
    MP_TAC(ISPECL
     [`general_linear_group(infinite_adele_ring (k:A ring)):(a1c_gi)group`;
      `arch_inf_gl_incl_at (k:A ring) w ((m:real->complex^2^2) t)`;
      `arch_inf_gl_incl_at (k:A ring) w ((m:real->complex^2^2) (--t))`]
     GROUP_LINV_EQ) THEN
    ASM_SIMP_TAC[A1C_INCL_IN_GL; A1C_GL_OPS; A1C_INCL_MUL; A1C_INCL_ONE;
                 REAL_ADD_RINV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY;
               TOPSPACE_INFINITE_ADELE_TOPOLOGY; A1C_INCL_IN_GL;
               DIMINDEX_2] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN CONJ_TAC THEN
  MATCH_MP_TAC A1C_INCL_ENTRY_CONTINUOUS THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`i':num`; `j':num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\t:real. ((m:real->complex^2^2)(--t))$i'$j') =
    (\t. (m t)$i'$j') o (\t. --t)`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `euclideanreal` THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_REAL_NEG THEN
  REWRITE_TAC[CONTINUOUS_MAP_ID]);;

(* ========================================================================= *)
(* Auxiliary notions of this file (eight definitions; the first four are the *)
(* notions inside is_arch_test_factor, the others organize the derivatives   *)
(* along the left action of GL2(C) at a place).                              *)
(* ========================================================================= *)

(* The matrix x + s u over the infinite adeles (the term lin of              *)
(* is_arch_test_factor).                                                     *)

let a1c_line = new_definition
 `a1c_line (k:A ring) (x:a1c_gi) (u:a1c_gi) (s:real) =
    ((lambda i j. RESTRICTION (complex_embeddings k)
                    (\e. (x$i$j) e + Cx s * (u$i$j) e)):a1c_gi)`;;

(* The derivative of q in the direction u, as a function of the point.       *)

let a1c_dd = new_definition
 `a1c_dd (k:A ring) (u:a1c_gi) (q:a1c_gi->complex) =
    \x:a1c_gi. vector_derivative
                 (\t:real^1. q(a1c_line k x u (drop t))) (at (lift(&0)))`;;

(* A class of continuous functions on GL2 of the infinite adeles that is     *)
(* closed under the derivatives in all directions (the class of              *)
(* is_arch_test_factor).                                                     *)

let a1c_family = new_definition
 `a1c_family (k:A ring) (d:(a1c_gi->complex)->bool) <=>
    !q. q IN d
        ==> continuous_map
             (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k),euclidean) q /\
            !u. (!i j. u$i$j IN ring_carrier(infinite_adele_ring k))
                ==> (!x. x IN group_carrier
                            (general_linear_group(infinite_adele_ring k))
                         ==> (\t:real^1. q(a1c_line k x u (drop t)))
                             differentiable (at (lift(&0)))) /\
                    a1c_dd k u q IN d`;;

(* The direction at the place w: the complex matrix c at the embedding of w, *)
(* its conjugate at the conjugate embedding, 0 at the other embeddings.      *)

let a1c_dir = new_definition
 `a1c_dir (k:A ring) (w:A->real) (c:complex^2^2) =
    ((lambda i j.
        RESTRICTION (complex_embeddings k)
          (\s. if s = infinite_place_embedding k w then c$i$j
               else if s = RESTRICTION (ring_carrier k)
                             (cnj o infinite_place_embedding k w)
               then cnj(c$i$j)
               else Cx(&0))):a1c_gi)`;;

(* The real linear combination with the coordinates of e of the values of  *)
(* gf at the eight basis matrices (gf e itself if gf is real linear).       *)

let a1c_comb = new_definition
 `a1c_comb (e:complex^2^2) (gf:complex^2^2->complex) =
    Cx(&1 / &2) * (e$1$1 + cnj(e$1$1)) *
    gf(ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&0))) +
    --(ii * Cx(&1 / &2)) * (e$1$1 - cnj(e$1$1)) *
    gf(ring_mat2 ii (Cx(&0)) (Cx(&0)) (Cx(&0))) +
    Cx(&1 / &2) * (e$1$2 + cnj(e$1$2)) *
    gf(ring_mat2 (Cx(&0)) (Cx(&1)) (Cx(&0)) (Cx(&0))) +
    --(ii * Cx(&1 / &2)) * (e$1$2 - cnj(e$1$2)) *
    gf(ring_mat2 (Cx(&0)) ii (Cx(&0)) (Cx(&0))) +
    Cx(&1 / &2) * (e$2$1 + cnj(e$2$1)) *
    gf(ring_mat2 (Cx(&0)) (Cx(&0)) (Cx(&1)) (Cx(&0))) +
    --(ii * Cx(&1 / &2)) * (e$2$1 - cnj(e$2$1)) *
    gf(ring_mat2 (Cx(&0)) (Cx(&0)) ii (Cx(&0))) +
    Cx(&1 / &2) * (e$2$2 + cnj(e$2$2)) *
    gf(ring_mat2 (Cx(&0)) (Cx(&0)) (Cx(&0)) (Cx(&1))) +
    --(ii * Cx(&1 / &2)) * (e$2$2 - cnj(e$2$2)) *
    gf(ring_mat2 (Cx(&0)) (Cx(&0)) (Cx(&0)) ii)`;;

(* The derivative of q along the left action at w with the velocity a (a     *)
(* complex matrix): at the point x the direction is a times the matrix of x  *)
(* at the embedding of w. Then the derivative of that function along the     *)
(* velocity b.                                                               *)

let a1c_ld = new_definition
 `a1c_ld (k:A ring) (w:A->real) (a:complex^2^2) (q:a1c_gi->complex) =
    \x:a1c_gi.
       a1c_comb
        (ring_matrix_mul complex_ring a
           (ring_matrix_map (\z:(A->complex)->complex.
               z (infinite_place_embedding k w)) x))
        (\e. a1c_dd k (a1c_dir k w e) q x)`;;

let a1c_ld2 = new_definition
 `a1c_ld2 (k:A ring) (w:A->real) (a:complex^2^2) (b:complex^2^2)
     (q:a1c_gi->complex) =
    \x:a1c_gi.
       a1c_comb
        (ring_matrix_mul complex_ring a
          (ring_matrix_mul complex_ring b
            (ring_matrix_map (\z:(A->complex)->complex.
                z (infinite_place_embedding k w)) x)))
        (\e. a1c_dd k (a1c_dir k w e) q x) +
       a1c_comb
        (ring_matrix_mul complex_ring a
           (ring_matrix_map (\z:(A->complex)->complex.
               z (infinite_place_embedding k w)) x))
        (\e. a1c_ld k w b (a1c_dd k (a1c_dir k w e) q) x)`;;

(* A one-parameter group of complex 2 x 2 matrices with the generator a.     *)

let a1c_flow = new_definition
 `a1c_flow (m:real->complex^2^2) (a:complex^2^2) <=>
    (!t. ~(ring_matrix_det complex_ring (m t) = Cx(&0))) /\
    (!s t. ring_matrix_mul complex_ring (m s) (m t) = m(s + t)) /\
    m(&0) = ring_matrix_1 complex_ring /\
    (!t i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
             ==> ((\s:real^1. (m(drop s))$i$j) has_vector_derivative
                  (ring_matrix_mul complex_ring (m t) a)$i$j)
                 (at (lift t)))`;;

(* A test factor is a member of such a class that vanishes off a compact     *)
(* set.                                                                      *)

let A1C_TEST_FACTOR = prove
 (`!(k:A ring) fa.
        is_arch_test_factor k fa
        ==> ?d c. fa IN d /\ a1c_family k d /\
                  compact_in
                   (general_linear_topology (infinite_adele_ring k)
                      (infinite_adele_topology k)) c /\
                  !x. x IN group_carrier
                        (general_linear_group(infinite_adele_ring k)) /\
                      ~(x IN c)
                      ==> fa x = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_arch_test_factor] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `d:(a1c_gi->complex)->bool` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `c:a1c_gi->bool` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`d:(a1c_gi->complex)->bool`; `c:a1c_gi->bool`] THEN
  ASM_REWRITE_TAC[a1c_family; a1c_dd; a1c_line]);;

(* ========================================================================= *)
(* The guarded derivative, and the seven one-parameter groups: the six of    *)
(* arch_left_casimir and local_casimir_hol and the central one.              *)
(* ========================================================================= *)

let A1C_GUARD = prove
 (`!(p:real^1->complex) v a.
        (p has_vector_derivative v) (at a)
        ==> (if p differentiable (at a) then vector_derivative p (at a)
             else Cx(&0)) = v`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(p:real^1->complex) differentiable (at a)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [REWRITE_TAC[differentiable] THEN
    ASM_MESON_TAC[has_vector_derivative];
    MATCH_MP_TAC VECTOR_DERIVATIVE_AT THEN ASM_REWRITE_TAC[]]);;

let A1C_MATRIX_MUL_LID = prove
 (`!x:complex^2^2.
        ring_matrix_mul complex_ring (ring_matrix_1 complex_ring) x = x`,
  GEN_TAC THEN GEN_REWRITE_TAC I [A1C_MAT2_EQ] THEN
  REWRITE_TAC[WCAS_MATRIX_MUL_COMPONENT; RING_MATRIX_1_MAT2;
              RING_MAT2_COMPONENT; COMPLEX_RING_CLAUSES] THEN
  CONV_TAC COMPLEX_RING);;

(* The reversed group t |-> m(-t): its value and its derivative at 0.        *)

let A1C_FLOW_NEG = prove
 (`!(m:real->complex^2^2) a.
        a1c_flow m a
        ==> m(--(&0)) = ring_matrix_1 complex_ring /\
            !i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                  ==> ((\t:real^1. (m(--drop t))$i$j) has_vector_derivative
                       --(a$i$j)) (at (lift(&0)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[a1c_flow] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[REAL_NEG_0] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`&0`; `i:num`; `j:num`]) THEN
  ASM_REWRITE_TAC[A1C_MATRIX_MUL_LID] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\t:real^1. --t`; `\s:real^1. ((m:real->complex^2^2)(drop s))$i$j`;
    `--(vec 1:real^1)`; `(a:complex^2^2)$i$j`; `lift(&0)`]
   VECTOR_DIFF_CHAIN_AT) THEN
  ASM_REWRITE_TAC[o_DEF; DROP_NEG; DROP_VEC; GSYM LIFT_NEG; REAL_NEG_0] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_NEG THEN
    REWRITE_TAC[HAS_VECTOR_DERIVATIVE_ID];
    REWRITE_TAC[VECTOR_MUL_LNEG; VECTOR_MUL_LID]]);;

let A1C_FLOW_CONTINUOUS = prove
 (`!(m:real->complex^2^2) a i j.
        a1c_flow m a /\ 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
        ==> continuous_map (euclideanreal,euclidean) (\t. (m t)$i$j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[a1c_flow] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\t:real. ((m:real->complex^2^2) t)$i$j) =
    (\s:real^1. (m(drop s))$i$j) o lift`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `euclidean:(real^1)topology` THEN
  REWRITE_TAC[CONTINUOUS_MAP_LIFT; CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN] THEN
  MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
  X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN
  MATCH_MP_TAC DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
  REWRITE_TAC[differentiable] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`drop s`; `i:num`; `j:num`]) THEN
  ASM_REWRITE_TAC[LIFT_DROP; has_vector_derivative] THEN MESON_TAC[]);;

(* The group in GL2 of the infinite adeles of a one-parameter group at w.    *)

let A1C_FLOW_GROUP = prove
 (`!(k:A ring) w (m:real->complex^2^2) a.
        w IN infinite_places k /\ real_embeddings k = {} /\ a1c_flow m a
        ==> (!t. arch_inf_gl_incl_at k w (m t) IN
                 group_carrier(general_linear_group(infinite_adele_ring k))) /\
            (!s t. group_mul (general_linear_group(infinite_adele_ring k))
                     (arch_inf_gl_incl_at k w (m s))
                     (arch_inf_gl_incl_at k w (m t)) =
                   arch_inf_gl_incl_at k w (m(s + t))) /\
            arch_inf_gl_incl_at k w (m(&0)) =
            group_id (general_linear_group(infinite_adele_ring k)) /\
            continuous_map
             (euclideanreal,
              general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k))
             (\t. arch_inf_gl_incl_at k w (m t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC A1C_INCL_FLOW THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [a1c_flow]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC A1C_FLOW_CONTINUOUS THEN
  EXISTS_TAC `a:complex^2^2` THEN ASM_REWRITE_TAC[]);;

(* The seven groups.                                                         *)

let A1C_FLOW_TAC : tactic =
  REWRITE_TAC[a1c_flow] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN
    REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2; COMPLEX_MUL_LZERO;
                COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO; COMPLEX_MUL_LID;
                GSYM CEXP_ADD; CEXP_NZ; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ];
    REPEAT GEN_TAC THEN GEN_REWRITE_TAC I [A1C_MAT2_EQ] THEN
    REWRITE_TAC[WCAS_MATRIX_MUL_COMPONENT; RING_MAT2_COMPONENT; CX_ADD;
                COMPLEX_ADD_RDISTRIB; COMPLEX_NEG_ADD; CEXP_ADD] THEN
    CONV_TAC COMPLEX_RING;
    REWRITE_TAC[RING_MATRIX_1_MAT2; COMPLEX_RING_CLAUSES; RING_MAT2_EQ;
                COMPLEX_MUL_LZERO; COMPLEX_NEG_0; CEXP_0];
    MAP_EVERY X_GEN_TAC [`t:real`; `i:num`; `j:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN(DISJ_CASES_THEN SUBST_ALL_TAC)) THEN
    REWRITE_TAC[RING_MAT2_COMPONENT; WCAS_MATRIX_MUL_COMPONENT] THEN
    WCAS_VDIFF_TAC [] THEN REWRITE_TAC[LIFT_DROP] THEN
    CONV_TAC COMPLEX_RING];;

let A1C_FLOW_H = prove
 (`a1c_flow
    (\t:real. ring_mat2 (cexp(Cx t)) (Cx(&0)) (Cx(&0)) (cexp(--Cx t)))
    (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (--Cx(&1)))`,
  A1C_FLOW_TAC);;

let A1C_FLOW_IH = prove
 (`a1c_flow
    (\t:real. ring_mat2 (cexp(Cx t * ii)) (Cx(&0)) (Cx(&0))
                        (cexp(--(Cx t * ii))))
    (ring_mat2 ii (Cx(&0)) (Cx(&0)) (--ii))`,
  A1C_FLOW_TAC);;

let A1C_FLOW_E = prove
 (`a1c_flow
    (\t:real. ring_mat2 (Cx(&1)) (Cx t) (Cx(&0)) (Cx(&1)))
    (ring_mat2 (Cx(&0)) (Cx(&1)) (Cx(&0)) (Cx(&0)))`,
  A1C_FLOW_TAC);;

let A1C_FLOW_IE = prove
 (`a1c_flow
    (\t:real. ring_mat2 (Cx(&1)) (Cx t * ii) (Cx(&0)) (Cx(&1)))
    (ring_mat2 (Cx(&0)) ii (Cx(&0)) (Cx(&0)))`,
  A1C_FLOW_TAC);;

let A1C_FLOW_F = prove
 (`a1c_flow
    (\t:real. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t) (Cx(&1)))
    (ring_mat2 (Cx(&0)) (Cx(&0)) (Cx(&1)) (Cx(&0)))`,
  A1C_FLOW_TAC);;

let A1C_FLOW_IF = prove
 (`a1c_flow
    (\t:real. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t * ii) (Cx(&1)))
    (ring_mat2 (Cx(&0)) (Cx(&0)) ii (Cx(&0)))`,
  A1C_FLOW_TAC);;

let A1C_FLOW_Z = prove
 (`a1c_flow
    (\t:real. ring_mat2 (cexp(Cx t)) (Cx(&0)) (Cx(&0)) (cexp(Cx t)))
    (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1)))`,
  A1C_FLOW_TAC);;

(* ========================================================================= *)
(* The combination a1c_comb (derivative, continuity) and the entries of      *)
(* matrices at the embedding of the place.                                   *)
(* ========================================================================= *)

let a1c_basis =
 [`ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&0))`;
  `ring_mat2 ii (Cx(&0)) (Cx(&0)) (Cx(&0))`;
  `ring_mat2 (Cx(&0)) (Cx(&1)) (Cx(&0)) (Cx(&0))`;
  `ring_mat2 (Cx(&0)) ii (Cx(&0)) (Cx(&0))`;
  `ring_mat2 (Cx(&0)) (Cx(&0)) (Cx(&1)) (Cx(&0))`;
  `ring_mat2 (Cx(&0)) (Cx(&0)) ii (Cx(&0))`;
  `ring_mat2 (Cx(&0)) (Cx(&0)) (Cx(&0)) (Cx(&1))`;
  `ring_mat2 (Cx(&0)) (Cx(&0)) (Cx(&0)) ii`];;

let A1C_COMB_VD = prove
 (`!(e:real^1->complex^2^2) e' (gs:real^1->complex^2^2->complex) gd t0.
        (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
               ==> ((\t. (e t)$i$j) has_vector_derivative e'$i$j) (at t0)) /\
        (!b. ((\t. gs t b) has_vector_derivative gd b) (at t0))
        ==> ((\t. a1c_comb (e t) (gs t)) has_vector_derivative
             a1c_comb e' (gs t0) + a1c_comb (e t0) gd) (at t0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[a1c_comb] THEN
  SUBGOAL_THEN
   `((\t:real^1. ((e:real^1->complex^2^2) t)$1$1) has_vector_derivative
     (e':complex^2^2)$1$1) (at t0) /\
    ((\t:real^1. (e t)$1$2) has_vector_derivative e'$1$2) (at t0) /\
    ((\t:real^1. (e t)$2$1) has_vector_derivative e'$2$1) (at t0) /\
    ((\t:real^1. (e t)$2$2) has_vector_derivative e'$2$2) (at t0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun b -> FIRST_ASSUM(ASSUME_TAC o SPEC b)) a1c_basis THEN
  WCAS_VDIFF_TAC [] THEN ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

let A1C_COMB_CONTINUOUS = prove
 (`!(top:B topology) (e:B->complex^2^2) (gx:B->complex^2^2->complex).
        (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
               ==> continuous_map (top,euclidean) (\x. (e x)$i$j)) /\
        (!b. continuous_map (top,euclidean) (\x. gx x b))
        ==> continuous_map (top,euclidean) (\x. a1c_comb (e x) (gx x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[a1c_comb] THEN
  REPEAT((MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_ADD ORELSE
          MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB ORELSE
          MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL) THEN CONJ_TAC) THEN
  TRY(MATCH_MP_TAC CONTINUOUS_MAP_CNJ) THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV; ARITH;
               ETA_AX]);;

(* The derivative of the entries of a * c t * b for a curve c of matrices.   *)

let A1C_MUL3_ENTRY_VD = prove
 (`!(c:real^1->complex^2^2) c' (a:complex^2^2) (b:complex^2^2) t0.
        (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
               ==> ((\t. (c t)$i$j) has_vector_derivative c'$i$j) (at t0))
        ==> !i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                  ==> ((\t. (ring_matrix_mul complex_ring a
                              (ring_matrix_mul complex_ring (c t) b))$i$j)
                       has_vector_derivative
                       (ring_matrix_mul complex_ring a
                          (ring_matrix_mul complex_ring c' b))$i$j) (at t0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `((\t:real^1. ((c:real^1->complex^2^2) t)$1$1) has_vector_derivative
     (c':complex^2^2)$1$1) (at t0) /\
    ((\t:real^1. (c t)$1$2) has_vector_derivative c'$1$2) (at t0) /\
    ((\t:real^1. (c t)$2$1) has_vector_derivative c'$2$1) (at t0) /\
    ((\t:real^1. (c t)$2$2) has_vector_derivative c'$2$2) (at t0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN(DISJ_CASES_THEN SUBST_ALL_TAC)) THEN
  REWRITE_TAC[WCAS_MATRIX_MUL_COMPONENT] THEN
  WCAS_VDIFF_TAC [] THEN ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

(* Elements of GL2 of the infinite adeles are matrices over the ring; the    *)
(* matrix at the embedding of w of jf c * x is c times the one of x; the     *)
(* entries are continuous.                                                   *)

let A1C_GI_MATRIX = prove
 (`!(k:A ring) (x:a1c_gi).
        x IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> ring_matrix (infinite_adele_ring k) x`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX]);;

let A1C_INCL_ACT_EVAL = prove
 (`!(k:A ring) w (c:complex^2^2) (x:a1c_gi).
        w IN infinite_places k /\ real_embeddings k = {} /\
        ring_matrix (infinite_adele_ring k) x
        ==> ring_matrix_map (\z. z (infinite_place_embedding k w))
              (ring_matrix_mul (infinite_adele_ring k)
                 (arch_inf_gl_incl_at k w c) x) =
            ring_matrix_mul complex_ring c
              (ring_matrix_map (\z. z (infinite_place_embedding k w)) x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`] A1C_PLACE_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[A1C_EVAL_MUL; A1C_INCL_MATRIX;
               ARCH_INF_GL_INCL_AT_COMPONENT]);;

let A1C_GI_ENTRY_CONTINUOUS = prove
 (`!(k:A ring) s i j.
        s IN complex_embeddings k /\
        1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
        ==> continuous_map
             (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k),euclidean)
             (\x:a1c_gi. (x$i$j) s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `continuous_map
     (general_linear_topology (infinite_adele_ring (k:A ring))
        (infinite_adele_topology k),infinite_adele_topology k)
     (\x:a1c_gi. x$i$j)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY;
                 TOPSPACE_INFINITE_ADELE_TOPOLOGY; DIMINDEX_2];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k):(a1c_gi)topology`;
    `k:A ring`; `\x:a1c_gi. x$i$j`; `s:A->complex`]
   CONTINUOUS_MAP_INFINITE_ADELE_COMPONENT) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* A class of test factors (a1c_family) along the left action at w: the      *)
(* directions, continuity of the derivatives a1c_ld and a1c_ld2.             *)
(* ========================================================================= *)

(* The directions are matrices over the infinite adeles (as A1C_INCL_MATRIX) *)

let A1C_DIR_CARRIER = prove
 (`!(k:A ring) w (c:complex^2^2).
        w IN infinite_places k /\ real_embeddings k = {}
        ==> ring_matrix (infinite_adele_ring k) (a1c_dir k w c) /\
            !i j. (a1c_dir k w c)$i$j IN ring_carrier(infinite_adele_ring k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
  REWRITE_TAC[RING_MATRIX_COMPONENT_IN_CARRIER] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP A1C_PLACE_EMBEDDING) THEN
  ABBREV_TAC `e = infinite_place_embedding (k:A ring) w` THEN
  REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[a1c_dir; LAMBDA_BETA; DIMINDEX_2;
               RESTRICTION_IN_INFINITE_ADELES] THEN
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->complex`] COMPLEX_EMBEDDINGS_CNJ_CNJ) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:A->complex`] COMPLEX_EMBEDDINGS_CNJ_CNJ) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[CNJ_CNJ; CNJ_CX] THEN ASM_SMT_TAC[]);;

(* The derivative of a member in a direction at w is a member; members are   *)
(* continuous.                                                               *)

let A1C_FAMILY_DD = prove
 (`!(k:A ring) w d q (c:complex^2^2).
        w IN infinite_places k /\ real_embeddings k = {} /\
        a1c_family k d /\ q IN d
        ==> a1c_dd k (a1c_dir k w c) q IN d /\
            continuous_map
             (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k),euclidean)
             (a1c_dd k (a1c_dir k w c) q) /\
            continuous_map
             (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k),euclidean) q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(p /\ r) /\ (p ==> q) ==> p /\ q /\ r`) THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `q:a1c_gi->complex` o
      GEN_REWRITE_RULE I [a1c_family]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a1c_dir (k:A ring) w c`) THEN
    ASM_SIMP_TAC[A1C_DIR_CARRIER];
    DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `a1c_dd (k:A ring) (a1c_dir k w c) q` o
      GEN_REWRITE_RULE I [a1c_family]) THEN
    ASM_SIMP_TAC[]]);;

(* The entries of a times the matrix of x at the embedding of w are          *)
(* continuous in x.                                                          *)

let A1C_EVAL_ENTRY_CONTINUOUS = prove
 (`!(k:A ring) w (a:complex^2^2) i j.
        w IN infinite_places k /\ real_embeddings k = {} /\
        1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
        ==> continuous_map
             (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k),euclidean)
             (\x:a1c_gi.
                (ring_matrix_mul complex_ring a
                   (ring_matrix_map
                      (\z. z (infinite_place_embedding k w)) x))$i$j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`] A1C_PLACE_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN(DISJ_CASES_THEN SUBST_ALL_TAC)) THEN
  REWRITE_TAC[WCAS_MATRIX_MUL_COMPONENT] THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_ADD THEN CONJ_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_LMUL THEN
  MATCH_MP_TAC A1C_GI_ENTRY_CONTINUOUS THEN ASM_REWRITE_TAC[] THEN
  ARITH_TAC);;

let A1C_LD_CONTINUOUS = prove
 (`!(k:A ring) w d q (a:complex^2^2).
        w IN infinite_places k /\ real_embeddings k = {} /\
        a1c_family k d /\ q IN d
        ==> continuous_map
             (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k),euclidean)
             (a1c_ld k w a q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[a1c_ld] THEN
  MATCH_MP_TAC A1C_COMB_CONTINUOUS THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[A1C_EVAL_ENTRY_CONTINUOUS] THEN
  X_GEN_TAC `b:complex^2^2` THEN REWRITE_TAC[ETA_AX] THEN
  ASM_MESON_TAC[A1C_FAMILY_DD]);;

let A1C_LD2_CONTINUOUS = prove
 (`!(k:A ring) w d q (a:complex^2^2) (b:complex^2^2).
        w IN infinite_places k /\ real_embeddings k = {} /\
        a1c_family k d /\ q IN d
        ==> continuous_map
             (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k),euclidean)
             (a1c_ld2 k w a b q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[a1c_ld2; WCAS_MATRIX_MUL_ASSOC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_ADD THEN CONJ_TAC THEN
  MATCH_MP_TAC A1C_COMB_CONTINUOUS THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[A1C_EVAL_ENTRY_CONTINUOUS] THEN
  X_GEN_TAC `e:complex^2^2` THEN REWRITE_TAC[ETA_AX] THENL
   [ASM_MESON_TAC[A1C_FAMILY_DD];
    MATCH_MP_TAC A1C_LD_CONTINUOUS THEN
    EXISTS_TAC `d:(a1c_gi->complex)->bool` THEN
    ASM_SMT_TAC[A1C_FAMILY_DD]]);;

(* ========================================================================= *)
(* Three lemmas on vector derivatives of complex functions of a real         *)
(* variable: a perturbation that is o(t - a), a mean value bound, the        *)
(* derivative along the diagonal of a function of two variables (the last    *)
(* two are local lemmas of the proof of                                      *)
(* ISARCHTESTFACTOR_OF_FORALL_EQ_INTEGRAL_SNOC,                              *)
(* FLT/archsplitmatch.ml).                                                   *)
(* ========================================================================= *)

let HAS_VECTOR_DERIVATIVE_PERTURB = prove
 (`!(f:real^1->complex) h f' a.
        (h has_vector_derivative f') (at a) /\
        (!e. &0 < e
             ==> ?d. &0 < d /\
                     !t. norm(t - a) < d
                         ==> norm(f t - h t) <= e * norm(t - a))
        ==> (f has_vector_derivative f') (at a)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[has_vector_derivative; HAS_DERIVATIVE_AT_ALT] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hh")) (LABEL_TAC "pp")) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(f:real^1->complex) a = h a` ASSUME_TAC THENL
   [USE_THEN "pp" (MP_TAC o SPEC `&1`) THEN REWRITE_TAC[REAL_LT_01] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:real^1`) THEN
    ASM_REWRITE_TAC[VECTOR_SUB_REFL; NORM_0; REAL_MUL_RZERO] THEN
    CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  REMOVE_THEN "hh" (MP_TAC o SPEC `e / &2`) THEN
  REMOVE_THEN "pp" (MP_TAC o SPEC `e / &2`) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min d1 d2:real` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  X_GEN_TAC `y:real^1` THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `y:real^1`)) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`drop(y - a) % (f':complex)`,`z:complex`) THEN
  SPEC_TAC(`(f:real^1->complex) y`,`u:complex`) THEN
  SPEC_TAC(`(h:real^1->complex) y`,`v:complex`) THEN
  SPEC_TAC(`(h:real^1->complex) a`,`c:complex`) THEN
  REPEAT GEN_TAC THEN CONV_TAC NORM_ARITH);;

let VECTOR_DERIVATIVE_MVT_BOUND =
 prove
 (`!(f:real^1->complex) f' r bd y.
     &0 < r /\ norm y < r /\
     (!s. norm s < r ==> (f has_vector_derivative f' s) (at s)) /\
     (!s. norm s < r ==> norm(f' s - f'(vec 0)) <= bd)
     ==> norm(f y - f(vec 0) - drop y % f'(vec 0)) <= bd * norm y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!v:complex. linear (\h:real^1. drop h % v)` ASSUME_TAC THENL
   [REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\s:real^1. (f:real^1->complex) s - drop s % f'(vec 0:real^1)`;
                 `\s:real^1. \h:real^1. drop h % ((f':real^1->complex) s -
                                                   f'(vec 0))`;
                 `ball(vec 0:real^1,r)`; `bd:real`] DIFFERENTIABLE_BOUND) THEN
  REWRITE_TAC[CONVEX_BALL; IN_BALL_0] THEN ANTS_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `x:real^1` THEN DISCH_TAC THENL
     [MATCH_MP_TAC HAS_DERIVATIVE_AT_WITHIN THEN
      REWRITE_TAC[GSYM has_vector_derivative] THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[has_vector_derivative] THEN
      MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPEC `\h:real^1. drop h % ((f':real^1->complex) x - f'(vec 0))`
        ONORM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      X_GEN_TAC `h:real^1` THEN REWRITE_TAC[NORM_MUL; GSYM NORM_1] THEN
      GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[NORM_POS_LE]];
    DISCH_THEN(MP_TAC o SPECL [`y:real^1`; `vec 0:real^1`]) THEN
    ASM_REWRITE_TAC[NORM_0; VECTOR_SUB_RZERO; DROP_VEC; VECTOR_MUL_LZERO] THEN
    MATCH_MP_TAC(REAL_ARITH `(a:real) = b ==> a <= c ==> b <= c`) THEN
    AP_TERM_TAC THEN VECTOR_ARITH_TAC]);;

let HAS_VECTOR_DERIVATIVE_DIAGONAL =
 prove
 (`!(F2:real^1->real^1->complex) G a b d.
     &0 < d /\
     ((\t. F2 t (vec 0)) has_vector_derivative a) (at (vec 0)) /\
     (!t s. norm t < d /\ norm s < d
            ==> (F2 t has_vector_derivative G t s) (at s)) /\
     (!e. &0 < e
          ==> ?r. &0 < r /\
                  !t s. norm t < r /\ norm s < r ==> norm(G t s - b) < e)
     ==> ((\t. F2 t t) has_vector_derivative (a + b)) (at (vec 0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[has_vector_derivative; HAS_DERIVATIVE_AT_ALT] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &4`) THEN
  ASM_REWRITE_TAC[REAL_ARITH `&0 < e / &4 <=> &0 < e`] THEN
  DISCH_THEN(X_CHOOSE_THEN `r2:real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o
    GEN_REWRITE_RULE I [has_vector_derivative]) THEN
  REWRITE_TAC[HAS_DERIVATIVE_AT_ALT] THEN
  DISCH_THEN(MP_TAC o SPEC `e / &4` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[REAL_ARITH `&0 < e / &4 <=> &0 < e`; VECTOR_SUB_RZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `r1:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min (d:real) (min r1 r2)` THEN
  ASM_REWRITE_TAC[REAL_LT_MIN; VECTOR_SUB_RZERO] THEN
  X_GEN_TAC `y:real^1` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:real^1`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`(F2:real^1->real^1->complex) y`;
                 `(G:real^1->real^1->complex) y`; `min (d:real) r2`; `e / &2`;
                 `y:real^1`] VECTOR_DERIVATIVE_MVT_BOUND) THEN
  ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `s:real^1` THEN STRIP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC(NORM_ARITH
       `norm(x - b:complex) < e / &4 /\ norm(z - b) < e / &4
        ==> norm(x - z) <= e / &2`) THEN
      CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[NORM_0]];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `norm(drop y % ((G:real^1->real^1->complex) y (vec 0) - b)) <=
    e / &4 * norm(y:real^1)`
  MP_TAC THENL
   [REWRITE_TAC[NORM_MUL; GSYM NORM_1] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    MATCH_MP_TAC REAL_LT_IMP_LE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[NORM_0];
    ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
  BETA_TAC THEN REWRITE_TAC[VECTOR_ADD_LDISTRIB; VECTOR_SUB_LDISTRIB] THEN
  SPEC_TAC(`drop(y:real^1) % (G:real^1->real^1->complex) y (vec 0)`,
           `u:complex`) THEN
  SPEC_TAC(`drop(y:real^1) % (a:complex)`,`ya:complex`) THEN
  SPEC_TAC(`drop(y:real^1) % (b:complex)`,`yb:complex`) THEN
  REPEAT GEN_TAC THEN CONV_TAC NORM_ARITH);;

(* ========================================================================= *)
(* The left action at w as a perturbation along a line: the entries of       *)
(* a1c_line and a1c_dir, and jf c * x = x + dir((c - 1) x_w).                *)
(* ========================================================================= *)

let A1C_LINE_ENTRY = prove
 (`!(k:A ring) (x:a1c_gi) (u:a1c_gi) s sg i j.
        sg IN complex_embeddings k /\
        1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
        ==> ((a1c_line k x u s)$i$j) sg = (x$i$j) sg + Cx s * (u$i$j) sg`,
  SIMP_TAC[a1c_line; LAMBDA_BETA; DIMINDEX_2; RESTRICTION]);;

let A1C_DIR_ENTRY = prove
 (`!(k:A ring) w (c:complex^2^2) sg i j.
        sg IN complex_embeddings k /\
        1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
        ==> ((a1c_dir k w c)$i$j) sg =
            (if sg = infinite_place_embedding k w then c$i$j
             else if sg = RESTRICTION (ring_carrier k)
                           (cnj o infinite_place_embedding k w)
             then cnj(c$i$j)
             else Cx(&0))`,
  SIMP_TAC[a1c_dir; LAMBDA_BETA; DIMINDEX_2; RESTRICTION]);;

let A1C_LINE_MATRIX = prove
 (`!(k:A ring) (x:a1c_gi) (u:a1c_gi) s.
        ring_matrix (infinite_adele_ring k) x /\
        (!i j. u$i$j IN ring_carrier(infinite_adele_ring k))
        ==> ring_matrix (infinite_adele_ring k) (a1c_line k x u s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[a1c_line; LAMBDA_BETA; DIMINDEX_2;
               RESTRICTION_IN_INFINITE_ADELES] THEN
  X_GEN_TAC `sg:A->complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `(x:a1c_gi)$i$j`; `sg:A->complex`]
    INFINITE_ADELE_CNJ) THEN
  MP_TAC(ISPECL [`k:A ring`; `(u:a1c_gi)$i$j`; `sg:A->complex`]
    INFINITE_ADELE_CNJ) THEN
  ASM_SIMP_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_CX]);;

(* The entries of an element of the carrier at the conjugate embedding.      *)

let A1C_GI_ENTRY_CNJ = prove
 (`!(k:A ring) w (x:a1c_gi) i j.
        w IN infinite_places k /\ real_embeddings k = {} /\
        ring_matrix (infinite_adele_ring k) x /\
        1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
        ==> (x$i$j) (RESTRICTION (ring_carrier k)
                       (cnj o infinite_place_embedding k w)) =
            cnj((x$i$j) (infinite_place_embedding k w))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INFINITE_ADELE_CNJ THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`] A1C_PLACE_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ring_matrix (infinite_adele_ring (k:A ring)) (x:a1c_gi)` THEN
  REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* The left translate by the inclusion of c is the point of a line through   *)
(* x at the parameter 1.                                                     *)

let A1C_INCL_ACT_LINE = prove
 (`!(k:A ring) w (c:complex^2^2) (x:a1c_gi).
        w IN infinite_places k /\ real_embeddings k = {} /\
        ring_matrix (infinite_adele_ring k) x
        ==> ring_matrix_mul (infinite_adele_ring k)
              (arch_inf_gl_incl_at k w c) x =
            a1c_line k x
             (a1c_dir k w
               (lambda i j.
                  (ring_matrix_mul complex_ring c
                    (ring_matrix_map
                      (\z. z (infinite_place_embedding k w)) x))$i$j -
                  (x$i$j) (infinite_place_embedding k w)))
             (&1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`] A1C_PLACE_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `dm:complex^2^2 =
    lambda i j.
       (ring_matrix_mul complex_ring (c:complex^2^2)
         (ring_matrix_map
           (\z:(A->complex)->complex. z (infinite_place_embedding k w))
           (x:a1c_gi)))$i$j -
       (x$i$j) (infinite_place_embedding (k:A ring) w)` THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `dm:complex^2^2`]
    A1C_DIR_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
          ==> ((x:a1c_gi)$i$j)
                (RESTRICTION (ring_carrier (k:A ring))
                   (cnj o infinite_place_embedding k w)) =
              cnj((x$i$j) (infinite_place_embedding k w))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC A1C_GI_ENTRY_CNJ THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC INFINITE_ADELE_MATRIX_EQ THEN EXISTS_TAC `k:A ring` THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL; A1C_INCL_MATRIX; A1C_LINE_MATRIX] THEN
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[A1C_EVAL_MUL; A1C_INCL_MATRIX;
               ARCH_INF_GL_INCL_AT_COMPONENT] THEN
  GEN_REWRITE_TAC I [A1C_MAT2_EQ] THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH;
               A1C_LINE_ENTRY; A1C_DIR_ENTRY] THEN
  ASM_CASES_TAC `s = infinite_place_embedding (k:A ring) w` THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "dm" THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    REWRITE_TAC[WCAS_MATRIX_MUL_COMPONENT] THEN
    SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_CASES_TAC
   `s = RESTRICTION (ring_carrier (k:A ring))
          (cnj o infinite_place_embedding k w)`
  THENL
   [ASM_REWRITE_TAC[WCAS_MATRIX_MUL_COMPONENT] THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; LAMBDA_BETA; DIMINDEX_2;
                 ARITH] THEN
    EXPAND_TAC "dm" THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    REWRITE_TAC[WCAS_MATRIX_MUL_COMPONENT; CNJ_SUB; CNJ_ADD; CNJ_MUL] THEN
    SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
    CONV_TAC COMPLEX_RING;
    ASM_REWRITE_TAC[A1C_MATRIX_MUL_LID] THEN
    SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
    CONV_TAC COMPLEX_RING]);;

(* A line in a direction at w, at the parameter t, is the line in the        *)
(* direction scaled by t at the parameter 1.                                 *)

let A1C_LINE_DIR_SCALE = prove
 (`!(k:A ring) w (x:a1c_gi) (b:complex^2^2) t.
        a1c_line k x (a1c_dir k w b) t =
        a1c_line k x (a1c_dir k w (lambda i j. Cx t * b$i$j)) (&1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[a1c_line] THEN
  REWRITE_TAC[INFINITE_ADELE_MATRIX_EQ_POINTWISE] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `sg:A->complex`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[A1C_DIR_ENTRY; LAMBDA_BETA; DIMINDEX_2] THEN
  ASM_CASES_TAC `sg:A->complex = infinite_place_embedding k w` THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LID] THEN COND_CASES_TAC THEN
  REWRITE_TAC[CNJ_MUL; CNJ_CX; COMPLEX_MUL_LID; COMPLEX_MUL_RZERO]);;

(* The local Lipschitz bound of a member of a class (ARCH_LINE_DERIV_LOCAL_  *)
(* LIPSCHITZ, FLT/archsmooth.ml) for perturbations at the place w.           *)

let A1C_FAMILY_LIPSCHITZ = prove
 (`!(k:A ring) w d q (x:a1c_gi).
        number_field k /\ real_embeddings k = {} /\ w IN infinite_places k /\
        a1c_family k d /\ q IN d /\
        x IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> ?dl bl.
               &0 < dl /\ &0 <= bl /\
               !(b1:complex^2^2) (b2:complex^2^2) r.
                  (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                         ==> norm(b1$i$j) < dl /\ norm(b2$i$j) < dl /\
                             norm(b1$i$j - b2$i$j) <= r)
                  ==> norm(q(a1c_line k x (a1c_dir k w b1) (&1)) -
                           q(a1c_line k x (a1c_dir k w b2) (&1))) <= bl * r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:a1c_gi->complex`; `x:a1c_gi`]
    ARCH_LINE_DERIV_LOCAL_LIPSCHITZ) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `u:a1c_gi` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `q:a1c_gi->complex` o
      GEN_REWRITE_RULE I [a1c_family]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `u:a1c_gi` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `a1c_dd (k:A ring) u q` o
      GEN_REWRITE_RULE I [a1c_family]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    UNDISCH_TAC
     `!x:a1c_gi.
          x IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> (\t:real^1. (q:a1c_gi->complex)
                 (a1c_line (k:A ring) x u (drop t)))
              differentiable (at (lift(&0)))` THEN
    REWRITE_TAC[a1c_dd; a1c_line] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `dl:real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `bl:real` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`b1:complex^2^2`; `b2:complex^2^2`; `r:real`] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`a1c_dir (k:A ring) w b1`; `a1c_dir (k:A ring) w b2`; `r:real`]) THEN
  ASM_SIMP_TAC[A1C_DIR_CARRIER] THEN
  REWRITE_TAC[a1c_line; COMPLEX_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `sg:A->complex`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`]) THEN
  ASM_SIMP_TAC[A1C_DIR_ENTRY] THEN
  ASM_CASES_TAC `sg:A->complex = infinite_place_embedding k w` THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
  REWRITE_TAC[GSYM CNJ_SUB; COMPLEX_NORM_CNJ; COMPLEX_SUB_REFL;
              COMPLEX_NORM_0] THEN
  SIMP_TAC[] THEN CONV_TAC NORM_ARITH);;

(* ========================================================================= *)
(* A member of a class along a curve of the left action at w: the            *)
(* derivative is the derivative along the tangent line (from the local       *)
(* Lipschitz bound).                                                         *)
(* ========================================================================= *)

let A1C_VD_ZERO_BOUND = prove
 (`!(f:real^1->complex) a.
        (f has_vector_derivative Cx(&0)) (at a) /\ f a = Cx(&0)
        ==> !e. &0 < e
                ==> ?d. &0 < d /\
                        !t. norm(t - a) < d
                            ==> norm(f t) <= e * norm(t - a)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[has_vector_derivative; HAS_DERIVATIVE_AT_ALT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o CONJUNCT2) SUBST1_TAC) THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; VECTOR_MUL_RZERO; VECTOR_SUB_RZERO]);;

(* The entries of (cv t - 1 - t dc) xw are o(t).                             *)

let A1C_CURVE_ENTRY_BOUND = prove
 (`!(cv:real->complex^2^2) (dc:complex^2^2) (xw:complex^2^2).
        cv(&0) = ring_matrix_1 complex_ring /\
        (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
               ==> ((\t:real^1. (cv(drop t))$i$j) has_vector_derivative
                    dc$i$j) (at (lift(&0))))
        ==> !e. &0 < e
                ==> ?de. &0 < de /\
                         !t i j. norm(t - lift(&0)) < de /\
                                 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                                 ==> norm((ring_matrix_mul complex_ring
                                            (cv(drop t)) xw)$i$j - xw$i$j -
                                          Cx(drop t) *
                                          (ring_matrix_mul complex_ring
                                             dc xw)$i$j)
                                     <= e * norm(t - lift(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
          ==> !e. &0 < e
                  ==> ?de. &0 < de /\
                           !t. norm(t - lift(&0)) < de
                               ==> norm((ring_matrix_mul complex_ring
                                          ((cv:real->complex^2^2)(drop t))
                                          (xw:complex^2^2))$i$j - xw$i$j -
                                        Cx(drop t) *
                                        (ring_matrix_mul complex_ring
                                           (dc:complex^2^2) xw)$i$j)
                                   <= e * norm(t - lift(&0))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(BETA_RULE(ISPECL
     [`\t:real^1. (ring_matrix_mul complex_ring
                    ((cv:real->complex^2^2)(drop t))
                    (xw:complex^2^2))$i$j - xw$i$j -
                  Cx(drop t) *
                  (ring_matrix_mul complex_ring (dc:complex^2^2) xw)$i$j`;
      `lift(&0)`] A1C_VD_ZERO_BOUND)) THEN
    ASM_REWRITE_TAC[LIFT_DROP; A1C_MATRIX_MUL_LID; COMPLEX_MUL_LZERO;
                    COMPLEX_SUB_REFL; COMPLEX_SUB_RZERO] THEN
    MP_TAC(ISPECL
     [`\t:real^1. (cv:real->complex^2^2)(drop t)`; `dc:complex^2^2`;
      `ring_matrix_1 complex_ring:complex^2^2`; `xw:complex^2^2`;
      `lift(&0)`] A1C_MUL3_ENTRY_VD) THEN
    ASM_REWRITE_TAC[A1C_MATRIX_MUL_LID] THEN
    DISCH_THEN(MP_TAC o SPECL [`i:num`; `j:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    WCAS_VDIFF_TAC [] THEN ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPECL [`2`; `2`] th) THEN MP_TAC(SPECL [`2`; `1`] th) THEN
    MP_TAC(SPECL [`1`; `2`] th) THEN MP_TAC(SPECL [`1`; `1`] th)) THEN
  REWRITE_TAC[ARITH] THEN
  DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d11:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d12:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d21:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d22:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min (min d11 d12) (min d21 d22):real` THEN
  ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  MAP_EVERY X_GEN_TAC [`t:real^1`; `i:num`; `j:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN(DISJ_CASES_THEN SUBST_ALL_TAC)) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* Two inequalities of real numbers for the proof below.                     *)

let A1C_ARITH_1 = prove
 (`!bl e n. &0 <= bl /\ &0 < e /\ &0 <= n
            ==> &0 < e / (bl + &1) /\
                bl * (e / (bl + &1) * n) <= e * n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < bl + &1` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_DIV] THEN
  SUBGOAL_THEN
   `bl * (e / (bl + &1) * n) = (e * n) * (bl / (bl + &1))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < bl + &1` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE; REAL_LE_LDIV_EQ] THEN
  ASM_REAL_ARITH_TAC);;

let A1C_ARITH_2 = prove
 (`!n mm dl a. &0 <= n /\ a <= mm /\ &0 < mm /\ n < dl / mm
               ==> n * a < dl`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC `n * mm:real` THEN
  ASM_SIMP_TAC[REAL_LE_LMUL; GSYM REAL_LT_RDIV_EQ]);;

let A1C_ARITH_3 = prove
 (`!(p:complex) (c:complex) n v dl.
        norm(p - c) <= n /\ norm c = n * v /\ n * (v + &1) < dl /\ &0 <= n
        ==> norm p < dl /\ norm c < dl`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`p:complex`; `c:complex`]
   (NORM_ARITH `!a c:complex. norm a <= norm(a - c) + norm c`)) THEN
  SPEC_TAC(`norm(p - c:complex)`,`a1:real`) THEN
  SPEC_TAC(`norm(p:complex)`,`a2:real`) THEN
  SPEC_TAC(`norm(c:complex)`,`a3:real`) THEN
  REPEAT GEN_TAC THEN REAL_ARITH_TAC);;

(* The assumption that every direction at w is a matrix over the infinite    *)
(* adeles (for goals with the variables k and w).                            *)

let A1C_DIR_TAC : tactic =
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`] A1C_DIR_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC;;

let A1C_CURVE_LINE_DERIVATIVE = prove
 (`!(k:A ring) w d q (cv:real->complex^2^2) (dc:complex^2^2) (x:a1c_gi).
        number_field k /\ real_embeddings k = {} /\ w IN infinite_places k /\
        a1c_family k d /\ q IN d /\
        x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
        cv(&0) = ring_matrix_1 complex_ring /\
        (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
               ==> ((\t:real^1. (cv(drop t))$i$j) has_vector_derivative
                    dc$i$j) (at (lift(&0))))
        ==> ((\t:real^1. q(ring_matrix_mul (infinite_adele_ring k)
                            (arch_inf_gl_incl_at k w (cv(drop t))) x))
             has_vector_derivative
             a1c_dd k
              (a1c_dir k w
                (ring_matrix_mul complex_ring dc
                  (ring_matrix_map
                    (\z. z (infinite_place_embedding k w)) x))) q x)
            (at (lift(&0)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP A1C_GI_MATRIX) THEN
  A1C_DIR_TAC THEN
  ABBREV_TAC
   `xw:complex^2^2 =
    ring_matrix_map (\z:(A->complex)->complex.
       z (infinite_place_embedding (k:A ring) w)) (x:a1c_gi)` THEN
  ABBREV_TAC
   `vm:complex^2^2 =
    ring_matrix_mul complex_ring (dc:complex^2^2) xw` THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_PERTURB THEN
  EXISTS_TAC
   `\t:real^1. (q:a1c_gi->complex)
       (a1c_line (k:A ring) x (a1c_dir k w vm) (drop t))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[a1c_dd; GSYM VECTOR_DERIVATIVE_WORKS] THEN
    FIRST_ASSUM(MP_TAC o SPEC `q:a1c_gi->complex` o
      GEN_REWRITE_RULE I [a1c_family]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `a1c_dir (k:A ring) w vm` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  BETA_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `d:(a1c_gi->complex)->bool`;
    `q:a1c_gi->complex`; `x:a1c_gi`] A1C_FAMILY_LIPSCHITZ) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`dl:real`; `bl:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lip"))) THEN
  MP_TAC(SPECL [`bl:real`; `e:real`; `&0`] A1C_ARITH_1) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`cv:real->complex^2^2`; `dc:complex^2^2`; `xw:complex^2^2`]
    A1C_CURVE_ENTRY_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    MP_TAC(SPEC `e / (bl + &1)` th) THEN MP_TAC(SPEC `&1` th)) THEN
  ASM_REWRITE_TAC[REAL_LT_01; REAL_MUL_LID] THEN
  DISCH_THEN(X_CHOOSE_THEN `d0:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "b0"))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "b1"))) THEN
  ABBREV_TAC
   `mm = norm((vm:complex^2^2)$1$1) + norm(vm$1$2) + norm(vm$2$1) +
         norm(vm$2$2) + &1` THEN
  SUBGOAL_THEN
   `&0 < mm /\
    !i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
          ==> norm((vm:complex^2^2)$i$j) + &1 <= mm`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "mm" THEN CONJ_TAC THENL
     [CONV_TAC NORM_ARITH; ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN(DISJ_CASES_THEN SUBST_ALL_TAC)) THEN
    CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  EXISTS_TAC `min (min d0 d1) (dl / mm):real` THEN
  ASM_SIMP_TAC[REAL_LT_MIN; REAL_LT_DIV] THEN
  X_GEN_TAC `t:real^1` THEN STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV o RAND_CONV)
   [A1C_LINE_DIR_SCALE] THEN
  ASM_SIMP_TAC[A1C_INCL_ACT_LINE] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `bl * (e / (bl + &1) * norm(t - lift(&0)))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(SPECL [`bl:real`; `e:real`; `norm(t - lift(&0))`]
      A1C_ARITH_1) THEN
    ASM_SIMP_TAC[NORM_POS_LE]] THEN
  USE_THEN "lip" MATCH_MP_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN
  SUBGOAL_THEN
   `((x:a1c_gi)$i$j) (infinite_place_embedding (k:A ring) w) =
    (xw:complex^2^2)$i$j`
  SUBST1_TAC THENL
   [EXPAND_TAC "xw" THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2];
    ALL_TAC] THEN
  REMOVE_THEN "b0" (MP_TAC o SPECL [`t:real^1`; `i:num`; `j:num`]) THEN
  REMOVE_THEN "b1" (MP_TAC o SPECL [`t:real^1`; `i:num`; `j:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC A1C_ARITH_3 THEN
  MAP_EVERY EXISTS_TAC
   [`norm(t - lift(&0))`; `norm((vm:complex^2^2)$i$j)`] THEN
  ASM_REWRITE_TAC[NORM_POS_LE] THEN CONJ_TAC THENL
   [REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; LIFT_NUM;
                VECTOR_SUB_RZERO; NORM_1];
    MATCH_MP_TAC A1C_ARITH_2 THEN EXISTS_TAC `mm:real` THEN
    ASM_SIMP_TAC[NORM_POS_LE]]);;

(* ========================================================================= *)
(* Small perturbations at the place w of an element of GL2 of the infinite   *)
(* adeles stay in the group.                                                 *)
(* ========================================================================= *)

let A1C_NORM_MUL_LE = prove
 (`!(u:complex) v al be.
        norm u <= al /\ norm v <= be ==> norm(u * v) <= al * be`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[NORM_POS_LE]);;

let A1C_DET_NEAR = prove
 (`!a11 a12 a21 a22:complex.
        ~(a11 * a22 - a12 * a21 = Cx(&0))
        ==> ?r. &0 < r /\
                !h11 h12 h21 h22.
                   norm h11 < r /\ norm h12 < r /\
                   norm h21 < r /\ norm h22 < r
                   ==> ~((a11 + h11) * (a22 + h22) -
                         (a12 + h12) * (a21 + h21) = Cx(&0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC
   `mm = norm(a11:complex) + norm(a12:complex) + norm(a21:complex) +
         norm(a22:complex) + &1` THEN
  ABBREV_TAC `dn = norm(a11 * a22 - a12 * a21:complex)` THEN
  SUBGOAL_THEN `&0 < dn` ASSUME_TAC THENL
   [EXPAND_TAC "dn" THEN ASM_REWRITE_TAC[COMPLEX_NORM_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &4 * mm + &3` ASSUME_TAC THENL
   [EXPAND_TAC "mm" THEN CONV_TAC NORM_ARITH; ALL_TAC] THEN
  EXISTS_TAC `min (&1) (dn / (&4 * mm + &3))` THEN
  ASM_SIMP_TAC[REAL_LT_MIN; REAL_LT_01; REAL_LT_DIV; REAL_LT_RDIV_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `norm(h11 * (a22 + h22)) <= norm(h11:complex) * mm /\
    norm(a11 * h22) <= mm * norm(h22:complex) /\
    norm(h12 * (a21 + h21)) <= norm(h12:complex) * mm /\
    norm(a12 * h21) <= mm * norm(h21:complex)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC A1C_NORM_MUL_LE THEN
    REWRITE_TAC[REAL_LE_REFL] THEN EXPAND_TAC "mm" THEN
    UNDISCH_TAC `norm(h22:complex) < &1` THEN
    UNDISCH_TAC `norm(h21:complex) < &1` THEN CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`h11 * (a22 + h22):complex`; `a11 * h22:complex`;
    `h12 * (a21 + h21):complex`; `a12 * h21:complex`]
   (NORM_ARITH
     `!a b c d:complex.
        norm(a + b - c - d) <= norm a + norm b + norm c + norm d`)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `norm(h11 * (a22 + h22) + a11 * h22 - h12 * (a21 + h21) - a12 * h21)
    < dn`
  MP_TAC THENL
   [MAP_EVERY (fun t -> MP_TAC(ISPEC t NORM_POS_LE))
     [`h11:complex`; `h12:complex`; `h21:complex`; `h22:complex`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXPAND_TAC "dn" THEN
  SUBGOAL_THEN
   `((a11:complex) + h11) * (a22 + h22) - (a12 + h12) * (a21 + h21) =
    (a11 * a22 - a12 * a21) +
    (h11 * (a22 + h22) + a11 * h22 - h12 * (a21 + h21) - a12 * h21)`
  SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  SPEC_TAC(`h11 * (a22 + h22) + a11 * h22 - h12 * (a21 + h21) -
            a12 * h21:complex`,`ee:complex`) THEN
  SPEC_TAC(`a11 * a22 - a12 * a21:complex`,`ax:complex`) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
  CONV_TAC NORM_ARITH);;

(* The perturbed matrices are in the group.                                  *)

let A1C_DIR_OPEN = prove
 (`!(k:A ring) w (x:a1c_gi).
        w IN infinite_places k /\ real_embeddings k = {} /\
        x IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> ?r. &0 < r /\
                !b:complex^2^2.
                   (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                          ==> norm(b$i$j) < r)
                   ==> a1c_line k x (a1c_dir k w b) (&1) IN
                       group_carrier
                        (general_linear_group(infinite_adele_ring k))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP A1C_GI_MATRIX) THEN
  A1C_DIR_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`] A1C_PLACE_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I
   [IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE]) THEN
  ASM_REWRITE_TAC[WCAS_MATRIX_DET] THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
  DISCH_THEN(LABEL_TAC "det") THEN
  USE_THEN "det"
   (MP_TAC o SPEC `infinite_place_embedding (k:A ring) w`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP A1C_DET_NEAR) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `r:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `b:complex^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE] THEN
  ASM_SIMP_TAC[A1C_LINE_MATRIX; WCAS_MATRIX_DET] THEN
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH;
               A1C_LINE_ENTRY; A1C_DIR_ENTRY; COMPLEX_MUL_LID] THEN
  ASM_CASES_TAC `s = infinite_place_embedding (k:A ring) w` THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC
   `s = RESTRICTION (ring_carrier (k:A ring))
          (cnj o infinite_place_embedding k w)`
  THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[A1C_GI_ENTRY_CNJ; ARITH] THEN
    REWRITE_TAC[GSYM CNJ_ADD; GSYM CNJ_MUL; GSYM CNJ_SUB; CNJ_EQ_0] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    ASM_REWRITE_TAC[COMPLEX_ADD_RID] THEN
    USE_THEN "det" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The derivative of a member in a direction at w is additive in the         *)
(* direction (the diagonal of the function of two parameters).               *)
(* ========================================================================= *)

(* Equalities of lines through x in directions at w, entry by entry.         *)

let A1C_LINE_EQ_TAC : tactic =
  GEN_REWRITE_TAC BINOP_CONV [a1c_line] THEN
  REWRITE_TAC[INFINITE_ADELE_MATRIX_EQ_POINTWISE] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `sg:A->complex`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[A1C_LINE_ENTRY; A1C_DIR_ENTRY; LAMBDA_BETA; DIMINDEX_2] THEN
  ASM_CASES_TAC `sg:A->complex = infinite_place_embedding (k:A ring) w` THEN
  ASM_REWRITE_TAC[] THEN TRY COND_CASES_TAC THEN
  REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_CX; CX_ADD] THEN
  CONV_TAC COMPLEX_RING;;

let A1C_LINE_MIX_SHIFT = prove
 (`!(k:A ring) w (x:a1c_gi) (ea:complex^2^2) (eb:complex^2^2) t s h.
        a1c_line k
          (a1c_line k x
            (a1c_dir k w (lambda i j. Cx t * ea$i$j + Cx s * eb$i$j)) (&1))
          (a1c_dir k w eb) h =
        a1c_line k x
          (a1c_dir k w (lambda i j. Cx t * ea$i$j + Cx(s + h) * eb$i$j))
          (&1)`,
  REPEAT GEN_TAC THEN A1C_LINE_EQ_TAC);;

let A1C_LINE_MIX_FST = prove
 (`!(k:A ring) w (x:a1c_gi) (ea:complex^2^2) (eb:complex^2^2) t.
        a1c_line k x
          (a1c_dir k w (lambda i j. Cx t * ea$i$j + Cx(&0) * eb$i$j))
          (&1) =
        a1c_line k x (a1c_dir k w ea) t`,
  REPEAT GEN_TAC THEN A1C_LINE_EQ_TAC);;

let A1C_LINE_MIX_DIAG = prove
 (`!(k:A ring) w (x:a1c_gi) (ea:complex^2^2) (eb:complex^2^2) t.
        a1c_line k x
          (a1c_dir k w (lambda i j. Cx t * ea$i$j + Cx t * eb$i$j))
          (&1) =
        a1c_line k x (a1c_dir k w (lambda i j. ea$i$j + eb$i$j)) t`,
  REPEAT GEN_TAC THEN A1C_LINE_EQ_TAC);;

let A1C_LINE_ZERO = prove
 (`!(k:A ring) w (x:a1c_gi).
        w IN infinite_places k /\ real_embeddings k = {} /\
        ring_matrix (infinite_adele_ring k) x
        ==> a1c_line k x (a1c_dir k w (lambda i j. Cx(&0))) (&1) = x`,
  REPEAT STRIP_TAC THEN A1C_DIR_TAC THEN
  MATCH_MP_TAC INFINITE_ADELE_MATRIX_EQ THEN EXISTS_TAC `k:A ring` THEN
  ASM_SIMP_TAC[A1C_LINE_MATRIX] THEN
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [A1C_MAT2_EQ] THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH;
               A1C_LINE_ENTRY; A1C_DIR_ENTRY; LAMBDA_BETA] THEN
  REPEAT COND_CASES_TAC THEN REWRITE_TAC[CNJ_CX] THEN
  CONV_TAC COMPLEX_RING);;

(* The entries of t ea + s eb are small for small t and s.                   *)

let A1C_MIX_SMALL = prove
 (`!(ea:complex^2^2) (eb:complex^2^2) tol.
        &0 < tol
        ==> ?rho. &0 < rho /\
                  !(t:real^1) (s:real^1) i j.
                     norm t < rho /\ norm s < rho /\
                     1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                     ==> norm(Cx(drop t) * ea$i$j + Cx(drop s) * eb$i$j)
                         < tol`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `mm = norm((ea:complex^2^2)$1$1) + norm(ea$1$2) + norm(ea$2$1) +
         norm(ea$2$2) + norm((eb:complex^2^2)$1$1) + norm(eb$1$2) +
         norm(eb$2$1) + norm(eb$2$2) + &1` THEN
  SUBGOAL_THEN
   `&0 < mm /\
    !i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
          ==> norm((ea:complex^2^2)$i$j) <= mm /\
              norm((eb:complex^2^2)$i$j) <= mm`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "mm" THEN CONJ_TAC THENL
     [ALL_TAC;
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN(DISJ_CASES_THEN SUBST_ALL_TAC))] THEN
    MAP_EVERY (fun t -> MP_TAC(ISPEC t NORM_POS_LE))
     [`(ea:complex^2^2)$1$1`; `(ea:complex^2^2)$1$2`;
      `(ea:complex^2^2)$2$1`; `(ea:complex^2^2)$2$2`;
      `(eb:complex^2^2)$1$1`; `(eb:complex^2^2)$1$2`;
      `(eb:complex^2^2)$2$1`; `(eb:complex^2^2)$2$2`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `(tol / &2) / mm` THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_HALF] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH
   `!x p q e. x <= p + q /\ p < e / &2 /\ q < e / &2 ==> x < e`) THEN
  MAP_EVERY EXISTS_TAC
   [`norm(t:real^1) * norm((ea:complex^2^2)$i$j)`;
    `norm(s:real^1) * norm((eb:complex^2^2)$i$j)`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[NORM_1] THEN
    MP_TAC(ISPECL
     [`Cx(drop t) * (ea:complex^2^2)$i$j`;
      `Cx(drop s) * (eb:complex^2^2)$i$j`] NORM_TRIANGLE) THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX];
    MATCH_MP_TAC A1C_ARITH_2 THEN EXISTS_TAC `mm:real` THEN
    ASM_SIMP_TAC[NORM_POS_LE];
    MATCH_MP_TAC A1C_ARITH_2 THEN EXISTS_TAC `mm:real` THEN
    ASM_SIMP_TAC[NORM_POS_LE]]);;

let A1C_DIR_ADD = prove
 (`!(k:A ring) w d q (x:a1c_gi) (ea:complex^2^2) (eb:complex^2^2).
        number_field k /\ real_embeddings k = {} /\ w IN infinite_places k /\
        a1c_family k d /\ q IN d /\
        x IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> a1c_dd k (a1c_dir k w (lambda i j. ea$i$j + eb$i$j)) q x =
            a1c_dd k (a1c_dir k w ea) q x + a1c_dd k (a1c_dir k w eb) q x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP A1C_GI_MATRIX) THEN A1C_DIR_TAC THEN
  SUBGOAL_THEN
   `!u (y:a1c_gi).
        (!i j. u$i$j IN ring_carrier(infinite_adele_ring (k:A ring))) /\
        y IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> ((\t:real^1. (q:a1c_gi->complex) (a1c_line k y u (drop t)))
             has_vector_derivative a1c_dd k u q y) (at (lift(&0))) /\
            a1c_dd k u q IN d`
  (LABEL_TAC "fam") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `q:a1c_gi->complex` o
      GEN_REWRITE_RULE I [a1c_family]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `u:a1c_gi` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[a1c_dd; GSYM VECTOR_DERIVATIVE_WORKS] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `dq = a1c_dd (k:A ring) (a1c_dir k w eb) q` THEN
  SUBGOAL_THEN `(dq:a1c_gi->complex) IN d` ASSUME_TAC THENL
   [EXPAND_TAC "dq" THEN
    USE_THEN "fam" (MP_TAC o SPECL
     [`a1c_dir (k:A ring) w eb`; `x:a1c_gi`]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `x:a1c_gi`] A1C_DIR_OPEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "open"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `d:(a1c_gi->complex)->bool`;
    `dq:a1c_gi->complex`; `x:a1c_gi`] A1C_FAMILY_LIPSCHITZ) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`dl:real`; `bl:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lip"))) THEN
  MP_TAC(ISPECL [`ea:complex^2^2`; `eb:complex^2^2`; `r:real`]
    A1C_MIX_SMALL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sm1"))) THEN
  SUBGOAL_THEN
   `!(t:real^1) (s:real^1).
        norm t < d1 /\ norm s < d1
        ==> a1c_line (k:A ring) x
             (a1c_dir k w
               (lambda i j. Cx(drop t) * (ea:complex^2^2)$i$j +
                            Cx(drop s) * (eb:complex^2^2)$i$j)) (&1) IN
            group_carrier(general_linear_group(infinite_adele_ring k))`
  (LABEL_TAC "mem") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "open" MATCH_MP_TAC THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN
    USE_THEN "sm1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\(t:real^1) (s:real^1).
        (q:a1c_gi->complex)
        (a1c_line (k:A ring) x
          (a1c_dir k w
            (lambda i j. Cx(drop t) * (ea:complex^2^2)$i$j +
                         Cx(drop s) * (eb:complex^2^2)$i$j)) (&1))`;
    `\(t:real^1) (s:real^1).
        (dq:a1c_gi->complex)
        (a1c_line (k:A ring) x
          (a1c_dir k w
            (lambda i j. Cx(drop t) * (ea:complex^2^2)$i$j +
                         Cx(drop s) * (eb:complex^2^2)$i$j)) (&1))`;
    `a1c_dd (k:A ring) (a1c_dir k w ea) q x`;
    `(dq:a1c_gi->complex) x`; `d1:real`]
   HAS_VECTOR_DERIVATIVE_DIAGONAL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[A1C_LINE_MIX_DIAG; GSYM LIFT_NUM] THEN
    DISCH_THEN(MP_TAC o MATCH_MP VECTOR_DERIVATIVE_AT) THEN
    GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o RATOR_CONV) [a1c_dd] THEN
    REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[DROP_VEC; LIFT_DROP; A1C_LINE_MIX_FST; GSYM LIFT_NUM] THEN
    REWRITE_TAC[LIFT_DROP; A1C_LINE_MIX_FST] THEN
    USE_THEN "fam" (MP_TAC o SPECL
     [`a1c_dir (k:A ring) w ea`; `x:a1c_gi`]) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`t:real^1`; `s:real^1`] THEN STRIP_TAC THEN
    USE_THEN "mem" (MP_TAC o SPECL [`t:real^1`; `s:real^1`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`\h:real^1.
          (q:a1c_gi->complex)
          (a1c_line (k:A ring) x
            (a1c_dir k w
              (lambda i j. Cx(drop t) * (ea:complex^2^2)$i$j +
                           Cx(drop s + drop h) * (eb:complex^2^2)$i$j))
            (&1))`;
      `(dq:a1c_gi->complex)
        (a1c_line (k:A ring) x
          (a1c_dir k w
            (lambda i j. Cx(drop t) * (ea:complex^2^2)$i$j +
                         Cx(drop s) * (eb:complex^2^2)$i$j)) (&1))`;
      `s:real^1`; `s:real^1`] HAS_VECTOR_DERIVATIVE_AT_SHIFT) THEN
    REWRITE_TAC[VECTOR_SUB_REFL; DROP_SUB;
                REAL_ARITH `a + (b - a):real = b`] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[GSYM LIFT_NUM; GSYM A1C_LINE_MIX_SHIFT] THEN
    EXPAND_TAC "dq" THEN
    USE_THEN "fam" (MP_TAC o SPECL
     [`a1c_dir (k:A ring) w eb`;
      `a1c_line (k:A ring) x
        (a1c_dir k w
          (lambda i j. Cx(drop t) * (ea:complex^2^2)$i$j +
                       Cx(drop s) * (eb:complex^2^2)$i$j)) (&1)`]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`bl:real`; `e / &2`; `&1`] A1C_ARITH_1) THEN
  ASM_REWRITE_TAC[REAL_HALF; REAL_POS; REAL_MUL_RID] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ea:complex^2^2`; `eb:complex^2^2`;
                 `min dl ((e / &2) / (bl + &1))`] A1C_MIX_SMALL) THEN
  ASM_REWRITE_TAC[REAL_LT_MIN] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `rho:real` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`t:real^1`; `s:real^1`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(dq:a1c_gi->complex) x =
    dq(a1c_line (k:A ring) x (a1c_dir k w (lambda i j. Cx(&0))) (&1))`
  SUBST1_TAC THENL
   [AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC A1C_LINE_ZERO THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC `bl * (e / &2) / (bl + &1)` THEN CONJ_TAC THENL
   [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  USE_THEN "lip" MATCH_MP_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; COMPLEX_SUB_RZERO;
               COMPLEX_NORM_0] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`t:real^1`; `s:real^1`; `i:num`; `j:num`]) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Homogeneity, real linearity of the derivative in the direction at w,      *)
(* and the derivative of a member along a curve of the left action.          *)
(* ========================================================================= *)

let A1C_DIR_SCALE = prove
 (`!(k:A ring) w d q (x:a1c_gi) (e:complex^2^2) r.
        number_field k /\ real_embeddings k = {} /\ w IN infinite_places k /\
        a1c_family k d /\ q IN d /\
        x IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> a1c_dd k (a1c_dir k w (lambda i j. Cx r * e$i$j)) q x =
            Cx r * a1c_dd k (a1c_dir k w e) q x`,
  REPEAT STRIP_TAC THEN A1C_DIR_TAC THEN
  SUBGOAL_THEN
   `!t. a1c_line (k:A ring) x
          (a1c_dir k w (lambda i j. Cx r * (e:complex^2^2)$i$j)) t =
        a1c_line k x (a1c_dir k w e) (r * t)`
  ASSUME_TAC THENL
   [GEN_TAC THEN GEN_REWRITE_TAC BINOP_CONV [a1c_line] THEN
    REWRITE_TAC[INFINITE_ADELE_MATRIX_EQ_POINTWISE] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `sg:A->complex`] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[A1C_DIR_ENTRY; LAMBDA_BETA; DIMINDEX_2] THEN
    ASM_CASES_TAC
     `sg:A->complex = infinite_place_embedding (k:A ring) w` THEN
    ASM_REWRITE_TAC[] THEN TRY COND_CASES_TAC THEN
    REWRITE_TAC[CNJ_MUL; CNJ_CX; CX_MUL] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[a1c_dd] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC VECTOR_DERIVATIVE_AT THEN
  MP_TAC(ISPECL
   [`\t:real^1. r % t`;
    `\t:real^1. (q:a1c_gi->complex)
        (a1c_line (k:A ring) x (a1c_dir k w e) (drop t))`;
    `r % vec 1:real^1`;
    `vector_derivative
      (\t:real^1. (q:a1c_gi->complex)
          (a1c_line (k:A ring) x (a1c_dir k w e) (drop t)))
      (at (lift(&0)))`;
    `lift(&0)`] VECTOR_DIFF_CHAIN_AT) THEN
  REWRITE_TAC[o_DEF; GSYM LIFT_CMUL; REAL_MUL_RZERO; DROP_CMUL; DROP_VEC;
              REAL_MUL_RID; COMPLEX_CMUL] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_CMUL THEN
    REWRITE_TAC[HAS_VECTOR_DERIVATIVE_ID];
    REWRITE_TAC[GSYM VECTOR_DERIVATIVE_WORKS] THEN
    FIRST_ASSUM(MP_TAC o SPEC `q:a1c_gi->complex` o
      GEN_REWRITE_RULE I [a1c_family]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `a1c_dir (k:A ring) w e` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]]);;

let A1C_RE_IM = prove
 (`!z. Cx(&1 / &2) * (z + cnj z) = Cx(Re z) /\
       --(ii * Cx(&1 / &2)) * (z - cnj z) = Cx(Im z)`,
  GEN_TAC THEN REWRITE_TAC[COMPLEX_EQ] THEN
  REWRITE_TAC[complex_mul; complex_add; complex_sub; complex_neg; cnj; ii;
              CX_DEF; RE; IM] THEN
  REAL_ARITH_TAC);;

let a1c_nest =
  let sc = `(lambda i j. Cx (rc:real) * (bm:complex^2^2)$i$j):complex^2^2`
  and ad = `(lambda i j. (xm:complex^2^2)$i$j +
                         (ym:complex^2^2)$i$j):complex^2^2` in
  let scale r b = subst [r,`rc:real`; b,`bm:complex^2^2`] sc
  and add x y = subst [x,`xm:complex^2^2`; y,`ym:complex^2^2`] ad in
  let cs = [`Re((e:complex^2^2)$1$1)`; `Im((e:complex^2^2)$1$1)`;
            `Re((e:complex^2^2)$1$2)`; `Im((e:complex^2^2)$1$2)`;
            `Re((e:complex^2^2)$2$1)`; `Im((e:complex^2^2)$2$1)`;
            `Re((e:complex^2^2)$2$2)`; `Im((e:complex^2^2)$2$2)`] in
  let ts = map2 scale cs a1c_basis in
  itlist (fun t acc -> add acc t) (rev(tl ts)) (hd ts);;

let A1C_DIR_LINEAR = prove
 (`!(k:A ring) w d q (x:a1c_gi).
        number_field k /\ real_embeddings k = {} /\ w IN infinite_places k /\
        a1c_family k d /\ q IN d /\
        x IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> !e:complex^2^2.
               a1c_dd k (a1c_dir k w e) q x =
               a1c_comb e (\b. a1c_dd k (a1c_dir k w b) q x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `d:(a1c_gi->complex)->bool`;
    `q:a1c_gi->complex`; `x:a1c_gi`] A1C_DIR_ADD) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `d:(a1c_gi->complex)->bool`;
    `q:a1c_gi->complex`; `x:a1c_gi`] A1C_DIR_SCALE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN (mk_eq(`e:complex^2^2`,a1c_nest))
   (fun th -> GEN_REWRITE_TAC
     (LAND_CONV o RATOR_CONV o RATOR_CONV o RAND_CONV o RAND_CONV) [th])
  THENL
   [GEN_REWRITE_TAC I [A1C_MAT2_EQ] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; RING_MAT2_COMPONENT] THEN
    MAP_EVERY (fun t -> MP_TAC(SPEC t COMPLEX_EXPAND))
     [`(e:complex^2^2)$1$1`; `(e:complex^2^2)$1$2`;
      `(e:complex^2^2)$2$1`; `(e:complex^2^2)$2$2`] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[a1c_comb] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC; A1C_RE_IM] THEN
  CONV_TAC COMPLEX_RING);;

(* The derivative of a member of a class along a curve of the left action at *)
(* w through the unit matrix with the velocity dc.                           *)

let A1C_FAMILY_CURVE_DERIVATIVE = prove
 (`!(k:A ring) w d q (cv:real->complex^2^2) dc (x:a1c_gi).
        number_field k /\ real_embeddings k = {} /\ w IN infinite_places k /\
        a1c_family k d /\ q IN d /\
        x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
        cv(&0) = ring_matrix_1 complex_ring /\
        (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
               ==> ((\t:real^1. (cv(drop t))$i$j) has_vector_derivative
                    dc$i$j) (at (lift(&0))))
        ==> ((\t:real^1. q(ring_matrix_mul (infinite_adele_ring k)
                            (arch_inf_gl_incl_at k w (cv(drop t))) x))
             has_vector_derivative a1c_ld k w dc q x) (at (lift(&0)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[a1c_ld] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `d:(a1c_gi->complex)->bool`;
    `q:a1c_gi->complex`; `x:a1c_gi`] A1C_DIR_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  MATCH_MP_TAC A1C_CURVE_LINE_DERIVATIVE THEN
  EXISTS_TAC `d:(a1c_gi->complex)->bool` THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The second level: the derivative of a1c_ld k w a q along a curve of the   *)
(* left action is a1c_ld2 (from A1C_FAMILY_CURVE_DERIVATIVE for the          *)
(* derivatives of q in the eight directions, and the product rule).          *)
(* ========================================================================= *)

let A1C_LD_CURVE_DERIVATIVE = prove
 (`!(k:A ring) w d q (a:complex^2^2) (cv:real->complex^2^2) dc x.
        number_field k /\ real_embeddings k = {} /\ w IN infinite_places k /\
        a1c_family k d /\ q IN d /\
        x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
        cv(&0) = ring_matrix_1 complex_ring /\
        (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
               ==> ((\t:real^1. (cv(drop t))$i$j) has_vector_derivative
                    dc$i$j) (at (lift(&0))))
        ==> ((\t:real^1. a1c_ld k w a q
                           (ring_matrix_mul (infinite_adele_ring k)
                              (arch_inf_gl_incl_at k w (cv(drop t))) x))
             has_vector_derivative a1c_ld2 k w a dc q x) (at (lift(&0)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP A1C_GI_MATRIX) THEN
  SUBGOAL_THEN
   `!t:real^1.
        a1c_ld (k:A ring) w a q
          (ring_matrix_mul (infinite_adele_ring k)
             (arch_inf_gl_incl_at k w (cv(drop t))) x) =
        a1c_comb
         (ring_matrix_mul complex_ring a
           (ring_matrix_mul complex_ring (cv(drop t))
             (ring_matrix_map (\z:(A->complex)->complex.
                 z (infinite_place_embedding k w)) x)))
         (\e. a1c_dd k (a1c_dir k w e) q
                (ring_matrix_mul (infinite_adele_ring k)
                   (arch_inf_gl_incl_at k w (cv(drop t))) x))`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN REWRITE_TAC[a1c_ld] THEN ASM_SIMP_TAC[A1C_INCL_ACT_EVAL];
    ALL_TAC] THEN
  REWRITE_TAC[a1c_ld2] THEN
  ABBREV_TAC
   `xw:complex^2^2 =
    ring_matrix_map (\z:(A->complex)->complex.
       z (infinite_place_embedding (k:A ring) w)) (x:a1c_gi)` THEN
  MP_TAC(ISPECL
   [`\t:real^1. ring_matrix_mul complex_ring (a:complex^2^2)
        (ring_matrix_mul complex_ring ((cv:real->complex^2^2)(drop t))
           (xw:complex^2^2))`;
    `ring_matrix_mul complex_ring (a:complex^2^2)
        (ring_matrix_mul complex_ring (dc:complex^2^2) (xw:complex^2^2))`;
    `\(t:real^1) (e:complex^2^2).
        a1c_dd (k:A ring) (a1c_dir k w e) q
          (ring_matrix_mul (infinite_adele_ring k)
             (arch_inf_gl_incl_at k w ((cv:real->complex^2^2)(drop t))) x)`;
    `\e:complex^2^2.
        a1c_ld (k:A ring) w dc (a1c_dd k (a1c_dir k w e) q) (x:a1c_gi)`;
    `lift(&0)`] A1C_COMB_VD) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`\t:real^1. (cv:real->complex^2^2)(drop t)`; `dc:complex^2^2`;
        `a:complex^2^2`; `xw:complex^2^2`; `lift(&0)`]
       A1C_MUL3_ENTRY_VD) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `b:complex^2^2` THEN
      MATCH_MP_TAC A1C_FAMILY_CURVE_DERIVATIVE THEN
      EXISTS_TAC `d:(a1c_gi->complex)->bool` THEN
      ASM_SIMP_TAC[A1C_FAMILY_DD]];
    ASM_SIMP_TAC[LIFT_DROP; A1C_MATRIX_MUL_LID; A1C_INCL_ONE;
                 RING_MATRIX_MUL_LID]]);;

(* ========================================================================= *)
(* The derivatives of a member along the reversed one-parameter groups (the  *)
(* operator ld of arch_left_casimir), and the transposition lemmas for GL2   *)
(* of the infinite adeles.                                                   *)
(* ========================================================================= *)

let A1C_FLOW_LD = prove
 (`!(k:A ring) w d q (m:real->complex^2^2) a x.
        number_field k /\ real_embeddings k = {} /\ w IN infinite_places k /\
        a1c_family k d /\ q IN d /\ a1c_flow m a /\
        x IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> ((\t:real^1. q(ring_matrix_mul (infinite_adele_ring k)
                            (arch_inf_gl_incl_at k w (m(--drop t))) x))
             has_vector_derivative
             a1c_ld k w (ring_mat2 (--(a$1$1)) (--(a$1$2))
                                   (--(a$2$1)) (--(a$2$2))) q x)
            (at (lift(&0)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `d:(a1c_gi->complex)->bool`;
    `q:a1c_gi->complex`; `\t:real. (m:real->complex^2^2)(--t)`;
    `ring_mat2 (--((a:complex^2^2)$1$1)) (--(a$1$2))
               (--(a$2$1)) (--(a$2$2))`;
    `x:a1c_gi`] A1C_FAMILY_CURVE_DERIVATIVE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP A1C_FLOW_NEG) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN(DISJ_CASES_THEN SUBST_ALL_TAC)) THEN
  REWRITE_TAC[RING_MAT2_COMPONENT] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC);;

let A1C_FLOW_LD2 = prove
 (`!(k:A ring) w d q (b:complex^2^2) (m:real->complex^2^2) a x.
        number_field k /\ real_embeddings k = {} /\ w IN infinite_places k /\
        a1c_family k d /\ q IN d /\ a1c_flow m a /\
        x IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> ((\t:real^1. a1c_ld k w b q
                           (ring_matrix_mul (infinite_adele_ring k)
                              (arch_inf_gl_incl_at k w (m(--drop t))) x))
             has_vector_derivative
             a1c_ld2 k w b (ring_mat2 (--(a$1$1)) (--(a$1$2))
                                      (--(a$2$1)) (--(a$2$2))) q x)
            (at (lift(&0)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `d:(a1c_gi->complex)->bool`;
    `q:a1c_gi->complex`; `b:complex^2^2`;
    `\t:real. (m:real->complex^2^2)(--t)`;
    `ring_mat2 (--((a:complex^2^2)$1$1)) (--(a$1$2))
               (--(a$2$1)) (--(a$2$2))`;
    `x:a1c_gi`] A1C_LD_CURVE_DERIVATIVE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP A1C_FLOW_NEG) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN(DISJ_CASES_THEN SUBST_ALL_TAC)) THEN
  REWRITE_TAC[RING_MAT2_COMPONENT] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC);;

(* First order: the integral of ef against the left derivative of fa along   *)
(* the group m is the integral of the derivative ef1 of ef along m against   *)
(* fa.                                                                       *)

let A1C_TRANSPOSE_1 = prove
 (`!(k:A ring) w d fa c (m:real->complex^2^2) a
    (ef:a1c_gi->complex) (ef1:a1c_gi->complex).
        number_field k /\ real_embeddings k = {} /\ w IN infinite_places k /\
        a1c_family k d /\ fa IN d /\
        compact_in
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k)) c /\
        (!x. x IN group_carrier
               (general_linear_group(infinite_adele_ring k)) /\
             ~(x IN c)
             ==> fa x = Cx(&0)) /\
        a1c_flow m a /\
        continuous_map
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k),euclidean) ef /\
        continuous_map
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k),euclidean) ef1 /\
        (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
             ==> ((\t:real^1. ef(ring_matrix_mul (infinite_adele_ring k)
                                  (arch_inf_gl_incl_at k w (m(drop t))) x))
                  has_vector_derivative ef1 x) (at (lift(&0))))
        ==> measure_integral (arch_haar_gl2 k)
              (\x. ef x *
                   a1c_ld k w (ring_mat2 (--(a$1$1)) (--(a$1$2))
                                         (--(a$2$1)) (--(a$2$2))) fa x) =
            measure_integral (arch_haar_gl2 k) (\x. ef1 x * fa x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `m:real->complex^2^2`;
                 `a:complex^2^2`] A1C_FLOW_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP A1C_ARCH_HAAR_GL2) THEN
  ABBREV_TAC
   `na:complex^2^2 =
    ring_mat2 (--((a:complex^2^2)$1$1)) (--(a$1$2))
              (--(a$2$1)) (--(a$2$2))` THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `d:(a1c_gi->complex)->bool`;
                 `fa:a1c_gi->complex`; `na:complex^2^2`]
     A1C_LD_CONTINUOUS) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `d:(a1c_gi->complex)->bool`;
                 `fa:a1c_gi->complex`; `na:complex^2^2`]
     A1C_FAMILY_DD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> ((\t:real^1. fa(ring_matrix_mul (infinite_adele_ring (k:A ring))
                             (arch_inf_gl_incl_at k w
                                ((m:real->complex^2^2)(--drop t))) x))
             has_vector_derivative a1c_ld k w na fa x) (at (lift(&0)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "na" THEN
    MATCH_MP_TAC A1C_FLOW_LD THEN
    EXISTS_TAC `d:(a1c_gi->complex)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group(infinite_adele_ring (k:A ring)):(a1c_gi)group`;
    `general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k):(a1c_gi)topology`;
    `arch_haar_gl2 (k:A ring)`;
    `\t:real. arch_inf_gl_incl_at (k:A ring) w ((m:real->complex^2^2) t)`;
    `fa:a1c_gi->complex`;
    `a1c_ld (k:A ring) w na fa`;
    `c:a1c_gi->bool`; `ef:a1c_gi->complex`; `ef1:a1c_gi->complex`]
   HAAR_INTEGRAL_FLOW_TRANSPOSE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_REWRITE_TAC[A1C_GL_OPS]);;

(* Second order: both derivatives of fa (first along my, then along mx) are  *)
(* moved to ef: ef1 a x is the derivative at 0 in the second parameter of    *)
(* ef((mx a)(my t) x), ef2 a x the derivative of ef1 at a.                   *)

let A1C_TRANSPOSE_2 = prove
 (`!(k:A ring) w d fa c (mx:real->complex^2^2) ax (my:real->complex^2^2) ay
    (ef:a1c_gi->complex) (ef1:real->a1c_gi->complex)
    (ef2:real->a1c_gi->complex) b.
        number_field k /\ real_embeddings k = {} /\ w IN infinite_places k /\
        a1c_family k d /\ fa IN d /\
        compact_in
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k)) c /\
        (!x. x IN group_carrier
               (general_linear_group(infinite_adele_ring k)) /\
             ~(x IN c)
             ==> fa x = Cx(&0)) /\
        a1c_flow mx ax /\ a1c_flow my ay /\
        continuous_map
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k),euclidean) ef /\
        (!a. continuous_map
              (general_linear_topology (infinite_adele_ring k)
                 (infinite_adele_topology k),euclidean) (ef1 a)) /\
        (!a x. x IN group_carrier
                 (general_linear_group(infinite_adele_ring k))
               ==> ((\t:real^1.
                       ef(ring_matrix_mul (infinite_adele_ring k)
                           (arch_inf_gl_incl_at k w
                              (ring_matrix_mul complex_ring
                                 (mx a) (my(drop t)))) x))
                    has_vector_derivative ef1 a x) (at (lift(&0)))) /\
        (!a x. x IN group_carrier
                 (general_linear_group(infinite_adele_ring k))
               ==> ((\t:real^1. ef1 (drop t) x) has_vector_derivative
                    ef2 a x) (at (lift a))) /\
        continuous_map
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k),euclidean) (ef2 (&0)) /\
        (!a x. abs a < &1 /\ x IN c ==> norm(ef2 a x) <= b)
        ==> measure_integral (arch_haar_gl2 k)
              (\x. ef x *
                   a1c_ld2 k w
                    (ring_mat2 (--(ay$1$1)) (--(ay$1$2))
                               (--(ay$2$1)) (--(ay$2$2)))
                    (ring_mat2 (--(ax$1$1)) (--(ax$1$2))
                               (--(ax$2$1)) (--(ax$2$2))) fa x) =
            measure_integral (arch_haar_gl2 k) (\x. ef2 (&0) x * fa x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `mx:real->complex^2^2`;
                 `ax:complex^2^2`] A1C_FLOW_GROUP) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `my:real->complex^2^2`;
                 `ay:complex^2^2`] A1C_FLOW_GROUP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP A1C_ARCH_HAAR_GL2) THEN
  ABBREV_TAC
   `nx:complex^2^2 =
    ring_mat2 (--((ax:complex^2^2)$1$1)) (--(ax$1$2))
              (--(ax$2$1)) (--(ax$2$2))` THEN
  ABBREV_TAC
   `ny:complex^2^2 =
    ring_mat2 (--((ay:complex^2^2)$1$1)) (--(ay$1$2))
              (--(ay$2$1)) (--(ay$2$2))` THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `d:(a1c_gi->complex)->bool`;
                 `fa:a1c_gi->complex`; `ny:complex^2^2`; `nx:complex^2^2`]
     A1C_LD2_CONTINUOUS) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `d:(a1c_gi->complex)->bool`;
                 `fa:a1c_gi->complex`; `ny:complex^2^2`]
     A1C_LD_CONTINUOUS) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `d:(a1c_gi->complex)->bool`;
                 `fa:a1c_gi->complex`; `ny:complex^2^2`]
     A1C_FAMILY_DD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
         ==> ((\t:real^1.
                 fa(ring_matrix_mul (infinite_adele_ring (k:A ring))
                     (arch_inf_gl_incl_at k w
                        ((my:real->complex^2^2)(--drop t))) x))
              has_vector_derivative a1c_ld k w ny fa x) (at (lift(&0)))) /\
    (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
         ==> ((\t:real^1.
                 a1c_ld k w ny fa
                    (ring_matrix_mul (infinite_adele_ring (k:A ring))
                       (arch_inf_gl_incl_at k w
                          ((mx:real->complex^2^2)(--drop t))) x))
              has_vector_derivative a1c_ld2 k w ny nx fa x)
             (at (lift(&0))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [EXPAND_TAC "ny" THEN MATCH_MP_TAC A1C_FLOW_LD;
      EXPAND_TAC "nx" THEN MATCH_MP_TAC A1C_FLOW_LD2] THEN
    EXISTS_TAC `d:(a1c_gi->complex)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group(infinite_adele_ring (k:A ring)):(a1c_gi)group`;
    `general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k):(a1c_gi)topology`;
    `arch_haar_gl2 (k:A ring)`;
    `\t:real. arch_inf_gl_incl_at (k:A ring) w ((mx:real->complex^2^2) t)`;
    `\t:real. arch_inf_gl_incl_at (k:A ring) w ((my:real->complex^2^2) t)`;
    `fa:a1c_gi->complex`;
    `a1c_ld (k:A ring) w ny fa`;
    `a1c_ld2 (k:A ring) w ny nx fa`;
    `c:a1c_gi->bool`; `ef:a1c_gi->complex`; `ef1:real->a1c_gi->complex`;
    `ef2:real->a1c_gi->complex`; `b:real`]
   HAAR_INTEGRAL_FLOW_TRANSPOSE_2) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_REWRITE_TAC[A1C_GL_OPS] THEN
  ASM_SIMP_TAC[A1C_INCL_MUL]);;

(* ========================================================================= *)
(* Linearity of the integrals of products against the Haar measure of GL2    *)
(* of the infinite adeles: a1c_cs k c q says that q is continuous and        *)
(* vanishes off c (a ninth auxiliary notion).                                *)
(* ========================================================================= *)

let a1c_cs = new_definition
 `a1c_cs (k:A ring) (c:a1c_gi->bool) (q:a1c_gi->complex) <=>
    continuous_map
     (general_linear_topology (infinite_adele_ring k)
        (infinite_adele_topology k),euclidean) q /\
    !x. x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
        ~(x IN c)
        ==> q x = Cx(&0)`;;

let A1C_CS_CLAUSES = prove
 (`!(k:A ring) c q1 q2 a.
        (a1c_cs k c q1 /\ a1c_cs k c q2 ==> a1c_cs k c (\x. q1 x + q2 x)) /\
        (a1c_cs k c q1 /\ a1c_cs k c q2 ==> a1c_cs k c (\x. q1 x - q2 x)) /\
        (a1c_cs k c q1 ==> a1c_cs k c (\x. --(q1 x))) /\
        (a1c_cs k c q1 ==> a1c_cs k c (\x. a * q1 x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[a1c_cs] THEN
  REPEAT CONJ_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_VECTOR_ADD; CONTINUOUS_MAP_VECTOR_SUB;
               CONTINUOUS_MAP_COMPLEX_NEG_EUCLIDEAN;
               CONTINUOUS_MAP_COMPLEX_LMUL; COMPLEX_ADD_LID;
               COMPLEX_SUB_REFL; COMPLEX_NEG_0; COMPLEX_MUL_RZERO]);;

let A1C_CS_INT = prove
 (`!(k:A ring) c ef q.
        number_field k /\
        compact_in
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k)) c /\
        continuous_map
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k),euclidean) ef /\
        a1c_cs k c q
        ==> measure_integrable (arch_haar_gl2 k) (\x. ef x * q x) /\
            measure_integrable (arch_haar_gl2 k) (\x. q x * ef x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[a1c_cs] THEN STRIP_TAC THEN CONJ_TAC THEN
  MATCH_MP_TAC HAAR_MEASURE_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT THEN
  MAP_EVERY EXISTS_TAC
   [`general_linear_group(infinite_adele_ring (k:A ring)):(a1c_gi)group`;
    `general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k):(a1c_gi)topology`;
    `c:a1c_gi->bool`] THEN
  ASM_SIMP_TAC[A1C_ARCH_HAAR_GL2; CONTINUOUS_MAP_COMPLEX_MUL;
               TOPSPACE_GENERAL_LINEAR_TOPOLOGY; COMPLEX_MUL_RZERO;
               COMPLEX_MUL_LZERO]);;

(* The integral of ef * q is linear in q (q continuous, zero off c) and in   *)
(* ef (continuous).                                                          *)

let A1C_INT_CLAUSES = prove
 (`!(k:A ring) c ef.
        number_field k /\
        compact_in
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k)) c /\
        continuous_map
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k),euclidean) ef
        ==> (!q1 q2. a1c_cs k c q1 /\ a1c_cs k c q2
                     ==> measure_integral (arch_haar_gl2 k)
                           (\x. ef x * (q1 x + q2 x)) =
                         measure_integral (arch_haar_gl2 k)
                           (\x. ef x * q1 x) +
                         measure_integral (arch_haar_gl2 k)
                           (\x. ef x * q2 x)) /\
            (!q1 q2. a1c_cs k c q1 /\ a1c_cs k c q2
                     ==> measure_integral (arch_haar_gl2 k)
                           (\x. ef x * (q1 x - q2 x)) =
                         measure_integral (arch_haar_gl2 k)
                           (\x. ef x * q1 x) -
                         measure_integral (arch_haar_gl2 k)
                           (\x. ef x * q2 x)) /\
            (!q1. a1c_cs k c q1
                  ==> measure_integral (arch_haar_gl2 k)
                        (\x. ef x * --(q1 x)) =
                      --(measure_integral (arch_haar_gl2 k)
                           (\x. ef x * q1 x))) /\
            (!q1 a. a1c_cs k c q1
                    ==> measure_integral (arch_haar_gl2 k)
                          (\x. ef x * (a * q1 x)) =
                        a * measure_integral (arch_haar_gl2 k)
                              (\x. ef x * q1 x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!q. a1c_cs (k:A ring) c q
        ==> measure_integrable (arch_haar_gl2 k)
              (\x. (ef:a1c_gi->complex) x * q x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `c:a1c_gi->bool`; `ef:a1c_gi->complex`;
                   `q:a1c_gi->complex`] A1C_CS_INT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [REWRITE_TAC[COMPLEX_ADD_LDISTRIB] THEN
    MP_TAC(ISPECL
     [`arch_haar_gl2 (k:A ring)`;
      `\x:a1c_gi. (ef:a1c_gi->complex) x * q1 x`;
      `\x:a1c_gi. (ef:a1c_gi->complex) x * q2 x`] MEASURE_INTEGRAL_ADD) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[COMPLEX_SUB_LDISTRIB] THEN
    MP_TAC(ISPECL
     [`arch_haar_gl2 (k:A ring)`;
      `\x:a1c_gi. (ef:a1c_gi->complex) x * q1 x`;
      `\x:a1c_gi. (ef:a1c_gi->complex) x * q2 x`] MEASURE_INTEGRAL_SUB) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[COMPLEX_MUL_RNEG] THEN
    MP_TAC(ISPECL
     [`arch_haar_gl2 (k:A ring)`;
      `\x:a1c_gi. (ef:a1c_gi->complex) x * q1 x`] MEASURE_INTEGRAL_NEG) THEN
    ASM_SIMP_TAC[];
    ONCE_REWRITE_TAC[COMPLEX_RING `e * a * q = a * e * q:complex`] THEN
    MP_TAC(ISPECL
     [`arch_haar_gl2 (k:A ring)`;
      `\x:a1c_gi. (ef:a1c_gi->complex) x * q1 x`; `a:complex`]
     MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    ASM_SIMP_TAC[]]);;

let A1C_INT_CLAUSES_LEFT = prove
 (`!(k:A ring) c q.
        number_field k /\
        compact_in
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k)) c /\
        a1c_cs k c q
        ==> (!ea eb.
               continuous_map
                (general_linear_topology (infinite_adele_ring k)
                   (infinite_adele_topology k),euclidean) ea /\
               continuous_map
                (general_linear_topology (infinite_adele_ring k)
                   (infinite_adele_topology k),euclidean) eb
               ==> measure_integral (arch_haar_gl2 k)
                     (\x. (ea x + eb x) * q x) =
                   measure_integral (arch_haar_gl2 k) (\x. ea x * q x) +
                   measure_integral (arch_haar_gl2 k) (\x. eb x * q x)) /\
            (!ea eb.
               continuous_map
                (general_linear_topology (infinite_adele_ring k)
                   (infinite_adele_topology k),euclidean) ea /\
               continuous_map
                (general_linear_topology (infinite_adele_ring k)
                   (infinite_adele_topology k),euclidean) eb
               ==> measure_integral (arch_haar_gl2 k)
                     (\x. (ea x - eb x) * q x) =
                   measure_integral (arch_haar_gl2 k) (\x. ea x * q x) -
                   measure_integral (arch_haar_gl2 k) (\x. eb x * q x)) /\
            (!ea.
               continuous_map
                (general_linear_topology (infinite_adele_ring k)
                   (infinite_adele_topology k),euclidean) ea
               ==> measure_integral (arch_haar_gl2 k)
                     (\x. --(ea x) * q x) =
                   --(measure_integral (arch_haar_gl2 k)
                        (\x. ea x * q x))) /\
            (!ea a.
               continuous_map
                (general_linear_topology (infinite_adele_ring k)
                   (infinite_adele_topology k),euclidean) ea
               ==> measure_integral (arch_haar_gl2 k)
                     (\x. (a * ea x) * q x) =
                   a * measure_integral (arch_haar_gl2 k)
                         (\x. ea x * q x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!ef. continuous_map
          (general_linear_topology (infinite_adele_ring (k:A ring))
             (infinite_adele_topology k),euclidean) ef
         ==> measure_integrable (arch_haar_gl2 k)
               (\x. (ef:a1c_gi->complex) x * q x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `c:a1c_gi->bool`; `ef:a1c_gi->complex`;
                   `q:a1c_gi->complex`] A1C_CS_INT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [REWRITE_TAC[COMPLEX_ADD_RDISTRIB] THEN
    MP_TAC(ISPECL
     [`arch_haar_gl2 (k:A ring)`;
      `\x:a1c_gi. (ea:a1c_gi->complex) x * q x`;
      `\x:a1c_gi. (eb:a1c_gi->complex) x * q x`] MEASURE_INTEGRAL_ADD) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[COMPLEX_SUB_RDISTRIB] THEN
    MP_TAC(ISPECL
     [`arch_haar_gl2 (k:A ring)`;
      `\x:a1c_gi. (ea:a1c_gi->complex) x * q x`;
      `\x:a1c_gi. (eb:a1c_gi->complex) x * q x`] MEASURE_INTEGRAL_SUB) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[COMPLEX_MUL_LNEG] THEN
    MP_TAC(ISPECL
     [`arch_haar_gl2 (k:A ring)`;
      `\x:a1c_gi. (ea:a1c_gi->complex) x * q x`] MEASURE_INTEGRAL_NEG) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
    MP_TAC(ISPECL
     [`arch_haar_gl2 (k:A ring)`;
      `\x:a1c_gi. (ea:a1c_gi->complex) x * q x`; `a:complex`]
     MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    ASM_SIMP_TAC[]]);;

(* Simplification with conditional rules to depth 12 (the conditions of the  *)
(* rules above are nested as deeply as the expression of the operator).      *)

let A1C_DEEP_SIMP_TAC thl =
  ASM (fun ths ->
    CONV_TAC(GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV (basic_ss []) 12 ths)) thl;;

(* ========================================================================= *)
(* The left Casimir operator of the tree on a member of a class: the         *)
(* guarded derivatives of arch_left_casimir are the operators a1c_ld and     *)
(* a1c_ld2 with the negatives of the generators.                             *)
(* ========================================================================= *)

let a1c_flow_m fth = rand(rator(concl fth))
and a1c_flow_a fth = rand(concl fth);;

let a1c_neg_tm =
  let rm = `ring_mat2:complex->complex->complex->complex->complex^2^2`
  and ng = `(--):complex->complex` in
  fun a -> list_mk_comb(rm,map (fun z -> mk_comb(ng,z)) (snd(strip_comb a)));;

let a1c_flow_inst fth th =
  REWRITE_RULE[RING_MAT2_COMPONENT]
   (BETA_RULE(REWRITE_RULE[fth]
     (ISPECL [a1c_flow_m fth; a1c_flow_a fth] th)));;

(* The translates of a point by a flow stay in the group.                    *)

let A1C_FLOW_ACT_IN_GL = prove
 (`!(m:real->complex^2^2) a (k:A ring) w (x:a1c_gi).
        w IN infinite_places k /\ real_embeddings k = {} /\ a1c_flow m a /\
        x IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> !t. ring_matrix_mul (infinite_adele_ring k)
                  (arch_inf_gl_incl_at k w (m t)) x IN
                group_carrier(general_linear_group(infinite_adele_ring k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `m:real->complex^2^2`;
                 `a:complex^2^2`] A1C_FLOW_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group(infinite_adele_ring (k:A ring)):(a1c_gi)group`;
    `arch_inf_gl_incl_at (k:A ring) w ((m:real->complex^2^2) t)`;
    `x:a1c_gi`] GROUP_MUL) THEN
  ASM_REWRITE_TAC[A1C_GL_OPS]);;

(* The guarded derivative along a reversed flow, and the guarded derivative  *)
(* of a combination of two operators a1c_ld.                                 *)

let A1C_LEFT_LD_GUARD = prove
 (`!(m:real->complex^2^2) a (k:A ring) w d q (x:a1c_gi).
        number_field k /\ real_embeddings k = {} /\ w IN infinite_places k /\
        a1c_family k d /\ q IN d /\ a1c_flow m a /\
        x IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> (if (\t:real^1. q(ring_matrix_mul (infinite_adele_ring k)
                               (arch_inf_gl_incl_at k w (m(--drop t))) x))
                differentiable (at (lift(&0)))
             then vector_derivative
                   (\t:real^1. q(ring_matrix_mul (infinite_adele_ring k)
                                  (arch_inf_gl_incl_at k w (m(--drop t))) x))
                   (at (lift(&0)))
             else Cx(&0)) =
            a1c_ld k w (ring_mat2 (--(a$1$1)) (--(a$1$2))
                                  (--(a$2$1)) (--(a$2$2))) q x`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC A1C_GUARD THEN
  MATCH_MP_TAC A1C_FLOW_LD THEN
  EXISTS_TAC `d:(a1c_gi->complex)->bool` THEN ASM_REWRITE_TAC[]);;

let A1C_LEFT_DEL_GUARD = prove
 (`!(m:real->complex^2^2) a (k:A ring) w d q (b1:complex^2^2)
    (b2:complex^2^2) (x:a1c_gi).
        number_field k /\ real_embeddings k = {} /\ w IN infinite_places k /\
        a1c_family k d /\ q IN d /\ a1c_flow m a /\
        x IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> (if (\t:real^1.
                   Cx(&1 / &2) *
                   (a1c_ld k w b1 q
                     (ring_matrix_mul (infinite_adele_ring k)
                        (arch_inf_gl_incl_at k w (m(--drop t))) x) -
                    ii * a1c_ld k w b2 q
                          (ring_matrix_mul (infinite_adele_ring k)
                             (arch_inf_gl_incl_at k w (m(--drop t))) x)))
                differentiable (at (lift(&0)))
             then vector_derivative
                   (\t:real^1.
                      Cx(&1 / &2) *
                      (a1c_ld k w b1 q
                        (ring_matrix_mul (infinite_adele_ring k)
                           (arch_inf_gl_incl_at k w (m(--drop t))) x) -
                       ii * a1c_ld k w b2 q
                             (ring_matrix_mul (infinite_adele_ring k)
                                (arch_inf_gl_incl_at k w (m(--drop t))) x)))
                   (at (lift(&0)))
             else Cx(&0)) =
            Cx(&1 / &2) *
            (a1c_ld2 k w b1 (ring_mat2 (--(a$1$1)) (--(a$1$2))
                                       (--(a$2$1)) (--(a$2$2))) q x -
             ii * a1c_ld2 k w b2 (ring_mat2 (--(a$1$1)) (--(a$1$2))
                                            (--(a$2$1)) (--(a$2$2))) q x)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC A1C_GUARD THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `d:(a1c_gi->complex)->bool`;
    `q:a1c_gi->complex`; `b1:complex^2^2`; `m:real->complex^2^2`;
    `a:complex^2^2`; `x:a1c_gi`] A1C_FLOW_LD2) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `d:(a1c_gi->complex)->bool`;
    `q:a1c_gi->complex`; `b2:complex^2^2`; `m:real->complex^2^2`;
    `a:complex^2^2`; `x:a1c_gi`] A1C_FLOW_LD2) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  WCAS_VDIFF_TAC [] THEN ASM_REWRITE_TAC[]);;

(* The combination of the operator: ten places p1 .. p10 for the four        *)
(* second derivatives of the block h, the two first derivatives, and the     *)
(* four second derivatives of the block e, f.                                *)

let a1c_cas_tm =
  `--((Cx(&1 / &4) *
       (Cx(&1 / &2) *
        (Cx(&1 / &2) * ((p1:complex) - ii * (p2:complex)) -
         ii * (Cx(&1 / &2) * ((p3:complex) - ii * (p4:complex))))) -
       Cx(&1 / &2) * (Cx(&1 / &2) * ((p5:complex) - ii * (p6:complex)))) +
      Cx(&1 / &2) *
      (Cx(&1 / &2) * ((p7:complex) - ii * (p8:complex)) -
       ii * (Cx(&1 / &2) * ((p9:complex) - ii * (p10:complex)))))`;;

let a1c_cas_vars =
  [`p1:complex`; `p2:complex`; `p3:complex`; `p4:complex`; `p5:complex`;
   `p6:complex`; `p7:complex`; `p8:complex`; `p9:complex`; `p10:complex`];;

let a1c_cas ts = subst (zip ts a1c_cas_vars) a1c_cas_tm;;

(* The ten pairs: (inner flow, outer flow) for the second derivatives, the   *)
(* flow for the first ones, in the order of the places.                      *)

let a1c_cas_pairs =
  let fh = A1C_FLOW_H and fih = A1C_FLOW_IH and fe = A1C_FLOW_E
  and fie = A1C_FLOW_IE and ff = A1C_FLOW_F and fif = A1C_FLOW_IF in
  [Some fh,fh; Some fih,fh; Some fh,fih; Some fih,fih;
   None,fh; None,fih;
   Some ff,fe; Some fif,fe; Some ff,fie; Some fif,fie];;

let a1c_test_terms =
  let l2 = `a1c_ld2 (k:A ring) w (by:complex^2^2) (bx:complex^2^2)
              (fa:a1c_gi->complex) (x:a1c_gi)`
  and l1 = `a1c_ld (k:A ring) w (bx:complex^2^2)
              (fa:a1c_gi->complex) (x:a1c_gi)` in
  map (fun (fy,fx) ->
         let nx = a1c_neg_tm(a1c_flow_a fx) in
         match fy with
           Some f -> subst [a1c_neg_tm(a1c_flow_a f),`by:complex^2^2`;
                            nx,`bx:complex^2^2`] l2
         | None -> subst [nx,`bx:complex^2^2`] l1)
      a1c_cas_pairs;;

let A1C_LEFT_CASIMIR_EXPLICIT = prove
 (mk_forall(`k:A ring`,mk_forall(`w:A->real`,
   mk_forall(`d:(a1c_gi->complex)->bool`,
    mk_forall(`fa:a1c_gi->complex`,mk_forall(`x:a1c_gi`,
     mk_imp
      (`number_field (k:A ring) /\ real_embeddings k = {} /\
        w IN infinite_places k /\ a1c_family k d /\ fa IN d /\
        (x:a1c_gi) IN
        group_carrier(general_linear_group(infinite_adele_ring k))`,
       mk_eq(`arch_left_casimir (k:A ring) w fa (x:a1c_gi)`,
             a1c_cas a1c_test_terms))))))),
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[arch_left_casimir] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN `~(w IN real_infinite_places (k:A ring))`
   (fun th -> REWRITE_TAC[th])
  THENL
   [ASM_REWRITE_TAC[real_infinite_places; IMAGE_CLAUSES; NOT_IN_EMPTY];
    ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[GSYM arch_inf_gl_incl_at] THEN
  MAP_EVERY (fun fth ->
     MP_TAC(SPECL [`k:A ring`; `w:A->real`; `x:a1c_gi`]
       (a1c_flow_inst fth A1C_FLOW_ACT_IN_GL)) THEN
     ASM_REWRITE_TAC[] THEN DISCH_TAC)
   [A1C_FLOW_H; A1C_FLOW_IH; A1C_FLOW_E; A1C_FLOW_IE] THEN
  MAP_EVERY (fun fth ->
     MP_TAC(SPECL [`k:A ring`; `w:A->real`; `d:(a1c_gi->complex)->bool`;
                   `fa:a1c_gi->complex`]
       (a1c_flow_inst fth A1C_LEFT_LD_GUARD)) THEN
     ASM_REWRITE_TAC[] THEN DISCH_TAC)
   [A1C_FLOW_H; A1C_FLOW_IH; A1C_FLOW_F; A1C_FLOW_IF] THEN
  ASM_SIMP_TAC[] THEN
  MAP_EVERY (fun (fx,fy,fiy) ->
     MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `d:(a1c_gi->complex)->bool`;
                    `fa:a1c_gi->complex`; a1c_neg_tm(a1c_flow_a fy);
                    a1c_neg_tm(a1c_flow_a fiy); `x:a1c_gi`]
       (a1c_flow_inst fx A1C_LEFT_DEL_GUARD)) THEN
     ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]))
   [A1C_FLOW_H,A1C_FLOW_H,A1C_FLOW_IH;
    A1C_FLOW_IH,A1C_FLOW_H,A1C_FLOW_IH;
    A1C_FLOW_E,A1C_FLOW_F,A1C_FLOW_IF;
    A1C_FLOW_IE,A1C_FLOW_F,A1C_FLOW_IF]);;

(* ========================================================================= *)
(* The derivatives of a member of a class along two flows of the left        *)
(* action at w, the first parameter at a and the second at 0 (a1c_j1), and   *)
(* the derivative of that in a (a1c_j2): two more auxiliary notions.         *)
(* ========================================================================= *)

let a1c_j1 = new_definition
 `a1c_j1 (k:A ring) (w:A->real) (q:a1c_gi->complex)
         (mx:real->complex^2^2) (ay:complex^2^2) =
    \(a:real) (y:a1c_gi).
       a1c_comb
        (ring_matrix_mul complex_ring (mx a)
          (ring_matrix_mul complex_ring ay
            (ring_matrix_map (\z:(A->complex)->complex.
                z (infinite_place_embedding k w)) y)))
        (\e. a1c_dd k (a1c_dir k w e) q
               (ring_matrix_mul (infinite_adele_ring k)
                  (arch_inf_gl_incl_at k w (mx a)) y))`;;

let a1c_j2 = new_definition
 `a1c_j2 (k:A ring) (w:A->real) (q:a1c_gi->complex)
         (mx:real->complex^2^2) (ax:complex^2^2) (ay:complex^2^2) =
    \(a:real) (y:a1c_gi).
       a1c_comb
        (ring_matrix_mul complex_ring (mx a)
          (ring_matrix_mul complex_ring ax
            (ring_matrix_mul complex_ring ay
              (ring_matrix_map (\z:(A->complex)->complex.
                  z (infinite_place_embedding k w)) y))))
        (\e. a1c_dd k (a1c_dir k w e) q
               (ring_matrix_mul (infinite_adele_ring k)
                  (arch_inf_gl_incl_at k w (mx a)) y)) +
       a1c_comb
        (ring_matrix_mul complex_ring (mx a)
          (ring_matrix_mul complex_ring ay
            (ring_matrix_map (\z:(A->complex)->complex.
                z (infinite_place_embedding k w)) y)))
        (\e. a1c_ld k w ax (a1c_dd k (a1c_dir k w e) q)
               (ring_matrix_mul (infinite_adele_ring k)
                  (arch_inf_gl_incl_at k w (mx a)) y))`;;

(* What a flow gives.                                                        *)

let A1C_FLOW_FACTS = prove
 (`!(m:real->complex^2^2) a.
        a1c_flow m a
        ==> m(&0) = ring_matrix_1 complex_ring /\
            (!s t. ring_matrix_mul complex_ring (m s) (m t) = m(s + t)) /\
            (!t. ring_matrix_mul complex_ring (m t) (m(--t)) =
                 ring_matrix_1 complex_ring) /\
            (!t. ring_matrix_mul complex_ring (m(--t)) (m t) =
                 ring_matrix_1 complex_ring) /\
            (!t (z:complex^2^2).
                   ring_matrix_mul complex_ring (m(--t))
                     (ring_matrix_mul complex_ring (m t) z) = z) /\
            (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                   ==> ((\s:real^1. (m(drop s))$i$j) has_vector_derivative
                        a$i$j) (at (lift(&0)))) /\
            (!t i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                     ==> ((\s:real^1. (m(drop s))$i$j) has_vector_derivative
                          (ring_matrix_mul complex_ring (m t) a)$i$j)
                         (at (lift t)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[a1c_flow] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[REAL_ADD_RINV; REAL_ADD_LINV; WCAS_MATRIX_MUL_ASSOC;
                  A1C_MATRIX_MUL_LID] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`&0`; `i:num`; `j:num`]) THEN
  ASM_REWRITE_TAC[A1C_MATRIX_MUL_LID]);;

(* Two left translations.                                                    *)

let A1C_INCL_ACT_ACT = prove
 (`!(k:A ring) w (c:complex^2^2) c' (y:a1c_gi).
        w IN infinite_places k /\ real_embeddings k = {} /\
        ring_matrix (infinite_adele_ring k) y
        ==> ring_matrix_mul (infinite_adele_ring k)
              (arch_inf_gl_incl_at k w c)
              (ring_matrix_mul (infinite_adele_ring k)
                 (arch_inf_gl_incl_at k w c') y) =
            ring_matrix_mul (infinite_adele_ring k)
              (arch_inf_gl_incl_at k w (ring_matrix_mul complex_ring c c'))
              y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`infinite_adele_ring (k:A ring)`;
    `arch_inf_gl_incl_at (k:A ring) w c`;
    `arch_inf_gl_incl_at (k:A ring) w c'`; `y:a1c_gi`]
   RING_MATRIX_MUL_ASSOC) THEN
  ASM_SIMP_TAC[A1C_INCL_MATRIX; A1C_INCL_MUL]);;

(* The first derivative: the second parameter at 0.                          *)

let A1C_JET_1 = prove
 (`!(k:A ring) w d q (mx:real->complex^2^2) ax (my:real->complex^2^2) ay
    a (y:a1c_gi).
        number_field k /\ real_embeddings k = {} /\ w IN infinite_places k /\
        a1c_family k d /\ q IN d /\ a1c_flow mx ax /\ a1c_flow my ay /\
        y IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> ((\t:real^1.
                q(ring_matrix_mul (infinite_adele_ring k)
                   (arch_inf_gl_incl_at k w
                      (ring_matrix_mul complex_ring (mx a) (my(drop t))))
                   y))
             has_vector_derivative a1c_j1 k w q mx ay a y) (at (lift(&0)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP A1C_GI_MATRIX) THEN
  MP_TAC(ISPECL [`mx:real->complex^2^2`; `ax:complex^2^2`]
    A1C_FLOW_FACTS) THEN
  MP_TAC(ISPECL [`my:real->complex^2^2`; `ay:complex^2^2`]
    A1C_FLOW_FACTS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`mx:real->complex^2^2`; `ax:complex^2^2`; `k:A ring`;
                 `w:A->real`; `y:a1c_gi`] A1C_FLOW_ACT_IN_GL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `a:real`) THEN
  ABBREV_TAC
   `x':a1c_gi =
    ring_matrix_mul (infinite_adele_ring (k:A ring))
      (arch_inf_gl_incl_at k w ((mx:real->complex^2^2) a)) y` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_map (\z:(A->complex)->complex.
       z (infinite_place_embedding (k:A ring) w)) (x':a1c_gi) =
    ring_matrix_mul complex_ring ((mx:real->complex^2^2) a)
      (ring_matrix_map (\z. z (infinite_place_embedding k w)) (y:a1c_gi))`
  ASSUME_TAC THENL
   [EXPAND_TAC "x'" THEN MATCH_MP_TAC A1C_INCL_ACT_EVAL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. ring_matrix_mul (infinite_adele_ring (k:A ring))
          (arch_inf_gl_incl_at k w
             (ring_matrix_mul complex_ring ((mx:real->complex^2^2) a)
                ((my:real->complex^2^2) t))) (y:a1c_gi) =
        ring_matrix_mul (infinite_adele_ring k)
          (arch_inf_gl_incl_at k w
             (ring_matrix_mul complex_ring (mx a)
                (ring_matrix_mul complex_ring (my t) (mx(--a)))))
          (x':a1c_gi)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `w:A->real`;
      `ring_matrix_mul complex_ring ((mx:real->complex^2^2) a)
         (ring_matrix_mul complex_ring ((my:real->complex^2^2) t)
            (mx(--a)))`;
      `(mx:real->complex^2^2) a`; `y:a1c_gi`] A1C_INCL_ACT_ACT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM WCAS_MATRIX_MUL_ASSOC] THEN
    ASM_REWRITE_TAC[WCAS_MATRIX_MUL_RID; REAL_ADD_LINV];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `d:(a1c_gi->complex)->bool`;
    `q:a1c_gi->complex`;
    `\t:real. ring_matrix_mul complex_ring ((mx:real->complex^2^2) a)
                (ring_matrix_mul complex_ring ((my:real->complex^2^2) t)
                   (mx(--a)))`;
    `ring_matrix_mul complex_ring ((mx:real->complex^2^2) a)
       (ring_matrix_mul complex_ring (ay:complex^2^2) (mx(--a)))`;
    `x':a1c_gi`] A1C_FAMILY_CURVE_DERIVATIVE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[A1C_MATRIX_MUL_LID; REAL_ADD_RINV] THEN
    MP_TAC(ISPECL
     [`\t:real^1. (my:real->complex^2^2)(drop t)`; `ay:complex^2^2`;
      `(mx:real->complex^2^2) a`; `(mx:real->complex^2^2)(--a)`;
      `lift(&0)`] A1C_MUL3_ENTRY_VD) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[a1c_ld; a1c_j1] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM WCAS_MATRIX_MUL_ASSOC] THEN ASM_REWRITE_TAC[]);;

(* The second derivative: the derivative of a1c_j1 in its parameter.         *)

let A1C_JET_2 = prove
 (`!(k:A ring) w d q (mx:real->complex^2^2) ax (ay:complex^2^2)
    a (y:a1c_gi).
        number_field k /\ real_embeddings k = {} /\ w IN infinite_places k /\
        a1c_family k d /\ q IN d /\ a1c_flow mx ax /\
        y IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> ((\t:real^1. a1c_j1 k w q mx ay (drop t) y)
             has_vector_derivative a1c_j2 k w q mx ax ay a y) (at (lift a))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP A1C_GI_MATRIX) THEN
  MP_TAC(ISPECL [`mx:real->complex^2^2`; `ax:complex^2^2`]
    A1C_FLOW_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`mx:real->complex^2^2`; `ax:complex^2^2`; `k:A ring`;
                 `w:A->real`; `y:a1c_gi`] A1C_FLOW_ACT_IN_GL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `a:real`) THEN
  REWRITE_TAC[a1c_j1; a1c_j2] THEN
  ABBREV_TAC
   `x':a1c_gi =
    ring_matrix_mul (infinite_adele_ring (k:A ring))
      (arch_inf_gl_incl_at k w ((mx:real->complex^2^2) a)) y` THEN
  DISCH_TAC THEN
  ABBREV_TAC
   `yw:complex^2^2 =
    ring_matrix_map (\z:(A->complex)->complex.
       z (infinite_place_embedding (k:A ring) w)) (y:a1c_gi)` THEN
  SUBGOAL_THEN
   `!s. ring_matrix_mul (infinite_adele_ring (k:A ring))
          (arch_inf_gl_incl_at k w ((mx:real->complex^2^2) (s - a)))
          (x':a1c_gi) =
        ring_matrix_mul (infinite_adele_ring k)
          (arch_inf_gl_incl_at k w (mx s)) (y:a1c_gi)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `w:A->real`; `(mx:real->complex^2^2) (s - a)`;
      `(mx:real->complex^2^2) a`; `y:a1c_gi`] A1C_INCL_ACT_ACT) THEN
    ASM_REWRITE_TAC[REAL_SUB_ADD];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\t:real^1. ring_matrix_mul complex_ring
        ((mx:real->complex^2^2)(drop t))
        (ring_matrix_mul complex_ring (ay:complex^2^2)
           (yw:complex^2^2))`;
    `ring_matrix_mul complex_ring ((mx:real->complex^2^2) a)
       (ring_matrix_mul complex_ring (ax:complex^2^2)
          (ring_matrix_mul complex_ring (ay:complex^2^2)
             (yw:complex^2^2)))`;
    `\(t:real^1) (e:complex^2^2).
        a1c_dd (k:A ring) (a1c_dir k w e) q
          (ring_matrix_mul (infinite_adele_ring k)
             (arch_inf_gl_incl_at k w
                ((mx:real->complex^2^2)(drop t))) y)`;
    `\e:complex^2^2.
        a1c_ld (k:A ring) w ax (a1c_dd k (a1c_dir k w e) q) (x':a1c_gi)`;
    `lift a`] A1C_COMB_VD) THEN
  ASM_REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\t:real^1. (mx:real->complex^2^2)(drop t)`;
      `ring_matrix_mul complex_ring ((mx:real->complex^2^2) a)
         (ax:complex^2^2)`;
      `ring_matrix_1 complex_ring:complex^2^2`;
      `ring_matrix_mul complex_ring (ay:complex^2^2) (yw:complex^2^2)`;
      `lift a`] A1C_MUL3_ENTRY_VD) THEN
    ASM_REWRITE_TAC[A1C_MATRIX_MUL_LID; GSYM WCAS_MATRIX_MUL_ASSOC];
    ALL_TAC] THEN
  X_GEN_TAC `b:complex^2^2` THEN
  MP_TAC(ISPECL
   [`\t:real^1.
        a1c_dd (k:A ring) (a1c_dir k w b) q
          (ring_matrix_mul (infinite_adele_ring k)
             (arch_inf_gl_incl_at k w
                ((mx:real->complex^2^2)(drop t))) x')`;
    `a1c_ld (k:A ring) w ax (a1c_dd k (a1c_dir k w b) q) (x':a1c_gi)`;
    `lift a`; `lift a`] HAS_VECTOR_DERIVATIVE_AT_SHIFT) THEN
  ASM_REWRITE_TAC[VECTOR_SUB_REFL; DROP_SUB; LIFT_DROP; GSYM LIFT_NUM] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC A1C_FAMILY_CURVE_DERIVATIVE THEN
  EXISTS_TAC `d:(a1c_gi->complex)->bool` THEN
  ASM_SIMP_TAC[A1C_FAMILY_DD]);;

(* Continuity in both arguments. First the action (a,y) |-> jf(m a) y.       *)

let A1C_ACT_JOINT_CONTINUOUS = prove
 (`!(k:A ring) w (m:real->complex^2^2) a.
        number_field k /\ real_embeddings k = {} /\ w IN infinite_places k /\
        a1c_flow m a
        ==> continuous_map
             (prod_topology euclideanreal
               (general_linear_topology (infinite_adele_ring k)
                  (infinite_adele_topology k)),
              general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k))
             (\p. ring_matrix_mul (infinite_adele_ring k)
                    (arch_inf_gl_incl_at k w (m(FST p))) (SND p))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `m:real->complex^2^2`;
                 `a:complex^2^2`] A1C_FLOW_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP A1C_ARCH_HAAR_GL2) THEN
  REWRITE_TAC[haar_measure] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group(infinite_adele_ring (k:A ring)):(a1c_gi)group`;
    `general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k):(a1c_gi)topology`;
    `prod_topology euclideanreal
      (general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology k):(a1c_gi)topology)`;
    `\p:real#a1c_gi. arch_inf_gl_incl_at (k:A ring) w
                       ((m:real->complex^2^2)(FST p))`;
    `SND:real#a1c_gi->a1c_gi`] CONTINUOUS_MAP_GROUP_MUL) THEN
  ASM_REWRITE_TAC[A1C_GL_OPS; CONTINUOUS_MAP_SND; CONTINUOUS_MAP_OF_FST]);;

(* The entries of products of matrices that depend continuously on a point   *)
(* (a,y) through the flow and through the matrix of y at w.                  *)

let A1C_JOINT_ENTRY_TAC : tactic =
  REWRITE_TAC[WCAS_MATRIX_MUL_COMPONENT] THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
  REPEAT((MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_ADD ORELSE
          MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL) THEN CONJ_TAC) THEN
  REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV;
              CONTINUOUS_MAP_OF_FST; CONTINUOUS_MAP_OF_SND] THEN
  TRY DISJ2_TAC THEN
  FIRST
   [MATCH_MP_TAC A1C_FLOW_CONTINUOUS THEN
    EXISTS_TAC `ax:complex^2^2` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    MATCH_MP_TAC A1C_GI_ENTRY_CONTINUOUS THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC;
    ALL_TAC];;

let A1C_JET_CONTINUOUS = prove
 (`!(k:A ring) w d q (mx:real->complex^2^2) ax (ay:complex^2^2).
        number_field k /\ real_embeddings k = {} /\ w IN infinite_places k /\
        a1c_family k d /\ q IN d /\ a1c_flow mx ax
        ==> continuous_map
             (prod_topology euclideanreal
               (general_linear_topology (infinite_adele_ring k)
                  (infinite_adele_topology k)),euclidean)
             (\p. a1c_j1 k w q mx ay (FST p) (SND p)) /\
            continuous_map
             (prod_topology euclideanreal
               (general_linear_topology (infinite_adele_ring k)
                  (infinite_adele_topology k)),euclidean)
             (\p. a1c_j2 k w q mx ax ay (FST p) (SND p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`] A1C_PLACE_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `mx:real->complex^2^2`;
                 `ax:complex^2^2`] A1C_ACT_JOINT_CONTINUOUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!p0. continuous_map
          (general_linear_topology (infinite_adele_ring (k:A ring))
             (infinite_adele_topology k),euclidean) (p0:a1c_gi->complex)
         ==> continuous_map
              (prod_topology euclideanreal
                (general_linear_topology (infinite_adele_ring k)
                   (infinite_adele_topology k)),euclidean)
              (\p. p0(ring_matrix_mul (infinite_adele_ring k)
                       (arch_inf_gl_incl_at k w
                          ((mx:real->complex^2^2)(FST p))) (SND p)))`
  (LABEL_TAC "comp") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(\p:real#a1c_gi.
          (p0:a1c_gi->complex)
          (ring_matrix_mul (infinite_adele_ring (k:A ring))
             (arch_inf_gl_incl_at k w ((mx:real->complex^2^2)(FST p)))
             (SND p))) =
      p0 o (\p. ring_matrix_mul (infinite_adele_ring k)
                  (arch_inf_gl_incl_at k w (mx(FST p))) (SND p))`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC
     `general_linear_topology (infinite_adele_ring (k:A ring))
        (infinite_adele_topology k):(a1c_gi)topology` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
           ==> continuous_map
                (prod_topology euclideanreal
                  (general_linear_topology (infinite_adele_ring (k:A ring))
                     (infinite_adele_topology k)),euclidean)
                (\p. (ring_matrix_mul complex_ring
                       ((mx:real->complex^2^2)(FST p))
                       (ring_matrix_mul complex_ring (ay:complex^2^2)
                         (ring_matrix_map (\z:(A->complex)->complex.
                             z (infinite_place_embedding k w))
                           (SND p))))$i$j)) /\
    (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
           ==> continuous_map
                (prod_topology euclideanreal
                  (general_linear_topology (infinite_adele_ring (k:A ring))
                     (infinite_adele_topology k)),euclidean)
                (\p. (ring_matrix_mul complex_ring
                       ((mx:real->complex^2^2)(FST p))
                       (ring_matrix_mul complex_ring (ax:complex^2^2)
                         (ring_matrix_mul complex_ring (ay:complex^2^2)
                           (ring_matrix_map (\z:(A->complex)->complex.
                               z (infinite_place_embedding k w))
                             (SND p)))))$i$j))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC; ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN(DISJ_CASES_THEN SUBST_ALL_TAC)) THEN
    A1C_JOINT_ENTRY_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[a1c_j1; a1c_j2] THEN CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_ADD THEN CONJ_TAC] THEN
  MATCH_MP_TAC A1C_COMB_CONTINUOUS THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `b:complex^2^2` THEN USE_THEN "comp" MATCH_MP_TAC THEN
  REWRITE_TAC[ETA_AX] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `d:(a1c_gi->complex)->bool`;
    `q:a1c_gi->complex`; `b:complex^2^2`] A1C_FAMILY_DD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC A1C_LD_CONTINUOUS THEN
  EXISTS_TAC `d:(a1c_gi->complex)->bool` THEN ASM_REWRITE_TAC[]);;

(* Continuity in the point for a fixed parameter, and a bound on a compact   *)
(* set for the parameters of absolute value less than 1.                     *)

let A1C_JET_CONTINUOUS_POINT = prove
 (`!(k:A ring) w d q (mx:real->complex^2^2) ax (ay:complex^2^2) a.
        number_field k /\ real_embeddings k = {} /\ w IN infinite_places k /\
        a1c_family k d /\ q IN d /\ a1c_flow mx ax
        ==> continuous_map
             (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k),euclidean)
             (a1c_j1 k w q mx ay a) /\
            continuous_map
             (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k),euclidean)
             (a1c_j2 k w q mx ax ay a)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `ay:complex^2^2` o MATCH_MP
    A1C_JET_CONTINUOUS) THEN
  SUBGOAL_THEN
   `continuous_map
     (general_linear_topology (infinite_adele_ring (k:A ring))
        (infinite_adele_topology k),
      prod_topology euclideanreal
       (general_linear_topology (infinite_adele_ring k)
          (infinite_adele_topology k)))
     (\y:a1c_gi. (a:real),y)`
  ASSUME_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_CONST;
                CONTINUOUS_MAP_ID; TOPSPACE_EUCLIDEANREAL; IN_UNIV];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_AND THEN CONJ_TAC THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(fun th' ->
    MP_TAC(MATCH_MP CONTINUOUS_MAP_COMPOSE (CONJ th' th)))) THEN
  REWRITE_TAC[o_DEF; ETA_AX]);;

let A1C_JET_BOUND = prove
 (`!(k:A ring) w d q (mx:real->complex^2^2) ax (ay:complex^2^2) c.
        number_field k /\ real_embeddings k = {} /\ w IN infinite_places k /\
        a1c_family k d /\ q IN d /\ a1c_flow mx ax /\
        compact_in
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k)) c
        ==> ?b. !a y. abs a < &1 /\ y IN c
                      ==> norm(a1c_j2 k w q mx ax ay a y) <= b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `d:(a1c_gi->complex)->bool`;
    `q:a1c_gi->complex`; `mx:real->complex^2^2`; `ax:complex^2^2`;
    `ay:complex^2^2`] A1C_JET_CONTINUOUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`prod_topology euclideanreal
      (general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology k):(a1c_gi)topology)`;
    `\p:real#a1c_gi. a1c_j2 (k:A ring) w q mx ax ay (FST p) (SND p)`;
    `real_interval[-- &1,&1] CROSS (c:a1c_gi->bool)`]
   CONTINUOUS_MAP_NORM_BOUNDED_ON_COMPACT) THEN
  ASM_REWRITE_TAC[COMPACT_IN_CROSS; COMPACT_IN_EUCLIDEANREAL_INTERVAL] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:real` THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`a:real`; `y:a1c_gi`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(a:real),(y:a1c_gi)`) THEN
  ASM_REWRITE_TAC[IN_CROSS; IN_REAL_INTERVAL] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC);;

(* The transpositions for a member q of a class (no support condition)       *)
(* against a member fa of a class that vanishes off a compact set.           *)

let A1C_FAMILY_TRANSPOSE_2 = prove
 (`!(k:A ring) w d fa c dq q (mx:real->complex^2^2) ax
    (my:real->complex^2^2) ay.
        number_field k /\ real_embeddings k = {} /\ w IN infinite_places k /\
        a1c_family k d /\ fa IN d /\
        compact_in
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k)) c /\
        (!x. x IN group_carrier
               (general_linear_group(infinite_adele_ring k)) /\
             ~(x IN c)
             ==> fa x = Cx(&0)) /\
        a1c_family k dq /\ q IN dq /\ a1c_flow mx ax /\ a1c_flow my ay
        ==> measure_integral (arch_haar_gl2 k)
              (\x. q x *
                   a1c_ld2 k w
                    (ring_mat2 (--(ay$1$1)) (--(ay$1$2))
                               (--(ay$2$1)) (--(ay$2$2)))
                    (ring_mat2 (--(ax$1$1)) (--(ax$1$2))
                               (--(ax$2$1)) (--(ax$2$2))) fa x) =
            measure_integral (arch_haar_gl2 k)
              (\x. a1c_j2 k w q mx ax ay (&0) x * fa x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `dq:(a1c_gi->complex)->bool`;
    `q:a1c_gi->complex`; `mx:real->complex^2^2`; `ax:complex^2^2`;
    `ay:complex^2^2`; `c:a1c_gi->bool`] A1C_JET_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `d:(a1c_gi->complex)->bool`;
    `fa:a1c_gi->complex`; `c:a1c_gi->bool`; `mx:real->complex^2^2`;
    `ax:complex^2^2`; `my:real->complex^2^2`; `ay:complex^2^2`;
    `q:a1c_gi->complex`; `a1c_j1 (k:A ring) w q mx ay`;
    `a1c_j2 (k:A ring) w q mx ax ay`; `b:real`] A1C_TRANSPOSE_2) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `dq:(a1c_gi->complex)->bool`;
    `q:a1c_gi->complex`; `mx:real->complex^2^2`; `ax:complex^2^2`;
    `ay:complex^2^2`] A1C_JET_CONTINUOUS_POINT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `a1c_family (k:A ring) dq` THEN REWRITE_TAC[a1c_family] THEN
    DISCH_THEN(MP_TAC o SPEC `q:a1c_gi->complex`) THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC A1C_JET_1 THEN
    MAP_EVERY EXISTS_TAC
     [`dq:(a1c_gi->complex)->bool`; `ax:complex^2^2`] THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC A1C_JET_2 THEN
    EXISTS_TAC `dq:(a1c_gi->complex)->bool` THEN ASM_REWRITE_TAC[]]);;

let A1C_FAMILY_TRANSPOSE_1 = prove
 (`!(k:A ring) w d fa c dq q (m:real->complex^2^2) a.
        number_field k /\ real_embeddings k = {} /\ w IN infinite_places k /\
        a1c_family k d /\ fa IN d /\
        compact_in
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k)) c /\
        (!x. x IN group_carrier
               (general_linear_group(infinite_adele_ring k)) /\
             ~(x IN c)
             ==> fa x = Cx(&0)) /\
        a1c_family k dq /\ q IN dq /\ a1c_flow m a
        ==> measure_integral (arch_haar_gl2 k)
              (\x. q x *
                   a1c_ld k w (ring_mat2 (--(a$1$1)) (--(a$1$2))
                                         (--(a$2$1)) (--(a$2$2))) fa x) =
            measure_integral (arch_haar_gl2 k)
              (\x. a1c_ld k w a q x * fa x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `d:(a1c_gi->complex)->bool`;
    `fa:a1c_gi->complex`; `c:a1c_gi->bool`; `m:real->complex^2^2`;
    `a:complex^2^2`; `q:a1c_gi->complex`;
    `a1c_ld (k:A ring) w a q`] A1C_TRANSPOSE_1) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`m:real->complex^2^2`; `a:complex^2^2`]
    A1C_FLOW_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `a1c_family (k:A ring) dq` THEN REWRITE_TAC[a1c_family] THEN
    DISCH_THEN(MP_TAC o SPEC `q:a1c_gi->complex`) THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC A1C_LD_CONTINUOUS THEN
    EXISTS_TAC `dq:(a1c_gi->complex)->bool` THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC A1C_FAMILY_CURVE_DERIVATIVE THEN
    EXISTS_TAC `dq:(a1c_gi->complex)->bool` THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The operator local_casimir_hol of the tree on a function whose            *)
(* derivatives along the flows are known (first the second parameter at 0,   *)
(* then the first parameter at 0): the same combination as for the left      *)
(* operator. The statement is built from the flow theorems.                  *)
(* ========================================================================= *)

let a1c_beta_tm tm =
  try rand(concl(TOP_DEPTH_CONV BETA_CONV tm)) with Failure _ -> tm;;

let a1c_hol_fns =
  [`fn1:real->complex`; `fn2:real->complex`; `fn3:real->complex`;
   `fn4:real->complex`; `fn5:real->complex`; `fn6:real->complex`;
   `fn7:real->complex`; `fn8:real->complex`]
and a1c_hol_evs =
  [`ev1:complex`; `ev2:complex`; `ev3:complex`; `ev4:complex`;
   `ev5:complex`; `ev6:complex`; `ev7:complex`; `ev8:complex`;
   `ev9:complex`; `ev10:complex`];;

(* The hypotheses: for a pair (inner fy, outer fx) with the function fn and  *)
(* the value ev; for a single flow fx with the value ev.                     *)

let a1c_hol_hyp2 =
  let tm =
   `(!t. ((\s:real^1.
             (wf:complex^2^2->complex)
             (ring_matrix_mul complex_ring
                (ring_matrix_mul complex_ring gm
                   ((mxv:real->complex^2^2) t))
                ((myv:real->complex^2^2) (drop s))))
          has_vector_derivative (fnv:real->complex) t) (at (lift(&0)))) /\
    ((\t:real^1. (fnv:real->complex) (drop t)) has_vector_derivative
     (evv:complex)) (at (lift(&0)))` in
  fun fx fy fn ev ->
    a1c_beta_tm(subst [a1c_flow_m fx,`mxv:real->complex^2^2`;
                       a1c_flow_m fy,`myv:real->complex^2^2`;
                       fn,`fnv:real->complex`; ev,`evv:complex`] tm)
and a1c_hol_hyp1 =
  let tm =
   `((\s:real^1.
        (wf:complex^2^2->complex)
        (ring_matrix_mul complex_ring gm
           ((mxv:real->complex^2^2) (drop s))))
     has_vector_derivative (evv:complex)) (at (lift(&0)))` in
  fun fx ev ->
    a1c_beta_tm(subst [a1c_flow_m fx,`mxv:real->complex^2^2`;
                       ev,`evv:complex`] tm);;

let a1c_hol_hyps =
  let rec build ps fns evs =
    match ps,evs with
      [],_ -> []
    | (Some fy,fx)::pt,ev::et ->
        a1c_hol_hyp2 fx fy (hd fns) ev :: build pt (tl fns) et
    | (None,fx)::pt,ev::et -> a1c_hol_hyp1 fx ev :: build pt fns et
    | _ -> failwith "a1c_hol_hyps" in
  build a1c_cas_pairs a1c_hol_fns a1c_hol_evs;;

(* The guard equation of an outer derivative.                                *)

let a1c_hol_outer =
  let tm =
   `(if (\t:real^1. Cx(&1 / &2) *
                    ((fpa:real->complex) (drop t) -
                     ii * (fpb:real->complex) (drop t)))
        differentiable (at (lift(&0)))
     then vector_derivative
           (\t:real^1. Cx(&1 / &2) *
                       ((fpa:real->complex) (drop t) -
                        ii * (fpb:real->complex) (drop t)))
           (at (lift(&0)))
     else Cx(&0)) =
    Cx(&1 / &2) * ((epa:complex) - ii * (epb:complex))` in
  fun fa fb ea eb ->
    subst [fa,`fpa:real->complex`; fb,`fpb:real->complex`;
           ea,`epa:complex`; eb,`epb:complex`] tm;;

let A1C_LOCAL_CASIMIR_HOL_JETS = prove
 (list_mk_forall
   ([`wf:complex^2^2->complex`; `gm:complex^2^2`] @ a1c_hol_fns @
    a1c_hol_evs,
    mk_imp(list_mk_conj a1c_hol_hyps,
           mk_eq(`local_casimir_hol (wf:complex^2^2->complex) gm`,
                 a1c_cas a1c_hol_evs))),
  REPEAT STRIP_TAC THEN REWRITE_TAC[local_casimir_hol] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  EVERY_ASSUM(fun th ->
    try ASSUME_TAC(GEN_ALL(MATCH_MP A1C_GUARD (SPEC_ALL th)))
    with Failure _ -> ALL_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY (fun (fa,fb,ea,eb) ->
     SUBGOAL_THEN (a1c_hol_outer fa fb ea eb) ASSUME_TAC THENL
      [MATCH_MP_TAC A1C_GUARD THEN WCAS_VDIFF_TAC [] THEN
       ASM_REWRITE_TAC[];
       ALL_TAC])
   [`fn1:real->complex`,`fn2:real->complex`,`ev1:complex`,`ev2:complex`;
    `fn3:real->complex`,`fn4:real->complex`,`ev3:complex`,`ev4:complex`;
    `fn5:real->complex`,`fn6:real->complex`,`ev7:complex`,`ev8:complex`;
    `fn7:real->complex`,`fn8:real->complex`,`ev9:complex`,`ev10:complex`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The slice of a member q of a class dq at a point y: the operator on       *)
(* c |-> q(jf c * y) at the unit matrix in terms of a1c_j2 and a1c_ld.       *)
(* ------------------------------------------------------------------------- *)

let a1c_flow_facts fth = BETA_RULE(MATCH_MP A1C_FLOW_FACTS fth);;

let a1c_jet1_inst fx fy =
  BETA_RULE(REWRITE_RULE[fx; fy]
   (ISPECL [`k:A ring`; `w:A->real`; `dq:(a1c_gi->complex)->bool`;
            `q:a1c_gi->complex`; a1c_flow_m fx; a1c_flow_a fx;
            a1c_flow_m fy; a1c_flow_a fy] A1C_JET_1))
and a1c_jet2_inst fx fy =
  BETA_RULE(REWRITE_RULE[fx]
   (ISPECL [`k:A ring`; `w:A->real`; `dq:(a1c_gi->complex)->bool`;
            `q:a1c_gi->complex`; a1c_flow_m fx; a1c_flow_a fx;
            a1c_flow_a fy] A1C_JET_2))
and a1c_core_inst fx =
  REWRITE_RULE[a1c_flow_facts fx]
   (BETA_RULE
     (ISPECL [`k:A ring`; `w:A->real`; `dq:(a1c_gi->complex)->bool`;
              `q:a1c_gi->complex`; a1c_flow_m fx; a1c_flow_a fx]
        A1C_FAMILY_CURVE_DERIVATIVE));;

let a1c_slice_terms,a1c_slice_fns =
  let j2 = `a1c_j2 (k:A ring) w (q:a1c_gi->complex)
              (mxv:real->complex^2^2) (axv:complex^2^2) (ayv:complex^2^2)
              (&0) (y:a1c_gi)`
  and l1 = `a1c_ld (k:A ring) w (axv:complex^2^2)
              (q:a1c_gi->complex) (y:a1c_gi)`
  and j1 = `\t:real. a1c_j1 (k:A ring) w (q:a1c_gi->complex)
                       (mxv:real->complex^2^2) (ayv:complex^2^2)
                       t (y:a1c_gi)` in
  let inst fy fx tm =
    subst [a1c_flow_m fx,`mxv:real->complex^2^2`;
           a1c_flow_a fx,`axv:complex^2^2`;
           a1c_flow_a fy,`ayv:complex^2^2`] tm in
  map (fun (fy,fx) ->
         match fy with
           Some f -> inst f fx j2
         | None -> inst fx fx l1) a1c_cas_pairs,
  mapfilter (fun (fy,fx) ->
         match fy with
           Some f -> inst f fx j1
         | None -> fail()) a1c_cas_pairs;;

let A1C_HOL_SLICE = prove
 (list_mk_forall
   ([`k:A ring`; `w:A->real`; `dq:(a1c_gi->complex)->bool`;
     `q:a1c_gi->complex`; `y:a1c_gi`],
    mk_imp
     (`number_field (k:A ring) /\ real_embeddings k = {} /\
       w IN infinite_places k /\ a1c_family k dq /\ q IN dq /\
       (y:a1c_gi) IN
       group_carrier(general_linear_group(infinite_adele_ring k))`,
      mk_eq
       (`local_casimir_hol
          (\c. (q:a1c_gi->complex)
               (ring_matrix_mul (infinite_adele_ring (k:A ring))
                  (arch_inf_gl_incl_at k w c) y))
          (ring_matrix_1 complex_ring)`,
        a1c_cas a1c_slice_terms))),
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   ([`\c. (q:a1c_gi->complex)
          (ring_matrix_mul (infinite_adele_ring (k:A ring))
             (arch_inf_gl_incl_at k w c) y)`;
     `ring_matrix_1 complex_ring:complex^2^2`] @ a1c_slice_fns @
    a1c_slice_terms) A1C_LOCAL_CASIMIR_HOL_JETS) THEN
  REWRITE_TAC[A1C_MATRIX_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN TRY GEN_TAC THEN
  FIRST(map (fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN NO_TAC)
   (mapfilter (fun (fy,fx) ->
        match fy with Some f -> a1c_jet1_inst fx f | None -> fail())
      a1c_cas_pairs @
    mapfilter (fun (fy,fx) ->
        match fy with Some f -> a1c_jet2_inst fx f | None -> fail())
      a1c_cas_pairs @
    map a1c_core_inst [A1C_FLOW_H; A1C_FLOW_IH])));;

(* ------------------------------------------------------------------------- *)
(* The operators along flows of a member that vanishes off a compact set     *)
(* are continuous and vanish off it.                                         *)
(* ------------------------------------------------------------------------- *)

let A1C_CS_FLOW = prove
 (`!(mx:real->complex^2^2) ax (my:real->complex^2^2) ay (k:A ring) w d fa c.
        number_field k /\ real_embeddings k = {} /\ w IN infinite_places k /\
        a1c_family k d /\ fa IN d /\
        compact_in
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k)) c /\
        (!x. x IN group_carrier
               (general_linear_group(infinite_adele_ring k)) /\
             ~(x IN c)
             ==> fa x = Cx(&0)) /\
        a1c_flow mx ax /\ a1c_flow my ay
        ==> a1c_cs k c fa /\
            a1c_cs k c
             (a1c_ld k w (ring_mat2 (--(ay$1$1)) (--(ay$1$2))
                                    (--(ay$2$1)) (--(ay$2$2))) fa) /\
            a1c_cs k c
             (a1c_ld2 k w
               (ring_mat2 (--(ay$1$1)) (--(ay$1$2))
                          (--(ay$2$1)) (--(ay$2$2)))
               (ring_mat2 (--(ax$1$1)) (--(ax$1$2))
                          (--(ax$2$1)) (--(ax$2$2))) fa)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `nx:complex^2^2 =
    ring_mat2 (--((ax:complex^2^2)$1$1)) (--(ax$1$2))
              (--(ax$2$1)) (--(ax$2$2))` THEN
  ABBREV_TAC
   `ny:complex^2^2 =
    ring_mat2 (--((ay:complex^2^2)$1$1)) (--(ay$1$2))
              (--(ay$2$1)) (--(ay$2$2))` THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP A1C_ARCH_HAAR_GL2) THEN
  REWRITE_TAC[haar_measure] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `d:(a1c_gi->complex)->bool`;
                 `fa:a1c_gi->complex`; `ny:complex^2^2`; `nx:complex^2^2`]
     A1C_LD2_CONTINUOUS) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `d:(a1c_gi->complex)->bool`;
                 `fa:a1c_gi->complex`; `ny:complex^2^2`]
     A1C_LD_CONTINUOUS) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `d:(a1c_gi->complex)->bool`;
                 `fa:a1c_gi->complex`; `ny:complex^2^2`]
     A1C_FAMILY_DD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `mx:real->complex^2^2`;
                 `ax:complex^2^2`] A1C_FLOW_GROUP) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `my:real->complex^2^2`;
                 `ay:complex^2^2`] A1C_FLOW_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
        ~(x IN c)
        ==> a1c_ld (k:A ring) w ny fa x = Cx(&0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`general_linear_group(infinite_adele_ring (k:A ring)):(a1c_gi)group`;
      `general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology k):(a1c_gi)topology`;
      `\t:real. arch_inf_gl_incl_at (k:A ring) w
                  ((my:real->complex^2^2) t)`;
      `fa:a1c_gi->complex`; `a1c_ld (k:A ring) w ny fa (x:a1c_gi)`;
      `c:a1c_gi->bool`; `x:a1c_gi`] GROUP_FLOW_DERIVATIVE_SUPPORT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[A1C_GL_OPS] THEN EXPAND_TAC "ny" THEN
    MATCH_MP_TAC A1C_FLOW_LD THEN
    EXISTS_TAC `d:(a1c_gi->complex)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[a1c_cs] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group(infinite_adele_ring (k:A ring)):(a1c_gi)group`;
    `general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k):(a1c_gi)topology`;
    `\t:real. arch_inf_gl_incl_at (k:A ring) w
                ((mx:real->complex^2^2) t)`;
    `a1c_ld (k:A ring) w ny fa`;
    `a1c_ld2 (k:A ring) w ny nx fa (x:a1c_gi)`;
    `c:a1c_gi->bool`; `x:a1c_gi`] GROUP_FLOW_DERIVATIVE_SUPPORT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[A1C_GL_OPS] THEN EXPAND_TAC "nx" THEN
  MATCH_MP_TAC A1C_FLOW_LD2 THEN
  EXISTS_TAC `d:(a1c_gi->complex)->bool` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The two sides as combinations of ten integrals each, and the              *)
(* transposition of the whole operator.                                      *)
(* ------------------------------------------------------------------------- *)

let a1c_flow2_inst fx fy th =
  REWRITE_RULE[RING_MAT2_COMPONENT]
   (BETA_RULE(REWRITE_RULE[fx; fy]
     (ISPECL [a1c_flow_m fx; a1c_flow_a fx; a1c_flow_m fy; a1c_flow_a fy]
        th)));;

let a1c_mk_int =
  let it = `measure_integral (arch_haar_gl2 (k:A ring))
              :(a1c_gi->complex)->complex` in
  fun v body -> mk_comb(it,mk_abs(v,body));;

let a1c_mul_tm = `( * ):complex->complex->complex`;;

let a1c_test_body t =
  list_mk_comb(a1c_mul_tm,[`(q:a1c_gi->complex) x`; t])
and a1c_slice_body t =
  list_mk_comb(a1c_mul_tm,[t; `(fa:a1c_gi->complex) y`]);;

let a1c_test_ints =
  map (fun t -> a1c_mk_int `x:a1c_gi` (a1c_test_body t)) a1c_test_terms
and a1c_slice_ints =
  map (fun t -> a1c_mk_int `y:a1c_gi` (a1c_slice_body t)) a1c_slice_terms;;

let a1c_tt_hyp =
  `number_field (k:A ring) /\ real_embeddings k = {} /\
   w IN infinite_places k /\ a1c_family k d /\ fa IN d /\
   compact_in
    (general_linear_topology (infinite_adele_ring k)
       (infinite_adele_topology k)) c /\
   (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
        ~(x IN c)
        ==> fa x = Cx(&0)) /\
   a1c_family k dq /\ q IN dq`
and a1c_tt_vars =
  [`k:A ring`; `w:A->real`; `d:(a1c_gi->complex)->bool`;
   `fa:a1c_gi->complex`; `c:a1c_gi->bool`; `dq:(a1c_gi->complex)->bool`;
   `q:a1c_gi->complex`];;

let A1C_TEST_SIDE_INTEGRAL = prove
 (list_mk_forall(a1c_tt_vars,
    mk_imp(a1c_tt_hyp,
      mk_eq(a1c_mk_int `x:a1c_gi` (a1c_test_body(a1c_cas a1c_test_terms)),
            a1c_cas a1c_test_ints))),
  REPEAT STRIP_TAC THEN
  MAP_EVERY (fun (fy,fx) ->
     let f = match fy with Some f -> f | None -> fx in
     MP_TAC(SPECL [`k:A ring`; `w:A->real`; `d:(a1c_gi->complex)->bool`;
                   `fa:a1c_gi->complex`; `c:a1c_gi->bool`]
       (a1c_flow2_inst fx f A1C_CS_FLOW)) THEN
     ASM_REWRITE_TAC[] THEN TRY(DISCH_THEN STRIP_ASSUME_TAC))
    a1c_cas_pairs THEN
  SUBGOAL_THEN
   `continuous_map
     (general_linear_topology (infinite_adele_ring (k:A ring))
        (infinite_adele_topology k),euclidean) (q:a1c_gi->complex)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `a1c_family (k:A ring) dq` THEN REWRITE_TAC[a1c_family] THEN
    DISCH_THEN(MP_TAC o SPEC `q:a1c_gi->complex`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:a1c_gi->bool`; `q:a1c_gi->complex`]
    A1C_INT_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  A1C_DEEP_SIMP_TAC[A1C_CS_CLAUSES; ETA_AX]);;

let A1C_SLICE_SIDE_INTEGRAL = prove
 (list_mk_forall(a1c_tt_vars,
    mk_imp(a1c_tt_hyp,
      mk_eq(a1c_mk_int `y:a1c_gi`
              (a1c_slice_body(a1c_cas a1c_slice_terms)),
            a1c_cas a1c_slice_ints))),
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `w:A->real`; `d:(a1c_gi->complex)->bool`;
                `fa:a1c_gi->complex`; `c:a1c_gi->bool`]
    (a1c_flow2_inst A1C_FLOW_H A1C_FLOW_H A1C_CS_FLOW)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MAP_EVERY (fun (fy,fx) ->
     (match fy with
        Some f ->
          MP_TAC(REWRITE_RULE[fx]
           (ISPECL [`k:A ring`; `w:A->real`; `dq:(a1c_gi->complex)->bool`;
                    `q:a1c_gi->complex`; a1c_flow_m fx; a1c_flow_a fx;
                    a1c_flow_a f; `&0`] A1C_JET_CONTINUOUS_POINT))
      | None ->
          MP_TAC(ISPECL [`k:A ring`; `w:A->real`;
                         `dq:(a1c_gi->complex)->bool`; `q:a1c_gi->complex`;
                         a1c_flow_a fx] A1C_LD_CONTINUOUS)) THEN
     ASM_REWRITE_TAC[] THEN TRY(DISCH_THEN STRIP_ASSUME_TAC))
    a1c_cas_pairs THEN
  MP_TAC(ISPECL [`k:A ring`; `c:a1c_gi->bool`; `fa:a1c_gi->complex`]
    A1C_INT_CLAUSES_LEFT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  A1C_DEEP_SIMP_TAC
   [CONTINUOUS_MAP_VECTOR_ADD; CONTINUOUS_MAP_VECTOR_SUB;
    CONTINUOUS_MAP_COMPLEX_NEG_EUCLIDEAN; CONTINUOUS_MAP_COMPLEX_LMUL;
    ETA_AX]);;

(* The transposition: the integral of q against the left Casimir operator    *)
(* of fa is the integral of the operator of the slices of q against fa.      *)

let A1C_HAAR_CARRIER = prove
 (`!k:A ring.
        number_field k
        ==> measure_carrier (arch_haar_gl2 k) =
            group_carrier(general_linear_group(infinite_adele_ring k))`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP A1C_ARCH_HAAR_GL2) THEN
  REWRITE_TAC[TWYL_HAAR_MEASURE_CARRIER]);;

let A1C_CASIMIR_TRANSPOSE = prove
 (list_mk_forall(a1c_tt_vars,
    mk_imp(a1c_tt_hyp,
     `measure_integral (arch_haar_gl2 (k:A ring))
        (\y. (q:a1c_gi->complex) y *
             (if y IN group_carrier
                        (general_linear_group(infinite_adele_ring k))
              then arch_left_casimir k w fa y else Cx(&0))) =
      measure_integral (arch_haar_gl2 k)
        (\y. local_casimir_hol
               (\c. q(ring_matrix_mul (infinite_adele_ring k)
                        (arch_inf_gl_incl_at k w c) y))
               (ring_matrix_1 complex_ring) * fa y)`)),
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP A1C_HAAR_CARRIER) THEN
  TRANS_TAC EQ_TRANS (a1c_cas a1c_test_ints) THEN CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     (a1c_mk_int `x:a1c_gi` (a1c_test_body(a1c_cas a1c_test_terms))) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
       `(!x. x IN measure_carrier m ==> (f:A->complex) x = h x)
        ==> measure_integral m f = measure_integral m h`) THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:a1c_gi` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
      MATCH_MP_TAC A1C_LEFT_CASIMIR_EXPLICIT THEN
      EXISTS_TAC `d:(a1c_gi->complex)->bool` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC A1C_TEST_SIDE_INTEGRAL THEN
      MAP_EVERY EXISTS_TAC
       [`d:(a1c_gi->complex)->bool`; `c:a1c_gi->bool`;
        `dq:(a1c_gi->complex)->bool`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY (fun (fy,fx) ->
     (match fy with
        Some f ->
          MP_TAC(REWRITE_RULE[fx; f; RING_MAT2_COMPONENT]
           (ISPECL
             [`k:A ring`; `w:A->real`; `d:(a1c_gi->complex)->bool`;
              `fa:a1c_gi->complex`; `c:a1c_gi->bool`;
              `dq:(a1c_gi->complex)->bool`; `q:a1c_gi->complex`;
              a1c_flow_m fx; a1c_flow_a fx; a1c_flow_m f; a1c_flow_a f]
             A1C_FAMILY_TRANSPOSE_2))
      | None ->
          MP_TAC(REWRITE_RULE[fx; RING_MAT2_COMPONENT]
           (ISPECL
             [`k:A ring`; `w:A->real`; `d:(a1c_gi->complex)->bool`;
              `fa:a1c_gi->complex`; `c:a1c_gi->bool`;
              `dq:(a1c_gi->complex)->bool`; `q:a1c_gi->complex`;
              a1c_flow_m fx; a1c_flow_a fx]
             A1C_FAMILY_TRANSPOSE_1))) THEN
     ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC) a1c_cas_pairs THEN
  CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS
   (a1c_mk_int `y:a1c_gi` (a1c_slice_body(a1c_cas a1c_slice_terms))) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `(!x. x IN measure_carrier m ==> (f:A->complex) x = h x)
      ==> measure_integral m f = measure_integral m h`) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:a1c_gi` THEN DISCH_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC A1C_HOL_SLICE THEN
    EXISTS_TAC `dq:(a1c_gi->complex)->bool` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC A1C_SLICE_SIDE_INTEGRAL THEN
    MAP_EVERY EXISTS_TAC
     [`d:(a1c_gi->complex)->bool`; `c:a1c_gi->bool`;
      `dq:(a1c_gi->complex)->bool`] THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Smooth functions on GL2 of the infinite adeles: members of some class     *)
(* that is closed under the derivatives in all directions (a1c_smooth, a     *)
(* twelfth auxiliary notion), with the usual closure properties.             *)
(* ========================================================================= *)

let a1c_smooth = new_definition
 `a1c_smooth (k:A ring) (q:a1c_gi->complex) <=>
    ?d. a1c_family k d /\ q IN d`;;

let A1C_SMOOTH_ELIM = prove
 (`!(k:A ring) q.
        a1c_smooth k q
        ==> continuous_map
             (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k),euclidean) q /\
            !u. (!i j. u$i$j IN ring_carrier(infinite_adele_ring k))
                ==> a1c_smooth k (a1c_dd k u q) /\
                    !x. x IN group_carrier
                          (general_linear_group(infinite_adele_ring k))
                        ==> ((\t:real^1. q(a1c_line k x u (drop t)))
                             has_vector_derivative a1c_dd k u q x)
                            (at (lift(&0)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[a1c_smooth] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(a1c_gi->complex)->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o SPEC `q:a1c_gi->complex` o
    GEN_REWRITE_RULE I [a1c_family]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:a1c_gi` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:a1c_gi`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [EXISTS_TAC `d:(a1c_gi->complex)->bool` THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[a1c_dd; GSYM VECTOR_DERIVATIVE_WORKS] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* A set d0 of continuous functions in which every member has, in every      *)
(* direction, a derivative that agrees on the group with a member: the       *)
(* functions that agree on the group with a member of d0 are smooth.         *)

let A1C_SMOOTH_INTRO = prove
 (`!(k:A ring) (d0:(a1c_gi->complex)->bool).
        number_field k /\
        (!p. p IN d0
             ==> continuous_map
                  (general_linear_topology (infinite_adele_ring k)
                     (infinite_adele_topology k),euclidean) p) /\
        (!p u. p IN d0 /\
               (!i j. u$i$j IN ring_carrier(infinite_adele_ring k))
               ==> ?p'. p' IN d0 /\
                        !x. x IN group_carrier
                              (general_linear_group(infinite_adele_ring k))
                            ==> ((\t:real^1. p(a1c_line k x u (drop t)))
                                 has_vector_derivative p' x)
                                (at (lift(&0))))
        ==> !q q0. q0 IN d0 /\
                   (!x. x IN group_carrier
                          (general_linear_group(infinite_adele_ring k))
                        ==> q x = q0 x)
                   ==> a1c_smooth k q`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "cont") (LABEL_TAC "der"))) THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[a1c_smooth] THEN
  EXISTS_TAC
   `{p:a1c_gi->complex |
     ?p0. p0 IN d0 /\
          !x. x IN group_carrier
                (general_linear_group(infinite_adele_ring (k:A ring)))
              ==> p x = p0 x}` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `q0:a1c_gi->complex` THEN
    ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[a1c_family; IN_ELIM_THM] THEN
  X_GEN_TAC `p:a1c_gi->complex` THEN
  DISCH_THEN(X_CHOOSE_THEN `p0:a1c_gi->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq"))) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN EXISTS_TAC `p0:a1c_gi->complex` THEN
    ASM_SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  X_GEN_TAC `u:a1c_gi` THEN DISCH_TAC THEN
  USE_THEN "der" (MP_TAC o SPECL [`p0:a1c_gi->complex`; `u:a1c_gi`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p1:a1c_gi->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d0"))) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier
          (general_linear_group(infinite_adele_ring (k:A ring)))
        ==> ((\t:real^1. (p:a1c_gi->complex)(a1c_line k x u (drop t)))
             has_vector_derivative (p1:a1c_gi->complex) x) (at (lift(&0)))`
  (LABEL_TAC "dp") THENL
   [X_GEN_TAC `x:a1c_gi` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `x:a1c_gi`; `u:a1c_gi`]
      GL_INFINITE_ADELE_LINE_OPEN) THEN
    ASM_REWRITE_TAC[GSYM a1c_line] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "op"))) THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_AT THEN
    MAP_EVERY EXISTS_TAC
     [`\t:real^1. (p0:a1c_gi->complex)(a1c_line (k:A ring) x u (drop t))`;
      `e:real`] THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `t:real^1` THEN
    REWRITE_TAC[dist; NORM_REAL; GSYM drop; DROP_SUB; LIFT_DROP;
                REAL_SUB_RZERO] THEN
    DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    USE_THEN "eq" MATCH_MP_TAC THEN USE_THEN "op" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:a1c_gi` THEN DISCH_TAC THEN
    USE_THEN "dp" (MP_TAC o SPEC `x:a1c_gi`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[differentiable; has_vector_derivative] THEN MESON_TAC[];
    EXISTS_TAC `p1:a1c_gi->complex` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:a1c_gi` THEN DISCH_TAC THEN REWRITE_TAC[a1c_dd] THEN
    MATCH_MP_TAC VECTOR_DERIVATIVE_AT THEN
    USE_THEN "dp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* The vector derivative of a finite sum over 1..n.                          *)

let HAS_VECTOR_DERIVATIVE_VSUM_NUMSEG = prove
 (`!(f:num->real^1->real^N) f' net n.
        (!i. 1 <= i /\ i <= n
             ==> ((\t. f i t) has_vector_derivative f' i) net)
        ==> ((\t. vsum (1..n) (\i. f i t)) has_vector_derivative
             vsum (1..n) f') net`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ARITH_EQ; HAS_VECTOR_DERIVATIVE_CONST;
              ARITH_RULE `1 <= SUC n`] THEN
  DISCH_TAC THEN MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_ADD THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC]);;

(* Constants and the entries at the complex embeddings are smooth.           *)

let A1C_LINE_GI_ENTRY = prove
 (`!(k:A ring) (x:a1c_gi) (u:a1c_gi) s i j t.
        s IN complex_embeddings k /\ 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
        ==> ((a1c_line k x u t)$i$j) s = (x$i$j) s + Cx t * (u$i$j) s`,
  SIMP_TAC[A1C_LINE_ENTRY]);;

let A1C_SMOOTH_CONST = prove
 (`!(k:A ring) c. number_field k ==> a1c_smooth k (\x. c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `{p:a1c_gi->complex | ?c. p = \x. c}`]
    A1C_SMOOTH_INTRO) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV];
      REPEAT STRIP_TAC THEN EXISTS_TAC `\x:a1c_gi. Cx(&0)` THEN
      CONJ_TAC THENL [EXISTS_TAC `Cx(&0)` THEN REFL_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[GSYM COMPLEX_VEC_0; HAS_VECTOR_DERIVATIVE_CONST]];
    DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `\x:a1c_gi. (c:complex)` THEN
    REWRITE_TAC[] THEN EXISTS_TAC `c:complex` THEN REFL_TAC]);;

let A1C_SMOOTH_ENTRY = prove
 (`!(k:A ring) s i j.
        number_field k /\ s IN complex_embeddings k /\
        1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
        ==> a1c_smooth k (\x. (x$i$j) s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `{p:a1c_gi->complex | p = (\x. (x$i$j) (s:A->complex)) \/
                          ?c. p = \x. c}`]
    A1C_SMOOTH_INTRO) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV;
                   A1C_GI_ENTRY_CONTINUOUS];
      REPEAT STRIP_TAC THENL
       [EXISTS_TAC `\x:a1c_gi. ((u:a1c_gi)$i$j) (s:A->complex)` THEN
        CONJ_TAC THENL
         [DISJ2_TAC THEN EXISTS_TAC `((u:a1c_gi)$i$j) (s:A->complex)` THEN
          REFL_TAC;
          ALL_TAC] THEN
        X_GEN_TAC `x:a1c_gi` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[A1C_LINE_GI_ENTRY] THEN
        WCAS_VDIFF_TAC [] THEN CONV_TAC COMPLEX_RING;
        EXISTS_TAC `\x:a1c_gi. Cx(&0)` THEN
        CONJ_TAC THENL
         [DISJ2_TAC THEN EXISTS_TAC `Cx(&0)` THEN REFL_TAC; ALL_TAC] THEN
        ASM_REWRITE_TAC[GSYM COMPLEX_VEC_0; HAS_VECTOR_DERIVATIVE_CONST]]];
    DISCH_THEN MATCH_MP_TAC THEN
    EXISTS_TAC `\x:a1c_gi. (x$i$j) (s:A->complex)` THEN REWRITE_TAC[]]);;

(* The line at the parameter 0, and the three parts of A1C_SMOOTH_ELIM.      *)

let A1C_LINE_0 = prove
 (`!(k:A ring) (x:a1c_gi) (u:a1c_gi).
        ring_matrix (infinite_adele_ring k) x /\
        (!i j. u$i$j IN ring_carrier(infinite_adele_ring k))
        ==> a1c_line k x u (&0) = x`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INFINITE_ADELE_MATRIX_EQ THEN
  EXISTS_TAC `k:A ring` THEN ASM_SIMP_TAC[A1C_LINE_MATRIX] THEN
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [A1C_MAT2_EQ] THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH;
               A1C_LINE_ENTRY] THEN
  CONV_TAC COMPLEX_RING);;

let A1C_SMOOTH_CONTINUOUS = prove
 (`!(k:A ring) q.
        a1c_smooth k q
        ==> continuous_map
             (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k),euclidean) q`,
  SMT_TAC[A1C_SMOOTH_ELIM]);;

let A1C_SMOOTH_DD = prove
 (`!(k:A ring) q u.
        a1c_smooth k q /\
        (!i j. u$i$j IN ring_carrier(infinite_adele_ring k))
        ==> a1c_smooth k (a1c_dd k u q)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `u:a1c_gi` o CONJUNCT2 o
    MATCH_MP A1C_SMOOTH_ELIM) THEN
  ASM_SIMP_TAC[]);;

let A1C_SMOOTH_HVD = prove
 (`!(k:A ring) q u x.
        a1c_smooth k q /\
        (!i j. u$i$j IN ring_carrier(infinite_adele_ring k)) /\
        x IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> ((\t:real^1. q(a1c_line k x u (drop t)))
             has_vector_derivative a1c_dd k u q x) (at (lift(&0)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `u:a1c_gi` o CONJUNCT2 o
    MATCH_MP A1C_SMOOTH_ELIM) THEN
  ASM_SIMP_TAC[]);;

(* The values at the point of the line at the parameter 0, for the product   *)
(* rule.                                                                     *)

let A1C_LINE_LIFT_0 = prove
 (`!(k:A ring) (x:a1c_gi) (u:a1c_gi).
        x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
        (!i j. u$i$j IN ring_carrier(infinite_adele_ring k))
        ==> a1c_line k x u (drop(lift(&0))) = x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
  MATCH_MP_TAC A1C_LINE_0 THEN ASM_SIMP_TAC[A1C_GI_MATRIX]);;

let A1C_SMOOTH_ADD = prove
 (`!(k:A ring) p1 p2.
        number_field k /\ a1c_smooth k p1 /\ a1c_smooth k p2
        ==> a1c_smooth k (\x. p1 x + p2 x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `{p:a1c_gi->complex |
      ?q1 q2. a1c_smooth (k:A ring) q1 /\ a1c_smooth k q2 /\
              p = \x. q1 x + q2 x}`] A1C_SMOOTH_INTRO) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_ADD THEN
      ASM_SIMP_TAC[ETA_AX; A1C_SMOOTH_CONTINUOUS];
      REPEAT STRIP_TAC THEN
      EXISTS_TAC
       `\x:a1c_gi. a1c_dd (k:A ring) u q1 x + a1c_dd k u q2 x` THEN
      CONJ_TAC THENL
       [MAP_EVERY EXISTS_TAC
         [`a1c_dd (k:A ring) u q1`; `a1c_dd (k:A ring) u q2`] THEN
        ASM_SIMP_TAC[A1C_SMOOTH_DD];
        X_GEN_TAC `x:a1c_gi` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_ADD THEN CONJ_TAC THEN
        MATCH_MP_TAC A1C_SMOOTH_HVD THEN ASM_REWRITE_TAC[]]];
    DISCH_THEN MATCH_MP_TAC THEN
    EXISTS_TAC `\x:a1c_gi. (p1:a1c_gi->complex) x + p2 x` THEN
    REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`p1:a1c_gi->complex`; `p2:a1c_gi->complex`] THEN
    ASM_REWRITE_TAC[]]);;

(* Products: the class of the finite sums of products of smooth functions.   *)

let A1C_VSUM_SPLIT_COND = prove
 (`!(a:num->complex) b n.
        vsum (1..n) (\i. a i + b i) =
        vsum (1..n + n) (\i. if i <= n then a i else b (i - n))`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[VSUM_ADD; FINITE_NUMSEG; VSUM_ADD_SPLIT;
           ARITH_RULE `1 <= n + 1`] THEN
  BINOP_TAC THENL
   [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN SIMP_TAC[];
    ONCE_REWRITE_TAC[ARITH_RULE `n + 1 = 1 + n`] THEN
    REWRITE_TAC[VSUM_OFFSET] THEN MATCH_MP_TAC VSUM_EQ_NUMSEG THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= i ==> ~(i + n <= n)`; ADD_SUB]]);;

let A1C_SMOOTH_MUL = prove
 (`!(k:A ring) p1 p2.
        number_field k /\ a1c_smooth k p1 /\ a1c_smooth k p2
        ==> a1c_smooth k (\x. p1 x * p2 x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `{p:a1c_gi->complex |
      ?n (f:num->a1c_gi->complex) (h:num->a1c_gi->complex).
         (!i. a1c_smooth (k:A ring) (f i)) /\ (!i. a1c_smooth k (h i)) /\
         p = \x. vsum (1..n) (\i. f i x * h i x)}`] A1C_SMOOTH_INTRO) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_VSUM THEN
      REWRITE_TAC[FINITE_NUMSEG] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
      ASM_SIMP_TAC[ETA_AX; A1C_SMOOTH_CONTINUOUS];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    EXISTS_TAC
     `\x:a1c_gi.
        vsum (1..n + n)
         (\i. (if i <= n then (f:num->a1c_gi->complex) i
               else a1c_dd (k:A ring) u (f (i - n))) x *
              (if i <= n then a1c_dd k u ((h:num->a1c_gi->complex) i)
               else h (i - n)) x)` THEN
    CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC
       [`n + n:num`;
        `\i. if i <= n then (f:num->a1c_gi->complex) i
             else a1c_dd (k:A ring) u (f (i - n))`;
        `\i. if i <= n then a1c_dd (k:A ring) u
                              ((h:num->a1c_gi->complex) i)
             else h (i - n)`] THEN
      REWRITE_TAC[] THEN CONJ_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[A1C_SMOOTH_DD];
      ALL_TAC] THEN
    X_GEN_TAC `x:a1c_gi` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `vsum (1..n + n)
       (\i. (if i <= n then (f:num->a1c_gi->complex) i
             else a1c_dd (k:A ring) u (f (i - n))) x *
            (if i <= n then a1c_dd k u ((h:num->a1c_gi->complex) i)
             else h (i - n)) x) =
      vsum (1..n)
       (\i. f i x * a1c_dd k u (h i) x + a1c_dd k u (f i) x * h i x)`
    SUBST1_TAC THENL
     [REWRITE_TAC[A1C_VSUM_SPLIT_COND] THEN MATCH_MP_TAC VSUM_EQ_NUMSEG THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\(i:num) (t:real^1).
          (f:num->a1c_gi->complex) i (a1c_line (k:A ring) x u (drop t)) *
          (h:num->a1c_gi->complex) i (a1c_line k x u (drop t))`;
      `\i:num. (f:num->a1c_gi->complex) i x * a1c_dd (k:A ring) u (h i) x +
               a1c_dd k u (f i) x * (h:num->a1c_gi->complex) i x`;
      `at (lift(&0))`; `n:num`] HAS_VECTOR_DERIVATIVE_VSUM_NUMSEG) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `(f:num->a1c_gi->complex) i`; `u:a1c_gi`;
                   `x:a1c_gi`] A1C_SMOOTH_HVD) THEN
    MP_TAC(ISPECL [`k:A ring`; `(h:num->a1c_gi->complex) i`; `u:a1c_gi`;
                   `x:a1c_gi`] A1C_SMOOTH_HVD) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    WCAS_VDIFF_TAC [] THEN ASM_SIMP_TAC[A1C_LINE_LIFT_0];
    DISCH_THEN MATCH_MP_TAC THEN
    EXISTS_TAC
     `\x:a1c_gi. vsum (1..1)
                  (\i:num. (p1:a1c_gi->complex) x * (p2:a1c_gi->complex) x)`
    THEN REWRITE_TAC[VSUM_SING_NUMSEG] THEN
    MAP_EVERY EXISTS_TAC
     [`1`; `\i:num. (p1:a1c_gi->complex)`; `\i:num. (p2:a1c_gi->complex)`]
    THEN ASM_REWRITE_TAC[VSUM_SING_NUMSEG]]);;

let A1C_SMOOTH_NEG = prove
 (`!(k:A ring) p.
        number_field k /\ a1c_smooth k p ==> a1c_smooth k (\x. --(p x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:a1c_gi. --((p:a1c_gi->complex) x)) = (\x. Cx(-- &1) * p x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; CX_NEG; COMPLEX_MUL_LNEG; COMPLEX_MUL_LID];
    MATCH_MP_TAC A1C_SMOOTH_MUL THEN
    ASM_SIMP_TAC[A1C_SMOOTH_CONST; ETA_AX]]);;

let A1C_SMOOTH_SUB = prove
 (`!(k:A ring) p1 p2.
        number_field k /\ a1c_smooth k p1 /\ a1c_smooth k p2
        ==> a1c_smooth k (\x. p1 x - p2 x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[complex_sub] THEN
  MATCH_MP_TAC A1C_SMOOTH_ADD THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC A1C_SMOOTH_NEG THEN ASM_REWRITE_TAC[]);;

let A1C_SMOOTH_CNJ = prove
 (`!(k:A ring) p.
        number_field k /\ a1c_smooth k p ==> a1c_smooth k (\x. cnj(p x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `{r:a1c_gi->complex |
      ?q1. a1c_smooth (k:A ring) q1 /\ r = \x. cnj(q1 x)}`]
    A1C_SMOOTH_INTRO) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_CNJ THEN
      ASM_SIMP_TAC[ETA_AX; A1C_SMOOTH_CONTINUOUS];
      REPEAT STRIP_TAC THEN
      EXISTS_TAC `\x:a1c_gi. cnj(a1c_dd (k:A ring) u q1 x)` THEN
      CONJ_TAC THENL
       [EXISTS_TAC `a1c_dd (k:A ring) u q1` THEN
        ASM_SIMP_TAC[A1C_SMOOTH_DD];
        X_GEN_TAC `x:a1c_gi` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_CNJ THEN
        MATCH_MP_TAC A1C_SMOOTH_HVD THEN ASM_REWRITE_TAC[]]];
    DISCH_THEN MATCH_MP_TAC THEN
    EXISTS_TAC `\x:a1c_gi. cnj((p:a1c_gi->complex) x)` THEN
    REWRITE_TAC[] THEN EXISTS_TAC `p:a1c_gi->complex` THEN
    ASM_REWRITE_TAC[]]);;

let A1C_SMOOTH_CEXP = prove
 (`!(k:A ring) q.
        number_field k /\ a1c_smooth k q ==> a1c_smooth k (\x. cexp(q x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `{r:a1c_gi->complex |
      ?p1. a1c_smooth (k:A ring) p1 /\
           r = \x. p1 x * cexp((q:a1c_gi->complex) x)}`]
    A1C_SMOOTH_INTRO) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[ETA_AX; A1C_SMOOTH_CONTINUOUS];
        MATCH_MP_TAC CONTINUOUS_MAP_CEXP THEN
        ASM_SIMP_TAC[ETA_AX; A1C_SMOOTH_CONTINUOUS]];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    EXISTS_TAC
     `\x:a1c_gi. (a1c_dd (k:A ring) u p1 x + p1 x * a1c_dd k u q x) *
                 cexp((q:a1c_gi->complex) x)` THEN
    CONJ_TAC THENL
     [EXISTS_TAC
       `\x:a1c_gi. a1c_dd (k:A ring) u p1 x + p1 x * a1c_dd k u q x` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC A1C_SMOOTH_ADD THEN
      ASM_SIMP_TAC[ETA_AX; A1C_SMOOTH_DD] THEN
      MATCH_MP_TAC A1C_SMOOTH_MUL THEN
      ASM_SIMP_TAC[ETA_AX; A1C_SMOOTH_DD];
      ALL_TAC] THEN
    X_GEN_TAC `x:a1c_gi` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `p1:a1c_gi->complex`; `u:a1c_gi`;
                   `x:a1c_gi`] A1C_SMOOTH_HVD) THEN
    MP_TAC(ISPECL [`k:A ring`; `q:a1c_gi->complex`; `u:a1c_gi`;
                   `x:a1c_gi`] A1C_SMOOTH_HVD) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    WCAS_VDIFF_TAC [] THEN ASM_SIMP_TAC[A1C_LINE_LIFT_0] THEN
    CONV_TAC COMPLEX_RING;
    DISCH_THEN MATCH_MP_TAC THEN
    EXISTS_TAC `\x:a1c_gi. Cx(&1) * cexp((q:a1c_gi->complex) x)` THEN
    REWRITE_TAC[COMPLEX_MUL_LID] THEN
    EXISTS_TAC `\x:a1c_gi. Cx(&1)` THEN
    ASM_SIMP_TAC[A1C_SMOOTH_CONST; COMPLEX_MUL_LID]]);;

(* Inverses of smooth functions without zeros on the group: the class of     *)
(* the functions p / q^n.                                                    *)

let A1C_INV_POW_ARITH = prove
 (`!(p:complex) dp qx dq n.
        ~(qx = Cx(&0))
        ==> p * (Cx(&n) * (Cx(&1) / qx) pow (n - 1) *
                 (Cx(&0) * qx - Cx(&1) * dq) / qx pow 2) +
            dp * (Cx(&1) / qx) pow n =
            (dp * qx - Cx(&n) * p * dq) * (Cx(&1) / qx) pow (n + 1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THENL
   [REWRITE_TAC[ARITH; complex_pow; COMPLEX_POW_1] THEN
    POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD;
    REWRITE_TAC[SUC_SUB1; GSYM ADD1; complex_pow] THEN
    SPEC_TAC(`(Cx(&1) / qx) pow n'`,`wm:complex`) THEN
    SPEC_TAC(`Cx(&(SUC n'))`,`cn:complex`) THEN
    POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD]);;

let A1C_SMOOTH_INV = prove
 (`!(k:A ring) q.
        number_field k /\ a1c_smooth k q /\
        (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
             ==> ~(q x = Cx(&0)))
        ==> a1c_smooth k (\x. inv(q x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `{r:a1c_gi->complex |
      ?p1 n. a1c_smooth (k:A ring) p1 /\
             r = \x. p1 x * (Cx(&1) / (q:a1c_gi->complex) x) pow n}`]
    A1C_SMOOTH_INTRO) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[ETA_AX; A1C_SMOOTH_CONTINUOUS]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_POW THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_DIV THEN
      ASM_SIMP_TAC[ETA_AX; A1C_SMOOTH_CONTINUOUS; CONTINUOUS_MAP_CONST;
                   TOPSPACE_EUCLIDEAN; IN_UNIV;
                   TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    EXISTS_TAC
     `\x:a1c_gi. (a1c_dd (k:A ring) u p1 x * q x -
                  Cx(&n) * p1 x * a1c_dd k u q x) *
                 (Cx(&1) / (q:a1c_gi->complex) x) pow (n + 1)` THEN
    CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC
       [`\x:a1c_gi. a1c_dd (k:A ring) u p1 x * (q:a1c_gi->complex) x -
                    Cx(&n) * p1 x * a1c_dd k u q x`; `n + 1`] THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC A1C_SMOOTH_SUB THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
      MATCH_MP_TAC A1C_SMOOTH_MUL THEN
      ASM_SIMP_TAC[ETA_AX; A1C_SMOOTH_DD; A1C_SMOOTH_CONST] THEN
      MATCH_MP_TAC A1C_SMOOTH_MUL THEN
      ASM_SIMP_TAC[ETA_AX; A1C_SMOOTH_DD];
      ALL_TAC] THEN
    X_GEN_TAC `x:a1c_gi` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `p1:a1c_gi->complex`; `u:a1c_gi`;
                   `x:a1c_gi`] A1C_SMOOTH_HVD) THEN
    MP_TAC(ISPECL [`k:A ring`; `q:a1c_gi->complex`; `u:a1c_gi`;
                   `x:a1c_gi`] A1C_SMOOTH_HVD) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    WCAS_VDIFF_TAC [] THEN ASM_SIMP_TAC[A1C_LINE_LIFT_0] THEN
    MATCH_MP_TAC A1C_INV_POW_ARITH THEN ASM_SIMP_TAC[];
    DISCH_THEN MATCH_MP_TAC THEN
    EXISTS_TAC
     `\x:a1c_gi. Cx(&1) * (Cx(&1) / (q:a1c_gi->complex) x) pow 1` THEN
    CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`\x:a1c_gi. Cx(&1)`; `1`] THEN
      ASM_SIMP_TAC[A1C_SMOOTH_CONST];
      REWRITE_TAC[COMPLEX_POW_1; complex_div; COMPLEX_MUL_LID]]]);;

let A1C_SMOOTH_DIV = prove
 (`!(k:A ring) p q.
        number_field k /\ a1c_smooth k p /\ a1c_smooth k q /\
        (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
             ==> ~(q x = Cx(&0)))
        ==> a1c_smooth k (\x. p x / q x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[complex_div] THEN
  MATCH_MP_TAC A1C_SMOOTH_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC A1C_SMOOTH_INV THEN ASM_REWRITE_TAC[]);;

let A1C_SMOOTH_CPRODUCT = prove
 (`!(k:A ring) (f:B->a1c_gi->complex) s.
        number_field k /\ FINITE s /\ (!v. v IN s ==> a1c_smooth k (f v))
        ==> a1c_smooth k (\x. cproduct s (\v. f v x))`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[CPRODUCT_CLAUSES; A1C_SMOOTH_CONST; FORALL_IN_INSERT] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC A1C_SMOOTH_MUL THEN
  ASM_SIMP_TAC[ETA_AX]);;

(* A tactic for the smoothness of explicit expressions; conditions "no       *)
(* zero on the group" of quotients are left.                                 *)

let rec A1C_SMOOTH_TAC gl =
  (FIRST
    [MATCH_MP_TAC A1C_SMOOTH_CONST THEN ASM_REWRITE_TAC[] THEN NO_TAC;
     MATCH_MP_TAC A1C_SMOOTH_ENTRY THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
     REWRITE_TAC[ETA_AX] THEN FIRST_ASSUM ACCEPT_TAC;
     MATCH_MP_TAC A1C_SMOOTH_ADD THEN ASM_REWRITE_TAC[] THEN
     REPEAT CONJ_TAC THEN A1C_SMOOTH_TAC;
     MATCH_MP_TAC A1C_SMOOTH_SUB THEN ASM_REWRITE_TAC[] THEN
     REPEAT CONJ_TAC THEN A1C_SMOOTH_TAC;
     MATCH_MP_TAC A1C_SMOOTH_NEG THEN ASM_REWRITE_TAC[] THEN
     A1C_SMOOTH_TAC;
     MATCH_MP_TAC A1C_SMOOTH_MUL THEN ASM_REWRITE_TAC[] THEN
     REPEAT CONJ_TAC THEN A1C_SMOOTH_TAC;
     MATCH_MP_TAC A1C_SMOOTH_CNJ THEN ASM_REWRITE_TAC[] THEN
     A1C_SMOOTH_TAC;
     MATCH_MP_TAC A1C_SMOOTH_CEXP THEN ASM_REWRITE_TAC[] THEN
     A1C_SMOOTH_TAC;
     MATCH_MP_TAC A1C_SMOOTH_DIV THEN ASM_REWRITE_TAC[] THEN
     CONJ_TAC THENL
      [A1C_SMOOTH_TAC; CONJ_TAC THENL [A1C_SMOOTH_TAC; ALL_TAC]];
     ALL_TAC]) gl;;

(* ========================================================================= *)
(* The terms of the theta lift at the infinite places. First the factor at   *)
(* one place as an explicit function of the complex matrix z of the point    *)
(* there (a1c_gfac, a thirteenth auxiliary notion): the norm of det z times  *)
(* the Gaussian of the parameter (xm,(h1,h2)) . (z,(det z,1)) . (0,1,1) at   *)
(* (z1,z2).                                                                  *)
(* ========================================================================= *)

let a1c_gfac = new_definition
 `a1c_gfac (xm:complex^2^2) (h1:complex) (h2:complex) (z1:complex)
           (z2:complex) (z:complex^2^2) =
    Cx(norm h1 * norm h2) *
    ((z$1$1 * z$2$2 - z$1$2 * z$2$1) *
     cnj(z$1$1 * z$2$2 - z$1$2 * z$2$1)) /
    ((ring_matrix_mul complex_ring xm z)$2$1 *
     cnj((ring_matrix_mul complex_ring xm z)$2$1) +
     (ring_matrix_mul complex_ring xm z)$2$2 *
     cnj((ring_matrix_mul complex_ring xm z)$2$2)) *
    cexp(((Cx(&2 * pi) * ii * (z1 * z2)) *
          ((ring_matrix_mul complex_ring xm z)$1$1 *
           cnj((ring_matrix_mul complex_ring xm z)$2$1) +
           (ring_matrix_mul complex_ring xm z)$1$2 *
           cnj((ring_matrix_mul complex_ring xm z)$2$2)) +
          (Cx(&2 * pi) * ii * cnj(z1 * z2)) *
          ((ring_matrix_mul complex_ring xm z)$2$1 *
           cnj((ring_matrix_mul complex_ring xm z)$1$1) +
           (ring_matrix_mul complex_ring xm z)$2$2 *
           cnj((ring_matrix_mul complex_ring xm z)$1$2)) -
          (Cx(&2 * pi * norm h1 pow 2 * norm z1 pow 2) *
           ((z$1$1 * z$2$2 - z$1$2 * z$2$1) *
            cnj(z$1$1 * z$2$2 - z$1$2 * z$2$1)) +
           Cx(&2 * pi * norm h2 pow 2 * norm z2 pow 2))) /
         ((ring_matrix_mul complex_ring xm z)$2$1 *
          cnj((ring_matrix_mul complex_ring xm z)$2$1) +
          (ring_matrix_mul complex_ring xm z)$2$2 *
          cnj((ring_matrix_mul complex_ring xm z)$2$2)))`;;

(* The constants of the explicit Gaussian in terms of det z.                 *)

let A1C_GFAC_CONST_1 = prove
 (`!(h1:complex) (h2:complex) (dz:complex).
        Cx(norm dz) *
        Cx(sqrt((&1 * norm(h1 * dz) pow 2) * (&1 * norm h2 pow 2))) =
        Cx(norm h1 * norm h2) * (dz * cnj dz)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[REAL_MUL_LID; COMPLEX_NORM_MUL; GSYM REAL_POW_MUL] THEN
  SIMP_TAC[POW_2_SQRT; REAL_LE_MUL; NORM_POS_LE] THEN
  REWRITE_TAC[GSYM WARC_CX_NORM_POW_2; GSYM CX_MUL; CX_INJ] THEN
  REAL_ARITH_TAC);;

let A1C_GFAC_CONST_2 = prove
 (`!(h1:complex) (h2:complex) (dz:complex) (z1:complex) (z2:complex).
        Cx(&2 * pi *
           (&1 * norm(h1 * dz) pow 2 * norm z1 pow 2 +
            &1 * norm h2 pow 2 * norm z2 pow 2)) =
        Cx(&2 * pi * norm h1 pow 2 * norm z1 pow 2) * (dz * cnj dz) +
        Cx(&2 * pi * norm h2 pow 2 * norm z2 pow 2)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[REAL_MUL_LID; COMPLEX_NORM_MUL; REAL_POW_MUL] THEN
  REWRITE_TAC[GSYM WARC_CX_NORM_POW_2; GSYM CX_MUL; GSYM CX_ADD; CX_INJ] THEN
  REAL_ARITH_TAC);;

let A1C_GFAC_CONG = prove
 (`!(a:complex) k d w a' k' d' w'.
        a * k = a' * k' /\ d = d' /\ w = w'
        ==> a * k / d * cexp(w / d) = a' * k' / d' * cexp(w' / d')`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[complex_div; COMPLEX_MUL_ASSOC] THEN ASM_REWRITE_TAC[]);;

let A1C_GFAC = prove
 (`!(xm:complex^2^2) h1 h2 z1 z2 (z:complex^2^2).
        ~(h1 = Cx(&0)) /\ ~(h2 = Cx(&0)) /\
        ring_matrix_det complex_ring xm = h1 * h2 /\
        ~(ring_matrix_det complex_ring z = Cx(&0))
        ==> Cx(norm(ring_matrix_det complex_ring z)) *
            weil_arch_gauss (&1)
             (weil_arch_act (xm,(h1,h2))
               (weil_arch_act (z,(ring_matrix_det complex_ring z,Cx(&1)))
                  (Cx(&0),&1,&1)))
             (z1,z2) =
            a1c_gfac xm h1 h2 z1 z2 z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`xm:complex^2^2`; `z:complex^2^2`; `(h1:complex),(h2:complex)`;
    `ring_matrix_det complex_ring (z:complex^2^2),Cx(&1)`;
    `Cx(&0)`; `&1`; `&1`] WEIL_ARCH_ACT) THEN
  ASM_REWRITE_TAC[FST; SND; REAL_LT_01; COMPLEX_MUL_RID; CX_INJ;
                  REAL_OF_NUM_EQ; ARITH_EQ] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  SIMP_TAC[WCAS_GAUSS_ACT_EXPLICIT; REAL_LT_01] THEN
  REWRITE_TAC[a1c_gfac; FST; SND] THEN
  MATCH_MP_TAC A1C_GFAC_CONG THEN
  REWRITE_TAC[WCAS_MATRIX_DET; A1C_GFAC_CONST_1; A1C_GFAC_CONST_2;
              COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; COMPLEX_ADD_LID;
              COMPLEX_ADD_RID; REAL_MUL_LID; COMPLEX_MUL_RID]);;

(* The denominator has no zero: the second row of a product of invertible    *)
(* matrices is not zero.                                                     *)

let A1C_ROW_NZ = prove
 (`!x11 x12 x21 x22 z11 z12 z21 z22:complex.
        ~(x11 * x22 - x12 * x21 = Cx(&0)) /\
        ~(z11 * z22 - z12 * z21 = Cx(&0))
        ==> ~((x21 * z11 + x22 * z21) * cnj(x21 * z11 + x22 * z21) +
              (x21 * z12 + x22 * z22) * cnj(x21 * z12 + x22 * z22) =
              Cx(&0))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM WARC_CX_NORM_POW_2; GSYM CX_ADD; CX_INJ] THEN
  SIMP_TAC[REAL_LE_POW_2; REAL_ARITH
   `&0 <= a /\ &0 <= b ==> (a + b = &0 <=> a = &0 /\ b = &0)`] THEN
  REWRITE_TAC[REAL_POW_EQ_0; COMPLEX_NORM_ZERO; ARITH_EQ] THEN
  CONV_TAC COMPLEX_FIELD);;

(* A product over the infinite places of factors a1c_gfac of the matrices    *)
(* of the point at the places, times a constant, is smooth.                  *)

let A1C_GTERM_SMOOTH = prove
 (`!(k:A ring) (xv:(A->real)->complex^2^2) h1 h2 z1 z2 fv.
        number_field k /\ real_embeddings k = {} /\
        (!v. v IN infinite_places k
             ==> ~(ring_matrix_det complex_ring (xv v) = Cx(&0)))
        ==> a1c_smooth k
             (\y. fv *
                  cproduct (infinite_places k)
                   (\v. a1c_gfac (xv v) (h1 v) (h2 v) (z1 v) (z2 v)
                         (ring_matrix_map
                           (\a:(A->complex)->complex.
                               a (infinite_place_embedding k v)) y)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC A1C_SMOOTH_MUL THEN
  ASM_SIMP_TAC[A1C_SMOOTH_CONST] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\(v:A->real) (y:a1c_gi).
        a1c_gfac ((xv:(A->real)->complex^2^2) v) (h1 v) (h2 v) (z1 v) (z2 v)
          (ring_matrix_map
            (\a:(A->complex)->complex.
                a (infinite_place_embedding (k:A ring) v)) y)`;
    `infinite_places (k:A ring)`] A1C_SMOOTH_CPRODUCT) THEN
  ASM_SIMP_TAC[FINITE_INFINITE_PLACES] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] A1C_PLACE_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:A->real`) THEN
  ASM_REWRITE_TAC[WCAS_MATRIX_DET] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> ~((((x:a1c_gi)$1$1) (infinite_place_embedding (k:A ring) v)) *
              ((x$2$2) (infinite_place_embedding k v)) -
              ((x$1$2) (infinite_place_embedding k v)) *
              ((x$2$1) (infinite_place_embedding k v)) = Cx(&0))`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE] THEN
    DISCH_THEN(MP_TAC o SPEC `infinite_place_embedding (k:A ring) v` o
      CONJUNCT2) THEN
    ASM_REWRITE_TAC[WCAS_MATRIX_DET] THEN
    SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  REWRITE_TAC[a1c_gfac; WCAS_MATRIX_MUL_COMPONENT] THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
  A1C_SMOOTH_TAC THEN
  X_GEN_TAC `x:a1c_gi` THEN DISCH_TAC THEN
  MATCH_MP_TAC A1C_ROW_NZ THEN
  MAP_EVERY EXISTS_TAC
   [`((xv:(A->real)->complex^2^2) v)$1$1`;
    `((xv:(A->real)->complex^2^2) v)$1$2`] THEN
  ASM_SIMP_TAC[]);;

(* The matrix at a place of a left translate at w.                           *)

let A1C_INCL_ACT_EVAL_PLACE = prove
 (`!(k:A ring) w v (c:complex^2^2) (y:a1c_gi).
        w IN infinite_places k /\ real_embeddings k = {} /\
        v IN infinite_places k /\ ring_matrix (infinite_adele_ring k) y
        ==> ring_matrix_map (\a. a (infinite_place_embedding k v))
              (ring_matrix_mul (infinite_adele_ring k)
                 (arch_inf_gl_incl_at k w c) y) =
            if v = w
            then ring_matrix_mul complex_ring c
                   (ring_matrix_map (\a. a (infinite_place_embedding k w)) y)
            else ring_matrix_map (\a. a (infinite_place_embedding k v)) y`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[A1C_INCL_ACT_EVAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`] INFINITE_PLACE_EMBEDDING) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] INFINITE_PLACE_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `infinite_place_embedding (k:A ring) w`]
    NORM_CONJUGATE_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `~(infinite_place_embedding (k:A ring) v =
      infinite_place_embedding k w) /\
    ~(infinite_place_embedding (k:A ring) v =
      RESTRICTION (ring_carrier k) (cnj o infinite_place_embedding k w))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    DISCH_THEN(MP_TAC o AP_TERM `\f:A->complex. \x:A. norm(f x)`) THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[A1C_EVAL_MUL; A1C_INCL_MATRIX; ARCH_INF_GL_INCL_AT_COMPONENT;
               A1C_MATRIX_MUL_LID]);;

(* The explicit term at a left translate at w: only the factor at w moves.   *)

let A1C_GTERM_SLICE = prove
 (`!(k:A ring) w (xv:(A->real)->complex^2^2) h1 h2 z1 z2 fv
    (c:complex^2^2) (y:a1c_gi).
        number_field k /\ w IN infinite_places k /\ real_embeddings k = {} /\
        ring_matrix (infinite_adele_ring k) y
        ==> fv *
            cproduct (infinite_places k)
             (\v. a1c_gfac (xv v) (h1 v) (h2 v) (z1 v) (z2 v)
                   (ring_matrix_map
                     (\a:(A->complex)->complex.
                         a (infinite_place_embedding k v))
                     (ring_matrix_mul (infinite_adele_ring k)
                        (arch_inf_gl_incl_at k w c) y))) =
            (fv *
             cproduct (infinite_places k DELETE w)
              (\v. a1c_gfac (xv v) (h1 v) (h2 v) (z1 v) (z2 v)
                    (ring_matrix_map
                      (\a:(A->complex)->complex.
                          a (infinite_place_embedding k v)) y))) *
            a1c_gfac (xv w) (h1 w) (h2 w) (z1 w) (z2 w)
             (ring_matrix_mul complex_ring c
               (ring_matrix_map
                 (\a:(A->complex)->complex.
                     a (infinite_place_embedding k w)) y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `infinite_places (k:A ring) = w INSERT (infinite_places k DELETE w)`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV) [th])
  THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[CPRODUCT_CLAUSES; FINITE_DELETE; FINITE_INFINITE_PLACES;
               IN_DELETE; A1C_INCL_ACT_EVAL_PLACE] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `p = p' ==> f * a * p = (f * p') * a:complex`) THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN
  REWRITE_TAC[IN_DELETE] THEN X_GEN_TAC `v:A->real` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[A1C_INCL_ACT_EVAL_PLACE]);;

(* ------------------------------------------------------------------------- *)
(* The operator local_casimir_hol at the unit matrix sees a function only    *)
(* on the matrices of determinant 1, and commutes with constant factors.     *)
(* ------------------------------------------------------------------------- *)

let A1C_DET_MUL = prove
 (`!(a:complex^2^2) (b:complex^2^2).
        ring_matrix_det complex_ring (ring_matrix_mul complex_ring a b) =
        ring_matrix_det complex_ring a * ring_matrix_det complex_ring b`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[WCAS_MATRIX_DET; WCAS_MATRIX_MUL_COMPONENT] THEN
  CONV_TAC COMPLEX_RING);;

let A1C_DET_MZ = prove
 (`!r. ring_matrix_det complex_ring
        (ring_mat2 (cexp(Cx r)) (Cx(&0)) (Cx(&0)) (cexp(Cx r))) =
       Cx(exp(&2 * r))`,
  GEN_TAC THEN
  REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2; CX_EXP; CX_MUL; CEXP_N] THEN
  CONV_TAC COMPLEX_RING);;

let A1C_DET_CENTRAL = prove
 (`!r (yw:complex^2^2).
        ring_matrix_det complex_ring
         (ring_matrix_mul complex_ring
           (ring_mat2 (cexp(Cx r)) (Cx(&0)) (Cx(&0)) (cexp(Cx r))) yw) =
        Cx(exp(&2 * r)) * ring_matrix_det complex_ring yw`,
  REWRITE_TAC[A1C_DET_MUL; A1C_DET_MZ]);;

let A1C_FLOW_DETS = prove
 (`(!t. ring_matrix_det complex_ring
          (ring_mat2 (cexp(Cx t)) (Cx(&0)) (Cx(&0)) (cexp(--Cx t))) =
        Cx(&1)) /\
   (!t. ring_matrix_det complex_ring
          (ring_mat2 (cexp(Cx t * ii)) (Cx(&0)) (Cx(&0))
                     (cexp(--(Cx t * ii)))) = Cx(&1)) /\
   (!t. ring_matrix_det complex_ring
          (ring_mat2 (Cx(&1)) (Cx t) (Cx(&0)) (Cx(&1))) = Cx(&1)) /\
   (!t. ring_matrix_det complex_ring
          (ring_mat2 (Cx(&1)) (Cx t * ii) (Cx(&0)) (Cx(&1))) = Cx(&1)) /\
   (!t. ring_matrix_det complex_ring
          (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t) (Cx(&1))) = Cx(&1)) /\
   (!t. ring_matrix_det complex_ring
          (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t * ii) (Cx(&1))) = Cx(&1))`,
  REWRITE_TAC[WCAS_MATRIX_DET; RING_MAT2_COMPONENT] THEN
  REPEAT CONJ_TAC THEN GEN_TAC THEN
  MP_TAC(SPEC `Cx t` CEXP_NEG_RMUL) THEN
  MP_TAC(SPEC `Cx t * ii` CEXP_NEG_RMUL) THEN
  CONV_TAC COMPLEX_RING);;

let A1C_CASIMIR_HOL_CONG = prove
 (`!(w1:complex^2^2->complex) w2.
        (!c. ring_matrix_det complex_ring c = Cx(&1) ==> w1 c = w2 c)
        ==> local_casimir_hol w1 (ring_matrix_1 complex_ring) =
            local_casimir_hol w2 (ring_matrix_1 complex_ring)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[local_casimir_hol] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  ASM_SIMP_TAC[A1C_MATRIX_MUL_LID; A1C_DET_MUL; A1C_FLOW_DETS;
               COMPLEX_MUL_LID]);;

(* A guarded derivative commutes with a constant factor.                     *)

let A1C_GUARD_LMUL = prove
 (`!(p:real^1->complex) kc a.
        (if (\t. kc * p t) differentiable (at a)
         then vector_derivative (\t. kc * p t) (at a) else Cx(&0)) =
        kc * (if p differentiable (at a)
              then vector_derivative p (at a) else Cx(&0))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `kc = Cx(&0)` THENL
   [ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
    MATCH_MP_TAC A1C_GUARD THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; HAS_VECTOR_DERIVATIVE_CONST];
    ALL_TAC] THEN
  ASM_CASES_TAC `(p:real^1->complex) differentiable (at a)` THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC A1C_GUARD THEN
    MATCH_MP_TAC WCAS_VD_LMUL THEN
    ASM_REWRITE_TAC[ETA_AX; GSYM VECTOR_DERIVATIVE_WORKS];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  SUBGOAL_THEN `~((\t:real^1. kc * (p:real^1->complex) t) differentiable
                  (at a))`
   (fun th -> REWRITE_TAC[th]) THEN
  DISCH_TAC THEN
  UNDISCH_TAC `~((p:real^1->complex) differentiable (at a))` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(p:real^1->complex) = (\t. inv(kc) * (kc * p t))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[FUN_EQ_THM; COMPLEX_MUL_ASSOC; COMPLEX_MUL_LINV;
                 COMPLEX_MUL_LID];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [VECTOR_DERIVATIVE_WORKS]) THEN
  DISCH_THEN(MP_TAC o SPEC `inv(kc:complex)` o
    MATCH_MP HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL) THEN
  REWRITE_TAC[differentiable; has_vector_derivative] THEN MESON_TAC[]);;

let A1C_CASIMIR_HOL_LMUL = prove
 (`!(wf:complex^2^2->complex) kc gm.
        local_casimir_hol (\c. kc * wf c) gm = kc * local_casimir_hol wf gm`,
  REPEAT GEN_TAC THEN REWRITE_TAC[local_casimir_hol] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  GEN_REWRITE_TAC (LAND_CONV o DEPTH_CONV)
   [A1C_GUARD_LMUL; COMPLEX_RING
     `Cx(&1 / &2) * (kc * a - ii * kc * b) =
      kc * Cx(&1 / &2) * (a - ii * b)`] THEN
  CONV_TAC COMPLEX_RING);;

(* The factor at w at a product c * yw with det c = 1 is a constant times    *)
(* the Gaussian of the parameter (xm * c,(h1,h2)) . q for the parameter q    *)
(* of yw: the form of the statements of FLT/cbd_a1_weilcasimir.ml.           *)

let A1C_GFAC_DET_ONE = prove
 (`!(xm:complex^2^2) h1 h2 z1 z2 (yw:complex^2^2) b0 al0 be0 (c:complex^2^2).
        ~(h1 = Cx(&0)) /\ ~(h2 = Cx(&0)) /\
        ring_matrix_det complex_ring xm = h1 * h2 /\
        ~(ring_matrix_det complex_ring yw = Cx(&0)) /\
        weil_arch_act (yw,(ring_matrix_det complex_ring yw,Cx(&1)))
                      (Cx(&0),&1,&1) = (b0,al0,be0) /\
        ring_matrix_det complex_ring c = Cx(&1)
        ==> a1c_gfac xm h1 h2 z1 z2 (ring_matrix_mul complex_ring c yw) =
            Cx(norm(ring_matrix_det complex_ring yw)) *
            weil_arch_gauss (&1)
             (weil_arch_act (ring_matrix_mul complex_ring xm c,(h1,h2))
                (b0,al0,be0))
             (z1,z2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`xm:complex^2^2`; `h1:complex`; `h2:complex`; `z1:complex`; `z2:complex`;
    `ring_matrix_mul complex_ring (c:complex^2^2) (yw:complex^2^2)`]
   A1C_GFAC) THEN
  ASM_REWRITE_TAC[A1C_DET_MUL; COMPLEX_MUL_LID] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`c:complex^2^2`; `yw:complex^2^2`; `Cx(&1),Cx(&1)`;
    `ring_matrix_det complex_ring (yw:complex^2^2),Cx(&1)`;
    `Cx(&0)`; `&1`; `&1`] WEIL_ARCH_ACT) THEN
  ASM_REWRITE_TAC[FST; SND; REAL_LT_01; COMPLEX_MUL_LID; COMPLEX_MUL_RID;
                  CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`yw:complex^2^2`; `yw:complex^2^2`;
    `ring_matrix_det complex_ring (yw:complex^2^2),Cx(&1)`;
    `ring_matrix_det complex_ring (yw:complex^2^2),Cx(&1)`;
    `Cx(&0)`; `&1`; `&1`] WEIL_ARCH_ACT) THEN
  ASM_REWRITE_TAC[FST; SND; REAL_LT_01; COMPLEX_MUL_RID; CX_INJ;
                  REAL_OF_NUM_EQ; ARITH_EQ] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`xm:complex^2^2`; `c:complex^2^2`; `(h1:complex),(h2:complex)`;
    `Cx(&1),Cx(&1)`; `b0:complex`; `al0:real`; `be0:real`]
   WEIL_ARCH_ACT) THEN
  ASM_REWRITE_TAC[FST; SND; COMPLEX_MUL_RID; COMPLEX_MUL_LID; CX_INJ;
                  REAL_OF_NUM_EQ; ARITH_EQ] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The centre: scalar matrices e^r and the parameters of the Gaussians.      *)
(* ------------------------------------------------------------------------- *)

let A1C_EXP_PROD = prove
 (`!a b r. (a * exp(&2 * r)) * b * exp(--(&2 * r)) = a * b`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `&2 * r` REAL_EXP_NEG_MUL) THEN CONV_TAC REAL_RING);;

let A1C_ARCH_ACT_CENTRAL = prove
 (`!r b0 al0 be0.
        weil_arch_act
         (ring_mat2 (cexp(Cx r)) (Cx(&0)) (Cx(&0)) (cexp(Cx r)),
          (Cx(exp(&2 * r)),Cx(&1))) (b0,al0,be0) =
        (b0,al0 * exp(&2 * r),be0 * exp(--(&2 * r)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[weil_arch_act; RING_MAT2_COMPONENT; FST; SND; PAIR_EQ] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_ADD_RID; CNJ_CX;
              COMPLEX_MUL_RZERO; COMPLEX_NORM_0; COMPLEX_NORM_CX;
              REAL_ABS_EXP; REAL_ABS_NUM; NORM_CEXP; RE_CX] THEN
  REWRITE_TAC[REAL_EXP_N; REAL_EXP_NEG; CNJ_CEXP; CNJ_CX; CX_ADD; CX_MUL;
              CX_POW; CX_EXP] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPEC `Cx r` CEXP_NZ) THEN CONV_TAC COMPLEX_FIELD;
    MP_TAC(SPEC `r:real` REAL_EXP_NZ) THEN CONV_TAC REAL_FIELD;
    MP_TAC(SPEC `r:real` REAL_EXP_NZ) THEN CONV_TAC REAL_FIELD]);;

let A1C_ARCH_ACT_TORUS = prove
 (`!(gm:complex^2^2) t b0 al0 be0 b al be r.
        weil_arch_act (gm,t) (b0,al0,be0) = (b,al,be)
        ==> weil_arch_act (gm,t)
              (b0,al0 * exp(&2 * r),be0 * exp(--(&2 * r))) =
            (b,al * exp(&2 * r),be * exp(--(&2 * r)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[weil_arch_act; PAIR_EQ; A1C_EXP_PROD] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[real_div] THEN CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* The explicit term as a function (a1c_gterm, a fourteenth auxiliary        *)
(* notion): smooth; its slices at w; its values along the centre and the     *)
(* value of the operator on its slices.                                      *)
(* ------------------------------------------------------------------------- *)

let a1c_gterm = new_definition
 `a1c_gterm (k:A ring) (xv:(A->real)->complex^2^2)
            (h1:(A->real)->complex) (h2:(A->real)->complex)
            (z1:(A->real)->complex) (z2:(A->real)->complex) (fv:complex) =
    \y:a1c_gi.
       fv *
       cproduct (infinite_places k)
        (\v. a1c_gfac (xv v) (h1 v) (h2 v) (z1 v) (z2 v)
              (ring_matrix_map
                (\a:(A->complex)->complex.
                    a (infinite_place_embedding k v)) y))`;;

let A1C_GTERM_SMOOTH_DEF = prove
 (`!(k:A ring) (xv:(A->real)->complex^2^2) h1 h2 z1 z2 fv.
        number_field k /\ real_embeddings k = {} /\
        (!v. v IN infinite_places k
             ==> ~(ring_matrix_det complex_ring (xv v) = Cx(&0)))
        ==> a1c_smooth k (a1c_gterm k xv h1 h2 z1 z2 fv)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[a1c_gterm] THEN
  MATCH_MP_TAC A1C_GTERM_SMOOTH THEN ASM_REWRITE_TAC[]);;

let A1C_TRIPLE = prove
 (`!p:complex#real#real. ?b al be. p = (b,al,be)`,
  REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ] THEN MESON_TAC[]);;

let A1C_GTERM_FORMS = prove
 (`!(k:A ring) w (xv:(A->real)->complex^2^2) h1 h2 z1 z2 fv (y:a1c_gi).
        number_field k /\ real_embeddings k = {} /\ w IN infinite_places k /\
        ~(h1 w = Cx(&0)) /\ ~(h2 w = Cx(&0)) /\
        ring_matrix_det complex_ring (xv w) = h1 w * h2 w /\
        y IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> ?kc b al be.
              (!r. a1c_gterm k xv h1 h2 z1 z2 fv
                    (ring_matrix_mul (infinite_adele_ring k)
                      (arch_inf_gl_incl_at k w
                        (ring_mat2 (cexp(Cx r)) (Cx(&0)) (Cx(&0))
                                   (cexp(Cx r)))) y) =
                   kc * Cx(exp(&2 * r)) *
                   weil_arch_gauss (&1)
                    (b,al * exp(&2 * r),be * exp(--(&2 * r)))
                    (z1 w,z2 w)) /\
              local_casimir_hol
               (\c. a1c_gterm k xv h1 h2 z1 z2 fv
                     (ring_matrix_mul (infinite_adele_ring k)
                        (arch_inf_gl_incl_at k w c) y))
               (ring_matrix_1 complex_ring) =
              kc *
              Cx(&1 / &4 +
                 pi / &2 * (al * norm(z1 w) pow 2 + be * norm(z2 w) pow 2) -
                 pi pow 2 *
                 (al * norm(z1 w) pow 2 - be * norm(z2 w) pow 2) pow 2) *
              weil_arch_gauss (&1) (b,al,be) (z1 w,z2 w)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP A1C_GI_MATRIX) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`] A1C_PLACE_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `yw:complex^2^2 =
    ring_matrix_map (\a:(A->complex)->complex.
       a (infinite_place_embedding (k:A ring) w)) (y:a1c_gi)` THEN
  SUBGOAL_THEN `~(ring_matrix_det complex_ring (yw:complex^2^2) = Cx(&0))`
  ASSUME_TAC THENL
   [EXPAND_TAC "yw" THEN
    UNDISCH_TAC
     `(y:a1c_gi) IN
      group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))`
    THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_CHOOSE_THEN `b0:complex` (X_CHOOSE_THEN `al0:real`
   (X_CHOOSE_TAC `be0:real`))
   (SPEC `weil_arch_act
           (yw:complex^2^2,(ring_matrix_det complex_ring yw,Cx(&1)))
           (Cx(&0),&1,&1)` A1C_TRIPLE) THEN
  MP_TAC(ISPECL
   [`yw:complex^2^2`; `yw:complex^2^2`;
    `ring_matrix_det complex_ring (yw:complex^2^2),Cx(&1)`;
    `ring_matrix_det complex_ring (yw:complex^2^2),Cx(&1)`;
    `Cx(&0)`; `&1`; `&1`] WEIL_ARCH_ACT) THEN
  ASM_REWRITE_TAC[FST; SND; REAL_LT_01; COMPLEX_MUL_RID; CX_INJ;
                  REAL_OF_NUM_EQ; ARITH_EQ] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  X_CHOOSE_THEN `b:complex` (X_CHOOSE_THEN `al:real`
   (X_CHOOSE_TAC `be:real`))
   (SPEC `weil_arch_act
           ((xv:(A->real)->complex^2^2) w,(h1 w,h2 w))
           (b0:complex,al0:real,be0:real)` A1C_TRIPLE) THEN
  ABBREV_TAC
   `aw = fv *
         cproduct (infinite_places (k:A ring) DELETE w)
          (\v. a1c_gfac ((xv:(A->real)->complex^2^2) v) (h1 v) (h2 v)
                (z1 v) (z2 v)
                (ring_matrix_map
                  (\a:(A->complex)->complex.
                      a (infinite_place_embedding k v)) (y:a1c_gi)))` THEN
  SUBGOAL_THEN
   `!c. a1c_gterm (k:A ring) xv h1 h2 z1 z2 fv
          (ring_matrix_mul (infinite_adele_ring k)
             (arch_inf_gl_incl_at k w c) y) =
        aw * a1c_gfac ((xv:(A->real)->complex^2^2) w) (h1 w) (h2 w)
               (z1 w) (z2 w) (ring_matrix_mul complex_ring c yw)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[a1c_gterm] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `w:A->real`; `xv:(A->real)->complex^2^2`;
      `h1:(A->real)->complex`; `h2:(A->real)->complex`;
      `z1:(A->real)->complex`; `z2:(A->real)->complex`; `fv:complex`;
      `c:complex^2^2`; `y:a1c_gi`] A1C_GTERM_SLICE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`aw * Cx(norm(ring_matrix_det complex_ring (yw:complex^2^2)))`;
    `b:complex`; `al:real`; `be:real`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `r:real` THEN
    SUBGOAL_THEN
     `ring_matrix_det complex_ring
       (ring_matrix_mul complex_ring
         (ring_mat2 (cexp(Cx r)) (Cx(&0)) (Cx(&0)) (cexp(Cx r))) yw) =
      Cx(exp(&2 * r)) * ring_matrix_det complex_ring (yw:complex^2^2)`
    ASSUME_TAC THENL
     [REWRITE_TAC[A1C_DET_CENTRAL]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`(xv:(A->real)->complex^2^2) w`; `(h1:(A->real)->complex) w`;
      `(h2:(A->real)->complex) w`; `(z1:(A->real)->complex) w`;
      `(z2:(A->real)->complex) w`;
      `ring_matrix_mul complex_ring
        (ring_mat2 (cexp(Cx r)) (Cx(&0)) (Cx(&0)) (cexp(Cx r)))
        (yw:complex^2^2)`] A1C_GFAC) THEN
    ASM_REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ; REAL_EXP_NZ] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`ring_mat2 (cexp(Cx r)) (Cx(&0)) (Cx(&0)) (cexp(Cx r))`;
      `yw:complex^2^2`; `Cx(exp(&2 * r)),Cx(&1)`;
      `ring_matrix_det complex_ring (yw:complex^2^2),Cx(&1)`;
      `Cx(&0)`; `&1`; `&1`] WEIL_ARCH_ACT) THEN
    ASM_REWRITE_TAC[FST; SND; REAL_LT_01; COMPLEX_MUL_RID; CX_INJ;
                    REAL_OF_NUM_EQ; ARITH_EQ; REAL_EXP_NZ; A1C_DET_MZ] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC[A1C_ARCH_ACT_CENTRAL] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[SPEC `r:real` (MATCH_MP A1C_ARCH_ACT_TORUS th)]) THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_EXP; CX_MUL] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `local_casimir_hol
     (\c. (aw * Cx(norm(ring_matrix_det complex_ring (yw:complex^2^2)))) *
          weil_arch_gauss (&1)
           (weil_arch_act
             (ring_matrix_mul complex_ring
               ((xv:(A->real)->complex^2^2) w) c,(h1 w,h2 w))
             (b0,al0,be0))
           (z1 w,z2 w))
     (ring_matrix_1 complex_ring)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC A1C_CASIMIR_HOL_CONG THEN X_GEN_TAC `c:complex^2^2` THEN
    DISCH_TAC THEN REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC A1C_GFAC_DET_ONE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[A1C_CASIMIR_HOL_LMUL] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`&1`; `(xv:(A->real)->complex^2^2) w`;
    `(h1:(A->real)->complex) w,(h2:(A->real)->complex) w`;
    `b0:complex`; `al0:real`; `be0:real`; `b:complex`; `al:real`; `be:real`;
    `(z1:(A->real)->complex) w,(z2:(A->real)->complex) w`]
   WEIL_ARCH_GAUSS_CASIMIR_HOL) THEN
  ASM_REWRITE_TAC[FST; SND]);;

(* The derivative at a as a derivative at 0.                                 *)

let HAS_VECTOR_DERIVATIVE_AT_SHIFT_0 = prove
 (`!(f:real^1->real^N) f' a.
        (f has_vector_derivative f') (at (lift a))
        ==> ((\t. f(lift(a + drop t))) has_vector_derivative f')
            (at (lift(&0)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^1->real^N`; `f':real^N`; `--(lift a)`; `lift(&0)`]
    HAS_VECTOR_DERIVATIVE_AT_SHIFT) THEN
  ASM_REWRITE_TAC[LIFT_NUM; VECTOR_ARITH `vec 0 - --x:real^1 = x`] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM DROP_EQ; DROP_SUB; DROP_NEG; LIFT_DROP] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* WEIL_ARCH_GAUSS_TORUS_DERIVATIVE, with the parameter shifted.             *)
(* ------------------------------------------------------------------------- *)

let A1C_TORUS_SHIFT = prove
 (`!s b al be (y:complex#complex) a.
     ((\t:real^1.
          weil_arch_gauss s
           (b,al * exp(&2 * (a + drop t)),be * exp(--(&2 * (a + drop t))))
           y)
      has_vector_derivative
      Cx(--(&4 * pi) * (al * exp(&2 * a) * norm(FST y) pow 2 -
                        be * exp(--(&2 * a)) * norm(SND y) pow 2)) *
      weil_arch_gauss s (b,al * exp(&2 * a),be * exp(--(&2 * a))) y)
     (at (lift(&0))) /\
     ((\t:real^1.
          Cx(--(&4 * pi) *
             (al * exp(&2 * (a + drop t)) * norm(FST y) pow 2 -
              be * exp(--(&2 * (a + drop t))) * norm(SND y) pow 2)) *
          weil_arch_gauss s
           (b,al * exp(&2 * (a + drop t)),be * exp(--(&2 * (a + drop t))))
           y)
      has_vector_derivative
      Cx(&16 * pi pow 2 *
         (al * exp(&2 * a) * norm(FST y) pow 2 -
          be * exp(--(&2 * a)) * norm(SND y) pow 2) pow 2 -
         &8 * pi * (al * exp(&2 * a) * norm(FST y) pow 2 +
                    be * exp(--(&2 * a)) * norm(SND y) pow 2)) *
      weil_arch_gauss s (b,al * exp(&2 * a),be * exp(--(&2 * a))) y)
     (at (lift(&0)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`s:real`; `b:complex`; `al:real`; `be:real`; `y:complex#complex`;
    `a:real`] WEIL_ARCH_GAUSS_TORUS_DERIVATIVE) THEN
  MATCH_MP_TAC MONO_AND THEN CONJ_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_VECTOR_DERIVATIVE_AT_SHIFT_0) THEN
  REWRITE_TAC[LIFT_DROP]);;

(* ------------------------------------------------------------------------- *)
(* The value of the operator on the slices of the explicit term, in terms    *)
(* of its derivatives along the centre.                                      *)
(* ------------------------------------------------------------------------- *)

let A1C_CX_EXP2 = prove
 (`!x. Cx(exp(&2 * x)) = cexp(Cx(&2) * Cx x)`,
  REWRITE_TAC[CX_EXP; CX_MUL]);;

let A1C_GTERM_IDENTITY = prove
 (`!(k:A ring) w (xv:(A->real)->complex^2^2) h1 h2 z1 z2 fv (y:a1c_gi).
        number_field k /\ real_embeddings k = {} /\ w IN infinite_places k /\
        (!v. v IN infinite_places k
             ==> ~(h1 v = Cx(&0)) /\ ~(h2 v = Cx(&0)) /\
                 ring_matrix_det complex_ring (xv v) = h1 v * h2 v) /\
        y IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> local_casimir_hol
             (\c. a1c_gterm k xv h1 h2 z1 z2 fv
                   (ring_matrix_mul (infinite_adele_ring k)
                      (arch_inf_gl_incl_at k w c) y))
             (ring_matrix_1 complex_ring) =
            Cx(&1 / &4) *
            a1c_ld k w (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1)))
              (a1c_gterm k xv h1 h2 z1 z2 fv) y -
            Cx(&1 / &16) *
            a1c_j2 k w (a1c_gterm k xv h1 h2 z1 z2 fv)
              (\t. ring_mat2 (cexp(Cx t)) (Cx(&0)) (Cx(&0)) (cexp(Cx t)))
              (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1)))
              (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))) (&0) y`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `tm = a1c_gterm (k:A ring) xv h1 h2 z1 z2 fv` THEN
  SUBGOAL_THEN `a1c_smooth (k:A ring) tm` MP_TAC THENL
   [EXPAND_TAC "tm" THEN MATCH_MP_TAC A1C_GTERM_SMOOTH_DEF THEN
    ASM_SIMP_TAC[COMPLEX_ENTIRE];
    REWRITE_TAC[a1c_smooth] THEN
    DISCH_THEN(X_CHOOSE_THEN `dq:(a1c_gi->complex)->bool`
      STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `xv:(A->real)->complex^2^2`;
    `h1:(A->real)->complex`; `h2:(A->real)->complex`;
    `z1:(A->real)->complex`; `z2:(A->real)->complex`; `fv:complex`;
    `y:a1c_gi`] A1C_GTERM_FORMS) THEN
  ASM_SIMP_TAC[] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `kc:complex` (X_CHOOSE_THEN `b:complex`
   (X_CHOOSE_THEN `al:real` (X_CHOOSE_THEN `be:real`
     (CONJUNCTS_THEN2 (LABEL_TAC "cen") SUBST1_TAC))))) THEN
  ABBREV_TAC
   `g0 = weil_arch_gauss (&1) (b:complex,al:real,be:real)
           ((z1:(A->real)->complex) w,(z2:(A->real)->complex) w)` THEN
  ABBREV_TAC
   `c10 = Cx(--(&4 * pi) *
             (al * norm((z1:(A->real)->complex) w) pow 2 -
              be * norm((z2:(A->real)->complex) w) pow 2))` THEN
  ABBREV_TAC
   `c20 = Cx(&16 * pi pow 2 *
             (al * norm((z1:(A->real)->complex) w) pow 2 -
              be * norm((z2:(A->real)->complex) w) pow 2) pow 2 -
             &8 * pi * (al * norm(z1 w) pow 2 + be * norm(z2 w) pow 2))` THEN
  MP_TAC(ISPECL
   [`&1`; `b:complex`; `al:real`; `be:real`;
    `(z1:(A->real)->complex) w,(z2:(A->real)->complex) w`; `&0`]
   A1C_TORUS_SHIFT) THEN
  REWRITE_TAC[REAL_ADD_LID; REAL_MUL_RZERO; REAL_EXP_0; REAL_NEG_0;
              REAL_MUL_LID; REAL_MUL_RID; FST; SND] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `a1c_ld (k:A ring) w (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1)))
      tm y = kc * (Cx(&2) * g0 + c10 * g0)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VECTOR_DERIVATIVE_UNIQUE_AT THEN
    MAP_EVERY EXISTS_TAC
     [`\t:real^1. (tm:a1c_gi->complex)
         (ring_matrix_mul (infinite_adele_ring (k:A ring))
            (arch_inf_gl_incl_at k w
               (ring_mat2 (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0))
                          (cexp(Cx(drop t))))) y)`;
      `lift(&0)`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(INST [`tm:a1c_gi->complex`,`q:a1c_gi->complex`]
        (a1c_core_inst A1C_FLOW_Z)) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[A1C_CX_EXP2] THEN WCAS_VDIFF_TAC [] THEN
      ASM_REWRITE_TAC[LIFT_DROP; COMPLEX_MUL_RZERO; CEXP_0; REAL_MUL_RZERO;
                      REAL_EXP_0; REAL_NEG_0; REAL_MUL_RID] THEN
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a1c_j1 (k:A ring) w tm
          (\t. ring_mat2 (cexp(Cx t)) (Cx(&0)) (Cx(&0)) (cexp(Cx t)))
          (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))) a y =
        kc *
        (Cx(&2) * Cx(exp(&2 * a)) *
         weil_arch_gauss (&1) (b,al * exp(&2 * a),be * exp(--(&2 * a)))
           ((z1:(A->real)->complex) w,(z2:(A->real)->complex) w) +
         Cx(exp(&2 * a)) *
         (Cx(--(&4 * pi) *
             (al * exp(&2 * a) * norm(z1 w) pow 2 -
              be * exp(--(&2 * a)) * norm(z2 w) pow 2)) *
          weil_arch_gauss (&1) (b,al * exp(&2 * a),be * exp(--(&2 * a)))
            (z1 w,z2 w)))`
  (LABEL_TAC "j1") THENL
   [X_GEN_TAC `a:real` THEN
    MATCH_MP_TAC VECTOR_DERIVATIVE_UNIQUE_AT THEN
    MAP_EVERY EXISTS_TAC
     [`\t:real^1. (tm:a1c_gi->complex)
         (ring_matrix_mul (infinite_adele_ring (k:A ring))
            (arch_inf_gl_incl_at k w
               (ring_matrix_mul complex_ring
                 (ring_mat2 (cexp(Cx a)) (Cx(&0)) (Cx(&0)) (cexp(Cx a)))
                 (ring_mat2 (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0))
                            (cexp(Cx(drop t)))))) y)`;
      `lift(&0)`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(INST [`tm:a1c_gi->complex`,`q:a1c_gi->complex`]
        (a1c_jet1_inst A1C_FLOW_Z A1C_FLOW_Z)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[a1c_flow_facts A1C_FLOW_Z] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`&1`; `b:complex`; `al:real`; `be:real`;
      `(z1:(A->real)->complex) w,(z2:(A->real)->complex) w`; `a:real`]
     A1C_TORUS_SHIFT) THEN
    REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
    REWRITE_TAC[A1C_CX_EXP2; CX_ADD] THEN WCAS_VDIFF_TAC [] THEN
    ASM_REWRITE_TAC[LIFT_DROP; COMPLEX_ADD_RID; REAL_ADD_RID] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `a1c_j2 (k:A ring) w tm
      (\t. ring_mat2 (cexp(Cx t)) (Cx(&0)) (Cx(&0)) (cexp(Cx t)))
      (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1)))
      (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))) (&0) y =
    kc * (Cx(&4) * g0 + Cx(&4) * c10 * g0 + c20 * g0)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VECTOR_DERIVATIVE_UNIQUE_AT THEN
    MAP_EVERY EXISTS_TAC
     [`\t:real^1. a1c_j1 (k:A ring) w tm
         (\t. ring_mat2 (cexp(Cx t)) (Cx(&0)) (Cx(&0)) (cexp(Cx t)))
         (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))) (drop t) y`;
      `lift(&0)`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC A1C_JET_2 THEN
      EXISTS_TAC `dq:(a1c_gi->complex)->bool` THEN
      ASM_REWRITE_TAC[A1C_FLOW_Z];
      ASM_REWRITE_TAC[A1C_CX_EXP2] THEN WCAS_VDIFF_TAC [] THEN
      ASM_REWRITE_TAC[LIFT_DROP; COMPLEX_MUL_RZERO; CEXP_0; REAL_MUL_RZERO;
                      REAL_EXP_0; REAL_NEG_0; REAL_MUL_RID; REAL_MUL_LID] THEN
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  MAP_EVERY EXPAND_TAC ["c10"; "c20"] THEN
  REWRITE_TAC[CX_ADD; CX_SUB; CX_MUL; CX_POW; CX_DIV; CX_NEG] THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The value at a point of the adeles of m of the vector of                  *)
(* THETA_WEIL_LIFT_ARCH moved by a pair, times the product of the absolute   *)
(* values of the determinants, is an explicit term.                          *)
(* ------------------------------------------------------------------------- *)

let A1C_PAIR_TERM = prove
 (`!(k:A ring) (m:A ring) xp hp fam pt (y:a1c_gi).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        (xp,hp) IN theta_pairs (k,m) /\
        y IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> Cx(product (infinite_places k)
              (\v. norm(ring_matrix_det complex_ring
                     (ring_matrix_map
                       (\a:(A->complex)->complex.
                            a (infinite_place_embedding k v)) y
                      :complex^2^2)))) *
            theta_weil_ev (k,m)
             (theta_weil_act (k,m) (xp,hp)
               ((\v:A->real.
                   if v IN infinite_places k
                   then weil_arch_act
                         ((ring_matrix_map
                            (\a:(A->complex)->complex.
                                 a (infinite_place_embedding k v)) y
                           :complex^2^2),
                          (ring_matrix_det complex_ring
                            (ring_matrix_map
                              (\a:(A->complex)->complex.
                                   a (infinite_place_embedding k v)) y
                             :complex^2^2),Cx(&1)))
                         (Cx(&0),&1,&1)
                   else (Cx(&0),&1,&1)),fam)) pt =
            a1c_gterm k
             (\v. ring_matrix_map
                    (\a. FST a (infinite_place_embedding k v)) xp)
             (\v. FST hp (theta_weil_emb1 (k,m) v))
             (\v. FST hp (theta_weil_emb2 (k,m) v))
             (\v. FST pt (theta_weil_emb1 (k,m) v))
             (\v. FST pt (theta_weil_emb2 (k,m) v))
             (theta_weil_fam_ev (k,m)
                (theta_weil_fam_act (k,m) (xp,hp) fam) pt) y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` FINITE_INFINITE_PLACES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[theta_weil_act; theta_weil_ev; theta_weil_par_ev;
              theta_weil_par_act; a1c_gterm] THEN
  ASM_SIMP_TAC[CX_PRODUCT] THEN
  GEN_REWRITE_TAC LAND_CONV
   [COMPLEX_RING `(a:complex) * b * c = c * a * b`] THEN
  AP_TERM_TAC THEN ASM_SIMP_TAC[GSYM CPRODUCT_MUL] THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC A1C_GFAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `v:A->real`; `xp:a1c_adele^2^2`;
    `hp:a1c_adele`] TACT_PAIR_COMPONENTS_ARCH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `(y:a1c_gi) IN
    group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))` THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  ASM_SIMP_TAC[A1C_PLACE_EMBEDDING]);;

(* ========================================================================= *)
(* Towards the exchange (the theorem A1C_EXCHANGE below): the components of  *)
(* the idele of m that pairs with the embedded matrix depend continuously    *)
(* on the matrix.                                                            *)
(* ========================================================================= *)

(* A map into a Euclidean space is continuous if at every point the square   *)
(* of the distance of its values is dominated by a continuous function that  *)
(* vanishes at the point.                                                    *)

let CONTINUOUS_MAP_SQUEEZE = prove
 (`!(top:A topology) (f:A->real^N).
        (!a. a IN topspace top
             ==> ?dr. continuous_map (top,euclideanreal) dr /\ dr a = &0 /\
                      !x. x IN topspace top
                          ==> norm(f x - f a) pow 2 <= dr x)
        ==> continuous_map (top,euclidean) f`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[CONTINUOUS_MAP_ATPOINTOF; LIMIT_EUCLIDEAN; tendsto] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `dr:A->real` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[EVENTUALLY_ATPOINTOF] THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC
   `{x:A | x IN topspace top /\ dr x IN real_interval(--(e pow 2),e pow 2)}`
  THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `euclideanreal` THEN
    ASM_REWRITE_TAC[GSYM REAL_OPEN_IN; REAL_OPEN_REAL_INTERVAL];
    ASM_REWRITE_TAC[IN_ELIM_THM; IN_REAL_INTERVAL] THEN
    MP_TAC(SPECL [`e:real`; `2`] REAL_POW_LT) THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `x:A` THEN
    REWRITE_TAC[IN_DELETE; IN_ELIM_THM; IN_REAL_INTERVAL; dist] THEN
    STRIP_TAC THEN MATCH_MP_TAC REAL_POW_LT2_REV THEN EXISTS_TAC `2` THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC]);;

(* The determinant of the matrix at a place is continuous.                   *)

let A1C_DET_PLACE_CONTINUOUS = prove
 (`!(k:A ring) v.
        number_field k /\ real_embeddings k = {} /\ v IN infinite_places k
        ==> continuous_map
             (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k),euclidean)
             (\y:a1c_gi. ring_matrix_det complex_ring
                (ring_matrix_map
                  (\a:(A->complex)->complex.
                       a (infinite_place_embedding k v)) y:complex^2^2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] A1C_PLACE_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[WCAS_MATRIX_DET] THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB THEN CONJ_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THEN
  MATCH_MP_TAC A1C_GI_ENTRY_CONTINUOUS THEN ASM_REWRITE_TAC[] THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* An assignment of ideles of m to the matrices with the components of       *)
(* A1L_ARCH_PAIR (FLT/cbd_a1_lift.ml: the determinant at the first           *)
(* embedding above every place, 1 at the second, finite part 1) is           *)
(* continuous: every component, by the sum of the squares over the           *)
(* embeddings of m (THETA_WEIL_EMBEDDINGS).                                  *)
(* ------------------------------------------------------------------------- *)

let A1C_ARCH_IDELE_COMPONENT = prove
 (`!(k:A ring) (m:A ring) (hy:a1c_gi->a1c_adele) sg.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
             ==> ring_unit (adele_ring m) (hy y) /\
                 !v. v IN infinite_places k
                     ==> FST(hy y) (theta_weil_emb1 (k,m) v) =
                         ring_matrix_det complex_ring
                          (ring_matrix_map
                            (\a:(A->complex)->complex.
                                 a (infinite_place_embedding k v)) y
                           :complex^2^2) /\
                         FST(hy y) (theta_weil_emb2 (k,m) v) = Cx(&1)) /\
        sg IN complex_embeddings m
        ==> continuous_map
             (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k),euclidean)
             (\y. FST(hy y) sg)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_SQUEEZE THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  X_GEN_TAC `y0:a1c_gi` THEN DISCH_TAC THEN
  EXISTS_TAC
   `\y:a1c_gi.
      &2 * sum (infinite_places (k:A ring))
            (\v. norm(ring_matrix_det complex_ring
                       (ring_matrix_map
                         (\a:(A->complex)->complex.
                              a (infinite_place_embedding k v)) y
                        :complex^2^2) -
                      ring_matrix_det complex_ring
                       (ring_matrix_map
                         (\a:(A->complex)->complex.
                              a (infinite_place_embedding k v)) (y0:a1c_gi)
                        :complex^2^2)) pow 2)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_REAL_LMUL THEN
    MATCH_MP_TAC CONTINUOUS_MAP_SUM THEN
    ASM_SIMP_TAC[FINITE_INFINITE_PLACES] THEN
    X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_POW THEN
    MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN
    MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB THEN
    REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV] THEN
    MATCH_MP_TAC A1C_DET_PLACE_CONTINUOUS THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[VECTOR_SUB_REFL; NORM_0] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[SUM_0; REAL_MUL_RZERO];
    ALL_TAC] THEN
  X_GEN_TAC `y:a1c_gi` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `y:a1c_gi` th) THEN MP_TAC(SPEC `y0:a1c_gi` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c0")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c1")) THEN
  SUBGOAL_THEN
   `FST((hy:a1c_gi->a1c_adele) y) IN
    ring_carrier(infinite_adele_ring (m:A ring)) /\
    FST(hy (y0:a1c_gi)) IN ring_carrier(infinite_adele_ring m)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN
    MATCH_MP_TAC ADELE_RING_UNIT_FST THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `z = ring_sub (infinite_adele_ring (m:A ring))
          (FST((hy:a1c_gi->a1c_adele) y)) (FST(hy (y0:a1c_gi)))` THEN
  SUBGOAL_THEN
   `(z:(A->complex)->complex) IN ring_carrier(infinite_adele_ring m)`
  ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ge. ge IN complex_embeddings (m:A ring)
        ==> (z:(A->complex)->complex) ge =
            FST((hy:a1c_gi->a1c_adele) y) ge - FST(hy (y0:a1c_gi)) ge`
  (LABEL_TAC "ze") THENL
   [X_GEN_TAC `ge:A->complex` THEN DISCH_TAC THEN EXPAND_TAC "z" THEN
    REWRITE_TAC[INFINITE_ADELE_RING_SUB] THEN
    FIRST_X_ASSUM(fun th -> REWRITE_TAC[RESTRICTION; th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN infinite_places k
        ==> theta_weil_emb1 (k:A ring,m:A ring) v IN complex_embeddings m /\
            theta_weil_emb2 (k,m) v IN complex_embeddings m`
  (LABEL_TAC "em") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `v:A->real`]
      THETA_WEIL_COMPONENTS_INFINITE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`] THETA_WEIL_EMBEDDINGS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `z:(A->complex)->complex` o CONJUNCT1 o
    CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `sum (infinite_places (k:A ring))
      (\v. norm((z:(A->complex)->complex) (theta_weil_emb1 (k,m) v)) pow 2 +
           norm(z (theta_weil_emb2 (k,m:A ring) v)) pow 2) =
    sum (infinite_places k)
      (\v. norm(ring_matrix_det complex_ring
                 (ring_matrix_map
                   (\a:(A->complex)->complex.
                        a (infinite_place_embedding k v)) (y:a1c_gi)
                  :complex^2^2) -
                ring_matrix_det complex_ring
                 (ring_matrix_map
                   (\a:(A->complex)->complex.
                        a (infinite_place_embedding k v)) (y0:a1c_gi)
                  :complex^2^2)) pow 2)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    REMOVE_THEN "em" (MP_TAC o SPEC `v:A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    REMOVE_THEN "c0" (MP_TAC o SPEC `v:A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    REMOVE_THEN "c1" (MP_TAC o SPEC `v:A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[VECTOR_SUB_REFL; NORM_0] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[REAL_ADD_RID];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REMOVE_THEN "ze" (MP_TAC o SPEC `sg:A->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL
   [`{sg:A->complex}`; `complex_embeddings (m:A ring)`;
    `\ge:A->complex. norm((z:(A->complex)->complex) ge) pow 2`]
   SUM_SUBSET_SIMPLE) THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS; SING_SUBSET; SUM_SING;
               REAL_LE_POW_2]);;

(* ========================================================================= *)
(* The integral of an explicit term against the combination q0 of the left   *)
(* Casimir operator and the two central derivatives of a test member         *)
(* vanishes; the exchange with the sum over the transversal, the average     *)
(* over the classes and the theta sum.                                       *)
(* ========================================================================= *)

(* The left Casimir operator of a test member (guarded as in the             *)
(* statement) is continuous and vanishes off the compact set.                *)

let A1C_CS_EQ = prove
 (`!(k:A ring) c q q'.
        a1c_cs k c q /\
        (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
             ==> q' x = q x)
        ==> a1c_cs k c q'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[a1c_cs] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN EXISTS_TAC `q:a1c_gi->complex` THEN
    ASM_SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ASM_SIMP_TAC[]]);;

let A1C_LEFT_CASIMIR_CS = prove
 (`!(k:A ring) w d fa c.
        number_field k /\ real_embeddings k = {} /\ w IN infinite_places k /\
        a1c_family k d /\ fa IN d /\
        compact_in
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k)) c /\
        (!x. x IN group_carrier
               (general_linear_group(infinite_adele_ring k)) /\
             ~(x IN c)
             ==> fa x = Cx(&0))
        ==> a1c_cs k c
             (\y. if y IN group_carrier
                           (general_linear_group(infinite_adele_ring k))
                  then arch_left_casimir k w fa y else Cx(&0))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC A1C_CS_EQ THEN
  EXISTS_TAC (mk_abs(`x:a1c_gi`,a1c_cas a1c_test_terms)) THEN
  CONJ_TAC THENL
   [MAP_EVERY (fun (fy,fx) ->
       let f = match fy with Some f -> f | None -> fx in
       MP_TAC(SPECL [`k:A ring`; `w:A->real`; `d:(a1c_gi->complex)->bool`;
                     `fa:a1c_gi->complex`; `c:a1c_gi->bool`]
         (a1c_flow2_inst fx f A1C_CS_FLOW)) THEN
       ASM_REWRITE_TAC[] THEN TRY(DISCH_THEN STRIP_ASSUME_TAC))
    a1c_cas_pairs THEN
    A1C_DEEP_SIMP_TAC[A1C_CS_CLAUSES; ETA_AX];
    X_GEN_TAC `x:a1c_gi` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC A1C_LEFT_CASIMIR_EXPLICIT THEN
    EXISTS_TAC `d:(a1c_gi->complex)->bool` THEN ASM_REWRITE_TAC[]]);;

(* A member q of a class whose slices satisfy: the operator at the identity  *)
(* is a quarter of the central derivative minus a sixteenth of the second    *)
(* central derivative. Then the integral of q against q0 vanishes.           *)

let A1C_CENTRAL_TERM_INTEGRAL = prove
 (`!(k:A ring) w d fa c dq q.
        number_field k /\ real_embeddings k = {} /\ w IN infinite_places k /\
        a1c_family k d /\ fa IN d /\
        compact_in
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k)) c /\
        (!x. x IN group_carrier
               (general_linear_group(infinite_adele_ring k)) /\
             ~(x IN c)
             ==> fa x = Cx(&0)) /\
        a1c_family k dq /\ q IN dq /\
        (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
             ==> local_casimir_hol
                  (\cm. q(ring_matrix_mul (infinite_adele_ring k)
                           (arch_inf_gl_incl_at k w cm) y))
                  (ring_matrix_1 complex_ring) =
                 Cx(&1 / &4) *
                 a1c_ld k w (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1)))
                   q y -
                 Cx(&1 / &16) *
                 a1c_j2 k w q
                  (\t. ring_mat2 (cexp(Cx t)) (Cx(&0)) (Cx(&0)) (cexp(Cx t)))
                  (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1)))
                  (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))) (&0) y)
        ==> measure_integral (arch_haar_gl2 k)
              (\y. q y *
                   ((if y IN group_carrier
                              (general_linear_group(infinite_adele_ring k))
                     then arch_left_casimir k w fa y else Cx(&0)) -
                    Cx(&1 / &4) *
                    a1c_ld k w
                     (ring_mat2 (--Cx(&1)) (--Cx(&0)) (--Cx(&0)) (--Cx(&1)))
                     fa y +
                    Cx(&1 / &16) *
                    a1c_ld2 k w
                     (ring_mat2 (--Cx(&1)) (--Cx(&0)) (--Cx(&0)) (--Cx(&1)))
                     (ring_mat2 (--Cx(&1)) (--Cx(&0)) (--Cx(&0)) (--Cx(&1)))
                     fa y)) =
            Cx(&0)`,
  let mz = a1c_flow_m A1C_FLOW_Z and az = a1c_flow_a A1C_FLOW_Z in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP A1C_HAAR_CARRIER) THEN
  MP_TAC(SPECL [`k:A ring`; `w:A->real`; `d:(a1c_gi->complex)->bool`;
                `fa:a1c_gi->complex`; `c:a1c_gi->bool`]
    (a1c_flow2_inst A1C_FLOW_Z A1C_FLOW_Z A1C_CS_FLOW)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `w:A->real`; `d:(a1c_gi->complex)->bool`;
                `fa:a1c_gi->complex`; `c:a1c_gi->bool`]
    A1C_LEFT_CASIMIR_CS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `continuous_map
     (general_linear_topology (infinite_adele_ring (k:A ring))
        (infinite_adele_topology k),euclidean) (q:a1c_gi->complex)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `a1c_family (k:A ring) dq` THEN REWRITE_TAC[a1c_family] THEN
    DISCH_THEN(MP_TAC o SPEC `q:a1c_gi->complex`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `dq:(a1c_gi->complex)->bool`;
                 `q:a1c_gi->complex`; az] A1C_LD_CONTINUOUS) THEN
  MP_TAC(REWRITE_RULE[A1C_FLOW_Z]
   (ISPECL [`k:A ring`; `w:A->real`; `dq:(a1c_gi->complex)->bool`;
            `q:a1c_gi->complex`; mz; az; az; `&0`]
      A1C_JET_CONTINUOUS_POINT)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL a1c_tt_vars A1C_CASIMIR_TRANSPOSE) THEN
  MP_TAC(REWRITE_RULE[A1C_FLOW_Z; RING_MAT2_COMPONENT]
   (ISPECL [`k:A ring`; `w:A->real`; `d:(a1c_gi->complex)->bool`;
            `fa:a1c_gi->complex`; `c:a1c_gi->bool`;
            `dq:(a1c_gi->complex)->bool`; `q:a1c_gi->complex`; mz; az]
      A1C_FAMILY_TRANSPOSE_1)) THEN
  MP_TAC(REWRITE_RULE[A1C_FLOW_Z; RING_MAT2_COMPONENT]
   (ISPECL [`k:A ring`; `w:A->real`; `d:(a1c_gi->complex)->bool`;
            `fa:a1c_gi->complex`; `c:a1c_gi->bool`;
            `dq:(a1c_gi->complex)->bool`; `q:a1c_gi->complex`; mz; az;
            mz; az] A1C_FAMILY_TRANSPOSE_2)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:a1c_gi->bool`; `q:a1c_gi->complex`]
    A1C_INT_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  A1C_DEEP_SIMP_TAC[A1C_CS_CLAUSES; ETA_AX] THEN
  SUBGOAL_THEN
   `measure_integral (arch_haar_gl2 (k:A ring))
     (\y. local_casimir_hol
           (\cm. (q:a1c_gi->complex)
                  (ring_matrix_mul (infinite_adele_ring k)
                     (arch_inf_gl_incl_at k w cm) y))
           (ring_matrix_1 complex_ring) * fa y) =
    measure_integral (arch_haar_gl2 k)
     (\y. (Cx(&1 / &4) *
           a1c_ld k w (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))) q y -
           Cx(&1 / &16) *
           a1c_j2 k w q
            (\t. ring_mat2 (cexp(Cx t)) (Cx(&0)) (Cx(&0)) (cexp(Cx t)))
            (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1)))
            (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))) (&0) y) *
          fa y)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `(!x. x IN measure_carrier m ==> (f:A->complex) x = h x)
      ==> measure_integral m f = measure_integral m h`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:a1c_gi->bool`; `fa:a1c_gi->complex`]
    A1C_INT_CLAUSES_LEFT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  A1C_DEEP_SIMP_TAC[CONTINUOUS_MAP_COMPLEX_LMUL; ETA_AX] THEN
  CONV_TAC COMPLEX_RING);;

(* The explicit terms.                                                       *)

let A1C_GTERM_INTEGRAL = prove
 (`!(k:A ring) w d fa c (xv:(A->real)->complex^2^2) h1 h2 z1 z2 fv.
        number_field k /\ real_embeddings k = {} /\ w IN infinite_places k /\
        a1c_family k d /\ fa IN d /\
        compact_in
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k)) c /\
        (!x. x IN group_carrier
               (general_linear_group(infinite_adele_ring k)) /\
             ~(x IN c)
             ==> fa x = Cx(&0)) /\
        (!v. v IN infinite_places k
             ==> ~(h1 v = Cx(&0)) /\ ~(h2 v = Cx(&0)) /\
                 ring_matrix_det complex_ring (xv v) = h1 v * h2 v)
        ==> measure_integral (arch_haar_gl2 k)
              (\y. a1c_gterm k xv h1 h2 z1 z2 fv y *
                   ((if y IN group_carrier
                              (general_linear_group(infinite_adele_ring k))
                     then arch_left_casimir k w fa y else Cx(&0)) -
                    Cx(&1 / &4) *
                    a1c_ld k w
                     (ring_mat2 (--Cx(&1)) (--Cx(&0)) (--Cx(&0)) (--Cx(&1)))
                     fa y +
                    Cx(&1 / &16) *
                    a1c_ld2 k w
                     (ring_mat2 (--Cx(&1)) (--Cx(&0)) (--Cx(&0)) (--Cx(&1)))
                     (ring_mat2 (--Cx(&1)) (--Cx(&0)) (--Cx(&0)) (--Cx(&1)))
                     fa y)) =
            Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `a1c_smooth (k:A ring) (a1c_gterm k xv h1 h2 z1 z2 fv)`
  MP_TAC THENL
   [MATCH_MP_TAC A1C_GTERM_SMOOTH_DEF THEN ASM_SIMP_TAC[COMPLEX_ENTIRE];
    REWRITE_TAC[a1c_smooth] THEN
    DISCH_THEN(X_CHOOSE_THEN `dq:(a1c_gi->complex)->bool`
      STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `d:(a1c_gi->complex)->bool`;
    `fa:a1c_gi->complex`; `c:a1c_gi->bool`; `dq:(a1c_gi->complex)->bool`;
    `a1c_gterm (k:A ring) xv h1 h2 z1 z2 fv`]
   A1C_CENTRAL_TERM_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `y:a1c_gi` THEN DISCH_TAC THEN
  MATCH_MP_TAC A1C_GTERM_IDENTITY THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The inclusion of GL2 of the infinite adeles into GL2 of the adeles is     *)
(* continuous, and so is a continuous function composed with a left          *)
(* translate of it (the twins of GPSU_CONTINUOUS_ARCH_GL_EMBEDDING and       *)
(* GPSU_TRANSLATE_CONTINUOUS of FLT/cbd_gps_unit.ml, which is not in         *)
(* the closure of this file).                                                *)
(* ------------------------------------------------------------------------- *)

let A1C_CONTINUOUS_ARCH_GL_EMBEDDING = prove
 (`!k:A ring.
     number_field k
     ==> continuous_map
          (general_linear_topology (infinite_adele_ring k)
             (infinite_adele_topology k),
           general_linear_topology (adele_ring k) (adele_topology k))
          (arch_gl_embedding k:a1c_gi->a1c_adele^2^2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`infinite_adele_ring (k:A ring)`;
    `finite_adele_ring(ring_of_integers (k:A ring))`;
    `infinite_adele_topology (k:A ring)`;
    `finite_adele_topology(ring_of_integers (k:A ring))`;
    `general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k):(a1c_gi)topology`;
    `\a:a1c_gi. a`;
    `\a:a1c_gi.
       (ring_matrix_1 (finite_adele_ring(ring_of_integers (k:A ring)))
        :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)`]
   CONTINUOUS_MAP_GENERAL_LINEAR_PROD_RING_PAIR) THEN
  REWRITE_TAC[GSYM adele_ring; GSYM adele_topology; CONTINUOUS_MAP_ID;
              CONTINUOUS_MAP_CONST; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MESON_TAC[TOPOLOGICAL_RING_INFINITE_ADELE_RING; topological_ring];
      ASM_SIMP_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY; DEDEKIND_RING_OF_INTEGERS];
      DISJ2_TAC THEN
      REWRITE_TAC[GSYM(el 1 (CONJUNCTS GENERAL_LINEAR_GROUP)); GROUP_ID]];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; arch_gl_embedding] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_matrix_1]);;

let A1C_TRANSLATE_CONTINUOUS = prove
 (`!(k:A ring) (f:a1c_adele^2^2->complex) gx.
     number_field k /\
     continuous_map
       (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
       f /\
     gx IN group_carrier(general_linear_group(adele_ring k))
     ==> continuous_map
           (general_linear_topology (infinite_adele_ring k)
              (infinite_adele_topology k),euclidean)
           (\y. f(ring_matrix_mul (adele_ring k) gx (arch_gl_embedding k y)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP THWH_TOPOLOGICAL_GROUP_GL2_ADELE_RING) THEN
  SUBGOAL_THEN
   `(\y:a1c_gi. (f:a1c_adele^2^2->complex)
        (ring_matrix_mul (adele_ring k) gx (arch_gl_embedding k y))) =
    (\z. f(group_mul (general_linear_group(adele_ring k)) gx z)) o
    (arch_gl_embedding k)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC
   `general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
    :(a1c_adele^2^2)topology` THEN
  ASM_SIMP_TAC[A1C_CONTINUOUS_ARCH_GL_EMBEDDING] THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring (k:A ring)):(a1c_adele^2^2)group`;
    `general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
     :(a1c_adele^2^2)topology`;
    `euclidean:complex topology`; `f:a1c_adele^2^2->complex`;
    `gx:a1c_adele^2^2`] CONTINUOUS_MAP_GROUP_TRANSLATES_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The exchange: if the integral against q of every term (the value at a     *)
(* point of the adeles of m of the vector of THETA_WEIL_LIFT_ARCH moved by   *)
(* a pair, times the product of the absolute values of the determinants)     *)
(* vanishes, then so does the integral against q of the lift at g times the  *)
(* embedded matrix.                                                          *)
(* ------------------------------------------------------------------------- *)

(* ========================================================================= *)
(* The exchange (A1C_EXCHANGE): proof.                                       *)
(*                                                                           *)
(* For y in GL2 of the infinite adeles let hy y be an idele of m as in       *)
(* A1L_ARCH_PAIR (finite part 1, the determinant of y at the first embedding *)
(* above every place and 1 at the second). The vector of THETA_WEIL_LIFT_    *)
(* ARCH at y is the vector of the datum moved by the pair (embedded y,hy y)  *)
(* (A1E_ARCH_VECTOR); hy is continuous into the ideles (A1E_ARCH_IDELE_      *)
(* CONTINUOUS, from A1C_ARCH_IDELE_COMPONENT above), so the product of a     *)
(* fixed pair with (embedded y,hy y) is continuous into the pairs (A1E_PAIR_ *)
(* CONTINUOUS). The lift at gg times the embedded y is the product of the    *)
(* absolute values of the determinants times the sum over the transversal    *)
(* of the lifts of that vector at gg diag(t,1) (A1E_LIFT_ARCH); a term is 0  *)
(* or the lift on the pairs at a pair that does not depend on y (A1E_TERM_   *)
(* INTEGRAL), which is a class average of theta sums. The integral over y    *)
(* goes inside the theta sum by THWH_MEASURE_INTEGRAL_USUM on the Haar       *)
(* measure restricted to c, with the bound of the partial sums on the        *)
(* compact image of c in the pairs (A1E_THETA_SUM_INTEGRAL), and inside the  *)
(* class average by Fubini on the product of the band of the fundamental     *)
(* domain and the group, where the kernel is continuous and bounded by       *)
(* THLF_PAIRS_BOUND (A1E_CLASS_AVERAGE_INTEGRAL, MEASURE_INTEGRAL_FUBINI_    *)
(* DOMINATED). A1E_PAIR_INTEGRAL joins the two for the lift on the pairs.    *)
(* No statement of FLT/cbd_a1_lift.ml or                                     *)
(* FLT/cbd_a1_weilcasimir.ml is used, only general lemmas of                 *)
(* FLT/cbd_a1_lift.ml.                                                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Fubini for a measurable kernel on the product of a finite measure and a   *)
(* sigma-finite measure that is dominated by an integrable function of the   *)
(* second variable; a constant factor on each side of an integrand; for a    *)
(* Haar measure the open sets are measurable and the compact sets have       *)
(* finite measure.                                                           *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRAL_FUBINI_DOMINATED = prove
 (`!(m1:A measure_space) (m2:B measure_space) (kf:A#B->complex) gf.
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        measure_carrier m1 IN measure_finite m1 /\
        measure_measurable (prod_measure m1 m2) kf /\
        measure_real_integrable m2 gf /\
        (!a. a IN measure_carrier m1
             ==> measure_integrable m2 (\b. kf(a,b))) /\
        (!a b. a IN measure_carrier m1 /\ b IN measure_carrier m2
               ==> norm(kf(a,b)) <= gf b)
        ==> measure_integrable (prod_measure m1 m2) kf /\
            measure_integrable m2
              (\b. measure_integral m1 (\a. kf(a,b))) /\
            measure_integral m2 (\b. measure_integral m1 (\a. kf(a,b))) =
            measure_integral m1 (\a. measure_integral m2 (\b. kf(a,b)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m1:A measure_space`; `m2:B measure_space`; `kf:A#B->complex`;
    `\a:A. measure_real_integral (m2:B measure_space) gf`]
   MEASURE_REAL_INTEGRAL_PROD_KERNEL_NORM_BOUND) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `measure_real_integrable (m2:B measure_space)
          (\b. norm((kf:A#B->complex)(a,b)))`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`m2:B measure_space`; `\b:B. (kf:A#B->complex)(a,b)`]
          MEASURE_REAL_INTEGRABLE_NORM_OF_INTEGRABLE) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
      X_GEN_TAC `b:B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_CONST]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PROD_FUBINI_VECTOR_SWAP) THEN SIMP_TAC[]);;

let MEASURE_INTEGRAL_COMPLEX_LMUL_RMUL = prove
 (`!(m:A measure_space) (f:A->complex) a b.
        measure_integral m (\x. (a * f x) * b) =
        (a * measure_integral m f) * b`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `(\x:A. (a * (f:A->complex) x) * b) = (\x. (a * b) * f x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
    CONV_TAC COMPLEX_RING]);;

let HAAR_MEASURE_OPEN_COMPACT_SETS = prove
 (`!(G:A group) top m.
        haar_measure G top m
        ==> measure_carrier m = topspace top /\
            (!u. open_in top u ==> u IN measure_sets m) /\
            (!c. compact_in top c ==> c IN measure_finite m)`,
  REWRITE_TAC[haar_measure; radon_measure] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[OPEN_IMP_BOREL_IN]);;

(* ------------------------------------------------------------------------- *)
(* An assignment of ideles of m to the matrices with the components of       *)
(* A1L_ARCH_PAIR and finite part 1 is continuous into the ideles (the        *)
(* components at the embeddings: A1C_ARCH_IDELE_COMPONENT above).            *)
(* ------------------------------------------------------------------------- *)

let A1E_ARCH_IDELE_CONTINUOUS = prove
 (`!(k:A ring) (m:A ring) (hy:a1c_gi->a1c_adele).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
             ==> ring_unit (adele_ring m) (hy y) /\
                 SND(hy y) = ring_1(finite_adele_ring(ring_of_integers m)) /\
                 !v. v IN infinite_places k
                     ==> FST(hy y) (theta_weil_emb1 (k,m) v) =
                         ring_matrix_det complex_ring
                          (ring_matrix_map
                            (\a:(A->complex)->complex.
                                 a (infinite_place_embedding k v)) y
                           :complex^2^2) /\
                         FST(hy y) (theta_weil_emb2 (k,m) v) = Cx(&1))
        ==> continuous_map
             (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k),idele_topology m) hy`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[idele_topology; CONTINUOUS_MAP_PAIRWISE] THEN CONJ_TAC THENL
   [REWRITE_TAC[infinite_idele_topology; CONTINUOUS_MAP_IN_SUBTOPOLOGY;
                CONTINUOUS_MAP_INTO_INFINITE_ADELES;
                TOPSPACE_GENERAL_LINEAR_TOPOLOGY; o_THM; SUBSET;
                FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `y:a1c_gi` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN
      MATCH_MP_TAC ADELE_RING_UNIT_FST THEN ASM_SIMP_TAC[];
      X_GEN_TAC `sg:A->complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC A1C_ARCH_IDELE_COMPONENT THEN
      EXISTS_TAC `m:A ring` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `y:a1c_gi` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y:a1c_gi`) THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[];
      X_GEN_TAC `y:a1c_gi` THEN DISCH_TAC THEN
      MATCH_MP_TAC ADELE_RING_UNIT_FST THEN ASM_SIMP_TAC[]];
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `\y:a1c_gi. ring_1(finite_adele_ring(ring_of_integers (m:A ring)))` THEN
    REWRITE_TAC[CONTINUOUS_MAP_CONST; o_THM;
                TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `y:a1c_gi` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      ASM_SIMP_TAC[];
      DISJ2_TAC THEN
      ASM_SIMP_TAC[TOPSPACE_FINITE_IDELE_TOPOLOGY; DEDEKIND_RING_OF_INTEGERS;
                   IN_ELIM_THM; RING_UNIT_1]]]);;

(* ------------------------------------------------------------------------- *)
(* The vector of THETA_WEIL_LIFT_ARCH is the vector of the datum moved by    *)
(* the pair of the embedded matrix and such an idele (the last step of the   *)
(* proof of THETA_WEIL_LIFT_ARCH in FLT/cbd_a1_lift.ml).                     *)
(* ------------------------------------------------------------------------- *)

let A1E_ARCH_VECTOR = prove
 (`!(k:A ring) (m:A ring) chi (y:a1c_gi) (h:a1c_adele).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        SND h = ring_1(finite_adele_ring(ring_of_integers m)) /\
        (arch_gl_embedding k y,h) IN theta_pairs (k,m) /\
        (!v. v IN infinite_places k
             ==> FST h (theta_weil_emb1 (k,m) v) =
                 ring_matrix_det complex_ring
                  (ring_matrix_map
                    (\a:(A->complex)->complex.
                         a (infinite_place_embedding k v)) y
                   :complex^2^2) /\
                 FST h (theta_weil_emb2 (k,m) v) = Cx(&1))
        ==> theta_weil_act (k,m) (arch_gl_embedding k y,h)
              (theta_weil_vector (k,m) chi) =
            ((\v:A->real.
                if v IN infinite_places k
                then weil_arch_act
                      ((ring_matrix_map
                         (\a:(A->complex)->complex.
                              a (infinite_place_embedding k v)) y
                        :complex^2^2),
                       (ring_matrix_det complex_ring
                         (ring_matrix_map
                           (\a:(A->complex)->complex.
                                a (infinite_place_embedding k v)) y
                          :complex^2^2),Cx(&1)))
                      (Cx(&0),&1,&1)
                else (Cx(&0),&1,&1)),
             SND(theta_weil_vector (k,m) chi))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `theta_weil_vector (k:A ring,m:A ring) chi IN theta_weil_space (k,m)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TLVL_VECTOR_IN_SPACE THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `finite_order_hecke_character (m:A ring) (chi:a1c_adele->complex)` THEN
    SIMP_TAC[finite_order_hecke_character];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `theta_weil_act (k:A ring,m:A ring)
      (arch_gl_embedding k (y:a1c_gi),h)
      (theta_weil_vector (k,m) chi) =
    (theta_weil_par_act (k,m) (arch_gl_embedding k y,h)
       (FST(theta_weil_vector (k,m) chi)),
     SND(theta_weil_vector (k,m) chi))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`;
      `arch_gl_embedding (k:A ring) (y:a1c_gi)`;
      `h:a1c_adele`; `FST(theta_weil_vector (k:A ring,m:A ring) chi)`;
      `SND(theta_weil_vector (k:A ring,m:A ring) chi)`]
     THETA_WEIL_ACT_INFINITE_PAIR) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[arch_gl_embedding; LAMBDA_BETA; DIMINDEX_2; SND];
    ALL_TAC] THEN
  REWRITE_TAC[PAIR_EQ] THEN
  REWRITE_TAC[theta_weil_par_act; theta_weil_vector; FST;
              RING_MATRIX_MAP_EVAL_ARCH_GL_EMBEDDING] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `v:A->real` THEN
  BETA_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:A->real`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The product of a fixed pair with the pair of the embedded matrix and its  *)
(* idele depends continuously on the matrix, as a map into the pairs.        *)
(* ------------------------------------------------------------------------- *)

let A1E_PAIR_CONTINUOUS = prove
 (`!(k:A ring) (m:A ring) (x:a1c_adele^2^2) (h:a1c_adele)
    (hy:a1c_gi->a1c_adele).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        (x,h) IN theta_pairs (k,m) /\
        (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
             ==> ring_unit (adele_ring m) (hy y) /\
                 SND(hy y) = ring_1(finite_adele_ring(ring_of_integers m)) /\
                 (arch_gl_embedding k y,hy y) IN theta_pairs (k,m) /\
                 !v. v IN infinite_places k
                     ==> FST(hy y) (theta_weil_emb1 (k,m) v) =
                         ring_matrix_det complex_ring
                          (ring_matrix_map
                            (\a:(A->complex)->complex.
                                 a (infinite_place_embedding k v)) y
                           :complex^2^2) /\
                         FST(hy y) (theta_weil_emb2 (k,m) v) = Cx(&1))
        ==> continuous_map
             (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k),
              subtopology
               (prod_topology
                 (general_linear_topology (adele_ring k) (adele_topology k))
                 (idele_topology m))
               (theta_pairs (k,m)))
             (\y. theta_pair_mul (k,m) (x,h) (arch_gl_embedding k y,hy y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `continuous_map
     (general_linear_topology (infinite_adele_ring (k:A ring))
        (infinite_adele_topology k),idele_topology (m:A ring))
     (hy:a1c_gi->a1c_adele)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC A1E_ARCH_IDELE_CONTINUOUS THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:a1c_gi` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:a1c_gi`) THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:a1c_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring))) /\
    ring_unit (adele_ring (m:A ring)) (h:a1c_adele)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(x:a1c_adele^2^2,h:a1c_adele) IN theta_pairs (k:A ring,m:A ring)` THEN
    SIMP_TAC[THLF_IN_PAIRS];
    ALL_TAC] THEN
  REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
   [REWRITE_TAC[theta_pair_mul; CONTINUOUS_MAP_PAIRED] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`general_linear_group(adele_ring (k:A ring)):(a1c_adele^2^2)group`;
        `general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
         :(a1c_adele^2^2)topology`;
        `general_linear_topology (infinite_adele_ring (k:A ring))
           (infinite_adele_topology k):(a1c_gi)topology`;
        `\y:a1c_gi. (x:a1c_adele^2^2)`;
        `arch_gl_embedding (k:A ring):a1c_gi->a1c_adele^2^2`]
       CONTINUOUS_MAP_GROUP_MUL) THEN
      REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[THWH_TOPOLOGICAL_GROUP_GL2_ADELE_RING;
                   A1C_CONTINUOUS_ARCH_GL_EMBEDDING; CONTINUOUS_MAP_CONST;
                   TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
      MP_TAC(ISPECL
       [`unit_group(adele_ring (m:A ring))`;
        `idele_topology (m:A ring)`;
        `general_linear_topology (infinite_adele_ring (k:A ring))
           (infinite_adele_topology k):(a1c_gi)topology`;
        `\y:a1c_gi. (h:a1c_adele)`; `hy:a1c_gi->a1c_adele`]
       CONTINUOUS_MAP_GROUP_MUL) THEN
      REWRITE_TAC[el 3 (CONJUNCTS UNIT_GROUP)] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES; CONTINUOUS_MAP_CONST;
                   TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM]];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    X_GEN_TAC `y:a1c_gi` THEN DISCH_TAC THEN
    MATCH_MP_TAC THLF_PAIR_MUL_IN_PAIRS THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A compact set of GL2 of the infinite adeles has finite Haar measure; the  *)
(* integral of f * q for q continuous and zero off the compact set c is the  *)
(* integral over the measure restricted to c.                                *)
(* ------------------------------------------------------------------------- *)

let A1E_COMPACT_FINITE = prove
 (`!(k:A ring) (c:a1c_gi->bool).
        number_field k /\
        compact_in
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k)) c
        ==> c IN measure_finite (arch_haar_gl2 k) /\
            c IN measure_sets (arch_haar_gl2 k) /\
            c SUBSET
            group_carrier(general_linear_group(infinite_adele_ring k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ r ==> p /\ q /\ r`) THEN
  REWRITE_TAC[MEASURE_FINITE_IMP_SETS] THEN CONJ_TAC THENL
   [MP_TAC(ISPEC `k:A ring` A1C_ARCH_HAAR_GL2) THEN
    ASM_REWRITE_TAC[haar_measure] THEN
    DISCH_THEN(MP_TAC o el 3 o CONJUNCTS) THEN
    REWRITE_TAC[radon_measure] THEN
    DISCH_THEN(MP_TAC o SPEC `c:a1c_gi->bool` o el 3 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
    REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY]]);;

let A1E_CS_RESTRICT = prove
 (`!(k:A ring) c q (f:a1c_gi->complex).
        number_field k /\
        compact_in
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k)) c /\
        a1c_cs k c q
        ==> (measure_integrable (restrict_measure (arch_haar_gl2 k) c)
               (\y. f y * q y) <=>
             measure_integrable (arch_haar_gl2 k) (\y. f y * q y)) /\
            measure_integral (restrict_measure (arch_haar_gl2 k) c)
              (\y. f y * q y) =
            measure_integral (arch_haar_gl2 k) (\y. f y * q y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[a1c_cs] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP A1C_HAAR_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:a1c_gi->bool`] A1E_COMPACT_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`arch_haar_gl2 (k:A ring)`; `c:a1c_gi->bool`;
    `\y:a1c_gi. (f:a1c_gi->complex) y * q y`]
   THAV_MEASURE_INTEGRAL_RESTRICT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:a1c_gi` THEN DISCH_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[COMPLEX_MUL_RZERO; COMPLEX_VEC_0]);;

(* ------------------------------------------------------------------------- *)
(* Along a continuous map pm into the pairs the values of the vector of the  *)
(* datum moved by pm y, and the theta sum of it, are continuous.             *)
(* ------------------------------------------------------------------------- *)

let A1E_PM_CONTINUOUS = prove
 (`!(k:A ring) (m:A ring) chi (top:B topology)
    (pm:B->a1c_adele^2^2#a1c_adele).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        continuous_map
         (top,
          subtopology
           (prod_topology
             (general_linear_topology (adele_ring k) (adele_topology k))
             (idele_topology m))
           (theta_pairs (k,m))) pm
        ==> (!pt. continuous_map (top,euclidean)
                   (\y. theta_weil_ev (k,m)
                         (theta_weil_act (k,m) (pm y)
                           (theta_weil_vector (k,m) chi)) pt)) /\
            continuous_map (top,euclidean)
             (\y. theta_sum m
                   (theta_weil_ev (k,m)
                     (theta_weil_act (k,m) (pm y)
                       (theta_weil_vector (k,m) chi))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `theta_weil_vector (k:A ring,m:A ring) chi IN theta_weil_space (k,m)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TLVL_VECTOR_IN_SPACE THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `finite_order_hecke_character (m:A ring) (chi:a1c_adele->complex)` THEN
    SIMP_TAC[finite_order_hecke_character];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `pt:a1c_adele` THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `chi:a1c_adele->complex`;
      `FST(theta_weil_vector (k:A ring,m:A ring) chi)`;
      `SND(theta_weil_vector (k:A ring,m:A ring) chi)`; `pt:a1c_adele`]
     TBND_EV_ACT_CONTINUOUS) THEN
    ASM_REWRITE_TAC[PAIR] THEN
    DISCH_THEN(MP_TAC o
      ISPECL [`pm:B->a1c_adele^2^2#a1c_adele`; `top:B topology`] o
      MATCH_MP THLF_CONTINUOUS_MAP_COMPOSE) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `chi:a1c_adele->complex`;
      `theta_weil_space (k:A ring,m:A ring)`;
      `theta_weil_act (k:A ring,m:A ring)`;
      `theta_weil_ev (k:A ring,m:A ring)`;
      `theta_weil_eps (k:A ring,m:A ring)`;
      `theta_weil_vector (k:A ring,m:A ring) chi`;
      `theta_weil_level (k:A ring,m:A ring) chi`;
      `theta_weil_bad (k:A ring,m:A ring) chi`;
      `theta_weil_vector (k:A ring,m:A ring) chi`]
     THETA_SUM_CONTINUOUS) THEN
    ASM_SIMP_TAC[THETA_KERNEL_DATUM_EXISTS] THEN
    DISCH_THEN(MP_TAC o
      ISPECL [`pm:B->a1c_adele^2^2#a1c_adele`; `top:B topology`] o
      MATCH_MP THLF_CONTINUOUS_MAP_COMPOSE) THEN
    ASM_REWRITE_TAC[]]);;

(* A bound for a product with a middle factor.                               *)

let A1E_NORM_BOUND = prove
 (`!(w:complex) e z b.
        norm e <= b ==> norm((w * e) * z) <= b * norm(w * z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `(a * e) * z = e * a * z`] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_SIMP_TAC[REAL_LE_MUL; NORM_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* The theta sum against the integral over y: for a continuous map pm into   *)
(* the pairs, a continuous weight wf and q continuous and zero off the       *)
(* compact set c, if every term has integral 0 then so has the theta sum     *)
(* (THWH_MEASURE_INTEGRAL_USUM on the measure restricted to c; the partial   *)
(* sums are bounded on the compact image of c in the pairs).                 *)
(* ------------------------------------------------------------------------- *)

let A1E_THETA_SUM_INTEGRAL = prove
 (`!(k:A ring) (m:A ring) chi c q wf (pm:a1c_gi->a1c_adele^2^2#a1c_adele).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        compact_in
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k)) c /\
        a1c_cs k c q /\
        continuous_map
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k),euclidean) wf /\
        continuous_map
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k),
          subtopology
           (prod_topology
             (general_linear_topology (adele_ring k) (adele_topology k))
             (idele_topology m))
           (theta_pairs (k,m))) pm /\
        (!xa. xa IN ring_carrier m
              ==> measure_integral (arch_haar_gl2 k)
                   (\y. (wf y *
                         theta_weil_ev (k,m)
                          (theta_weil_act (k,m) (pm y)
                            (theta_weil_vector (k,m) chi))
                          (adele_map m xa)) * q y) = Cx(&0))
        ==> measure_integral (arch_haar_gl2 k)
             (\y. (wf y *
                   theta_sum m
                    (theta_weil_ev (k,m)
                      (theta_weil_act (k,m) (pm y)
                        (theta_weil_vector (k,m) chi)))) * q y) = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `theta_kernel_datum (k:A ring,m:A ring) chi
      (theta_weil_space (k,m),theta_weil_act (k,m),theta_weil_ev (k,m),
       theta_weil_eps (k,m),theta_weil_vector (k,m) chi,
       theta_weil_level (k,m) chi,theta_weil_bad (k,m) chi)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC THETA_KERNEL_DATUM_EXISTS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    let ths = CONJUNCTS(MATCH_MP THLF_DATUM th) in
    LABEL_TAC "k1" (el 0 ths) THEN LABEL_TAC "sm" (el 3 ths) THEN
    ASSUME_TAC(el 7 ths)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [a1c_cs]) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:a1c_gi->bool`] A1E_COMPACT_FINITE) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `continuous_map
     (general_linear_topology (infinite_adele_ring (k:A ring))
        (infinite_adele_topology k),
      prod_topology
       (general_linear_topology (adele_ring k) (adele_topology k))
       (idele_topology (m:A ring)))
     (pm:a1c_gi->a1c_adele^2^2#a1c_adele) /\
    (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
         ==> pm y IN theta_pairs (k,m))`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o
      GEN_REWRITE_RULE I [CONTINUOUS_MAP_IN_SUBTOPOLOGY]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:a1c_adele->complex`;
    `general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k):(a1c_gi)topology`;
    `pm:a1c_gi->a1c_adele^2^2#a1c_adele`] A1E_PM_CONTINUOUS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ce") (LABEL_TAC "ct")) THEN
  MP_TAC(ISPECL
   [`general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k):(a1c_gi)topology`;
    `\y:a1c_gi. (wf:a1c_gi->complex) y * q y`; `c:a1c_gi->bool`]
   CONTINUOUS_MAP_NORM_BOUNDED_ON_COMPACT) THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_COMPLEX_MUL] THEN
  DISCH_THEN(X_CHOOSE_THEN `b0:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "b0"))) THEN
  MP_TAC(ISPECL
   [`general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k):(a1c_gi)topology`;
    `subtopology
      (prod_topology
        (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
        (idele_topology (m:A ring)))
      (theta_pairs (k,m))`;
    `pm:a1c_gi->a1c_adele^2^2#a1c_adele`; `c:a1c_gi->bool`]
   IMAGE_COMPACT_IN) THEN
  ASM_REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:a1c_adele->complex`;
    `theta_weil_space (k:A ring,m:A ring)`;
    `theta_weil_act (k:A ring,m:A ring)`;
    `theta_weil_ev (k:A ring,m:A ring)`;
    `theta_weil_eps (k:A ring,m:A ring)`;
    `theta_weil_vector (k:A ring,m:A ring) chi`;
    `theta_weil_level (k:A ring,m:A ring) chi`;
    `theta_weil_bad (k:A ring,m:A ring) chi`;
    `theta_weil_vector (k:A ring,m:A ring) chi`;
    `IMAGE (pm:a1c_gi->a1c_adele^2^2#a1c_adele) c`]
   THSM_THETA_SUM_UNIFORM_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:real` (LABEL_TAC "b1")) THEN
  (* the theta sum with the factors inside, at every matrix *)
  SUBGOAL_THEN
   `!y:a1c_gi.
        y IN group_carrier
              (general_linear_group(infinite_adele_ring (k:A ring)))
        ==> family_sum (ring_carrier (m:A ring))
              (\xa. (wf y *
                     theta_weil_ev (k,m)
                      (theta_weil_act (k,m)
                        ((pm:a1c_gi->a1c_adele^2^2#a1c_adele) y)
                        (theta_weil_vector (k,m) chi))
                      (adele_map m xa)) * (q:a1c_gi->complex) y) =
            (wf y *
             theta_sum m
              (theta_weil_ev (k,m)
                (theta_weil_act (k,m) (pm y) (theta_weil_vector (k,m) chi)))) *
            q y`
  (LABEL_TAC "p1") THENL
   [X_GEN_TAC `y:a1c_gi` THEN DISCH_TAC THEN REWRITE_TAC[theta_sum] THEN
    MP_TAC(ISPECL
     [`ring_carrier (m:A ring)`;
      `\x:A. theta_weil_ev (k:A ring,m:A ring)
              (theta_weil_act (k,m)
                ((pm:a1c_gi->a1c_adele^2^2#a1c_adele) y)
                (theta_weil_vector (k,m) chi))
              (adele_map m x)`;
      `\xa:A. ((wf:a1c_gi->complex) y *
               theta_weil_ev (k:A ring,m:A ring)
                (theta_weil_act (k,m)
                  ((pm:a1c_gi->a1c_adele^2^2#a1c_adele) y)
                  (theta_weil_vector (k,m) chi))
                (adele_map m xa)) * (q:a1c_gi->complex) y`;
      `(wf:a1c_gi->complex) y * (q:a1c_gi->complex) y`]
     USUM_COMPLEX_LMUL_EQ) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "sm" MATCH_MP_TAC THEN USE_THEN "k1" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[];
        REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING];
      DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  (* to the measure restricted to c *)
  MP_TAC(ISPECL
   [`k:A ring`; `c:a1c_gi->bool`; `q:a1c_gi->complex`;
    `\y:a1c_gi.
        (wf:a1c_gi->complex) y *
        theta_sum (m:A ring)
         (theta_weil_ev (k:A ring,m)
           (theta_weil_act (k,m) ((pm:a1c_gi->a1c_adele^2^2#a1c_adele) y)
             (theta_weil_vector (k,m) chi)))`]
   A1E_CS_RESTRICT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  (* integrability on the restricted measure of f * q for continuous f *)
  SUBGOAL_THEN
   `!f:a1c_gi->complex.
        continuous_map
         (general_linear_topology (infinite_adele_ring (k:A ring))
            (infinite_adele_topology k),euclidean) f
        ==> measure_integrable (restrict_measure (arch_haar_gl2 k) c)
             (\y. f y * (q:a1c_gi->complex) y)`
  (LABEL_TAC "ig") THENL
   [X_GEN_TAC `f:a1c_gi->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `c:a1c_gi->bool`; `q:a1c_gi->complex`;
      `f:a1c_gi->complex`] A1E_CS_RESTRICT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `c:a1c_gi->bool`; `f:a1c_gi->complex`;
      `q:a1c_gi->complex`] A1C_CS_INT) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`restrict_measure (arch_haar_gl2 (k:A ring)) (c:a1c_gi->bool)`;
    `ring_carrier (m:A ring)`;
    `\(xa:A) (y:a1c_gi).
        ((wf:a1c_gi->complex) y *
         theta_weil_ev (k:A ring,m:A ring)
          (theta_weil_act (k,m) ((pm:a1c_gi->a1c_adele^2^2#a1c_adele) y)
            (theta_weil_vector (k,m) chi))
          (adele_map m xa)) * (q:a1c_gi->complex) y`;
    `b0 * b1:real`]
   THWH_MEASURE_INTEGRAL_USUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[NUMBER_FIELD_CARRIER_COUNTABLE];
      ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM; SUBSET_REFL];
      X_GEN_TAC `xa:A` THEN DISCH_TAC THEN
      USE_THEN "ig" (MP_TAC o SPEC
       `\y:a1c_gi.
          (wf:a1c_gi->complex) y *
          theta_weil_ev (k:A ring,m:A ring)
           (theta_weil_act (k,m) ((pm:a1c_gi->a1c_adele^2^2#a1c_adele) y)
             (theta_weil_vector (k,m) chi))
           (adele_map m xa)`) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
      ASM_REWRITE_TAC[ETA_AX];
      MP_TAC(ISPECL
       [`arch_haar_gl2 (k:A ring)`; `c:a1c_gi->bool`;
        `\y:a1c_gi.
           family_sum (ring_carrier (m:A ring))
            (\a. ((wf:a1c_gi->complex) y *
                  theta_weil_ev (k:A ring,m)
                   (theta_weil_act (k,m)
                     ((pm:a1c_gi->a1c_adele^2^2#a1c_adele) y)
                     (theta_weil_vector (k,m) chi))
                   (adele_map m a)) * (q:a1c_gi->complex) y)`;
        `\y:a1c_gi.
           ((wf:a1c_gi->complex) y *
            theta_sum (m:A ring)
             (theta_weil_ev (k:A ring,m)
               (theta_weil_act (k,m)
                 ((pm:a1c_gi->a1c_adele^2^2#a1c_adele) y)
                 (theta_weil_vector (k,m) chi)))) * (q:a1c_gi->complex) y`]
       THAV_MEASURE_INTEGRABLE_RESTRICT_EQ) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [X_GEN_TAC `y:a1c_gi` THEN DISCH_TAC THEN
        USE_THEN "p1" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "ig" (MP_TAC o SPEC
       `\y:a1c_gi.
          (wf:a1c_gi->complex) y *
          theta_sum (m:A ring)
           (theta_weil_ev (k:A ring,m)
             (theta_weil_act (k,m) ((pm:a1c_gi->a1c_adele^2^2#a1c_adele) y)
               (theta_weil_vector (k,m) chi)))`) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
      ASM_REWRITE_TAC[ETA_AX];
      ASM_SIMP_TAC[RESTRICT_MEASURE] THEN
      MAP_EVERY X_GEN_TAC [`y:a1c_gi`; `t:A->bool`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `sum t (\a:A. norm(((wf:a1c_gi->complex) y *
                          theta_weil_ev (k:A ring,m:A ring)
                           (theta_weil_act (k,m)
                             ((pm:a1c_gi->a1c_adele^2^2#a1c_adele) y)
                             (theta_weil_vector (k,m) chi))
                           (adele_map m a)) * (q:a1c_gi->complex) y)) =
        norm(wf y * q y) *
        sum t (\a. norm(theta_weil_ev (k,m)
                         (theta_weil_act (k,m) (pm y)
                           (theta_weil_vector (k,m) chi))
                         (adele_map m a)))`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ THEN
        REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
        REAL_ARITH_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "b0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[NORM_POS_LE];
        USE_THEN "b1" MATCH_MP_TAC THEN ASM_SIMP_TAC[FUN_IN_IMAGE]]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "us") (LABEL_TAC "ex")) THEN
  TRANS_TAC EQ_TRANS
   `measure_integral (restrict_measure (arch_haar_gl2 (k:A ring)) c)
     (\y:a1c_gi.
        family_sum (ring_carrier (m:A ring))
         (\a. ((wf:a1c_gi->complex) y *
               theta_weil_ev (k:A ring,m)
                (theta_weil_act (k,m)
                  ((pm:a1c_gi->a1c_adele^2^2#a1c_adele) y)
                  (theta_weil_vector (k,m) chi))
                (adele_map m a)) * (q:a1c_gi->complex) y))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC THAV_MEASURE_INTEGRAL_RESTRICT_EQ THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:a1c_gi` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    USE_THEN "p1" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "ex" SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`ring_carrier (m:A ring)`;
    `\a:A. measure_integral (restrict_measure (arch_haar_gl2 (k:A ring)) c)
            (\y:a1c_gi.
               ((wf:a1c_gi->complex) y *
                theta_weil_ev (k:A ring,m:A ring)
                 (theta_weil_act (k,m)
                   ((pm:a1c_gi->a1c_adele^2^2#a1c_adele) y)
                   (theta_weil_vector (k,m) chi))
                 (adele_map m a)) * (q:a1c_gi->complex) y)`;
    `\a:A. measure_integral (restrict_measure (arch_haar_gl2 (k:A ring)) c)
            (\y:a1c_gi.
               ((wf:a1c_gi->complex) y *
                theta_weil_ev (k:A ring,m:A ring)
                 (theta_weil_act (k,m)
                   ((pm:a1c_gi->a1c_adele^2^2#a1c_adele) y)
                   (theta_weil_vector (k,m) chi))
                 (adele_map m a)) * (q:a1c_gi->complex) y)`;
    `Cx(&0)`]
   USUM_COMPLEX_LMUL_EQ) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `xa:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `c:a1c_gi->bool`; `q:a1c_gi->complex`;
    `\y:a1c_gi.
        (wf:a1c_gi->complex) y *
        theta_weil_ev (k:A ring,m:A ring)
         (theta_weil_act (k,m) ((pm:a1c_gi->a1c_adele^2^2#a1c_adele) y)
           (theta_weil_vector (k,m) chi))
         (adele_map m xa)`]
   A1E_CS_RESTRICT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The class average against the integral over y (Fubini): for a continuous  *)
(* map pm into the pairs, a continuous weight wf and q continuous and zero   *)
(* off the compact set c, if for every idele u of norm one the integral over *)
(* y of the function of THLF_PAIRS_NORM_ONE_CONTINUOUS at (pm y,u), with the *)
(* weight and q, is 0, then the same holds for its class average, which is   *)
(* integrable in y. The kernel is continuous on the product of the band of   *)
(* the fundamental domain and the group, and bounded on the image of c       *)
(* (THLF_PAIRS_BOUND).                                                       *)
(* ------------------------------------------------------------------------- *)

let A1E_CLASS_AVERAGE_INTEGRAL = prove
 (`!(k:A ring) (m:A ring) chi s ms d c q wf
    (pm:a1c_gi->a1c_adele^2^2#a1c_adele).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group(adele_ring m)) (idele_topology m) ms /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           ms d /\
        compact_in
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k)) c /\
        a1c_cs k c q /\
        continuous_map
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k),euclidean) wf /\
        continuous_map
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k),
          subtopology
           (prod_topology
             (general_linear_topology (adele_ring k) (adele_topology k))
             (idele_topology m))
           (theta_pairs (k,m))) pm /\
        (!u. ring_unit (adele_ring m) u /\
             idelic_norm (k,m) I u = ring_1(adele_ring k)
             ==> measure_integral (arch_haar_gl2 k)
                  (\y. (wf y *
                        chi(ring_mul (adele_ring m) (SND(pm y)) u) *
                        theta_sum m
                         (theta_weil_ev (k,m)
                           (theta_weil_act (k,m)
                             (FST(pm y),
                              ring_mul (adele_ring m) (SND(pm y)) u)
                             (theta_weil_vector (k,m) chi)))) * q y) =
                 Cx(&0))
        ==> measure_integrable (arch_haar_gl2 k)
             (\y. (wf y *
                   theta_class_average m s ms d
                    (\u. chi(ring_mul (adele_ring m) (SND(pm y)) u) *
                         theta_sum m
                          (theta_weil_ev (k,m)
                            (theta_weil_act (k,m)
                              (FST(pm y),
                               ring_mul (adele_ring m) (SND(pm y)) u)
                              (theta_weil_vector (k,m) chi))))) * q y) /\
            measure_integral (arch_haar_gl2 k)
             (\y. (wf y *
                   theta_class_average m s ms d
                    (\u. chi(ring_mul (adele_ring m) (SND(pm y)) u) *
                         theta_sum m
                          (theta_weil_ev (k,m)
                            (theta_weil_act (k,m)
                              (FST(pm y),
                               ring_mul (adele_ring m) (SND(pm y)) u)
                              (theta_weil_vector (k,m) chi))))) * q y) =
            Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `theta_kernel_datum (k:A ring,m:A ring) chi
      (theta_weil_space (k,m),theta_weil_act (k,m),theta_weil_ev (k,m),
       theta_weil_eps (k,m),theta_weil_vector (k,m) chi,
       theta_weil_level (k,m) chi,theta_weil_bad (k,m) chi)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC THETA_KERNEL_DATUM_EXISTS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o el 7 o CONJUNCTS o MATCH_MP THLF_DATUM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [a1c_cs]) THEN
  (* the band of the fundamental domain *)
  MP_TAC(ISPECL
   [`m:A ring`; `ms:a1c_adele measure_space`; `d:a1c_adele->bool`]
   THAV_CLASS_AVERAGE_BAND) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `s:A->A`; `ms:a1c_adele measure_space`;
    `d:a1c_adele->bool`] THLF_BAND) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `bd = d INTER {y:a1c_adele | ring_unit (adele_ring (m:A ring)) y /\
                               &1 <= idele_norm m y /\
                               idele_norm m y <= &2}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cr"))) THEN
  STRIP_TAC THEN
  (* the two measures: open sets, second countability, sigma-finiteness *)
  MP_TAC(ISPECL
   [`unit_group(adele_ring (m:A ring))`; `idele_topology (m:A ring)`;
    `ms:a1c_adele measure_space`] HAAR_MEASURE_OPEN_COMPACT_SETS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "om") (K ALL_TAC))) THEN
  MP_TAC(ISPEC `k:A ring` A1C_ARCH_HAAR_GL2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group(infinite_adele_ring (k:A ring)):(a1c_gi)group`;
    `general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k):(a1c_gi)topology`;
    `arch_haar_gl2 (k:A ring)`] HAAR_MEASURE_OPEN_COMPACT_SETS) THEN
  ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "og") (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `second_countable (idele_topology (m:A ring)) /\
    second_countable
     (general_linear_topology (infinite_adele_ring (k:A ring))
        (infinite_adele_topology k):(a1c_gi)topology)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SECOND_COUNTABLE_IDELE_TOPOLOGY] THEN
    MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY THEN
    ASM_SIMP_TAC[TOPSPACE_INFINITE_ADELE_TOPOLOGY;
                 SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sigma_finite_measure (ms:a1c_adele measure_space) /\
    sigma_finite_measure (arch_haar_gl2 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THENL
     [MAP_EVERY EXISTS_TAC
       [`unit_group(adele_ring (m:A ring))`; `idele_topology (m:A ring)`];
      MAP_EVERY EXISTS_TAC
       [`general_linear_group(infinite_adele_ring (k:A ring))
         :(a1c_gi)group`;
        `general_linear_topology (infinite_adele_ring (k:A ring))
           (infinite_adele_topology k):(a1c_gi)topology`]] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sigma_finite_measure (restrict_measure (ms:a1c_adele measure_space) bd)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SIGMA_FINITE_MEASURE_RESTRICT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`idele_topology (m:A ring)`; `ms:a1c_adele measure_space`;
    `bd:a1c_adele->bool`] RESTRICT_MEASURE_SUBTOPOLOGY_OPEN_SETS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MEASURE_SETS_SUBSET_CARRIER) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) (LABEL_TAC "ob"))] THEN
  (* the ratio of conjugates on the band, into the ideles of norm one *)
  SUBGOAL_THEN
   `continuous_map
     (subtopology (idele_topology (m:A ring)) bd,
      subtopology (idele_topology m)
       {u | ring_unit (adele_ring m) u /\
            idelic_norm (k:A ring,m) I u = ring_1(adele_ring k)})
     (idele_conj_ratio m s)`
  ASSUME_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      MATCH_MP_TAC IDELE_CONJ_RATIO_CONTINUOUS THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_SUBTOPOLOGY; IN_INTER;
                  IN_ELIM_THM] THEN
      X_GEN_TAC `zi:a1c_adele` THEN STRIP_TAC THEN
      USE_THEN "cr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the kernel is continuous on the product *)
  SUBGOAL_THEN
   `continuous_map
     (prod_topology
       (subtopology (idele_topology (m:A ring)) bd)
       (general_linear_topology (infinite_adele_ring (k:A ring))
          (infinite_adele_topology k)),euclidean)
     (\p:a1c_adele#a1c_gi.
        ((wf:a1c_gi->complex)(SND p) *
         chi(ring_mul (adele_ring m)
              (SND((pm:a1c_gi->a1c_adele^2^2#a1c_adele)(SND p)))
              (idele_conj_ratio m s (FST p))) *
         theta_sum m
          (theta_weil_ev (k,m)
            (theta_weil_act (k,m)
              (FST(pm(SND p)),
               ring_mul (adele_ring m) (SND(pm(SND p)))
                 (idele_conj_ratio m s (FST p)))
              (theta_weil_vector (k,m) chi)))) *
        (q:a1c_gi->complex)(SND p))`
  (LABEL_TAC "jc") THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP THLF_CONTINUOUS_MAP_COMPOSE) THEN
        REWRITE_TAC[CONTINUOUS_MAP_SND];
        MP_TAC(ISPECL
         [`k:A ring`; `m:A ring`; `chi:a1c_adele->complex`;
          `theta_weil_space (k:A ring,m:A ring)`;
          `theta_weil_act (k:A ring,m:A ring)`;
          `theta_weil_ev (k:A ring,m:A ring)`;
          `theta_weil_eps (k:A ring,m:A ring)`;
          `theta_weil_vector (k:A ring,m:A ring) chi`;
          `theta_weil_level (k:A ring,m:A ring) chi`;
          `theta_weil_bad (k:A ring,m:A ring) chi`;
          `theta_weil_vector (k:A ring,m:A ring) chi`]
         THLF_PAIRS_NORM_ONE_CONTINUOUS) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o
          ISPECL
           [`\p:a1c_adele#a1c_gi.
               ((pm:a1c_gi->a1c_adele^2^2#a1c_adele)(SND p),
                idele_conj_ratio (m:A ring) s (FST p))`;
            `prod_topology
              (subtopology (idele_topology (m:A ring)) bd)
              (general_linear_topology (infinite_adele_ring (k:A ring))
                 (infinite_adele_topology k):(a1c_gi)topology)`] o
          MATCH_MP THLF_CONTINUOUS_MAP_COMPOSE) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        REWRITE_TAC[CONTINUOUS_MAP_PAIRED] THEN CONJ_TAC THEN
        FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP THLF_CONTINUOUS_MAP_COMPOSE) THEN
        REWRITE_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND]];
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP THLF_CONTINUOUS_MAP_COMPOSE) THEN
      REWRITE_TAC[CONTINUOUS_MAP_SND]];
    ALL_TAC] THEN
  (* the bound on the compact image of c *)
  MP_TAC(ISPECL
   [`general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k):(a1c_gi)topology`;
    `subtopology
      (prod_topology
        (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
        (idele_topology (m:A ring)))
      (theta_pairs (k,m))`;
    `pm:a1c_gi->a1c_adele^2^2#a1c_adele`; `c:a1c_gi->bool`]
   IMAGE_COMPACT_IN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:a1c_adele->complex`;
    `theta_weil_space (k:A ring,m:A ring)`;
    `theta_weil_act (k:A ring,m:A ring)`;
    `theta_weil_ev (k:A ring,m:A ring)`;
    `theta_weil_eps (k:A ring,m:A ring)`;
    `theta_weil_vector (k:A ring,m:A ring) chi`;
    `theta_weil_level (k:A ring,m:A ring) chi`;
    `theta_weil_bad (k:A ring,m:A ring) chi`;
    `theta_weil_vector (k:A ring,m:A ring) chi`;
    `IMAGE (pm:a1c_gi->a1c_adele^2^2#a1c_adele) c`]
   THLF_PAIRS_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:real` (LABEL_TAC "b1")) THEN
  (* the dominating function is integrable *)
  SUBGOAL_THEN
   `measure_real_integrable (arch_haar_gl2 (k:A ring))
     (\y:a1c_gi. b1 * norm((wf:a1c_gi->complex) y * q y))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `c:a1c_gi->bool`; `wf:a1c_gi->complex`;
      `q:a1c_gi->complex`] A1C_CS_INT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MEASURE_REAL_INTEGRABLE_NORM_OF_INTEGRABLE o
               CONJUNCT1) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `b1:real` o
               MATCH_MP MEASURE_REAL_INTEGRAL_LMUL) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  (* the sections are integrable *)
  SUBGOAL_THEN
   `!zi:a1c_adele.
        zi IN bd
        ==> measure_integrable (arch_haar_gl2 (k:A ring))
             (\y:a1c_gi.
                ((wf:a1c_gi->complex) y *
                 chi(ring_mul (adele_ring (m:A ring))
                      (SND((pm:a1c_gi->a1c_adele^2^2#a1c_adele) y))
                      (idele_conj_ratio m s zi)) *
                 theta_sum m
                  (theta_weil_ev (k,m)
                    (theta_weil_act (k,m)
                      (FST(pm y),
                       ring_mul (adele_ring m) (SND(pm y))
                         (idele_conj_ratio m s zi))
                      (theta_weil_vector (k,m) chi)))) *
                (q:a1c_gi->complex) y)`
  (LABEL_TAC "si") THENL
   [X_GEN_TAC `zi:a1c_adele` THEN DISCH_TAC THEN
    USE_THEN "cr" (MP_TAC o SPEC `zi:a1c_adele`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `chi:a1c_adele->complex`;
      `theta_weil_space (k:A ring,m:A ring)`;
      `theta_weil_act (k:A ring,m:A ring)`;
      `theta_weil_ev (k:A ring,m:A ring)`;
      `theta_weil_eps (k:A ring,m:A ring)`;
      `theta_weil_vector (k:A ring,m:A ring) chi`;
      `theta_weil_level (k:A ring,m:A ring) chi`;
      `theta_weil_bad (k:A ring,m:A ring) chi`;
      `theta_weil_vector (k:A ring,m:A ring) chi`;
      `idele_conj_ratio (m:A ring) s zi`]
     THLF_PAIRS_FIXED_CONTINUOUS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o
      ISPECL
       [`pm:a1c_gi->a1c_adele^2^2#a1c_adele`;
        `general_linear_topology (infinite_adele_ring (k:A ring))
           (infinite_adele_topology k):(a1c_gi)topology`] o
      MATCH_MP THLF_CONTINUOUS_MAP_COMPOSE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `c:a1c_gi->bool`;
      `\y:a1c_gi.
          (wf:a1c_gi->complex) y *
          chi(ring_mul (adele_ring (m:A ring))
               (SND((pm:a1c_gi->a1c_adele^2^2#a1c_adele) y))
               (idele_conj_ratio m s zi)) *
          theta_sum m
           (theta_weil_ev (k:A ring,m)
             (theta_weil_act (k,m)
               (FST(pm y),
                ring_mul (adele_ring m) (SND(pm y))
                  (idele_conj_ratio m s zi))
               (theta_weil_vector (k,m) chi)))`;
      `q:a1c_gi->complex`] A1C_CS_INT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN ASM_REWRITE_TAC[ETA_AX];
      SIMP_TAC[]];
    ALL_TAC] THEN
  (* Fubini *)
  MP_TAC(ISPECL
   [`restrict_measure (ms:a1c_adele measure_space) bd`;
    `arch_haar_gl2 (k:A ring)`;
    `\p:a1c_adele#a1c_gi.
        ((wf:a1c_gi->complex)(SND p) *
         chi(ring_mul (adele_ring (m:A ring))
              (SND((pm:a1c_gi->a1c_adele^2^2#a1c_adele)(SND p)))
              (idele_conj_ratio m s (FST p))) *
         theta_sum m
          (theta_weil_ev (k:A ring,m)
            (theta_weil_act (k,m)
              (FST(pm(SND p)),
               ring_mul (adele_ring m) (SND(pm(SND p)))
                 (idele_conj_ratio m s (FST p)))
              (theta_weil_vector (k,m) chi)))) *
        (q:a1c_gi->complex)(SND p)`;
    `\y:a1c_gi. b1 * norm((wf:a1c_gi->complex) y * q y)`]
   MEASURE_INTEGRAL_FUBINI_DOMINATED) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC PROD_MEASURE_MEASURABLE_CONTINUOUS_MAP THEN
      MAP_EVERY EXISTS_TAC
       [`subtopology (idele_topology (m:A ring)) bd`;
        `general_linear_topology (infinite_adele_ring (k:A ring))
           (infinite_adele_topology k):(a1c_gi)topology`] THEN
      ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY;
                   TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
      ASM_REWRITE_TAC[];
      X_GEN_TAC `zi:a1c_adele` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      USE_THEN "si" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`zi:a1c_adele`; `y:a1c_gi`] THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_CASES_TAC `(y:a1c_gi) IN c` THENL
       [MATCH_MP_TAC A1E_NORM_BOUND THEN USE_THEN "b1" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[FUN_IN_IMAGE];
        ASM_SIMP_TAC[COMPLEX_MUL_RZERO; COMPLEX_NORM_0; REAL_MUL_RZERO;
                     REAL_LE_REFL]]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "f1") (LABEL_TAC "f2"))) THEN
  (* the class average with the factors inside *)
  SUBGOAL_THEN
   `(\y:a1c_gi.
       ((wf:a1c_gi->complex) y *
        theta_class_average (m:A ring) s ms d
         (\u. chi(ring_mul (adele_ring m)
                   (SND((pm:a1c_gi->a1c_adele^2^2#a1c_adele) y)) u) *
              theta_sum m
               (theta_weil_ev (k:A ring,m)
                 (theta_weil_act (k,m)
                   (FST(pm y),ring_mul (adele_ring m) (SND(pm y)) u)
                   (theta_weil_vector (k,m) chi))))) *
       (q:a1c_gi->complex) y) =
    (\y. measure_integral (restrict_measure ms bd)
          (\zi. (wf y *
                 chi(ring_mul (adele_ring m) (SND(pm y))
                      (idele_conj_ratio m s zi)) *
                 theta_sum m
                  (theta_weil_ev (k,m)
                    (theta_weil_act (k,m)
                      (FST(pm y),
                       ring_mul (adele_ring m) (SND(pm y))
                         (idele_conj_ratio m s zi))
                      (theta_weil_vector (k,m) chi)))) * q y))`
  SUBST1_TAC THENL
   [REWRITE_TAC[theta_class_average; MEASURE_INTEGRAL_COMPLEX_LMUL_RMUL] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "f1" ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "f2" SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`restrict_measure (ms:a1c_adele measure_space) bd`;
    `\zi:a1c_adele.
       measure_integral (arch_haar_gl2 (k:A ring))
        (\y:a1c_gi.
           ((wf:a1c_gi->complex) y *
            chi(ring_mul (adele_ring (m:A ring))
                 (SND((pm:a1c_gi->a1c_adele^2^2#a1c_adele) y))
                 (idele_conj_ratio m s zi)) *
            theta_sum m
             (theta_weil_ev (k,m)
               (theta_weil_act (k,m)
                 (FST(pm y),
                  ring_mul (adele_ring m) (SND(pm y))
                    (idele_conj_ratio m s zi))
                 (theta_weil_vector (k,m) chi)))) *
           (q:a1c_gi->complex) y)`]
   MEASURE_INTEGRAL_ZERO_ON) THEN
  REWRITE_TAC[COMPLEX_VEC_0] THEN ANTS_TAC THENL
   [X_GEN_TAC `zi:a1c_adele` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN USE_THEN "cr" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The product over the places of the absolute values of the determinants    *)
(* is continuous in the matrix.                                              *)
(* ------------------------------------------------------------------------- *)

let A1E_DET_PRODUCT_CONTINUOUS = prove
 (`!k:A ring.
        number_field k /\ real_embeddings k = {}
        ==> continuous_map
             (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k),euclidean)
             (\y:a1c_gi.
                Cx(product (infinite_places k)
                    (\v. norm(ring_matrix_det complex_ring
                           (ring_matrix_map
                             (\a:(A->complex)->complex.
                                  a (infinite_place_embedding k v)) y
                            :complex^2^2)))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_CX THEN
  MATCH_MP_TAC CONTINUOUS_MAP_REAL_PRODUCT THEN
  ASM_SIMP_TAC[FINITE_INFINITE_PLACES] THEN
  X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN
  MATCH_MP_TAC A1C_DET_PLACE_CONTINUOUS THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The lift at gg times the embedded matrix is the product of the absolute   *)
(* values of the determinants times the lift at gg of the vector moved by    *)
(* the pair of the embedded matrix and an idele h with the properties of     *)
(* A1L_ARCH_PAIR (the first steps of the proof of THETA_WEIL_LIFT_ARCH in    *)
(* FLT/cbd_a1_lift.ml, from the general lemmas of that file).                *)
(* ------------------------------------------------------------------------- *)

let A1E_LIFT_ARCH = prove
 (`!(k:A ring) (m:A ring) chi s ms d R gg (y:a1c_gi) (h:a1c_adele).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group(adele_ring m)) (idele_topology m) ms /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           ms d /\
        theta_unit_transversal (k,m) (theta_weil_bad (k,m) chi) R /\
        gg IN group_carrier(general_linear_group(adele_ring k)) /\
        y IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
        ring_unit (adele_ring m) h /\
        SND h = ring_1(finite_adele_ring(ring_of_integers m)) /\
        (arch_gl_embedding k y,h) IN theta_pairs (k,m) /\
        (!v. v IN infinite_places k
             ==> FST h (theta_weil_emb1 (k,m) v) =
                 ring_matrix_det complex_ring
                  (ring_matrix_map
                    (\a:(A->complex)->complex.
                         a (infinite_place_embedding k v)) y
                   :complex^2^2) /\
                 FST h (theta_weil_emb2 (k,m) v) = Cx(&1))
        ==> theta_level_lift (k,m) chi s ms d
              (theta_weil_act (k,m),theta_weil_ev (k,m))
              (theta_weil_vector (k,m) chi) R
              (ring_matrix_mul (adele_ring k) gg (arch_gl_embedding k y)) =
            Cx(product (infinite_places k)
                 (\v. norm(ring_matrix_det complex_ring
                        (ring_matrix_map
                          (\a:(A->complex)->complex.
                               a (infinite_place_embedding k v)) y
                         :complex^2^2)))) *
            theta_level_lift (k,m) chi s ms d
              (theta_weil_act (k,m),theta_weil_ev (k,m))
              (theta_weil_act (k,m) (arch_gl_embedding k y,h)
                (theta_weil_vector (k,m) chi))
              R gg`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `theta_weil_vector (k:A ring,m:A ring) chi IN theta_weil_space (k,m)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TLVL_VECTOR_IN_SPACE THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `finite_order_hecke_character (m:A ring) (chi:a1c_adele->complex)` THEN
    SIMP_TAC[finite_order_hecke_character];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix (infinite_adele_ring (k:A ring)) (y:a1c_gi)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(y:a1c_gi) IN
      group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))`
    THEN SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:a1c_adele->complex`; `s:A->A`;
    `ms:a1c_adele measure_space`; `d:a1c_adele->bool`; `R:a1c_adele->bool`;
    `theta_weil_vector (k:A ring,m:A ring) chi`; `gg:a1c_adele^2^2`;
    `arch_gl_embedding (k:A ring) (y:a1c_gi)`; `h:a1c_adele`]
   A1L_LEVEL_LIFT_MUL_PAIR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:a1c_adele` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `theta_weil_bad (k:A ring,m:A ring) chi`;
      `R:a1c_adele->bool`; `t:a1c_adele`] THLF_TRANSVERSAL_DIAG) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC ARCH_GL_EMBEDDING_MAT2_DIAG_COMMUTE THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
    UNDISCH_TAC
     `theta_unit_transversal (k:A ring,m:A ring)
        (theta_weil_bad (k,m) chi) R` THEN
    REWRITE_TAC[theta_unit_transversal] THEN
    DISCH_THEN(MP_TAC o SPEC `t:a1c_adele` o CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:a1c_adele->complex`; `h:a1c_adele`]
   A1L_HECKE_FINITE_ONE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_LID] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `h:a1c_adele`]
    A1L_IDELE_FINITE_ONE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o el 2 o CONJUNCTS)] THEN
  BINOP_TAC THENL
   [AP_TERM_TAC THEN MATCH_MP_TAC PRODUCT_EQ THEN
    X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_MUL_RID];
    REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Integrals that vanish: a function that agrees on the carrier with one of  *)
(* integral 0, or with a constant multiple of it.                            *)
(* ------------------------------------------------------------------------- *)

let A1E_INTEGRAL_ZERO_EQ = prove
 (`!(m:A measure_space) (f:A->complex).
        measure_integral m f = Cx(&0)
        ==> !h. (!x. x IN measure_carrier m ==> h x = f x)
                ==> measure_integral m h = Cx(&0)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `(!x. x IN measure_carrier m ==> (f:A->complex) x = h x)
    ==> measure_integral m f = measure_integral m h`) THEN
  ASM_REWRITE_TAC[]);;

let A1E_INTEGRAL_ZERO_LMUL = prove
 (`!(m:A measure_space) (f:A->complex).
        measure_integral m f = Cx(&0)
        ==> !a h. (!x. x IN measure_carrier m ==> h x = a * f x)
                  ==> measure_integral m h = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. a * (f:A->complex) x`]
    A1E_INTEGRAL_ZERO_EQ) THEN
  ASM_REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN; COMPLEX_MUL_RZERO] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let A1E_INTEGRABLE_ZERO_EQ = prove
 (`!(m:A measure_space) (f:A->complex).
        measure_integrable m f /\ measure_integral m f = Cx(&0)
        ==> !h. (!x. x IN measure_carrier m ==> h x = f x)
                ==> measure_integrable m h /\ measure_integral m h = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP MEASURE_INTEGRAL_EQ_ON) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A pair whose idele is multiplied by an idele of norm one is a pair; the   *)
(* pair of a product with such an idele in the last place (the form of the   *)
(* class average) in terms of the product of the pairs.                      *)
(* ------------------------------------------------------------------------- *)

let A1E_PAIR_UNIT = prove
 (`!(k:A ring) (m:A ring) (xm:a1c_adele^2^2) (hm:a1c_adele) u.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        (xm,hm) IN theta_pairs (k,m) /\
        ring_unit (adele_ring m) u /\
        idelic_norm (k,m) I u = ring_1(adele_ring k)
        ==> (xm,ring_mul (adele_ring m) hm u) IN theta_pairs (k,m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[THLF_IN_PAIRS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`] THLF_IDELIC_NORM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`hm:a1c_adele`; `u:a1c_adele`] o
             el 1 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_UNIT_MUL] THEN MATCH_MP_TAC RING_MUL_RID THEN
  MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN
  UNDISCH_TAC
   `(xm:a1c_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
  SIMP_TAC[IN_GENERAL_LINEAR_GROUP]);;

let A1E_PAIR_SHIFT = prove
 (`!(k:A ring) (m:A ring) chi (xm:a1c_adele^2^2) (hm:a1c_adele)
    (xe:a1c_adele^2^2) (he:a1c_adele) u.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        (xm,hm) IN theta_pairs (k,m) /\ (xe,he) IN theta_pairs (k,m) /\
        chi he = Cx(&1) /\
        ring_unit (adele_ring m) u /\
        idelic_norm (k,m) I u = ring_1(adele_ring k)
        ==> chi(ring_mul (adele_ring m) (ring_mul (adele_ring m) hm he) u) =
            chi(ring_mul (adele_ring m) hm u) /\
            theta_weil_act (k,m)
             (ring_matrix_mul (adele_ring k) xm xe,
              ring_mul (adele_ring m) (ring_mul (adele_ring m) hm he) u)
             (theta_weil_vector (k,m) chi) =
            theta_weil_act (k,m) (xm,ring_mul (adele_ring m) hm u)
             (theta_weil_act (k,m) (xe,he) (theta_weil_vector (k,m) chi)) /\
            theta_pair_mul (k,m) (xm,ring_mul (adele_ring m) hm u) (xe,he) =
            (ring_matrix_mul (adele_ring k) xm xe,
             ring_mul (adele_ring m) (ring_mul (adele_ring m) hm he) u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(xm:a1c_adele^2^2,ring_mul (adele_ring (m:A ring)) hm u) IN
    theta_pairs (k:A ring,m)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC A1E_PAIR_UNIT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (m:A ring)) (hm:a1c_adele) /\
    ring_unit (adele_ring m) (he:a1c_adele)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(xe:a1c_adele^2^2,he:a1c_adele) IN theta_pairs (k:A ring,m:A ring)` THEN
    UNDISCH_TAC
     `(xm:a1c_adele^2^2,hm:a1c_adele) IN theta_pairs (k:A ring,m:A ring)` THEN
    SIMP_TAC[THLF_IN_PAIRS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring (m:A ring)) (ring_mul (adele_ring m) hm he)
      (u:a1c_adele) =
    ring_mul (adele_ring m) (ring_mul (adele_ring m) hm u) he`
  (LABEL_TAC "sw") THENL
   [SUBGOAL_THEN
     `(hm:a1c_adele) IN ring_carrier(adele_ring (m:A ring)) /\
      (he:a1c_adele) IN ring_carrier(adele_ring m) /\
      (u:a1c_adele) IN ring_carrier(adele_ring m)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `theta_kernel_datum (k:A ring,m:A ring) chi
      (theta_weil_space (k,m),theta_weil_act (k,m),theta_weil_ev (k,m),
       theta_weil_eps (k,m),theta_weil_vector (k,m) chi,
       theta_weil_level (k,m) chi,theta_weil_bad (k,m) chi)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC THETA_KERNEL_DATUM_EXISTS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    let ths = CONJUNCTS(MATCH_MP THLF_DATUM th) in
    LABEL_TAC "k2" (el 1 ths) THEN ASSUME_TAC(el 7 ths)) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "sw" SUBST1_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP THLF_HECKE_FACTS) THEN
    DISCH_THEN(MP_TAC o SPECL
     [`ring_mul (adele_ring (m:A ring)) hm (u:a1c_adele)`;
      `he:a1c_adele`]) THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; COMPLEX_MUL_RID];
    USE_THEN "sw" SUBST1_TAC THEN
    USE_THEN "k2" (MP_TAC o SPECL
     [`(xm:a1c_adele^2^2,ring_mul (adele_ring (m:A ring)) hm (u:a1c_adele))`;
      `(xe:a1c_adele^2^2,he:a1c_adele)`;
      `theta_weil_vector (k:A ring,m:A ring) chi`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[theta_pair_mul]];
    REWRITE_TAC[theta_pair_mul; PAIR_EQ] THEN
    USE_THEN "sw" (SUBST1_TAC o SYM) THEN REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The lift on the pairs against the integral over y, in pair form: hy is an *)
(* assignment of ideles as in A1L_ARCH_PAIR, the vector at y is the vector   *)
(* of the datum moved by the pair (embedded y,hy y), wf a continuous weight. *)
(* If the integral of every value of every moved vector vanishes, then y     *)
(* |-> wf y * (lift on the pairs of the vector at y, at a fixed pair) * q y  *)
(* is integrable with integral 0.                                            *)
(* ------------------------------------------------------------------------- *)

let A1E_PAIR_INTEGRAL = prove
 (`!(k:A ring) (m:A ring) chi s ms d c q wf (hy:a1c_gi->a1c_adele)
    (xm:a1c_adele^2^2) (hm:a1c_adele).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group(adele_ring m)) (idele_topology m) ms /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           ms d /\
        compact_in
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k)) c /\
        a1c_cs k c q /\
        continuous_map
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k),euclidean) wf /\
        (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
             ==> ring_unit (adele_ring m) (hy y) /\
                 SND(hy y) = ring_1(finite_adele_ring(ring_of_integers m)) /\
                 (arch_gl_embedding k y,hy y) IN theta_pairs (k,m) /\
                 !v. v IN infinite_places k
                     ==> FST(hy y) (theta_weil_emb1 (k,m) v) =
                         ring_matrix_det complex_ring
                          (ring_matrix_map
                            (\a:(A->complex)->complex.
                                 a (infinite_place_embedding k v)) y
                           :complex^2^2) /\
                         FST(hy y) (theta_weil_emb2 (k,m) v) = Cx(&1)) /\
        (!p pt.
           p IN theta_pairs (k,m)
           ==> measure_integral (arch_haar_gl2 k)
                (\y. (wf y *
                      theta_weil_ev (k,m)
                       (theta_weil_act (k,m) p
                         (theta_weil_act (k,m) (arch_gl_embedding k y,hy y)
                           (theta_weil_vector (k,m) chi))) pt) * q y) =
               Cx(&0)) /\
        (xm,hm) IN theta_pairs (k,m)
        ==> measure_integrable (arch_haar_gl2 k)
             (\y. (wf y *
                   theta_lift_pairs (k,m) chi s ms d
                    (theta_weil_act (k,m),theta_weil_ev (k,m))
                    (theta_weil_act (k,m) (arch_gl_embedding k y,hy y)
                      (theta_weil_vector (k,m) chi))
                    (xm,hm)) * q y) /\
            measure_integral (arch_haar_gl2 k)
             (\y. (wf y *
                   theta_lift_pairs (k,m) chi s ms d
                    (theta_weil_act (k,m),theta_weil_ev (k,m))
                    (theta_weil_act (k,m) (arch_gl_embedding k y,hy y)
                      (theta_weil_vector (k,m) chi))
                    (xm,hm)) * q y) =
            Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC th THEN LABEL_TAC "hp" (el 14 (CONJUNCTS th))) THEN
  MP_TAC(ISPEC `k:A ring` A1C_HAAR_CARRIER) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `theta_kernel_datum (k:A ring,m:A ring) chi
      (theta_weil_space (k,m),theta_weil_act (k,m),theta_weil_ev (k,m),
       theta_weil_eps (k,m),theta_weil_vector (k,m) chi,
       theta_weil_level (k,m) chi,theta_weil_bad (k,m) chi)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC THETA_KERNEL_DATUM_EXISTS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    let ths = CONJUNCTS(MATCH_MP THLF_DATUM th) in
    LABEL_TAC "k2" (el 1 ths) THEN ASSUME_TAC(el 7 ths)) THEN
  (* an idele of norm one in the last place *)
  SUBGOAL_THEN
   `!y u. y IN group_carrier
                (general_linear_group(infinite_adele_ring (k:A ring))) /\
          ring_unit (adele_ring (m:A ring)) u /\
          idelic_norm (k,m) I u = ring_1(adele_ring k)
          ==> chi(ring_mul (adele_ring m)
                   (ring_mul (adele_ring m) hm ((hy:a1c_gi->a1c_adele) y))
                   u) =
              chi(ring_mul (adele_ring m) hm u) /\
              theta_weil_act (k,m)
               (ring_matrix_mul (adele_ring k) (xm:a1c_adele^2^2)
                  (arch_gl_embedding k y),
                ring_mul (adele_ring m) (ring_mul (adele_ring m) hm (hy y)) u)
               (theta_weil_vector (k,m) chi) =
              theta_weil_act (k,m) (xm,ring_mul (adele_ring m) hm u)
               (theta_weil_act (k,m) (arch_gl_embedding k y,hy y)
                 (theta_weil_vector (k,m) chi)) /\
              theta_pair_mul (k,m) (xm,ring_mul (adele_ring m) hm u)
                (arch_gl_embedding k y,hy y) =
              (ring_matrix_mul (adele_ring k) xm (arch_gl_embedding k y),
               ring_mul (adele_ring m) (ring_mul (adele_ring m) hm (hy y)) u)`
  (LABEL_TAC "sh") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC A1E_PAIR_SHIFT THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC A1L_HECKE_FINITE_ONE THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `m:A ring`] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the theta sum for a fixed idele of norm one *)
  SUBGOAL_THEN
   `!u. ring_unit (adele_ring (m:A ring)) u /\
        idelic_norm (k:A ring,m) I u = ring_1(adele_ring k)
        ==> measure_integral (arch_haar_gl2 k)
             (\y. ((wf:a1c_gi->complex) y *
                   theta_sum m
                    (theta_weil_ev (k,m)
                      (theta_weil_act (k,m)
                        (theta_pair_mul (k,m)
                          (xm:a1c_adele^2^2,ring_mul (adele_ring m) hm u)
                          (arch_gl_embedding k y,
                           (hy:a1c_gi->a1c_adele) y))
                        (theta_weil_vector (k,m) chi)))) *
                  (q:a1c_gi->complex) y) = Cx(&0)`
  (LABEL_TAC "ts") THENL
   [X_GEN_TAC `u:a1c_adele` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(xm:a1c_adele^2^2,ring_mul (adele_ring (m:A ring)) hm u) IN
      theta_pairs (k:A ring,m)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC A1E_PAIR_UNIT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC A1E_THETA_SUM_INTEGRAL THEN
    EXISTS_TAC `c:a1c_gi->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC A1E_PAIR_CONTINUOUS THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `xa:A` THEN DISCH_TAC THEN
      USE_THEN "hp" (MP_TAC o SPECL
       [`(xm:a1c_adele^2^2,ring_mul (adele_ring (m:A ring)) hm u)`;
        `adele_map (m:A ring) xa`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP A1E_INTEGRAL_ZERO_EQ) THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:a1c_gi` THEN DISCH_TAC THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN
      AP_TERM_TAC THEN USE_THEN "k2" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  (* the product of the fixed pair with the pair of the matrix *)
  SUBGOAL_THEN
   `continuous_map
     (general_linear_topology (infinite_adele_ring (k:A ring))
        (infinite_adele_topology k),
      subtopology
       (prod_topology
         (general_linear_topology (adele_ring k) (adele_topology k))
         (idele_topology (m:A ring)))
       (theta_pairs (k,m)))
     (\y:a1c_gi.
        (ring_matrix_mul (adele_ring k) (xm:a1c_adele^2^2)
           (arch_gl_embedding k y),
         ring_mul (adele_ring m) hm ((hy:a1c_gi->a1c_adele) y)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `xm:a1c_adele^2^2`; `hm:a1c_adele`;
      `hy:a1c_gi->a1c_adele`] A1E_PAIR_CONTINUOUS) THEN
    ASM_REWRITE_TAC[theta_pair_mul];
    ALL_TAC] THEN
  (* the class average *)
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:a1c_adele->complex`; `s:A->A`;
    `ms:a1c_adele measure_space`; `d:a1c_adele->bool`; `c:a1c_gi->bool`;
    `q:a1c_gi->complex`;
    `\y:a1c_gi. Cx(sqrt(idele_norm (m:A ring) hm)) * (wf:a1c_gi->complex) y`;
    `\y:a1c_gi.
        (ring_matrix_mul (adele_ring (k:A ring)) (xm:a1c_adele^2^2)
           (arch_gl_embedding k y),
         ring_mul (adele_ring (m:A ring)) hm ((hy:a1c_gi->a1c_adele) y))`]
   A1E_CLASS_AVERAGE_INTEGRAL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[CONTINUOUS_MAP_COMPLEX_LMUL] THEN
    X_GEN_TAC `u:a1c_adele` THEN STRIP_TAC THEN
    USE_THEN "ts" (MP_TAC o SPEC `u:a1c_adele`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o
      SPEC `Cx(sqrt(idele_norm (m:A ring) hm)) *
            chi(ring_mul (adele_ring m) hm (u:a1c_adele))` o
      MATCH_MP A1E_INTEGRAL_ZERO_LMUL) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:a1c_gi` THEN DISCH_TAC THEN
    USE_THEN "sh" (MP_TAC o SPECL [`y:a1c_gi`; `u:a1c_adele`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP A1E_INTEGRABLE_ZERO_EQ) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:a1c_gi` THEN DISCH_TAC THEN
  REWRITE_TAC[theta_lift_pairs] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `(t2:complex) = t1 ==> (a * e * t2) * b = ((e * a) * t1) * b`) THEN
  MATCH_MP_TAC THAV_CLASS_AVERAGE_EQ THEN EXISTS_TAC `k:A ring` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:a1c_adele` THEN STRIP_TAC THEN
  USE_THEN "sh" (MP_TAC o SPECL [`y:a1c_gi`; `u:a1c_adele`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* A finite sum of integrable functions with integral 0.                     *)
(* ------------------------------------------------------------------------- *)

let A1E_INTEGRAL_VSUM_ZERO = prove
 (`!(m:A measure_space) (f:B->A->complex) r.
        FINITE r /\
        (!i. i IN r
             ==> measure_integrable m (f i) /\
                 measure_integral m (f i) = Cx(&0))
        ==> measure_integral m (\x. vsum r (\i. f i x)) = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:B->A->complex`; `r:B->bool`]
    MEASURE_INTEGRAL_VSUM) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
  ASM_SIMP_TAC[COMPLEX_VEC_0]);;

(* ------------------------------------------------------------------------- *)
(* One term of the sum over the transversal: the lift at a fixed matrix gx   *)
(* of the vector at y. It is 0, or the lift on the pairs at a pair that does *)
(* not depend on y (A1L_LIFT_EQ_PAIRS, THLF_DIAG_PAIR).                      *)
(* ------------------------------------------------------------------------- *)

let A1E_TERM_INTEGRAL = prove
 (`!(k:A ring) (m:A ring) chi s ms d c q wf (hy:a1c_gi->a1c_adele)
    (gx:a1c_adele^2^2).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group(adele_ring m)) (idele_topology m) ms /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           ms d /\
        compact_in
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k)) c /\
        a1c_cs k c q /\
        continuous_map
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k),euclidean) wf /\
        (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
             ==> ring_unit (adele_ring m) (hy y) /\
                 SND(hy y) = ring_1(finite_adele_ring(ring_of_integers m)) /\
                 (arch_gl_embedding k y,hy y) IN theta_pairs (k,m) /\
                 !v. v IN infinite_places k
                     ==> FST(hy y) (theta_weil_emb1 (k,m) v) =
                         ring_matrix_det complex_ring
                          (ring_matrix_map
                            (\a:(A->complex)->complex.
                                 a (infinite_place_embedding k v)) y
                           :complex^2^2) /\
                         FST(hy y) (theta_weil_emb2 (k,m) v) = Cx(&1)) /\
        (!p pt.
           p IN theta_pairs (k,m)
           ==> measure_integral (arch_haar_gl2 k)
                (\y. (wf y *
                      theta_weil_ev (k,m)
                       (theta_weil_act (k,m) p
                         (theta_weil_act (k,m) (arch_gl_embedding k y,hy y)
                           (theta_weil_vector (k,m) chi))) pt) * q y) =
               Cx(&0)) /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> measure_integrable (arch_haar_gl2 k)
             (\y. (wf y *
                   theta_lift (k,m) chi s ms d
                    (theta_weil_act (k,m),theta_weil_ev (k,m))
                    (theta_weil_act (k,m) (arch_gl_embedding k y,hy y)
                      (theta_weil_vector (k,m) chi))
                    gx) * q y) /\
            measure_integral (arch_haar_gl2 k)
             (\y. (wf y *
                   theta_lift (k,m) chi s ms d
                    (theta_weil_act (k,m),theta_weil_ev (k,m))
                    (theta_weil_act (k,m) (arch_gl_embedding k y,hy y)
                      (theta_weil_vector (k,m) chi))
                    gx) * q y) =
            Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` A1C_HAAR_CARRIER) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `theta_kernel_datum (k:A ring,m:A ring) chi
      (theta_weil_space (k,m),theta_weil_act (k,m),theta_weil_ev (k,m),
       theta_weil_eps (k,m),theta_weil_vector (k,m) chi,
       theta_weil_level (k,m) chi,theta_weil_bad (k,m) chi)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC THETA_KERNEL_DATUM_EXISTS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    let ths = CONJUNCTS(MATCH_MP THLF_DATUM th) in
    LABEL_TAC "k1" (el 0 ths) THEN ASSUME_TAC(el 7 ths)) THEN
  ASM_CASES_TAC
   `?a h. ring_unit (k:A ring) a /\ ring_unit (adele_ring (m:A ring)) h /\
          ring_matrix_det (adele_ring k) (gx:a1c_adele^2^2) =
          ring_mul (adele_ring k) (adele_map k a) (idelic_norm (k,m) I h)`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `a:A`
     (X_CHOOSE_THEN `h:a1c_adele` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `chi:a1c_adele->complex`; `s:A->A`;
      `ms:a1c_adele measure_space`; `d:a1c_adele->bool`; `c:a1c_gi->bool`;
      `q:a1c_gi->complex`; `wf:a1c_gi->complex`; `hy:a1c_gi->a1c_adele`;
      `ring_matrix_mul (adele_ring (k:A ring))
         (ring_matrix_map (adele_map k)
           (ring_mat2 (ring_inv k a) (ring_0 k) (ring_0 k) (ring_1 k)))
         (gx:a1c_adele^2^2)`;
      `h:a1c_adele`] A1E_PAIR_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC THLF_DIAG_PAIR THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP A1E_INTEGRABLE_ZERO_EQ) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:a1c_gi` THEN DISCH_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC A1L_LIFT_EQ_PAIRS THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "k1" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[theta_lift; COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0]]);;

(* ------------------------------------------------------------------------- *)
(* The exchange (the statement of the comment before this block).            *)
(* ------------------------------------------------------------------------- *)

let A1C_EXCHANGE = prove
 (`!(k:A ring) (m:A ring) chi s ms d R gg c q.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group(adele_ring m)) (idele_topology m) ms /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           ms d /\
        theta_unit_transversal (k,m) (theta_weil_bad (k,m) chi) R /\
        gg IN group_carrier(general_linear_group(adele_ring k)) /\
        compact_in
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k)) c /\
        a1c_cs k c q /\
        (!p pt.
           p IN theta_pairs (k,m)
           ==> measure_integral (arch_haar_gl2 k)
                (\y. (Cx(product (infinite_places k)
                       (\v. norm(ring_matrix_det complex_ring
                              (ring_matrix_map
                                (\a:(A->complex)->complex.
                                     a (infinite_place_embedding k v)) y
                               :complex^2^2)))) *
                      theta_weil_ev (k,m)
                       (theta_weil_act (k,m) p
                         ((\v:A->real.
                             if v IN infinite_places k
                             then weil_arch_act
                                   ((ring_matrix_map
                                      (\a:(A->complex)->complex.
                                           a (infinite_place_embedding k v))
                                      y:complex^2^2),
                                    (ring_matrix_det complex_ring
                                      (ring_matrix_map
                                        (\a:(A->complex)->complex.
                                           a (infinite_place_embedding k v))
                                        y:complex^2^2),Cx(&1)))
                                   (Cx(&0),&1,&1)
                             else (Cx(&0),&1,&1)),
                          SND(theta_weil_vector (k,m) chi))) pt) *
                     q y) =
               Cx(&0))
        ==> measure_integral (arch_haar_gl2 k)
             (\y. theta_level_lift (k,m) chi s ms d
                    (theta_weil_act (k,m),theta_weil_ev (k,m))
                    (theta_weil_vector (k,m) chi) R
                    (ring_matrix_mul (adele_ring k) gg
                       (arch_gl_embedding k y)) *
                  q y) =
            Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` A1C_HAAR_CARRIER) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  (* an idele for every matrix (A1L_ARCH_PAIR) *)
  MP_TAC(GEN `y:a1c_gi`
   (ISPECL [`k:A ring`; `m:A ring`; `y:a1c_gi`] A1L_ARCH_PAIR)) THEN
  ASM_REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `hy:a1c_gi->a1c_adele` (LABEL_TAC "hy")) THEN
  (* the hypothesis in pair form *)
  SUBGOAL_THEN
   `!p pt.
      p IN theta_pairs (k:A ring,m:A ring)
      ==> measure_integral (arch_haar_gl2 k)
           (\y. (Cx(product (infinite_places k)
                  (\v. norm(ring_matrix_det complex_ring
                         (ring_matrix_map
                           (\a:(A->complex)->complex.
                                a (infinite_place_embedding k v)) y
                          :complex^2^2)))) *
                 theta_weil_ev (k,m)
                  (theta_weil_act (k,m) p
                    (theta_weil_act (k,m)
                      (arch_gl_embedding k y,(hy:a1c_gi->a1c_adele) y)
                      (theta_weil_vector (k,m) chi))) pt) *
                (q:a1c_gi->complex) y) =
          Cx(&0)`
  (LABEL_TAC "hp") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`p:a1c_adele^2^2#a1c_adele`; `pt:a1c_adele`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP A1E_INTEGRAL_ZERO_EQ) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:a1c_gi` THEN DISCH_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC A1E_ARCH_VECTOR THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "hy" (MP_TAC o SPEC `y:a1c_gi`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  (* the sum over the transversal: every term has integral 0 *)
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [theta_unit_transversal]) THEN
  MP_TAC(ISPECL
   [`arch_haar_gl2 (k:A ring)`;
    `\(t:a1c_adele) (y:a1c_gi).
        (Cx(product (infinite_places (k:A ring))
           (\v. norm(ring_matrix_det complex_ring
                  (ring_matrix_map
                    (\a:(A->complex)->complex.
                         a (infinite_place_embedding k v)) y
                   :complex^2^2)))) *
         theta_lift (k,m:A ring) chi s ms d
          (theta_weil_act (k,m),theta_weil_ev (k,m))
          (theta_weil_act (k,m)
            (arch_gl_embedding k y,(hy:a1c_gi->a1c_adele) y)
            (theta_weil_vector (k,m) chi))
          (ring_matrix_mul (adele_ring k) gg
            (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                         (ring_1(adele_ring k))))) *
        (q:a1c_gi->complex) y`;
    `R:a1c_adele->bool`] A1E_INTEGRAL_VSUM_ZERO) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `t:a1c_adele` THEN DISCH_TAC THEN
    MATCH_MP_TAC A1E_TERM_INTEGRAL THEN EXISTS_TAC `c:a1c_gi->bool` THEN
    ASM_SIMP_TAC[A1E_DET_PRODUCT_CONTINUOUS] THEN
    MATCH_MP_TAC RING_MATRIX_MUL_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `theta_weil_bad (k:A ring,m:A ring) chi`;
      `R:a1c_adele->bool`; `t:a1c_adele`] THLF_TRANSVERSAL_DIAG) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* the lift at gg times the embedded matrix is that sum *)
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP A1E_INTEGRAL_ZERO_EQ) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:a1c_gi` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:a1c_adele->complex`; `s:A->A`;
    `ms:a1c_adele measure_space`; `d:a1c_adele->bool`; `R:a1c_adele->bool`;
    `gg:a1c_adele^2^2`; `y:a1c_gi`; `(hy:a1c_gi->a1c_adele) y`]
   A1E_LIFT_ARCH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "hy" (MP_TAC o SPEC `y:a1c_gi`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[theta_level_lift] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_COMPLEX_RMUL]);;

(* ========================================================================= *)
(* The lift at g times the embedded matrix along the centre at w; the two    *)
(* central transpositions; the statement.                                    *)
(* ========================================================================= *)

(* The lift depends on the vector only through the lift on the pairs.        *)

let A1C_LIFT_CONG = prove
 (`!(k:A ring) (m:A ring) chi s ms d act ev (v:X) (v':X) gx.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        gx IN group_carrier(general_linear_group(adele_ring k)) /\
        (!p. p IN theta_pairs (k,m)
             ==> theta_lift_pairs (k,m) chi s ms d (act,ev) v' p =
                 theta_lift_pairs (k,m) chi s ms d (act,ev) v p)
        ==> theta_lift (k,m) chi s ms d (act,ev) v' gx =
            theta_lift (k,m) chi s ms d (act,ev) v gx`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_lift] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  W(fun (asl,w) ->
      let st = find_term is_select w in
      let pv,bod = dest_select st in
      SUBGOAL_THEN (mk_exists(pv,bod)) (MP_TAC o SELECT_RULE) THENL
       [ASM_MESON_TAC[]; SPEC_TAC(st,pv)]) THEN
  GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `h:a1c_adele`
    STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC THLF_DIAG_PAIR THEN
  ASM_REWRITE_TAC[]);;

(* The lift with the level of a vector whose Gaussian parameters at w are    *)
(* moved by the torus.                                                       *)

let A1C_LEVEL_LIFT_TORUS = prove
 (`!(k:A ring) (m:A ring) chi s ms d R w par fam gg rho.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group(adele_ring m)) (idele_topology m) ms /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           ms d /\
        theta_unit_transversal (k,m) (theta_weil_bad (k,m) chi) R /\
        w IN infinite_places k /\ (par,fam) IN theta_weil_space (k,m) /\
        gg IN group_carrier(general_linear_group(adele_ring k)) /\ &0 < rho
        ==> theta_level_lift (k,m) chi s ms d
              (theta_weil_act (k,m),theta_weil_ev (k,m))
              ((\v:A->real.
                  if v = w
                  then (FST(par w),FST(SND(par w)) * rho pow 2,
                        SND(SND(par w)) / rho pow 2)
                  else par v),fam) R gg =
            theta_level_lift (k,m) chi s ms d
              (theta_weil_act (k,m),theta_weil_ev (k,m)) (par,fam) R gg`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_level_lift] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `t:a1c_adele` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC A1C_LIFT_CONG THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `theta_weil_bad (k:A ring,m:A ring) chi`;
      `R:a1c_adele->bool`; `t:a1c_adele`] THLF_TRANSVERSAL_DIAG) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ISPEC `adele_ring (k:A ring)` THLF_GL_FACTS];
    X_GEN_TAC `p:a1c_adele^2^2#a1c_adele` THEN DISCH_TAC THEN
    MATCH_MP_TAC THETA_WEIL_LIFT_PAIRS_TORUS THEN ASM_REWRITE_TAC[]]);;

(* The vector of THETA_WEIL_LIFT_ARCH is in the space.                       *)

let A1C_ARCH_VECTOR_IN_SPACE = prove
 (`!(k:A ring) (m:A ring) chi (y:a1c_gi).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        y IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> ((\v:A->real.
                if v IN infinite_places k
                then weil_arch_act
                      ((ring_matrix_map
                         (\a:(A->complex)->complex.
                              a (infinite_place_embedding k v)) y
                        :complex^2^2),
                       (ring_matrix_det complex_ring
                         (ring_matrix_map
                           (\a:(A->complex)->complex.
                                a (infinite_place_embedding k v)) y
                          :complex^2^2),Cx(&1)))
                      (Cx(&0),&1,&1)
                else (Cx(&0),&1,&1)),
             SND(theta_weil_vector (k,m) chi)) IN theta_weil_space (k,m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `chi:a1c_adele->complex`]
    TLVL_VECTOR_IN_SPACE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `finite_order_hecke_character (m:A ring) (chi:a1c_adele->complex)` THEN
    SIMP_TAC[finite_order_hecke_character];
    ALL_TAC] THEN
  REWRITE_TAC[theta_weil_vector; theta_weil_space; IN_ELIM_PAIR_THM; SND] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `yv:complex^2^2 =
    ring_matrix_map (\a:(A->complex)->complex.
       a (infinite_place_embedding (k:A ring) v)) (y:a1c_gi)` THEN
  SUBGOAL_THEN `~(ring_matrix_det complex_ring (yv:complex^2^2) = Cx(&0))`
  ASSUME_TAC THENL
   [EXPAND_TAC "yv" THEN
    UNDISCH_TAC
     `(y:a1c_gi) IN
      group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))`
    THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[A1C_PLACE_EMBEDDING];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`yv:complex^2^2`; `yv:complex^2^2`;
    `ring_matrix_det complex_ring (yv:complex^2^2),Cx(&1)`;
    `ring_matrix_det complex_ring (yv:complex^2^2),Cx(&1)`;
    `Cx(&0)`; `&1`; `&1`] WEIL_ARCH_ACT) THEN
  ASM_REWRITE_TAC[FST; SND; REAL_LT_01; COMPLEX_MUL_RID; CX_INJ;
                  REAL_OF_NUM_EQ; ARITH_EQ] THEN
  SIMP_TAC[]);;

(* A product with one factor scaled.                                         *)

let A1C_PRODUCT_AT = prove
 (`!(s:A->bool) f a c.
        FINITE s /\ a IN s
        ==> product s (\x. if x = a then c * f x else f x) = c * product s f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:A. if x = a then c * f x else f x) =
    (\x. (if x = a then c else &1) * f x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[REAL_MUL_LID];
    ASM_SIMP_TAC[PRODUCT_MUL; PRODUCT_DELTA]]);;

(* The lift at g times the embedded matrix, the matrix moved by the centre   *)
(* at w: the factor exp(2 r).                                                *)

let A1C_LIFT_CENTRAL = prove
 (`!(k:A ring) (m:A ring) chi s ms d R w gg (y:a1c_gi) r.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group(adele_ring m)) (idele_topology m) ms /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           ms d /\
        theta_unit_transversal (k,m) (theta_weil_bad (k,m) chi) R /\
        w IN infinite_places k /\
        gg IN group_carrier(general_linear_group(adele_ring k)) /\
        y IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> theta_level_lift (k,m) chi s ms d
              (theta_weil_act (k,m),theta_weil_ev (k,m))
              (theta_weil_vector (k,m) chi) R
              (ring_matrix_mul (adele_ring k) gg
                (arch_gl_embedding k
                  (ring_matrix_mul (infinite_adele_ring k)
                    (arch_inf_gl_incl_at k w
                      (ring_mat2 (cexp(Cx r)) (Cx(&0)) (Cx(&0))
                                 (cexp(Cx r)))) y))) =
            Cx(exp(&2 * r)) *
            theta_level_lift (k,m) chi s ms d
              (theta_weil_act (k,m),theta_weil_ev (k,m))
              (theta_weil_vector (k,m) chi) R
              (ring_matrix_mul (adele_ring k) gg (arch_gl_embedding k y))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP A1C_GI_MATRIX) THEN
  MP_TAC(ISPEC `k:A ring` FINITE_INFINITE_PLACES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `y':a1c_gi =
    ring_matrix_mul (infinite_adele_ring (k:A ring))
      (arch_inf_gl_incl_at k w
        (ring_mat2 (cexp(Cx r)) (Cx(&0)) (Cx(&0)) (cexp(Cx r)))) y` THEN
  SUBGOAL_THEN
   `(y':a1c_gi) IN
    group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "y'" THEN
    MP_TAC(SPECL [`k:A ring`; `w:A->real`; `y:a1c_gi`]
      (a1c_flow_inst A1C_FLOW_Z A1C_FLOW_ACT_IN_GL)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `r:real`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN infinite_places k
        ==> ring_matrix_map
             (\a:(A->complex)->complex. a (infinite_place_embedding k v))
             (y':a1c_gi) =
            if v = w
            then ring_matrix_mul complex_ring
                  (ring_mat2 (cexp(Cx r)) (Cx(&0)) (Cx(&0)) (cexp(Cx r)))
                  (ring_matrix_map
                    (\a:(A->complex)->complex.
                         a (infinite_place_embedding k w)) (y:a1c_gi))
            else ring_matrix_map
                  (\a:(A->complex)->complex.
                       a (infinite_place_embedding k v)) y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "y'" THEN
    MATCH_MP_TAC A1C_INCL_ACT_EVAL_PLACE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:a1c_adele->complex`; `s:A->A`;
    `ms:a1c_adele measure_space`; `d:a1c_adele->bool`; `R:a1c_adele->bool`;
    `gg:a1c_adele^2^2`; `y':a1c_gi`] THETA_WEIL_LIFT_ARCH) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:a1c_adele->complex`; `s:A->A`;
    `ms:a1c_adele measure_space`; `d:a1c_adele->bool`; `R:a1c_adele->bool`;
    `gg:a1c_adele^2^2`; `y:a1c_gi`] THETA_WEIL_LIFT_ARCH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `product (infinite_places (k:A ring))
     (\v. norm(ring_matrix_det complex_ring
            (ring_matrix_map
              (\a:(A->complex)->complex. a (infinite_place_embedding k v))
              (y':a1c_gi):complex^2^2))) =
    exp(&2 * r) *
    product (infinite_places k)
     (\v. norm(ring_matrix_det complex_ring
            (ring_matrix_map
              (\a:(A->complex)->complex. a (infinite_place_embedding k v))
              (y:a1c_gi):complex^2^2)))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `product (infinite_places (k:A ring))
       (\v. if v = w
            then exp(&2 * r) *
                 norm(ring_matrix_det complex_ring
                   (ring_matrix_map
                     (\a:(A->complex)->complex.
                          a (infinite_place_embedding k v))
                     (y:a1c_gi):complex^2^2))
            else norm(ring_matrix_det complex_ring
                   (ring_matrix_map
                     (\a:(A->complex)->complex.
                          a (infinite_place_embedding k v))
                     (y:a1c_gi):complex^2^2)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[A1C_DET_CENTRAL; COMPLEX_NORM_MUL; COMPLEX_NORM_CX;
                      REAL_ABS_EXP];
      MATCH_MP_TAC A1C_PRODUCT_AT THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `par = \v:A->real.
       if v IN infinite_places (k:A ring)
       then weil_arch_act
             ((ring_matrix_map
                (\a:(A->complex)->complex.
                     a (infinite_place_embedding k v)) (y:a1c_gi)
               :complex^2^2),
              (ring_matrix_det complex_ring
                (ring_matrix_map
                  (\a:(A->complex)->complex.
                       a (infinite_place_embedding k v)) y
                 :complex^2^2),Cx(&1)))
             (Cx(&0),&1,&1)
       else (Cx(&0),&1,&1)` THEN
  SUBGOAL_THEN
   `(\v:A->real.
       if v IN infinite_places (k:A ring)
       then weil_arch_act
             ((ring_matrix_map
                (\a:(A->complex)->complex.
                     a (infinite_place_embedding k v)) (y':a1c_gi)
               :complex^2^2),
              (ring_matrix_det complex_ring
                (ring_matrix_map
                  (\a:(A->complex)->complex.
                       a (infinite_place_embedding k v)) y'
                 :complex^2^2),Cx(&1)))
             (Cx(&0),&1,&1)
       else (Cx(&0),&1,&1)) =
    (\v. if v = w
         then (FST(par w),FST(SND(par w)) * exp r pow 2,
               SND(SND(par w)) / exp r pow 2)
         else par v)`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `v:A->real` THEN
    BETA_TAC THEN ASM_CASES_TAC `v:A->real = w` THENL
     [UNDISCH_THEN `v:A->real = w` SUBST_ALL_TAC THEN
      EXPAND_TAC "par" THEN ASM_SIMP_TAC[A1C_DET_CENTRAL] THEN
      ABBREV_TAC
       `yw:complex^2^2 =
        ring_matrix_map (\a:(A->complex)->complex.
           a (infinite_place_embedding (k:A ring) w)) (y:a1c_gi)` THEN
      SUBGOAL_THEN
       `~(ring_matrix_det complex_ring (yw:complex^2^2) = Cx(&0))`
      ASSUME_TAC THENL
       [EXPAND_TAC "yw" THEN
        UNDISCH_TAC
         `(y:a1c_gi) IN
          group_carrier
           (general_linear_group(infinite_adele_ring (k:A ring)))` THEN
        REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
        ASM_SIMP_TAC[A1C_PLACE_EMBEDDING];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`ring_mat2 (cexp(Cx r)) (Cx(&0)) (Cx(&0)) (cexp(Cx r))`;
        `yw:complex^2^2`; `Cx(exp(&2 * r)),Cx(&1)`;
        `ring_matrix_det complex_ring (yw:complex^2^2),Cx(&1)`;
        `Cx(&0)`; `&1`; `&1`] WEIL_ARCH_ACT) THEN
      ASM_REWRITE_TAC[FST; SND; REAL_LT_01; COMPLEX_MUL_RID; CX_INJ;
                      REAL_OF_NUM_EQ; ARITH_EQ; REAL_EXP_NZ; A1C_DET_MZ] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      X_CHOOSE_THEN `b0:complex` (X_CHOOSE_THEN `al0:real`
       (X_CHOOSE_THEN `be0:real` SUBST1_TAC))
       (SPEC `weil_arch_act
               (yw:complex^2^2,(ring_matrix_det complex_ring yw,Cx(&1)))
               (Cx(&0),&1,&1)` A1C_TRIPLE) THEN
      REWRITE_TAC[A1C_ARCH_ACT_CENTRAL; FST; SND; PAIR_EQ; real_div;
                  REAL_EXP_NEG; REAL_EXP_N];
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "par" THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:a1c_adele->complex`; `s:A->A`;
    `ms:a1c_adele measure_space`; `d:a1c_adele->bool`; `R:a1c_adele->bool`;
    `w:A->real`; `par:(A->real)->complex#real#real`;
    `SND(theta_weil_vector (k:A ring,m:A ring) chi)`;
    `gg:a1c_adele^2^2`; `exp r`] A1C_LEVEL_LIFT_TORUS) THEN
  ASM_REWRITE_TAC[REAL_EXP_POS_LT] THEN ANTS_TAC THENL
   [EXPAND_TAC "par" THEN MATCH_MP_TAC A1C_ARCH_VECTOR_IN_SPACE THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[CX_MUL; COMPLEX_MUL_ASSOC]]);;

(* ------------------------------------------------------------------------- *)
(* The statement for a member of a class that vanishes off a compact set.    *)
(* ------------------------------------------------------------------------- *)

let A1C_FINAL_ARITH = prove
 (`!a i. a - Cx(&1 / &4) * Cx(&2) * i + Cx(&1 / &16) * Cx(&4) * i = Cx(&0)
         ==> a = Cx(&1 / &4) * i`,
  REWRITE_TAC[CX_DIV] THEN CONV_TAC COMPLEX_FIELD);;

let A1C_LIFT_CASIMIR_FAMILY = prove
 (`!(k:A ring) (m:A ring) chi s ms d R w gg dt fa c.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group(adele_ring m)) (idele_topology m) ms /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           ms d /\
        theta_unit_transversal (k,m) (theta_weil_bad (k,m) chi) R /\
        w IN infinite_places k /\
        gg IN group_carrier(general_linear_group(adele_ring k)) /\
        a1c_family k dt /\ fa IN dt /\
        compact_in
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k)) c /\
        (!x. x IN group_carrier
               (general_linear_group(infinite_adele_ring k)) /\
             ~(x IN c)
             ==> fa x = Cx(&0))
        ==> measure_integral (arch_haar_gl2 k)
             (\y. theta_level_lift (k,m) chi s ms d
                    (theta_weil_act (k,m),theta_weil_ev (k,m))
                    (theta_weil_vector (k,m) chi) R
                    (ring_matrix_mul (adele_ring k) gg
                       (arch_gl_embedding k y)) *
                  (if y IN group_carrier
                             (general_linear_group(infinite_adele_ring k))
                   then arch_left_casimir k w fa y else Cx(&0))) =
            Cx(&1 / &4) *
            measure_integral (arch_haar_gl2 k)
             (\y. theta_level_lift (k,m) chi s ms d
                    (theta_weil_act (k,m),theta_weil_ev (k,m))
                    (theta_weil_vector (k,m) chi) R
                    (ring_matrix_mul (adele_ring k) gg
                       (arch_gl_embedding k y)) *
                  fa y)`,
  let mz = a1c_flow_m A1C_FLOW_Z and az = a1c_flow_a A1C_FLOW_Z in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` A1C_HAAR_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `w:A->real`; `dt:(a1c_gi->complex)->bool`;
                `fa:a1c_gi->complex`; `c:a1c_gi->bool`]
    (a1c_flow2_inst A1C_FLOW_Z A1C_FLOW_Z A1C_CS_FLOW)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `w:A->real`; `dt:(a1c_gi->complex)->bool`;
                `fa:a1c_gi->complex`; `c:a1c_gi->bool`]
    A1C_LEFT_CASIMIR_CS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `a1c_cs (k:A ring) c
     (\y. (if y IN group_carrier
                    (general_linear_group(infinite_adele_ring k))
           then arch_left_casimir k w fa y else Cx(&0)) -
          Cx(&1 / &4) *
          a1c_ld k w
           (ring_mat2 (--Cx(&1)) (--Cx(&0)) (--Cx(&0)) (--Cx(&1))) fa y +
          Cx(&1 / &16) *
          a1c_ld2 k w
           (ring_mat2 (--Cx(&1)) (--Cx(&0)) (--Cx(&0)) (--Cx(&1)))
           (ring_mat2 (--Cx(&1)) (--Cx(&0)) (--Cx(&0)) (--Cx(&1))) fa y)`
  ASSUME_TAC THENL
   [A1C_DEEP_SIMP_TAC[A1C_CS_CLAUSES; ETA_AX]; ALL_TAC] THEN
  ABBREV_TAC
   `q0 = \y:a1c_gi.
          (if y IN group_carrier
                    (general_linear_group(infinite_adele_ring (k:A ring)))
           then arch_left_casimir k w fa y else Cx(&0)) -
          Cx(&1 / &4) *
          a1c_ld k w
           (ring_mat2 (--Cx(&1)) (--Cx(&0)) (--Cx(&0)) (--Cx(&1))) fa y +
          Cx(&1 / &16) *
          a1c_ld2 k w
           (ring_mat2 (--Cx(&1)) (--Cx(&0)) (--Cx(&0)) (--Cx(&1)))
           (ring_mat2 (--Cx(&1)) (--Cx(&0)) (--Cx(&0)) (--Cx(&1))) fa y` THEN
  ABBREV_TAC
   `ph = \y:a1c_gi.
          theta_level_lift (k:A ring,m:A ring) chi s ms d
            (theta_weil_act (k,m),theta_weil_ev (k,m))
            (theta_weil_vector (k,m) chi) R
            (ring_matrix_mul (adele_ring k) gg (arch_gl_embedding k y))` THEN
  SUBGOAL_THEN
   `continuous_map
     (general_linear_topology (infinite_adele_ring (k:A ring))
        (infinite_adele_topology k),euclidean) (ph:a1c_gi->complex)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ph" THEN MATCH_MP_TAC A1C_TRANSLATE_CONTINUOUS THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `chi:a1c_adele->complex`; `s:A->A`;
      `ms:a1c_adele measure_space`; `d:a1c_adele->bool`;
      `theta_weil_space (k:A ring,m:A ring)`;
      `theta_weil_act (k:A ring,m:A ring)`;
      `theta_weil_ev (k:A ring,m:A ring)`;
      `theta_weil_eps (k:A ring,m:A ring)`;
      `theta_weil_vector (k:A ring,m:A ring) chi`;
      `theta_weil_level (k:A ring,m:A ring) chi`;
      `theta_weil_bad (k:A ring,m:A ring) chi`; `R:a1c_adele->bool`]
     THETA_LEVEL_LIFT_CONTINUOUS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC THETA_KERNEL_DATUM_EXISTS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> (ph:a1c_gi->complex)
               (ring_matrix_mul (infinite_adele_ring (k:A ring))
                 (arch_inf_gl_incl_at k w
                   (ring_mat2 (cexp(Cx r)) (Cx(&0)) (Cx(&0)) (cexp(Cx r))))
                 y) =
              Cx(exp(&2 * r)) * ph y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "ph" THEN
    MATCH_MP_TAC A1C_LIFT_CENTRAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:a1c_gi.
        theta_level_lift (k:A ring,m:A ring) chi s ms d
          (theta_weil_act (k,m),theta_weil_ev (k,m))
          (theta_weil_vector (k,m) chi) R
          (ring_matrix_mul (adele_ring k) gg (arch_gl_embedding k y)) =
        ph y`
  ASSUME_TAC THENL [EXPAND_TAC "ph" THEN REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:a1c_gi->bool`; `fa:a1c_gi->complex`]
    A1C_INT_CLAUSES_LEFT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_integral (arch_haar_gl2 (k:A ring))
     (\y. ph y *
          a1c_ld k w
           (ring_mat2 (--Cx(&1)) (--Cx(&0)) (--Cx(&0)) (--Cx(&1))) fa y) =
    Cx(&2) * measure_integral (arch_haar_gl2 k) (\y. ph y * fa y)`
  ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[A1C_FLOW_Z; RING_MAT2_COMPONENT]
     (ISPECL
       [`k:A ring`; `w:A->real`; `dt:(a1c_gi->complex)->bool`;
        `fa:a1c_gi->complex`; `c:a1c_gi->bool`; mz; az;
        `ph:a1c_gi->complex`;
        `\y:a1c_gi. Cx(&2) * (ph:a1c_gi->complex) y`] A1C_TRANSPOSE_1)) THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_COMPLEX_LMUL; ETA_AX] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `x:a1c_gi` THEN DISCH_TAC THEN
      REWRITE_TAC[A1C_CX_EXP2] THEN WCAS_VDIFF_TAC [] THEN
      REWRITE_TAC[LIFT_DROP; COMPLEX_MUL_RZERO; CEXP_0] THEN
      CONV_TAC COMPLEX_RING;
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[ETA_AX]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integral (arch_haar_gl2 (k:A ring))
     (\y. ph y *
          a1c_ld2 k w
           (ring_mat2 (--Cx(&1)) (--Cx(&0)) (--Cx(&0)) (--Cx(&1)))
           (ring_mat2 (--Cx(&1)) (--Cx(&0)) (--Cx(&0)) (--Cx(&1))) fa y) =
    Cx(&4) * measure_integral (arch_haar_gl2 k) (\y. ph y * fa y)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology k):(a1c_gi)topology`;
      `ph:a1c_gi->complex`; `c:a1c_gi->bool`]
     CONTINUOUS_MAP_NORM_BOUNDED_ON_COMPACT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `bd:real` STRIP_ASSUME_TAC) THEN
    MP_TAC(REWRITE_RULE[A1C_FLOW_Z; RING_MAT2_COMPONENT]
     (ISPECL
       [`k:A ring`; `w:A->real`; `dt:(a1c_gi->complex)->bool`;
        `fa:a1c_gi->complex`; `c:a1c_gi->bool`; mz; az; mz; az;
        `ph:a1c_gi->complex`;
        `\(a:real) (y:a1c_gi).
            Cx(&2) * Cx(exp(&2 * a)) * (ph:a1c_gi->complex) y`;
        `\(a:real) (y:a1c_gi).
            Cx(&4) * Cx(exp(&2 * a)) * (ph:a1c_gi->complex) y`;
        `&4 * exp(&2) * bd`] A1C_TRANSPOSE_2)) THEN
    REWRITE_TAC[a1c_flow_facts A1C_FLOW_Z] THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_COMPLEX_LMUL; ETA_AX] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MAP_EVERY X_GEN_TAC [`a:real`; `x:a1c_gi`] THEN DISCH_TAC THEN
        REWRITE_TAC[A1C_CX_EXP2; CX_ADD] THEN WCAS_VDIFF_TAC [] THEN
        REWRITE_TAC[LIFT_DROP; COMPLEX_ADD_RID] THEN CONV_TAC COMPLEX_RING;
        MAP_EVERY X_GEN_TAC [`a:real`; `x:a1c_gi`] THEN DISCH_TAC THEN
        REWRITE_TAC[A1C_CX_EXP2] THEN WCAS_VDIFF_TAC [] THEN
        REWRITE_TAC[LIFT_DROP] THEN CONV_TAC COMPLEX_RING;
        MAP_EVERY X_GEN_TAC [`a:real`; `x:a1c_gi`] THEN STRIP_TAC THEN
        REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_EXP;
                    REAL_ABS_NUM] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN
        CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_MUL2 THEN
        ASM_SIMP_TAC[REAL_EXP_POS_LE; NORM_POS_LE; REAL_EXP_MONO_LE] THEN
        ASM_REAL_ARITH_TAC];
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[REAL_MUL_RZERO; REAL_EXP_0; COMPLEX_MUL_LID] THEN
      ASM_SIMP_TAC[ETA_AX]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:a1c_adele->complex`; `s:A->A`;
    `ms:a1c_adele measure_space`; `d:a1c_adele->bool`; `R:a1c_adele->bool`;
    `gg:a1c_adele^2^2`; `c:a1c_gi->bool`; `q0:a1c_gi->complex`]
   A1C_EXCHANGE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`xp:a1c_adele^2^2`; `hp:a1c_adele`; `pt:a1c_adele`] THEN
    DISCH_TAC THEN EXPAND_TAC "q0" THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `measure_integral (arch_haar_gl2 (k:A ring))
       (\y. a1c_gterm k
             (\v. ring_matrix_map
                    (\a. FST a (infinite_place_embedding k v))
                    (xp:a1c_adele^2^2))
             (\v. FST (hp:a1c_adele) (theta_weil_emb1 (k,m:A ring) v))
             (\v. FST hp (theta_weil_emb2 (k,m) v))
             (\v. FST (pt:a1c_adele) (theta_weil_emb1 (k,m) v))
             (\v. FST pt (theta_weil_emb2 (k,m) v))
             (theta_weil_fam_ev (k,m)
                (theta_weil_fam_act (k,m) (xp,hp)
                   (SND(theta_weil_vector (k,m) chi))) pt) y *
            ((if y IN group_carrier
                       (general_linear_group(infinite_adele_ring k))
              then arch_left_casimir k w fa y else Cx(&0)) -
             Cx(&1 / &4) *
             a1c_ld k w
              (ring_mat2 (--Cx(&1)) (--Cx(&0)) (--Cx(&0)) (--Cx(&1)))
              fa y +
             Cx(&1 / &16) *
             a1c_ld2 k w
              (ring_mat2 (--Cx(&1)) (--Cx(&0)) (--Cx(&0)) (--Cx(&1)))
              (ring_mat2 (--Cx(&1)) (--Cx(&0)) (--Cx(&0)) (--Cx(&1)))
              fa y))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
       `(!x. x IN measure_carrier m ==> (f:A->complex) x = h x)
        ==> measure_integral m f = measure_integral m h`) THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:a1c_gi` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC A1C_PAIR_TERM THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC A1C_GTERM_INTEGRAL THEN
      MAP_EVERY EXISTS_TAC
       [`dt:(a1c_gi->complex)->bool`; `c:a1c_gi->bool`] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
      MATCH_MP_TAC TACT_PAIR_COMPONENTS_ARCH THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXPAND_TAC "q0" THEN
  MP_TAC(ISPECL [`k:A ring`; `c:a1c_gi->bool`; `ph:a1c_gi->complex`]
    A1C_INT_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  A1C_DEEP_SIMP_TAC[A1C_CS_CLAUSES; ETA_AX] THEN
  REWRITE_TAC[A1C_FINAL_ARITH]);;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let THETA_WEIL_LIFT_CASIMIR_WEAK = prove
 (`!(k:A ring) (m:A ring) chi s ms d R w fa gg.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group(adele_ring m)) (idele_topology m) ms /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           ms d /\
        theta_unit_transversal (k,m) (theta_weil_bad (k,m) chi) R /\
        w IN infinite_places k /\ is_arch_test_factor k fa /\
        gg IN group_carrier(general_linear_group(adele_ring k))
        ==> measure_integral (arch_haar_gl2 k)
             (\y. theta_level_lift (k,m) chi s ms d
                    (theta_weil_act (k,m),theta_weil_ev (k,m))
                    (theta_weil_vector (k,m) chi) R
                    (ring_matrix_mul (adele_ring k) gg
                       (arch_gl_embedding k y)) *
                  (if y IN group_carrier
                             (general_linear_group(infinite_adele_ring k))
                   then arch_left_casimir k w fa y else Cx(&0))) =
            Cx(&1 / &4) *
            measure_integral (arch_haar_gl2 k)
             (\y. theta_level_lift (k,m) chi s ms d
                    (theta_weil_act (k,m),theta_weil_ev (k,m))
                    (theta_weil_vector (k,m) chi) R
                    (ring_matrix_mul (adele_ring k) gg
                       (arch_gl_embedding k y)) *
                  fa y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP A1C_TEST_FACTOR) THEN
  DISCH_THEN(X_CHOOSE_THEN `dt:(a1c_gi->complex)->bool`
   (X_CHOOSE_THEN `c:a1c_gi->bool` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC A1C_LIFT_CASIMIR_FAMILY THEN
  MAP_EVERY EXISTS_TAC [`dt:(a1c_gi->complex)->bool`; `c:a1c_gi->bool`] THEN
  ASM_REWRITE_TAC[]);;

remove_type_abbrev "a1c_adele";;
remove_type_abbrev "a1c_gi";;
the_interface := cbd_a1_casimir_saved_interface;;
type_invention_error := cbd_a1_casimir_saved_tie;;
