(* ========================================================================= *)
(* Even smooth functions with smooth parameters as split transforms of       *)
(* SO(2)-bi-invariant functions on 2 x 2 real matrices                       *)
(*                                                                           *)
(* EXISTS_LINEAR_ENTRYSLICE_ARCHWEIGHTCHAR_ONE_SPLITTRANSFORM_EQ:            *)
(* there is a map iop from functions real^2 -> complex to functions on       *)
(* real^2^2, linear on smooth functions with compact support, such that for  *)
(* H smooth on real^(2,N)finite_sum with compact support inside a1 * a2 <> 0 *)
(* and invariant under the swap and the sign change of (a1,a2), the family   *)
(* q |-> iop (H(.,sndcart q)) (ring_mat2 q1 q2 q3 q4) is smooth with compact *)
(* support inside det <> 0, each slice has so2_bi_weight 0, and its          *)
(* split_transform at a1 a2 with a1 * a2 <> 0 is H at (a1,a2).               *)
(*                                                                           *)
(* Route: in u = a1 + a2, v = a1 - a2 the slice is even in u and v; the      *)
(* Whitney even map W (archwhitney.ml) applied twice writes it as a smooth   *)
(* function of (a1 + a2)^2 and (a1 - a2)^2, and iop h M is the Abel inverse  *)
(* (archabel.ml) of that function along xi + 2 det M, xi - 2 det M at        *)
(* lift |M|^2; the split transform is recovered by the Abel inversion, the   *)
(* family smoothness by composition of the smooth families of W and of the   *)
(* Abel inverse. The helpers (prefix ARL_) of this theorem are top-level     *)
(* theorems: the weight-1 theorem below uses them too.                       *)
(*                                                                           *)
(* Odd smooth functions with smooth parameters as split transforms of        *)
(* SO(2)-bi-weight-1 functions on 2 x 2 real matrices                        *)
(*                                                                           *)
(* EXISTS_LINEAR_ENTRYSLICE_ARCHWEIGHTCHAR_ONE_SPLITTRANSFORM_EQ:            *)
(* there is a map iop from functions real^2 -> complex to functions on       *)
(* real^2^2, linear on smooth functions with compact support, such that for  *)
(* H smooth on real^(2,N)finite_sum with compact support inside a1 * a2 <> 0, *)
(* invariant under the swap and odd under the sign change of (a1,a2), the    *)
(* family q |-> iop (H(.,sndcart q)) (ring_mat2 q1 q2 q3 q4) is smooth with  *)
(* compact support inside det <> 0, each slice has so2_bi_weight 1, and its  *)
(* split_transform at a1 a2 with a1 * a2 <> 0 is H at (a1,a2).               *)
(*                                                                           *)
(* Route: H = (a1 + a2) * H1 with H1 even and swap-invariant, H1 smooth with *)
(* compact support (odd part of the Whitney map W of archwhitney.ml in       *)
(* u = a1 + a2; continuity across a1 + a2 = 0); iop h M is the weight-0      *)
(* operator of the weight-0 theorem of archrealise.ml applied to h1, times   *)
(* the weight-1 character trace M + i (M12 - M21); the split transform of    *)
(* the product is (a1 + a2) times that of the weight-0 part plus the         *)
(* integral                                                                  *)
(* of an odd function, which is 0. Every helper (prefix ARL_) is a local let *)
(* of the weight-1 theorem unless the weight-0 theorem uses it too (top      *)
(* level).                                                                   *)
(*                                                                           *)
(* The loads run with type_invention_error off; it is set back on before     *)
(* the theorems of this file. The real Multivariate files load first, then   *)
(* archabel.ml BEFORE the Fourier library and archwhitney.ml: the Fourier    *)
(* library defines the constant eta, a variable in archabel.ml's closure.    *)
(* ========================================================================= *)

type_invention_error := false;;
(* Library/integer.ml loads first: its prioritize_int() must not be the *)
(* last priority change before 100/fourier.ml. *)
needs "Library/integer.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/lpspaces.ml";;
(* archabel.ml before the Fourier library: eta clash.                     *)
needs "FLT/archabel.ml";;
needs "FLT/archwhitney.ml";;
type_invention_error := true;;

let ARL_SQ_CHANGE = prove
 (`!f:real^1->real^N c b.
      ((\u. (&2 * drop u) % f(lift(c + drop u pow 2)))
         absolutely_integrable_on {u | &0 <= drop u} /\
       integral {u | &0 <= drop u}
         (\u. (&2 * drop u) % f(lift(c + drop u pow 2))) = b) <=>
      (f absolutely_integrable_on {x | c <= drop x} /\
       integral {x | c <= drop x} f = b)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`f:real^1->real^N`; `\u:real^1. lift(c + drop u pow 2)`;
                 `\x:real. &2 * x`; `{u:real^1 | &0 <= drop u}`; `b:real^N`]
                HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES_1) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LEBESGUE_MEASURABLE_CLOSED THEN
      REWRITE_TAC[drop; GSYM real_ge; CLOSED_HALFSPACE_COMPONENT_GE];
      REWRITE_TAC[IN_ELIM_THM; GSYM DROP_EQ; LIFT_DROP] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_POW_EQ THEN
      EXISTS_TAC `2` THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REAL_ARITH_TAC;
      X_GEN_TAC `u:real^1` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
      MP_TAC(INST [`\x:real. c + x pow 2`,`f:real->real`;
                   `&2 * drop u`,`f':real`; `drop u`,`x:real`]
                  HAS_REAL_VECTOR_DERIVATIVE_AT) THEN
      REWRITE_TAC[o_DEF; LIFT_DROP] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REAL_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[REAL_POW_1] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (\u:real^1. lift(c + drop u pow 2)) {u | &0 <= drop u} =
                {x | c <= drop x}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `x:real^1`
     THEN
    EQ_TAC THENL
     [STRIP_TAC THEN ASM_REWRITE_TAC[LIFT_DROP] THEN
      REWRITE_TAC[REAL_LE_ADDR; REAL_LE_POW_2];
      DISCH_TAC THEN EXISTS_TAC `lift(sqrt(drop x - c))` THEN
      ASM_SIMP_TAC[LIFT_DROP; SQRT_POS_LE; REAL_SUB_LE; SQRT_POW_2] THEN
      REWRITE_TAC[GSYM DROP_EQ; LIFT_DROP] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `!u:real^1. u IN {u | &0 <= drop u}
     ==> (\u. abs(&2 * drop u) % (f:real^1->real^N)(lift(c + drop u pow 2))) u
       =
         (\u. (&2 * drop u) % f(lift(c + drop u pow 2))) u` ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= (x:real) ==> abs(&2 * x) = &2 * x`];
    ALL_TAC] THEN
  EQ_TAC THEN STRIP_TAC THEN
  ASM_SMT_TAC[ABSOLUTELY_INTEGRABLE_EQ; INTEGRAL_EQ]);;

let ARL_EVEN_HALF = prove
 (`!g:real^1->real^N.
      (!u. g(--u) = g u) /\ g absolutely_integrable_on (:real^1)
      ==> integral (:real^1) g = &2 % integral {u | &0 <= drop u} g`,
  (* Multivariate/measure.ml *)
  ACCEPT_TAC INTEGRAL_EVEN_HALFLINE);;

let ARL_SQ_EVEN_AI = prove
 (`!h:real^1->real^N c R.
      h continuous_on (:real^1) /\ (!t. R <= drop t ==> h t = vec 0)
      ==> (\u. h(lift(c + drop u pow 2))) continuous_on (:real^1) /\
          (\u. h(lift(c + drop u pow 2))) absolutely_integrable_on (:real^1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\u:real^1. (h:real^1->real^N)(lift(c + drop u pow 2)))
                continuous_on (:real^1)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\u:real^1. lift(c + drop u pow 2)`; `h:real^1->real^N`;
                   `(:real^1)`] CONTINUOUS_ON_COMPOSE) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[LIFT_ADD] THEN MATCH_MP_TAC CONTINUOUS_ON_ADD THEN
      REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
      MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW THEN
      REWRITE_TAC[LIFT_DROP; CONTINUOUS_ON_ID];
      ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!u:real^1. ~(u IN interval[--lift(abs(R - c) + &1),lift(abs(R - c) + &1)])
               ==> (h:real^1->real^N)(lift(c + drop u pow 2)) = vec 0`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_INTERVAL_1; DROP_NEG; LIFT_DROP] THEN
    X_GEN_TAC `u:real^1` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
    SUBGOAL_THEN `abs(R - c) + &1 <= abs(drop(u:real^1))` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (abs(drop(u:real^1)) - &1) * abs(drop u)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_EQ THEN
  EXISTS_TAC `\u:real^1. if u IN interval[--lift(abs(R - c) + &1),
                                          lift(abs(R - c) + &1)]
                         then (h:real^1->real^N)(lift(c + drop u pow 2))
                         else vec 0` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `u:real^1` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_SMT_TAC[];
    REWRITE_TAC[ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV] THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CONTINUOUS THEN
    ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]]);;

let ARL_SINGULAR = prove
 (`!h:real^1->complex c R.
      h continuous_on (:real^1) /\ (!t. R <= drop t ==> h t = Cx(&0))
      ==> (\x. h x / Cx(sqrt(drop x - c))) absolutely_integrable_on
          {x | c < drop x} /\
          integral {x | c < drop x} (\x. h x / Cx(sqrt(drop x - c))) =
          integral (:real^1) (\u. h(lift(c + drop u pow 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real^1->complex`; `c:real`; `R:real`] ARL_SQ_EVEN_AI) THEN
  ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\u:real^1. (h:real^1->complex)(lift(c + drop u pow 2)))
                absolutely_integrable_on {u:real^1 | &0 <= drop u}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
    EXISTS_TAC `(:real^1)` THEN ASM_REWRITE_TAC[SUBSET_UNIV] THEN
    MATCH_MP_TAC LEBESGUE_MEASURABLE_CLOSED THEN
    REWRITE_TAC[drop; GSYM real_ge; CLOSED_HALFSPACE_COMPONENT_GE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:real^1. u IN {u | &0 <= drop u} DIFF {vec 0}
     ==> (&2 * drop u) %
         ((h:real^1->complex)(lift(c + drop u pow 2)) /
          Cx(sqrt(drop(lift(c + drop u pow 2)) - c))) =
         &2 % h(lift(c + drop u pow 2))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_DIFF; IN_ELIM_THM; IN_SING; GSYM DROP_EQ; DROP_VEC;
                LIFT_DROP] THEN
    X_GEN_TAC `u:real^1` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < drop(u:real^1)` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `((c:real) + x) - c = x`] THEN
    ASM_SIMP_TAC[POW_2_SQRT; REAL_LT_IMP_LE] THEN
    REWRITE_TAC[COMPLEX_CMUL; CX_MUL] THEN
    SUBGOAL_THEN `~(Cx(drop(u:real^1)) = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x:real^1. (h:real^1->complex) x / Cx(sqrt(drop x - c))`;
                 `c:real`;
                 `&2 % integral {u:real^1 | &0 <= drop u}
                         (\u. (h:real^1->complex)(lift(c + drop u pow 2)))`]
         ARL_SQ_CHANGE) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] ABSOLUTELY_INTEGRABLE_SPIKE) THEN
      EXISTS_TAC `\u:real^1. &2 % (h:real^1->complex)(lift(c + drop u pow 2))`
      THEN EXISTS_TAC `{vec 0:real^1}` THEN
      ASM_SIMP_TAC[NEGLIGIBLE_SING; ABSOLUTELY_INTEGRABLE_CMUL];
      TRANS_TAC EQ_TRANS
       `integral {u:real^1 | &0 <= drop u}
          (\u. &2 % (h:real^1->complex)(lift(c + drop u pow 2)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC INTEGRAL_SPIKE THEN EXISTS_TAC `{vec 0:real^1}` THEN
        REWRITE_TAC[NEGLIGIBLE_SING] THEN
        X_GEN_TAC `u:real^1` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC INTEGRAL_CMUL THEN
        ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]]];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `negligible({x:real^1 | c <= drop x} DIFF {x | c < drop x} UNION
               {x | c < drop x} DIFF {x | c <= drop x})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{lift c}` THEN
    REWRITE_TAC[NEGLIGIBLE_SING; SUBSET; IN_UNION; IN_DIFF; IN_ELIM_THM;
                IN_SING] THEN
    GEN_TAC THEN REWRITE_TAC[GSYM DROP_EQ; LIFT_DROP] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ABSOLUTELY_INTEGRABLE_SPIKE_SET]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `integral {x:real^1 | c <= drop x}
      (\x. (h:real^1->complex) x / Cx(sqrt(drop x - c)))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC INTEGRAL_SPIKE_SET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC ARL_EVEN_HALF THEN ASM_REWRITE_TAC[DROP_NEG] THEN
  REWRITE_TAC[REAL_POW_NEG; ARITH]);;

let ARL_CONJ_ENTRIES = prove
 (`!t a1 a2 u (m:real^2^2).
     m = ring_mat2 (cos t) (sin t) (--(sin t)) (cos t) **
         ring_mat2 a1 u (&0) a2 **
         ring_mat2 (cos t) (--(sin t)) (sin t) (cos t)
     ==> m$1$1 pow 2 + m$1$2 pow 2 + m$2$1 pow 2 + m$2$2 pow 2 =
         a1 pow 2 + a2 pow 2 + u pow 2 /\
         det m = a1 * a2`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[matrix_mul; LAMBDA_BETA; DIMINDEX_2; ARITH; SUM_2;
           RING_MAT2_COMPONENT; DET_2] THEN
  MP_TAC(SPEC `t:real` SIN_CIRCLE) THEN CONV_TAC REAL_RING);;

let ARL_SPLIT_INVARIANT = prove
 (`!(F:real^2^2->complex) (gq:real->real->complex) a1 a2.
     (!m:real^2^2. F m = gq (m$1$1 pow 2 + m$1$2 pow 2 + m$2$1 pow 2 +
                              m$2$2 pow 2) (det m)) /\
     ~(a1 * a2 = &0)
     ==> split_transform F a1 a2 =
         integral (:real^1)
           (\u:real^1. gq (a1 pow 2 + a2 pow 2 + drop u pow 2) (a1 * a2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[split_transform] THEN
  SUBGOAL_THEN
   `!th:real^1 u:real^1.
      (gq:real->real->complex)
       ((ring_mat2 (cos(drop th)) (sin(drop th)) (--(sin(drop th)))
          (cos(drop th)) ** ring_mat2 a1 (drop u) (&0) a2 **
         ring_mat2 (cos(drop th)) (--(sin(drop th))) (sin(drop th))
          (cos(drop th)))$1$1 pow 2 +
        (ring_mat2 (cos(drop th)) (sin(drop th)) (--(sin(drop th)))
          (cos(drop th)) ** ring_mat2 a1 (drop u) (&0) a2 **
         ring_mat2 (cos(drop th)) (--(sin(drop th))) (sin(drop th))
          (cos(drop th)))$1$2 pow 2 +
        (ring_mat2 (cos(drop th)) (sin(drop th)) (--(sin(drop th)))
          (cos(drop th)) ** ring_mat2 a1 (drop u) (&0) a2 **
         ring_mat2 (cos(drop th)) (--(sin(drop th))) (sin(drop th))
          (cos(drop th)))$2$1 pow 2 +
        (ring_mat2 (cos(drop th)) (sin(drop th)) (--(sin(drop th)))
          (cos(drop th)) ** ring_mat2 a1 (drop u) (&0) a2 **
         ring_mat2 (cos(drop th)) (--(sin(drop th))) (sin(drop th))
          (cos(drop th)))$2$2 pow 2)
       (det(ring_mat2 (cos(drop th)) (sin(drop th)) (--(sin(drop th)))
          (cos(drop th)) ** ring_mat2 a1 (drop u) (&0) a2 **
         ring_mat2 (cos(drop th)) (--(sin(drop th))) (sin(drop th))
          (cos(drop th)))) =
      gq (a1 pow 2 + a2 pow 2 + drop u pow 2) (a1 * a2)`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`drop th`; `a1:real`; `a2:real`; `drop u`]
      ARL_CONJ_ENTRIES) THEN
    DISCH_THEN(MP_TAC o SPEC
     `ring_mat2 (cos(drop th)) (sin(drop th)) (--(sin(drop th)))
          (cos(drop th)) ** ring_mat2 a1 (drop u) (&0) a2 **
         ring_mat2 (cos(drop th)) (--(sin(drop th))) (sin(drop th))
          (cos(drop th)):real^2^2`) THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[INTEGRAL_CONST] THEN
  SIMP_TAC[CONTENT_1; LIFT_DROP; REAL_LE_MUL; PI_POS_LE; REAL_POS] THEN
  REWRITE_TAC[COMPLEX_CMUL; COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
  SUBGOAL_THEN `&1 / (&2 * pi) * (&2 * pi - &0) = &1`
   (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LID]) THEN
  MP_TAC PI_POS THEN CONV_TAC REAL_FIELD);;

let ARL_SMOOTH_ON_COMPOSE_UNIV = prove
 (`!(f:real^M->real^N) (g:real^N->real^P).
     smooth_on (:real^M) f /\ smooth_on (:real^N) g
     ==> smooth_on (:real^M) (\x. g(f x))`,
  let SMD = prove
   (`!(f:real^A->real^B) x. smooth_on (:real^A) f ==> f differentiable (at x)`,
    MESON_TAC[SMOOTH_ON_IMP_DIFFERENTIABLE_AT; OPEN_UNIV; IN_UNIV]) in
  let PPUSE q h =
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) && is_var(rhs(concl th)) &&
         fst(dest_var(rhs(concl th))) = "PP"
      then (let ppdef = GSYM(BETA_RULE(REWRITE_RULE[FUN_EQ_THM] th)) in
            MP_TAC(BETA_RULE(SPEC q (EQ_MP (SPEC h ppdef)
              (ASSUME (mk_comb(rhs(concl th),h)))))))
      else failwith "PPUSE") in
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `PP = \h:real^M->real^P.
      !Q. (!G:real^N->real^P. smooth_on (:real^N) G
             ==> Q(\x. G((f:real^M->real^N) x))) /\
          (!h1 h2. Q h1 /\ Q h2 ==> Q(\x. h1 x + h2 x)) /\
          (!a h. smooth_on (:real^M) (\x. lift(a x)) /\ Q h
                 ==> Q(\x. a x % h x))
          ==> Q h` THEN
  SUBGOAL_THEN `!G:real^N->real^P. smooth_on (:real^N) G ==> PP(\x.
    G((f:real^M->real^N) x))` ASSUME_TAC THENL
   [EXPAND_TAC "PP" THEN REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    X_GEN_TAC `Q:(real^M->real^P)->bool` THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `Q:(real^M->real^P)->bool` o
                         check (is_forall o concl))) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!h1 h2:real^M->real^P. PP h1 /\ PP h2 ==> PP(\x. h1 x + h2 x)`
    ASSUME_TAC THENL
   [EXPAND_TAC "PP" THEN REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    X_GEN_TAC `Q:(real^M->real^P)->bool` THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `Q:(real^M->real^P)->bool` o
                         check (is_forall o concl))) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a (h:real^M->real^P). smooth_on (:real^M) (\x. lift(a x)) /\ PP
    h ==> PP(\x. a x % h x)` ASSUME_TAC THENL
   [EXPAND_TAC "PP" THEN REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    X_GEN_TAC `Q:(real^M->real^P)->bool` THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `Q:(real^M->real^P)->bool` o
                         check (is_forall o concl))) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n (a:num->real^M->real) (G:num->real^N->real^P).
      (!j. 1 <= j /\ j <= n ==> smooth_on (:real^M) (\x. lift(a j x))) /\
      (!j. 1 <= j /\ j <= n ==> smooth_on (:real^N) (G j))
      ==> PP(\x. vsum(1..n) (\j. a j x % G j ((f:real^M->real^N) x)))`
        ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ARITH_RULE `~(1 = 0)`;
                                ARITH_RULE `1 <= SUC n`] THEN
    REPEAT STRIP_TAC THENL
     [MP_TAC(SPEC `\y:real^N. vec 0:real^P` (ASSUME `!G:real^N->real^P.
       smooth_on (:real^N) G ==> PP(\x. G((f:real^M->real^N) x))`)) THEN
      SIMP_TAC[SMOOTH_ON_CONST; OPEN_UNIV];
      MATCH_MP_TAC(ASSUME `!h1 h2:real^M->real^P. PP h1 /\ PP h2 ==> PP(\x. h1 x
        + h2 x)`) THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o check (is_imp o snd o strip_forall o
         concl))
        THEN CONJ_TAC THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_ARITH_TAC;
        MATCH_MP_TAC(ASSUME `!a (h:real^M->real^P). smooth_on (:real^M) (\x.
          lift(a x)) /\ PP h ==> PP(\x. a x % h x)`) THEN CONJ_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
          MATCH_MP_TAC(ASSUME `!G:real^N->real^P. smooth_on (:real^N) G ==>
            PP(\x. G((f:real^M->real^N) x))`) THEN REWRITE_TAC[ETA_AX] THEN
            FIRST_X_ASSUM MATCH_MP_TAC THEN
          ARITH_TAC]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!h:real^M->real^P. PP h ==> !x. h differentiable (at x)`
    ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    PPUSE `\h:real^M->real^P. !x. h differentiable (at x)` `h:real^M->real^P`
      THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [SUBGOAL_THEN `(\x. (G:real^N->real^P)((f:real^M->real^N) x)) = G o f`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN ASM_SIMP_TAC[SMD];
      MATCH_MP_TAC DIFFERENTIABLE_ADD THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC DIFFERENTIABLE_MUL_AT THEN ASM_REWRITE_TAC[o_DEF] THEN
      ASM_SIMP_TAC[SMD]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!h:real^M->real^P. PP h ==> PP h /\ !i. 1 <= i /\ i <=
    dimindex(:M) ==>
        PP(\x. frechet_derivative h (at x) (basis i))` ASSUME_TAC THENL
   [X_GEN_TAC `h0:real^M->real^P` THEN DISCH_TAC THEN PPUSE `\h:real^M->real^P.
     PP h /\ !i. 1 <= i /\ i <= dimindex(:M) ==>
        PP(\x. frechet_derivative h (at x) (basis i))` `h0:real^M->real^P` THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `G:real^N->real^P` THEN DISCH_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC(ASSUME `!G:real^N->real^P. smooth_on (:real^N) G ==> PP(\x.
         G((f:real^M->real^N) x))`) THEN REWRITE_TAC[ETA_AX] THEN FIRST_ASSUM
         ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(\x. frechet_derivative (\x. (G:real^N->real^P)((f:real^M->real^N) x))
               (at x) (basis i)) =
        (\x. vsum(1..dimindex(:N))
               (\j. (frechet_derivative f (at x) (basis i))$j %
                    frechet_derivative G (at (f x)) (basis j)))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^M` THEN
        SUBGOAL_THEN
         `frechet_derivative (\x. (G:real^N->real^P)((f:real^M->real^N) x))
            (at x) = frechet_derivative G (at (f x)) o frechet_derivative f (at
              x)`
        SUBST1_TAC THENL
         [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FRECHET_DERIVATIVE_AT THEN
          SUBGOAL_THEN `(\x. (G:real^N->real^P)((f:real^M->real^N) x)) = G o f`
          SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
          MATCH_MP_TAC DIFF_CHAIN_AT THEN
          REWRITE_TAC[ETA_AX; GSYM FRECHET_DERIVATIVE_WORKS] THEN
            ASM_SIMP_TAC[SMD];
          ALL_TAC] THEN
        REWRITE_TAC[o_THM] THEN
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM BASIS_EXPANSION] THEN
        SUBGOAL_THEN `linear(frechet_derivative (G:real^N->real^P)
                        (at ((f:real^M->real^N) x)))` ASSUME_TAC THENL
         [MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_SIMP_TAC[SMD];
          ALL_TAC] THEN
        ASM_SIMP_TAC[LINEAR_VSUM; FINITE_NUMSEG; o_DEF; LINEAR_CMUL];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`dimindex(:N)`;
        `\j (x:real^M). (frechet_derivative (f:real^M->real^N) (at x)
                          (basis i))$j`;
        `\j (y:real^N). frechet_derivative (G:real^N->real^P) (at y) (basis j)`]
       (ASSUME `!n (a:num->real^M->real) (G:num->real^N->real^P).
      (!j. 1 <= j /\ j <= n ==> smooth_on (:real^M) (\x. lift(a j x))) /\
      (!j. 1 <= j /\ j <= n ==> smooth_on (:real^N) (G j))
      ==> PP(\x. vsum(1..n) (\j. a j x % G j ((f:real^M->real^N) x)))`)) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN
      X_GEN_TAC `j:num` THEN STRIP_TAC THENL
       [MP_TAC(ISPECL [`higher_partial [i] (f:real^M->real^N)`;
                       `\v:real^N. lift(v$j)`]
          SMOOTH_ON_LINEAR_COMPOSE_LEFT_UNIV) THEN
        REWRITE_TAC[higher_partial] THEN DISCH_THEN MATCH_MP_TAC THEN
        CONJ_TAC THENL
         [MP_TAC(ISPECL [`(:real^M)`; `f:real^M->real^N`; `[i:num]`]
            SMOOTH_ON_HIGHER_PARTIAL) THEN
          ASM_REWRITE_TAC[ALL; higher_partial];
          REWRITE_TAC[linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                      LIFT_ADD; LIFT_CMUL]];
        MP_TAC(ISPECL [`(:real^N)`; `G:real^N->real^P`; `[j:num]`]
          SMOOTH_ON_HIGHER_PARTIAL) THEN
        ASM_REWRITE_TAC[ALL; higher_partial]];
      MAP_EVERY X_GEN_TAC [`h1:real^M->real^P`; `h2:real^M->real^P`] THEN
      STRIP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC(ASSUME `!h1 h2:real^M->real^P. PP h1 /\ PP h2 ==> PP(\x. h1
         x + h2 x)`) THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(\x. frechet_derivative (\x. (h1:real^M->real^P) x + h2 x) (at x)
               (basis i)) =
        (\x. frechet_derivative h1 (at x) (basis i) +
             frechet_derivative h2 (at x) (basis i))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^M` THEN
        SUBGOAL_THEN
         `frechet_derivative (\x. (h1:real^M->real^P) x + h2 x) (at x) =
          (\v. frechet_derivative h1 (at x) v + frechet_derivative h2 (at x) v)`
        (fun th -> REWRITE_TAC[th]) THEN
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC FRECHET_DERIVATIVE_AT THEN
        MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN
        REWRITE_TAC[ETA_AX; GSYM FRECHET_DERIVATIVE_WORKS] THEN CONJ_TAC THEN
        MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] (ASSUME
          `!h:real^M->real^P. PP h ==> !x. h differentiable (at x)`)) THEN
        FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC(ASSUME `!h1 h2:real^M->real^P. PP h1 /\ PP h2 ==> PP(\x. h1
          x + h2 x)`) THEN CONJ_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`a:real^M->real`; `h:real^M->real^P`] THEN
      STRIP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC(ASSUME `!a (h:real^M->real^P). smooth_on (:real^M) (\x.
         lift(a x)) /\ PP h ==> PP(\x. a x % h x)`) THEN CONJ_TAC THEN
         FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(\x. frechet_derivative (\x. (a:real^M->real) x % (h:real^M->real^P) x)
               (at x) (basis i)) =
        (\x. a x % frechet_derivative h (at x) (basis i) +
             drop(frechet_derivative (\x. lift(a x)) (at x) (basis i)) % h x)`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^M` THEN
        SUBGOAL_THEN
         `frechet_derivative (\x. (a:real^M->real) x % (h:real^M->real^P) x)
            (at x) =
          (\v. a x % frechet_derivative h (at x) v +
               drop(frechet_derivative (\x. lift(a x)) (at x) v) % h x)`
        (fun th -> REWRITE_TAC[th]) THEN
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC FRECHET_DERIVATIVE_AT THEN
        MATCH_MP_TAC HAS_DERIVATIVE_MUL_AT THEN CONJ_TAC THENL
         [REWRITE_TAC[o_DEF; LIFT_DROP; ETA_AX] THEN
          REWRITE_TAC[ETA_AX; GSYM FRECHET_DERIVATIVE_WORKS] THEN
          MATCH_MP_TAC SMD THEN FIRST_ASSUM ACCEPT_TAC;
          REWRITE_TAC[ETA_AX; GSYM FRECHET_DERIVATIVE_WORKS] THEN
          MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] (ASSUME
            `!h:real^M->real^P. PP h ==> !x. h differentiable (at x)`)) THEN
          FIRST_ASSUM ACCEPT_TAC];
        MATCH_MP_TAC(ASSUME `!h1 h2:real^M->real^P. PP h1 /\ PP h2 ==> PP(\x. h1
          x + h2 x)`) THEN CONJ_TAC THEN
        MATCH_MP_TAC(ASSUME `!a (h:real^M->real^P). smooth_on (:real^M) (\x.
          lift(a x)) /\ PP h ==> PP(\x. a x % h x)`) THEN CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          MP_TAC(ISPECL [`(:real^M)`; `\x. lift((a:real^M->real) x)`; `[i:num]`]
            SMOOTH_ON_HIGHER_PARTIAL) THEN
          ASM_REWRITE_TAC[ALL; higher_partial; LIFT_DROP; ETA_AX];
          FIRST_ASSUM ACCEPT_TAC]]];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_ON_INVARIANT_FAMILY THEN
  EXISTS_TAC `PP:(real^M->real^P)->bool` THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(ASSUME `!G:real^N->real^P. smooth_on (:real^N) G ==> PP(\x.
     G((f:real^M->real^N) x))`) THEN REWRITE_TAC[ETA_AX] THEN FIRST_ASSUM
     ACCEPT_TAC;
    ACCEPT_TAC(ASSUME `!h:real^M->real^P. PP h ==> !x. h differentiable (at
      x)`);
    MAP_EVERY X_GEN_TAC [`h:real^M->real^P`; `i:num`] THEN STRIP_TAC THEN
    MP_TAC(SPEC `i:num` (CONJUNCT2 (MATCH_MP (ASSUME `!h:real^M->real^P. PP h
      ==> PP h /\ !i. 1 <= i /\ i <= dimindex(:M) ==>
        PP(\x. frechet_derivative h (at x) (basis i))`) (ASSUME
          `(PP:(real^M->real^P)->bool) h`)))) THEN
    ASM_REWRITE_TAC[]]);;

let ARL_SLICES = prove
 (`!H:real^(M,N)finite_sum->complex.
     smooth_on (:real^(M,N)finite_sum) H /\
     (?k. compact k /\ !z. ~(z IN k) ==> H z = Cx(&0))
     ==> (!p:real^N. smooth_on (:real^M) (\a. H(pastecart a p)) /\
                     (?k. compact k /\ !a. ~(a IN k) ==> H(pastecart a p) =
                       Cx(&0))) /\
         (!a:real^M. smooth_on (:real^N) (\p. H(pastecart a p)) /\
                     (?k. compact k /\ !p. ~(p IN k) ==> H(pastecart a p) =
                       Cx(&0)))`,
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `k:real^(M,N)finite_sum->bool` STRIP_ASSUME_TAC)) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `p:real^N` THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`H:real^(M,N)finite_sum->complex`;
                     `\a:real^M. pastecart a (vec 0:real^N)`;
                     `pastecart (vec 0:real^M) (p:real^N)`]
        SMOOTH_ON_COMPOSE_AFFINE_UNIV) THEN
      ASM_REWRITE_TAC[PASTECART_ADD; VECTOR_ADD_LID; VECTOR_ADD_RID] THEN
      ANTS_TAC THENL
       [REWRITE_TAC[linear; PASTECART_ADD; GSYM PASTECART_CMUL; VECTOR_ADD_RID;
                    VECTOR_MUL_RZERO];
        DISCH_THEN ACCEPT_TAC];
      EXISTS_TAC `IMAGE fstcart (k:real^(M,N)finite_sum->bool)` THEN
      ASM_SIMP_TAC[COMPACT_LINEAR_IMAGE; LINEAR_FSTCART; IN_IMAGE] THEN
      ASM_MESON_TAC[FSTCART_PASTECART]];
    X_GEN_TAC `a:real^M` THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`H:real^(M,N)finite_sum->complex`;
                     `\p:real^N. pastecart (vec 0:real^M) p`;
                     `pastecart (a:real^M) (vec 0:real^N)`]
        SMOOTH_ON_COMPOSE_AFFINE_UNIV) THEN
      ASM_REWRITE_TAC[PASTECART_ADD; VECTOR_ADD_LID; VECTOR_ADD_RID] THEN
      ANTS_TAC THENL
       [REWRITE_TAC[linear; PASTECART_ADD; GSYM PASTECART_CMUL; VECTOR_ADD_RID;
                    VECTOR_MUL_RZERO];
        DISCH_THEN ACCEPT_TAC];
      EXISTS_TAC `IMAGE sndcart (k:real^(M,N)finite_sum->bool)` THEN
      ASM_SIMP_TAC[COMPACT_LINEAR_IMAGE; LINEAR_SNDCART; IN_IMAGE] THEN
      ASM_MESON_TAC[SNDCART_PASTECART]]]);;

let ARL_LINCOMP = prove
 (`!(H:real^N->complex) (L:real^M->real^N) (L':real^N->real^M).
     smooth_on (:real^N) H /\ (?k. compact k /\ !z. ~(z IN k) ==> H z = Cx(&0))
       /\
     linear L /\ linear L' /\ (!x. L'(L x) = x)
     ==> smooth_on (:real^M) (\x. H(L x)) /\
         (?k. compact k /\ !x. ~(x IN k) ==> H(L x) = Cx(&0))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `k:real^N->bool` STRIP_ASSUME_TAC)
       STRIP_ASSUME_TAC)) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`H:real^N->complex`; `L:real^M->real^N`; `vec 0:real^N`]
      SMOOTH_ON_COMPOSE_AFFINE_UNIV) THEN
    ASM_REWRITE_TAC[VECTOR_ADD_LID];
    EXISTS_TAC `IMAGE (L':real^N->real^M) k` THEN
    ASM_SIMP_TAC[COMPACT_LINEAR_IMAGE; IN_IMAGE] THEN ASM_MESON_TAC[]]);;

let ARL_KH_EVAL = prove
 (`!(W:(real^1->complex)->real^1->complex) (h:real^2->complex).
     (!f. smooth_on (:real^1) f /\
          (?k. compact k /\ !x. ~(x IN k) ==> f x = Cx(&0)) /\
          (!x. f(--x) = f x)
          ==> !x. W f (lift(x pow 2)) = f(lift x)) /\
     (!H:real^(1,1)finite_sum->complex.
        smooth_on (:real^(1,1)finite_sum) H /\
        (?k. compact k /\ !z. ~(z IN k) ==> H z = Cx(&0))
        ==> smooth_on (:real^(1,1)finite_sum)
              (\q. W (\x. H(pastecart x (sndcart q))) (fstcart q)) /\
            (?k. compact k /\
                 !q. ~(q IN k)
                     ==> W (\x. H(pastecart x (sndcart q))) (fstcart q) =
                         Cx(&0))) /\
     smooth_on (:real^2) h /\
     (?k. compact k /\ !x. ~(x IN k) ==> h x = Cx(&0)) /\
     (!a1 a2. h(vector[a2;a1]) = h(vector[a1;a2])) /\
     (!a1 a2. h(vector[--a1;--a2]) = h(vector[a1;a2]))
     ==> !u0 v0.
           W (\u. W (\v. h(vector[(drop u + drop v) / &2;
                                  (drop u - drop v) / &2]))
                    (lift(v0 pow 2))) (lift(u0 pow 2)) =
           h(vector[(u0 + v0) / &2; (u0 - v0) / &2])`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "weven") (CONJUNCTS_THEN2
    (LABEL_TAC "wfam") (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "swap") (LABEL_TAC "even")))))) THEN
  SUBGOAL_THEN `!x y. (h:real^2->complex)(vector[--y;--x]) = h(vector[x;y])`
  (LABEL_TAC "sw2") THENL
   [REPEAT GEN_TAC THEN USE_THEN "even" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "swap" MATCH_ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `k2 = \z:real^(1,1)finite_sum. (h:real^2->complex)
     (vector[(drop(sndcart z) + drop(fstcart z)) / &2;
             (drop(sndcart z) - drop(fstcart z)) / &2])` THEN
  SUBGOAL_THEN `!u v. (h:real^2->complex)
       (vector[(drop u + drop v) / &2; (drop u - drop v) / &2]) =
       (k2:real^(1,1)finite_sum->complex)(pastecart v u)` (fun th ->
         REWRITE_TAC[th]) THENL
   [EXPAND_TAC "k2" THEN REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_on (:real^(1,1)finite_sum)
    (k2:real^(1,1)finite_sum->complex) /\
                (?k. compact k /\ !z. ~(z IN k) ==> k2 z = Cx(&0))`
  (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THENL
   [EXPAND_TAC "k2" THEN
    MP_TAC(ISPECL [`h:real^2->complex`;
      `\z:real^(1,1)finite_sum.
         vector[(drop(sndcart z) + drop(fstcart z)) / &2;
                (drop(sndcart z) - drop(fstcart z)) / &2]:real^2`;
      `\w:real^2. pastecart (lift(w$1 - w$2)) (lift(w$1 + w$2))`]
      ARL_LINCOMP) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[linear] THEN REPEAT STRIP_TAC THEN
        REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
          VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; FSTCART_ADD;
          SNDCART_ADD; FSTCART_CMUL; SNDCART_CMUL; DROP_ADD; DROP_CMUL] THEN
        REAL_ARITH_TAC;
        REWRITE_TAC[linear] THEN REPEAT STRIP_TAC THEN
        REWRITE_TAC[PASTECART_ADD; GSYM PASTECART_CMUL; PASTECART_INJ;
          GSYM LIFT_ADD; GSYM LIFT_CMUL; LIFT_EQ; VECTOR_ADD_COMPONENT;
          VECTOR_MUL_COMPONENT] THEN
        REAL_ARITH_TAC;
        X_GEN_TAC `z:real^(1,1)finite_sum` THEN REWRITE_TAC[VECTOR_2] THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM PASTECART_FST_SND] THEN
        REWRITE_TAC[PASTECART_INJ] THEN CONJ_TAC THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM LIFT_DROP] THEN AP_TERM_TAC THEN
        REAL_ARITH_TAC];
      REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!u:real^1. smooth_on (:real^1) (\v.
    (k2:real^(1,1)finite_sum->complex)(pastecart v u)) /\
       (?k. compact k /\ !v. ~(v IN k) ==>
         (k2:real^(1,1)finite_sum->complex)(pastecart v u) = Cx(&0))`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k2:real^(1,1)finite_sum->complex` ARL_SLICES) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y2:real^1.
       smooth_on (:real^1) (\u. W (\v.
         (k2:real^(1,1)finite_sum->complex)(pastecart v u)) y2) /\
       (?k. compact k /\
            !u. ~(u IN k) ==> W (\v.
              (k2:real^(1,1)finite_sum->complex)(pastecart v u)) y2 = Cx(&0))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    USE_THEN "wfam" (MP_TAC o SPEC `k2:real^(1,1)finite_sum->complex`) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    MP_TAC(ISPEC `\q:real^(1,1)finite_sum.
      (W:(real^1->complex)->real^1->complex)
        (\x. (k2:real^(1,1)finite_sum->complex)(pastecart x (sndcart q)))
          (fstcart q)` ARL_SLICES) THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o SPEC `y2:real^1` o CONJUNCT2);
    ALL_TAC] THEN
  SUBGOAL_THEN `!u:real^1. (\v. (k2:real^(1,1)finite_sum->complex)(pastecart v
    (--u))) =
                           (\v. (k2:real^(1,1)finite_sum->complex)(pastecart
                             (v:real^1) u))`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `v:real^1` THEN
    EXPAND_TAC "k2" THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; DROP_NEG] THEN
    SUBGOAL_THEN `(--drop u + drop v) / &2 = --((drop u - drop v) / &2) /\
                  (--drop u - drop v) / &2 = --((drop (u:real^1) + drop
                    (v:real^1)) / &2)`
    (fun th -> REWRITE_TAC[th]) THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "sw2" MATCH_ACCEPT_TAC;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  USE_THEN "weven" (MP_TAC o ISPEC `\u:real^1.
    (W:(real^1->complex)->real^1->complex) (\v.
      (k2:real^(1,1)finite_sum->complex)(pastecart v u))
      (lift(v0 pow 2))`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  USE_THEN "weven" (MP_TAC o ISPEC `\v:real^1.
    (k2:real^(1,1)finite_sum->complex)(pastecart v (lift u0))`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:real^1` THEN EXPAND_TAC "k2" THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; DROP_NEG; LIFT_DROP;
                REAL_ARITH `!a b:real. a + --b = a - b /\ a - --b = a + b`] THEN
    USE_THEN "swap" MATCH_ACCEPT_TAC;
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  EXPAND_TAC "k2" THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP]);;

let ARL_KK1 = prove
 (`!(W:(real^1->complex)->real^1->complex) (h:real^2->complex).
     (!H:real^(1,1)finite_sum->complex.
        smooth_on (:real^(1,1)finite_sum) H /\
        (?k. compact k /\ !z. ~(z IN k) ==> H z = Cx(&0))
        ==> smooth_on (:real^(1,1)finite_sum)
              (\q. W (\x. H(pastecart x (sndcart q))) (fstcart q)) /\
            (?k. compact k /\
                 !q. ~(q IN k)
                     ==> W (\x. H(pastecart x (sndcart q))) (fstcart q) =
                         Cx(&0))) /\
     smooth_on (:real^2) h /\
     (?k. compact k /\ !x. ~(x IN k) ==> h x = Cx(&0))
     ==> smooth_on (:real^(1,1)finite_sum)
           (\q. W (\u. W (\v. h(vector[(drop u + drop v) / &2; (drop u - drop v)
             / &2])) (sndcart q))
                  (fstcart q)) /\
         (?k. compact k /\
              !q. ~(q IN k)
                  ==> W (\u. W (\v. h(vector[(drop u + drop v) / &2; (drop u -
                    drop v) / &2])) (sndcart q))
                        (fstcart q) = Cx(&0)) /\
         (!u. smooth_on (:real^1) (\v. h(vector[(drop u + drop v) / &2; (drop u
           - drop v) / &2])) /\
              (?k. compact k /\ !v. ~(v IN k) ==> h(vector[(drop u + drop v) /
                &2; (drop u - drop v) / &2]) = Cx(&0))) /\
         (!y2. smooth_on (:real^1) (\u. W (\v. h(vector[(drop u + drop v) / &2;
           (drop u - drop v) / &2])) y2) /\
              (?k. compact k /\
                   !u. ~(u IN k) ==> W (\v. h(vector[(drop u + drop v) / &2;
                     (drop u - drop v) / &2])) y2 = Cx(&0)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "wfam") (CONJUNCTS_THEN2
    ASSUME_TAC ASSUME_TAC)) THEN
  ABBREV_TAC `k2 = \z:real^(1,1)finite_sum. (h:real^2->complex)
     (vector[(drop(sndcart z) + drop(fstcart z)) / &2;
             (drop(sndcart z) - drop(fstcart z)) / &2])` THEN
  SUBGOAL_THEN `!u v. (h:real^2->complex)
       (vector[(drop u + drop v) / &2; (drop u - drop v) / &2]) =
       (k2:real^(1,1)finite_sum->complex)(pastecart v u)` (fun th ->
         REWRITE_TAC[th]) THENL
   [EXPAND_TAC "k2" THEN REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_on (:real^(1,1)finite_sum)
    (k2:real^(1,1)finite_sum->complex) /\
                (?k. compact k /\ !z. ~(z IN k) ==> k2 z = Cx(&0))`
  (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THENL
   [EXPAND_TAC "k2" THEN
    MP_TAC(ISPECL [`h:real^2->complex`;
      `\z:real^(1,1)finite_sum.
         vector[(drop(sndcart z) + drop(fstcart z)) / &2;
                (drop(sndcart z) - drop(fstcart z)) / &2]:real^2`;
      `\w:real^2. pastecart (lift(w$1 - w$2)) (lift(w$1 + w$2))`]
      ARL_LINCOMP) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[linear] THEN REPEAT STRIP_TAC THEN
        REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
          VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; FSTCART_ADD;
          SNDCART_ADD; FSTCART_CMUL; SNDCART_CMUL; DROP_ADD; DROP_CMUL] THEN
        REAL_ARITH_TAC;
        REWRITE_TAC[linear] THEN REPEAT STRIP_TAC THEN
        REWRITE_TAC[PASTECART_ADD; GSYM PASTECART_CMUL; PASTECART_INJ;
          GSYM LIFT_ADD; GSYM LIFT_CMUL; LIFT_EQ; VECTOR_ADD_COMPONENT;
          VECTOR_MUL_COMPONENT] THEN
        REAL_ARITH_TAC;
        X_GEN_TAC `z:real^(1,1)finite_sum` THEN REWRITE_TAC[VECTOR_2] THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM PASTECART_FST_SND] THEN
        REWRITE_TAC[PASTECART_INJ] THEN CONJ_TAC THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM LIFT_DROP] THEN AP_TERM_TAC THEN
        REAL_ARITH_TAC];
      REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!u:real^1. smooth_on (:real^1) (\v.
    (k2:real^(1,1)finite_sum->complex)(pastecart v u)) /\
       (?k. compact k /\ !v. ~(v IN k) ==>
         (k2:real^(1,1)finite_sum->complex)(pastecart v u) = Cx(&0))`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k2:real^(1,1)finite_sum->complex` ARL_SLICES) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y2:real^1.
       smooth_on (:real^1) (\u. W (\v.
         (k2:real^(1,1)finite_sum->complex)(pastecart v u)) y2) /\
       (?k. compact k /\
            !u. ~(u IN k) ==> W (\v.
              (k2:real^(1,1)finite_sum->complex)(pastecart v u)) y2 = Cx(&0))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    USE_THEN "wfam" (MP_TAC o SPEC `k2:real^(1,1)finite_sum->complex`) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    MP_TAC(ISPEC `\q:real^(1,1)finite_sum.
      (W:(real^1->complex)->real^1->complex)
        (\x. (k2:real^(1,1)finite_sum->complex)(pastecart x (sndcart q)))
          (fstcart q)` ARL_SLICES) THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o SPEC `y2:real^1` o CONJUNCT2);
    ALL_TAC] THEN
  REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "wfam" (MP_TAC o SPEC `k2:real^(1,1)finite_sum->complex`) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`\q:real^(1,1)finite_sum.
      (W:(real^1->complex)->real^1->complex)
        (\x. (k2:real^(1,1)finite_sum->complex)(pastecart x (sndcart q)))
          (fstcart q)`;
    `\z:real^(1,1)finite_sum. pastecart (sndcart z) (fstcart z)`;
    `\z:real^(1,1)finite_sum. pastecart (sndcart z) (fstcart z)`]
    ARL_LINCOMP) THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; PASTECART_FST_SND] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    REWRITE_TAC[linear; PASTECART_ADD; GSYM PASTECART_CMUL; FSTCART_ADD;
                SNDCART_ADD; FSTCART_CMUL; SNDCART_CMUL];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)] THEN
  USE_THEN "wfam" (MP_TAC o SPEC `\z:real^(1,1)finite_sum.
      (W:(real^1->complex)->real^1->complex)
        (\x. (k2:real^(1,1)finite_sum->complex)(pastecart x (fstcart z)))
          (sndcart z)`) THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                  DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

let ARL_KKN = prove
 (`!(W:(real^1->complex)->real^1->complex) (H:real^(2,N)finite_sum->complex).
     (!G:real^(1,(1,N)finite_sum)finite_sum->complex.
        smooth_on (:real^(1,(1,N)finite_sum)finite_sum) G /\
        (?k. compact k /\ !z. ~(z IN k) ==> G z = Cx(&0))
        ==> smooth_on (:real^(1,(1,N)finite_sum)finite_sum)
              (\q. W (\x. G(pastecart x (sndcart q))) (fstcart q)) /\
            (?k. compact k /\
                 !q. ~(q IN k)
                     ==> W (\x. G(pastecart x (sndcart q))) (fstcart q) =
                         Cx(&0))) /\
     smooth_on (:real^(2,N)finite_sum) H /\
     (?k. compact k /\ !z. ~(z IN k) ==> H z = Cx(&0))
     ==> smooth_on (:real^(1,(1,N)finite_sum)finite_sum)
           (\q. W (\u. W (\v. H(pastecart (vector[(drop u + drop v) / &2; (drop
             u - drop v) / &2]) (sndcart(sndcart q)))) (fstcart(sndcart q)))
             (fstcart q)) /\
         (?k. compact k /\
              !q. ~(q IN k)
                  ==> W (\u. W (\v. H(pastecart (vector[(drop u + drop v) / &2;
                    (drop u - drop v) / &2]) (sndcart(sndcart q))))
                    (fstcart(sndcart q))) (fstcart q) =
                      Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "wfam") (CONJUNCTS_THEN2
    ASSUME_TAC ASSUME_TAC)) THEN
  ABBREV_TAC `k2 = \z:real^(1,(1,N)finite_sum)finite_sum.
    (H:real^(2,N)finite_sum->complex)
     (pastecart (vector[(drop(fstcart(sndcart z)) + drop(fstcart z)) / &2;
                        (drop(fstcart(sndcart z)) - drop(fstcart z)) / &2])
                (sndcart(sndcart z)))` THEN
  SUBGOAL_THEN `!u v (p:real^N). (H:real^(2,N)finite_sum->complex)
       (pastecart (vector[(drop u + drop v) / &2; (drop u - drop v) / &2]) p) =
       (k2:real^(1,(1,N)finite_sum)finite_sum->complex)(pastecart v (pastecart u
         p))` (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "k2" THEN REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_on (:real^(1,(1,N)finite_sum)finite_sum)
    (k2:real^(1,(1,N)finite_sum)finite_sum->complex) /\
                (?k. compact k /\ !z. ~(z IN k) ==>
                  (k2:real^(1,(1,N)finite_sum)finite_sum->complex) z = Cx(&0))`
  (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THENL
   [EXPAND_TAC "k2" THEN
    MP_TAC(ISPECL [`H:real^(2,N)finite_sum->complex`;
      `\z:real^(1,(1,N)finite_sum)finite_sum. pastecart
         (vector[(drop(fstcart(sndcart z)) + drop(fstcart z)) / &2;
                 (drop(fstcart(sndcart z)) - drop(fstcart z)) / &2]:real^2)
         (sndcart(sndcart z))`;
      `\w:real^(2,N)finite_sum. pastecart (lift(fstcart w$1 - fstcart w$2))
         (pastecart (lift(fstcart w$1 + fstcart w$2)) (sndcart w))`]
      ARL_LINCOMP) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[linear] THEN REPEAT STRIP_TAC THEN
        REWRITE_TAC[PASTECART_ADD; GSYM PASTECART_CMUL; PASTECART_INJ;
          FSTCART_ADD; SNDCART_ADD; FSTCART_CMUL; SNDCART_CMUL] THEN
        REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
          VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; DROP_ADD;
          DROP_CMUL] THEN
        REAL_ARITH_TAC;
        REWRITE_TAC[linear] THEN REPEAT STRIP_TAC THEN
        REWRITE_TAC[PASTECART_ADD; GSYM PASTECART_CMUL; PASTECART_INJ;
          GSYM LIFT_ADD; GSYM LIFT_CMUL; LIFT_EQ; VECTOR_ADD_COMPONENT;
          VECTOR_MUL_COMPONENT; FSTCART_ADD; SNDCART_ADD; FSTCART_CMUL;
          SNDCART_CMUL] THEN
        REAL_ARITH_TAC;
        X_GEN_TAC `z:real^(1,(1,N)finite_sum)finite_sum` THEN
        REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_2] THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM PASTECART_FST_SND] THEN
        REWRITE_TAC[PASTECART_INJ] THEN CONJ_TAC THENL
         [GEN_REWRITE_TAC RAND_CONV [GSYM LIFT_DROP] THEN AP_TERM_TAC THEN
          REAL_ARITH_TAC;
          GEN_REWRITE_TAC RAND_CONV [GSYM PASTECART_FST_SND] THEN
          REWRITE_TAC[PASTECART_INJ] THEN
          GEN_REWRITE_TAC RAND_CONV [GSYM LIFT_DROP] THEN AP_TERM_TAC THEN
          REAL_ARITH_TAC]];
      REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "wfam" (MP_TAC o SPEC
    `(k2:real^(1,(1,N)finite_sum)finite_sum->complex)`) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`\q:real^(1,(1,N)finite_sum)finite_sum.
    (W:(real^1->complex)->real^1->complex)
        (\x. (k2:real^(1,(1,N)finite_sum)finite_sum->complex)(pastecart x
          (sndcart q))) (fstcart q)`;
    `\z:real^(1,(1,N)finite_sum)finite_sum. pastecart (fstcart(sndcart z))
                      (pastecart (fstcart z) (sndcart(sndcart z)))`;
    `\z:real^(1,(1,N)finite_sum)finite_sum. pastecart (fstcart(sndcart z))
                      (pastecart (fstcart z) (sndcart(sndcart z)))`]
    ARL_LINCOMP) THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; PASTECART_FST_SND] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    REWRITE_TAC[linear; PASTECART_ADD; GSYM PASTECART_CMUL; FSTCART_ADD;
                SNDCART_ADD; FSTCART_CMUL; SNDCART_CMUL];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)] THEN
  USE_THEN "wfam" (MP_TAC o SPEC `\z:real^(1,(1,N)finite_sum)finite_sum.
      (W:(real^1->complex)->real^1->complex)
        (\x. (k2:real^(1,(1,N)finite_sum)finite_sum->complex)(pastecart x
          (pastecart (fstcart z) (sndcart(sndcart z)))))
        (fstcart(sndcart z))`) THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                  DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

let ARL_ABI_LOCAL = prove
 (`!(abi:(real^1->complex)->real^1->complex) (g:real^1->complex) s.
     (!G:real^(1,1)finite_sum->complex.
        smooth_on (:real^(1,1)finite_sum) G /\
        (?k. compact k /\ !z. ~(z IN k) ==> G z = Cx(&0))
        ==> !R. (!p xi. R <= drop xi ==> G(pastecart xi p) = Cx(&0))
                ==> !p xi. R <= drop xi
                           ==> abi (\xi'. G(pastecart xi' p)) xi = Cx(&0)) /\
     smooth_on (:real^1) g /\
     (?k. compact k /\ !x. ~(x IN k) ==> g x = Cx(&0)) /\
     (!xi. s <= drop xi ==> g xi = Cx(&0))
     ==> !xi. s <= drop xi ==> abi g xi = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sup") (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `kg:real^1->bool` STRIP_ASSUME_TAC)
       ASSUME_TAC))) THEN
  X_CHOOSE_THEN `b:real^1->complex` STRIP_ASSUME_TAC
    (INST_TYPE [`:1`,`:N`]
      EXISTS_HAS_COMPACT_SUPPORT_RE_NONNEG_APPLY_EQ_ONE_OF_NORM_LE_ONE) THEN
  USE_THEN "sup" (MP_TAC o SPEC
    `\z:real^(1,1)finite_sum. Re(b(sndcart z)) % (g:real^1->complex)(fstcart
      z)`) THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[LIFT_DROP] (ISPECL
        [`\z:real^(1,1)finite_sum. lift(Re(b(sndcart z)))`;
         `\z:real^(1,1)finite_sum. (g:real^1->complex)(fstcart z)`]
        SMOOTH_ON_DROP_MUL_UNIV)) THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`\z:real^(1,1)finite_sum. (b:real^1->complex)(sndcart
         z)`;
                       `\w:complex. lift(Re w)`]
          SMOOTH_ON_LINEAR_COMPOSE_LEFT_UNIV) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
         [MP_TAC(ISPECL [`b:real^1->complex`;
           `sndcart:real^(1,1)finite_sum->real^1`;
                         `vec 0:real^1`] SMOOTH_ON_COMPOSE_AFFINE_UNIV) THEN
          ASM_REWRITE_TAC[VECTOR_ADD_LID; LINEAR_SNDCART];
          REWRITE_TAC[linear; RE_ADD; RE_CMUL; LIFT_ADD; LIFT_CMUL]];
        MP_TAC(ISPECL [`g:real^1->complex`;
          `fstcart:real^(1,1)finite_sum->real^1`;
                       `vec 0:real^1`] SMOOTH_ON_COMPOSE_AFFINE_UNIV) THEN
        ASM_REWRITE_TAC[VECTOR_ADD_LID; LINEAR_FSTCART]];
      EXISTS_TAC `(kg:real^1->bool) PCROSS
                  closure {x:real^1 | ~(b x = Cx(&0))}` THEN
      ASM_SIMP_TAC[COMPACT_PCROSS; FORALL_PASTECART; PASTECART_IN_PCROSS;
                   FSTCART_PASTECART; SNDCART_PASTECART] THEN
      MAP_EVERY X_GEN_TAC [`x:real^1`; `y:real^1`] THEN
      ASM_CASES_TAC `(x:real^1) IN kg` THEN ASM_SIMP_TAC[] THENL
       [DISCH_TAC THEN
        SUBGOAL_THEN `(b:real^1->complex) y = Cx(&0)` SUBST1_TAC THENL
         [MP_TAC(ISPEC `{x:real^1 | ~(b x = Cx(&0))}` CLOSURE_SUBSET) THEN
          REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[];
          REWRITE_TAC[RE_CX; VECTOR_MUL_LZERO; COMPLEX_VEC_0]];
        REWRITE_TAC[GSYM COMPLEX_VEC_0; VECTOR_MUL_RZERO]]];
    DISCH_THEN(MP_TAC o SPEC `s:real`) THEN
    ASM_SIMP_TAC[GSYM COMPLEX_VEC_0; VECTOR_MUL_RZERO] THEN
    DISCH_THEN(MP_TAC o SPEC `vec 0:real^1`) THEN
    SUBGOAL_THEN `(b:real^1->complex)(vec 0) = Cx(&1)` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[NORM_0; REAL_POS];
      REWRITE_TAC[RE_CX; VECTOR_MUL_LID; ETA_AX]]]);;

let ARL_GGN = prove
 (`!K:real^(1,(1,N)finite_sum)finite_sum->complex.
     smooth_on (:real^(1,(1,N)finite_sum)finite_sum) K /\ (?k. compact k /\ !z.
       ~(z IN k) ==> K z = Cx(&0))
     ==> smooth_on (:real^(1,(1,N)finite_sum)finite_sum)
           (\z. K(pastecart (lift(drop(fstcart z) + &2 * drop(fstcart(sndcart
             z))))
                   (pastecart (lift(drop(fstcart z) - &2 * drop(fstcart(sndcart
                     z))))
                              (sndcart(sndcart z))))) /\
         (?k. compact k /\
              !z. ~(z IN k)
                  ==> K(pastecart (lift(drop(fstcart z) + &2 *
                    drop(fstcart(sndcart z))))
                        (pastecart (lift(drop(fstcart z) - &2 *
                          drop(fstcart(sndcart z))))
                                   (sndcart(sndcart z)))) = Cx(&0))`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:real^(1,(1,N)finite_sum)finite_sum->complex`;
    `\z:real^(1,(1,N)finite_sum)finite_sum. pastecart (lift(drop(fstcart z) + &2
      * drop(fstcart(sndcart z))))
                      (pastecart (lift(drop(fstcart z) - &2 *
                        drop(fstcart(sndcart z))))
                                 (sndcart(sndcart z)))`;
    `\w:real^(1,(1,N)finite_sum)finite_sum. pastecart (lift((drop(fstcart w) +
      drop(fstcart(sndcart w))) / &2))
                      (pastecart (lift((drop(fstcart w) - drop(fstcart(sndcart
                        w))) / &4))
                                 (sndcart(sndcart w)))`]
    ARL_LINCOMP) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_MESON_TAC[];
    REWRITE_TAC[linear] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[PASTECART_ADD; GSYM PASTECART_CMUL; PASTECART_INJ; FSTCART_ADD;
      SNDCART_ADD; FSTCART_CMUL; SNDCART_CMUL; GSYM LIFT_ADD; GSYM LIFT_CMUL;
      LIFT_EQ; DROP_ADD; DROP_CMUL] THEN REAL_ARITH_TAC;
    REWRITE_TAC[linear] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[PASTECART_ADD; GSYM PASTECART_CMUL; PASTECART_INJ; FSTCART_ADD;
      SNDCART_ADD; FSTCART_CMUL; SNDCART_CMUL; GSYM LIFT_ADD; GSYM LIFT_CMUL;
      LIFT_EQ; DROP_ADD; DROP_CMUL] THEN REAL_ARITH_TAC;
    X_GEN_TAC `z:real^(1,(1,N)finite_sum)finite_sum` THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM PASTECART_FST_SND] THEN
    REWRITE_TAC[PASTECART_INJ] THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM LIFT_DROP] THEN AP_TERM_TAC THEN
      REAL_ARITH_TAC;
      GEN_REWRITE_TAC RAND_CONV [GSYM PASTECART_FST_SND] THEN
      REWRITE_TAC[PASTECART_INJ] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM LIFT_DROP] THEN AP_TERM_TAC THEN
      REAL_ARITH_TAC]]);;

let ARL_GG1 = prove
 (`!K:real^(1,1)finite_sum->complex.
     smooth_on (:real^(1,1)finite_sum) K /\
     (?k. compact k /\ !z. ~(z IN k) ==> K z = Cx(&0))
     ==> smooth_on (:real^(1,1)finite_sum)
           (\z. K(pastecart (lift(drop(fstcart z) + &2 * drop(sndcart z)))
                            (lift(drop(fstcart z) - &2 * drop(sndcart z))))) /\
         (?k. compact k /\
              !z. ~(z IN k)
                  ==> K(pastecart (lift(drop(fstcart z) + &2 * drop(sndcart z)))
                                  (lift(drop(fstcart z) - &2 * drop(sndcart
                              z)))) =
                      Cx(&0))`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:real^(1,1)finite_sum->complex`;
    `\z:real^(1,1)finite_sum.
        pastecart (lift(drop(fstcart z) + &2 * drop(sndcart z)))
                  (lift(drop(fstcart z) - &2 * drop(sndcart z)))`;
    `\w:real^(1,1)finite_sum.
        pastecart (lift((drop(fstcart w) + drop(sndcart w)) / &2))
                  (lift((drop(fstcart w) - drop(sndcart w)) / &4))`]
    ARL_LINCOMP) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_MESON_TAC[];
    REWRITE_TAC[linear] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[PASTECART_ADD; GSYM PASTECART_CMUL; PASTECART_INJ; FSTCART_ADD;
      SNDCART_ADD; FSTCART_CMUL; SNDCART_CMUL; GSYM LIFT_ADD; GSYM LIFT_CMUL;
      LIFT_EQ; DROP_ADD; DROP_CMUL] THEN REAL_ARITH_TAC;
    REWRITE_TAC[linear] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[PASTECART_ADD; GSYM PASTECART_CMUL; PASTECART_INJ; FSTCART_ADD;
      SNDCART_ADD; FSTCART_CMUL; SNDCART_CMUL; GSYM LIFT_ADD; GSYM LIFT_CMUL;
      LIFT_EQ; DROP_ADD; DROP_CMUL] THEN REAL_ARITH_TAC;
    X_GEN_TAC `z:real^(1,1)finite_sum` THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM PASTECART_FST_SND] THEN
    REWRITE_TAC[PASTECART_INJ] THEN CONJ_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM LIFT_DROP] THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC]);;

let ARL_SO2_INV = prove
 (`!s t (g:real^2^2) (m:real^2^2).
     m = ring_mat2 (cos s) (sin s) (--(sin s)) (cos s) ** g **
         ring_mat2 (cos t) (sin t) (--(sin t)) (cos t)
     ==> m$1$1 pow 2 + m$1$2 pow 2 + m$2$1 pow 2 + m$2$2 pow 2 =
         g$1$1 pow 2 + g$1$2 pow 2 + g$2$1 pow 2 + g$2$2 pow 2 /\
         det m = det g`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[DET_2] THEN
  SIMP_TAC[matrix_mul; LAMBDA_BETA; DIMINDEX_2; ARITH; SUM_2;
           RING_MAT2_COMPONENT] THEN
  MP_TAC(SPEC `s:real` SIN_CIRCLE) THEN MP_TAC(SPEC `t:real` SIN_CIRCLE) THEN
  CONV_TAC REAL_RING);;

let ARL_SUMSQ_DET = prove
 (`!g:real^2^2.
     &2 * abs(det g) <= g$1$1 pow 2 + g$1$2 pow 2 + g$2$1 pow 2 + g$2$2 pow 2`,
  GEN_TAC THEN REWRITE_TAC[DET_2] THEN
  MP_TAC(SPEC `(g:real^2^2)$1$1 - g$2$2` REAL_LE_POW_2) THEN
  MP_TAC(SPEC `(g:real^2^2)$1$2 + g$2$1` REAL_LE_POW_2) THEN
  MP_TAC(SPEC `(g:real^2^2)$1$1 + g$2$2` REAL_LE_POW_2) THEN
  MP_TAC(SPEC `(g:real^2^2)$1$2 - g$2$1` REAL_LE_POW_2) THEN
  REAL_ARITH_TAC);;

let ARL_IMAGE_PT = prove
 (`!xi d. &2 * abs d <= xi
          ==> sqrt(xi + &2 * d) pow 2 = xi + &2 * d /\
              sqrt(xi - &2 * d) pow 2 = xi - &2 * d /\
              ((sqrt(xi + &2 * d) + sqrt(xi - &2 * d)) / &2) *
              ((sqrt(xi + &2 * d) - sqrt(xi - &2 * d)) / &2) = d /\
              ((sqrt(xi + &2 * d) + sqrt(xi - &2 * d)) / &2) pow 2 +
              ((sqrt(xi + &2 * d) - sqrt(xi - &2 * d)) / &2) pow 2 = xi`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `sqrt(xi + &2 * d) pow 2 = xi + &2 * d /\
                sqrt(xi - &2 * d) pow 2 = xi - &2 * d`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC REAL_RING]);;

let ARL_SMOOTH_LINEAR = prove
 (`!s (f:real^M->real^N). open s /\ linear f ==> smooth_on s f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_ON_INVARIANT_FAMILY_OPEN THEN
  EXISTS_TAC `\h:real^M->real^N. h = f \/ ?c. h = (\x:real^M. c)` THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[DIFFERENTIABLE_ON_LINEAR; DIFFERENTIABLE_ON_CONST];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`h:real^M->real^N`; `i:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (DISJ_CASES_THEN STRIP_ASSUME_TAC)
    STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[] THENL
   [EXISTS_TAC `\x:real^M. (f:real^M->real^N)(basis i)` THEN CONJ_TAC THENL
     [DISJ2_TAC THEN EXISTS_TAC `(f:real^M->real^N)(basis i)` THEN
      REWRITE_TAC[];
      REPEAT STRIP_TAC THEN BETA_TAC THEN AP_THM_TAC THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC FRECHET_DERIVATIVE_AT THEN
      ASM_SIMP_TAC[HAS_DERIVATIVE_LINEAR]];
    EXISTS_TAC `\x:real^M. vec 0:real^N` THEN CONJ_TAC THENL
     [DISJ2_TAC THEN EXISTS_TAC `vec 0:real^N` THEN REWRITE_TAC[];
      REWRITE_TAC[FRECHET_DERIVATIVE_CONST_AT]]]);;

let ARL_POLYMAP = prove
 (`smooth_on (:real^(4,N)finite_sum)
     (\z. pastecart (lift((fstcart z:real^4)$1 pow 2 + (fstcart z:real^4)$2 pow
       2 + (fstcart z:real^4)$3 pow 2 + (fstcart z:real^4)$4 pow 2))
                    (pastecart (lift((fstcart z:real^4)$1 * (fstcart z:real^4)$4
                      - (fstcart z:real^4)$2 * (fstcart z:real^4)$3)) (sndcart
                      z:real^N)))`,
  SUBGOAL_THEN `!i. smooth_on (:real^(4,N)finite_sum) (\z. lift((fstcart
    z:real^4)$i))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC ARL_SMOOTH_LINEAR THEN
    REWRITE_TAC[OPEN_UNIV; linear; FSTCART_ADD; FSTCART_CMUL;
                VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; LIFT_ADD;
                  LIFT_CMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i j. smooth_on (:real^(4,N)finite_sum)
                  (\z. lift((fstcart z:real^4)$i * (fstcart z:real^4)$j))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    MATCH_MP_TAC SMOOTH_ON_MUL THEN ASM_REWRITE_TAC[OPEN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_on (:real^(4,N)finite_sum) (\z. lift((fstcart z:real^4)$1
    pow 2 + (fstcart z:real^4)$2 pow 2 + (fstcart z:real^4)$3 pow 2 + (fstcart
    z:real^4)$4 pow 2)) /\
                smooth_on (:real^(4,N)finite_sum) (\z. lift((fstcart z:real^4)$1
                  * (fstcart z:real^4)$4 - (fstcart z:real^4)$2 * (fstcart
                  z:real^4)$3))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LIFT_ADD; LIFT_SUB; REAL_POW_2;
      VECTOR_ARITH `x - y:real^1 = x + --(&1) % y`] THEN
    CONJ_TAC THEN
    REPEAT(MATCH_MP_TAC SMOOTH_ON_ADD THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC)
      THEN
    ASM_SIMP_TAC[SMOOTH_ON_CMUL_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z:real^(4,N)finite_sum. pastecart (lift((fstcart z:real^4)$1 pow 2 +
     (fstcart z:real^4)$2 pow 2 + (fstcart z:real^4)$3 pow 2 + (fstcart
     z:real^4)$4 pow 2)) (pastecart (lift((fstcart z:real^4)$1 * (fstcart
     z:real^4)$4 - (fstcart z:real^4)$2 * (fstcart z:real^4)$3)) (sndcart
     z:real^N))) =
    (\z. (\v:real^1. pastecart v (vec 0:real^(1,N)finite_sum)) (lift((fstcart
      z:real^4)$1 pow 2 + (fstcart z:real^4)$2 pow 2 + (fstcart z:real^4)$3 pow
      2 + (fstcart z:real^4)$4 pow 2)) +
         ((\w:real^1. pastecart (vec 0:real^1) (pastecart w (vec 0:real^N)))
           (lift((fstcart z:real^4)$1 * (fstcart z:real^4)$4 - (fstcart
           z:real^4)$2 * (fstcart z:real^4)$3)) +
          (\y:real^(4,N)finite_sum. pastecart (vec 0:real^1)
                 (pastecart (vec 0:real^1) (sndcart y))) z))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; PASTECART_ADD; VECTOR_ADD_LID; VECTOR_ADD_RID];
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC SMOOTH_ON_ADD THEN CONJ_TAC THENL [MATCH_ACCEPT_TAC
    OPEN_UNIV; CONJ_TAC]) THENL
   [MATCH_MP_TAC SMOOTH_ON_LINEAR_COMPOSE_LEFT_UNIV THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[linear; PASTECART_ADD; GSYM PASTECART_CMUL; VECTOR_ADD_RID;
                VECTOR_MUL_RZERO];
    MATCH_MP_TAC SMOOTH_ON_LINEAR_COMPOSE_LEFT_UNIV THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[linear; PASTECART_ADD; GSYM PASTECART_CMUL; VECTOR_ADD_RID;
                VECTOR_ADD_LID; VECTOR_MUL_RZERO];
    REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC ARL_SMOOTH_LINEAR THEN
    REWRITE_TAC[OPEN_UNIV; linear; PASTECART_ADD; GSYM PASTECART_CMUL;
                VECTOR_ADD_RID; VECTOR_ADD_LID; VECTOR_MUL_RZERO; SNDCART_ADD;
                SNDCART_CMUL]]);;

let ARL_WFAM_RESTRICT = prove
 (`!(W:(real^1->complex)->real^1->complex).
     (!G:real^(1,(1,N)finite_sum)finite_sum->complex.
        smooth_on (:real^(1,(1,N)finite_sum)finite_sum) G /\ (?k. compact k /\
          !z. ~(z IN k) ==> G z = Cx(&0))
        ==> smooth_on (:real^(1,(1,N)finite_sum)finite_sum) (\q. W (\x.
          G(pastecart x (sndcart q))) (fstcart q)) /\
            (?k. compact k /\
                 !q. ~(q IN k) ==> W (\x. G(pastecart x (sndcart q))) (fstcart
                   q) = Cx(&0)))
     ==> (!G:real^(1,1)finite_sum->complex.
        smooth_on (:real^(1,1)finite_sum) G /\ (?k. compact k /\ !z. ~(z IN k)
          ==> G z = Cx(&0))
        ==> smooth_on (:real^(1,1)finite_sum) (\q. W (\x. G(pastecart x (sndcart
          q))) (fstcart q)) /\
            (?k. compact k /\
                 !q. ~(q IN k) ==> W (\x. G(pastecart x (sndcart q))) (fstcart
                   q) = Cx(&0)))`,
  GEN_TAC THEN DISCH_THEN(LABEL_TAC "big") THEN X_GEN_TAC
    `G:real^(1,1)finite_sum->complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `kg:real^(1,1)finite_sum->bool` STRIP_ASSUME_TAC)) THEN
  X_CHOOSE_THEN `b:real^N->complex` STRIP_ASSUME_TAC
    EXISTS_HAS_COMPACT_SUPPORT_RE_NONNEG_APPLY_EQ_ONE_OF_NORM_LE_ONE THEN
  USE_THEN "big" (MP_TAC o SPEC `\z:real^(1,(1,N)finite_sum)finite_sum.
    Re(b(sndcart(sndcart z))) %
      (G:real^(1,1)finite_sum->complex)(pastecart (fstcart z) (fstcart(sndcart
        z)))`) THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[LIFT_DROP] (ISPECL
        [`\z:real^(1,(1,N)finite_sum)finite_sum. lift(Re(b(sndcart(sndcart
          z))))`;
         `\z:real^(1,(1,N)finite_sum)finite_sum.
           (G:real^(1,1)finite_sum->complex)(pastecart (fstcart z)
           (fstcart(sndcart z)))`]
        SMOOTH_ON_DROP_MUL_UNIV)) THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`\z:real^(1,(1,N)finite_sum)finite_sum.
         (b:real^N->complex)(sndcart(sndcart z))`;
                       `\w:complex. lift(Re w)`]
          SMOOTH_ON_LINEAR_COMPOSE_LEFT_UNIV) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
         [MP_TAC(ISPECL [`b:real^N->complex`;
           `\z:real^(1,(1,N)finite_sum)finite_sum. sndcart(sndcart z)`;
                         `vec 0:real^N`] SMOOTH_ON_COMPOSE_AFFINE_UNIV) THEN
          ASM_REWRITE_TAC[VECTOR_ADD_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
          REWRITE_TAC[linear; SNDCART_ADD; SNDCART_CMUL];
          REWRITE_TAC[linear; RE_ADD; RE_CMUL; LIFT_ADD; LIFT_CMUL]];
        MP_TAC(ISPECL [`G:real^(1,1)finite_sum->complex`;
                       `\z:real^(1,(1,N)finite_sum)finite_sum. pastecart
                         (fstcart z) (fstcart(sndcart z))`;
                       `vec 0:real^(1,1)finite_sum`]
                         SMOOTH_ON_COMPOSE_AFFINE_UNIV) THEN
        ASM_REWRITE_TAC[VECTOR_ADD_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
        REWRITE_TAC[linear; PASTECART_ADD; GSYM PASTECART_CMUL; FSTCART_ADD;
                    SNDCART_ADD; FSTCART_CMUL; SNDCART_CMUL]];
      EXISTS_TAC `IMAGE (\w:real^((1,1)finite_sum,N)finite_sum. pastecart
        (fstcart(fstcart w))
                   (pastecart (sndcart(fstcart w)) (sndcart w)))
                  ((kg:real^(1,1)finite_sum->bool) PCROSS closure {x:real^N |
                    ~(b x = Cx(&0))})` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC COMPACT_LINEAR_IMAGE THEN
        ASM_SIMP_TAC[COMPACT_PCROSS] THEN
        REWRITE_TAC[linear; PASTECART_ADD; GSYM PASTECART_CMUL; FSTCART_ADD;
                    SNDCART_ADD; FSTCART_CMUL; SNDCART_CMUL];
        X_GEN_TAC `z:real^(1,(1,N)finite_sum)finite_sum` THEN
          REWRITE_TAC[IN_IMAGE; EXISTS_PASTECART;
          PASTECART_IN_PCROSS; FSTCART_PASTECART; SNDCART_PASTECART] THEN
        DISCH_TAC THEN
        ASM_CASES_TAC `pastecart (fstcart
          (z:real^(1,(1,N)finite_sum)finite_sum)) (fstcart(sndcart z)) IN
          (kg:real^(1,1)finite_sum->bool)` THENL
         [SUBGOAL_THEN `(b:real^N->complex)(sndcart(sndcart
           (z:real^(1,(1,N)finite_sum)finite_sum))) = Cx(&0)`
          SUBST1_TAC THENL
           [MP_TAC(ISPEC `{x:real^N | ~(b x = Cx(&0))}` CLOSURE_SUBSET) THEN
            REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
            FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[FSTCART_PASTECART;
              SNDCART_PASTECART; PASTECART_FST_SND] o SPECL
              [`fstcart (z:real^(1,(1,N)finite_sum)finite_sum):real^1`;
               `fstcart(sndcart (z:real^(1,(1,N)finite_sum)finite_sum)):real^1`;
               `sndcart(sndcart (z:real^(1,(1,N)finite_sum)finite_sum)):real^N`]
                 o
              REWRITE_RULE[NOT_EXISTS_THM]) THEN
            REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; PASTECART_FST_SND]
              THEN
            ASM_SMT_TAC[];
            REWRITE_TAC[RE_CX; VECTOR_MUL_LZERO; COMPLEX_VEC_0]];
          ASM_SIMP_TAC[GSYM COMPLEX_VEC_0; VECTOR_MUL_RZERO]]]];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `kb:real^(1,(1,N)finite_sum)finite_sum->bool`
        STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `Re((b:real^N->complex)(vec 0)) = &1` ASSUME_TAC THENL
     [SUBGOAL_THEN `(b:real^N->complex)(vec 0) = Cx(&1)` SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[NORM_0; REAL_POS];
        REWRITE_TAC[RE_CX]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`\q:real^(1,(1,N)finite_sum)finite_sum.
       (W:(real^1->complex)->real^1->complex)
          (\x. Re((b:real^N->complex)(sndcart(sndcart q))) %
               (G:real^(1,1)finite_sum->complex)(pastecart x (fstcart(sndcart
                 q)))) (fstcart q)`;
        `\q:real^(1,1)finite_sum. pastecart (fstcart q) (pastecart (sndcart q)
          (vec 0:real^N))`;
        `vec 0:real^(1,(1,N)finite_sum)finite_sum`]
          SMOOTH_ON_COMPOSE_AFFINE_UNIV) THEN
      ASM_REWRITE_TAC[VECTOR_ADD_LID; FSTCART_PASTECART; SNDCART_PASTECART;
                      VECTOR_MUL_LID; ETA_AX] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[linear; PASTECART_ADD; GSYM PASTECART_CMUL; FSTCART_ADD;
                  SNDCART_ADD; FSTCART_CMUL; SNDCART_CMUL; VECTOR_ADD_RID;
                  VECTOR_MUL_RZERO];
      EXISTS_TAC `IMAGE (\w:real^(1,(1,N)finite_sum)finite_sum. pastecart
        (fstcart w) (fstcart(sndcart w)))
                        (kb:real^(1,(1,N)finite_sum)finite_sum->bool)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC COMPACT_LINEAR_IMAGE THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[linear; PASTECART_ADD; GSYM PASTECART_CMUL; FSTCART_ADD;
                    SNDCART_ADD; FSTCART_CMUL; SNDCART_CMUL];
        X_GEN_TAC `q:real^(1,1)finite_sum` THEN REWRITE_TAC[IN_IMAGE] THEN
          DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC
          `pastecart (fstcart q) (pastecart (sndcart q) (vec
            0:real^N)):real^(1,(1,N)finite_sum)finite_sum`) THEN
        ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_MUL_LID;
                        ETA_AX] THEN
        ANTS_TAC THENL
         [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC
            `pastecart (fstcart q) (pastecart (sndcart q) (vec
              0:real^N)):real^(1,(1,N)finite_sum)finite_sum` o
            REWRITE_RULE[NOT_EXISTS_THM]) THEN
          ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART;
            PASTECART_FST_SND];
          REWRITE_TAC[]]]]]);;

let ARL_AFAM_RESTRICT = prove
 (`!(abi:(real^1->complex)->real^1->complex).
     (!G:real^(1,(1,N)finite_sum)finite_sum->complex.
        smooth_on (:real^(1,(1,N)finite_sum)finite_sum) G /\ (?k. compact k /\
          !z. ~(z IN k) ==> G z = Cx(&0))
        ==> smooth_on (:real^(1,(1,N)finite_sum)finite_sum) (\q. abi (\xi.
          G(pastecart xi (sndcart q))) (fstcart q)) /\
            (!R. (!p xi. R <= drop xi ==> G(pastecart xi p) = Cx(&0))
                 ==> !p xi. R <= drop xi ==> abi (\xi'. G(pastecart xi' p)) xi =
                   Cx(&0)) /\
            (!eta0 p. (\xi. abi (\xi'. G(pastecart xi' p)) xi / Cx(sqrt(drop xi
              - drop eta0)))
                        absolutely_integrable_on {xi | drop eta0 < drop xi} /\
                      integral {xi | drop eta0 < drop xi}
                        (\xi. abi (\xi'. G(pastecart xi' p)) xi / Cx(sqrt(drop
                          xi - drop eta0))) =
                      G(pastecart eta0 p)))
     ==> (!G:real^(1,1)finite_sum->complex.
        smooth_on (:real^(1,1)finite_sum) G /\ (?k. compact k /\ !z. ~(z IN k)
          ==> G z = Cx(&0))
        ==> smooth_on (:real^(1,1)finite_sum) (\q. abi (\xi. G(pastecart xi
          (sndcart q))) (fstcart q)) /\
            (!R. (!p xi. R <= drop xi ==> G(pastecart xi p) = Cx(&0))
                 ==> !p xi. R <= drop xi ==> abi (\xi'. G(pastecart xi' p)) xi =
                   Cx(&0)) /\
            (!eta0 p. (\xi. abi (\xi'. G(pastecart xi' p)) xi / Cx(sqrt(drop xi
              - drop eta0)))
                        absolutely_integrable_on {xi | drop eta0 < drop xi} /\
                      integral {xi | drop eta0 < drop xi}
                        (\xi. abi (\xi'. G(pastecart xi' p)) xi / Cx(sqrt(drop
                          xi - drop eta0))) =
                      G(pastecart eta0 p)))`,
  GEN_TAC THEN DISCH_THEN(LABEL_TAC "big") THEN X_GEN_TAC
    `G:real^(1,1)finite_sum->complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `kg:real^(1,1)finite_sum->bool` STRIP_ASSUME_TAC)) THEN
  X_CHOOSE_THEN `b:real^N->complex` STRIP_ASSUME_TAC
    EXISTS_HAS_COMPACT_SUPPORT_RE_NONNEG_APPLY_EQ_ONE_OF_NORM_LE_ONE THEN
  USE_THEN "big" (MP_TAC o SPEC `\z:real^(1,(1,N)finite_sum)finite_sum.
    Re(b(sndcart(sndcart z))) %
      (G:real^(1,1)finite_sum->complex)(pastecart (fstcart z) (fstcart(sndcart
        z)))`) THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[LIFT_DROP] (ISPECL
        [`\z:real^(1,(1,N)finite_sum)finite_sum. lift(Re(b(sndcart(sndcart
          z))))`;
         `\z:real^(1,(1,N)finite_sum)finite_sum.
           (G:real^(1,1)finite_sum->complex)(pastecart (fstcart z)
           (fstcart(sndcart z)))`]
        SMOOTH_ON_DROP_MUL_UNIV)) THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`\z:real^(1,(1,N)finite_sum)finite_sum.
         (b:real^N->complex)(sndcart(sndcart z))`;
                       `\w:complex. lift(Re w)`]
          SMOOTH_ON_LINEAR_COMPOSE_LEFT_UNIV) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
         [MP_TAC(ISPECL [`b:real^N->complex`;
           `\z:real^(1,(1,N)finite_sum)finite_sum. sndcart(sndcart z)`;
                         `vec 0:real^N`] SMOOTH_ON_COMPOSE_AFFINE_UNIV) THEN
          ASM_REWRITE_TAC[VECTOR_ADD_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
          REWRITE_TAC[linear; SNDCART_ADD; SNDCART_CMUL];
          REWRITE_TAC[linear; RE_ADD; RE_CMUL; LIFT_ADD; LIFT_CMUL]];
        MP_TAC(ISPECL [`G:real^(1,1)finite_sum->complex`;
                       `\z:real^(1,(1,N)finite_sum)finite_sum. pastecart
                         (fstcart z) (fstcart(sndcart z))`;
                       `vec 0:real^(1,1)finite_sum`]
                         SMOOTH_ON_COMPOSE_AFFINE_UNIV) THEN
        ASM_REWRITE_TAC[VECTOR_ADD_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
        REWRITE_TAC[linear; PASTECART_ADD; GSYM PASTECART_CMUL; FSTCART_ADD;
                    SNDCART_ADD; FSTCART_CMUL; SNDCART_CMUL]];
      EXISTS_TAC `IMAGE (\w:real^((1,1)finite_sum,N)finite_sum. pastecart
        (fstcart(fstcart w))
                   (pastecart (sndcart(fstcart w)) (sndcart w)))
                  ((kg:real^(1,1)finite_sum->bool) PCROSS closure {x:real^N |
                    ~(b x = Cx(&0))})` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC COMPACT_LINEAR_IMAGE THEN
        ASM_SIMP_TAC[COMPACT_PCROSS] THEN
        REWRITE_TAC[linear; PASTECART_ADD; GSYM PASTECART_CMUL; FSTCART_ADD;
                    SNDCART_ADD; FSTCART_CMUL; SNDCART_CMUL];
        X_GEN_TAC `z:real^(1,(1,N)finite_sum)finite_sum` THEN
          REWRITE_TAC[IN_IMAGE; EXISTS_PASTECART;
          PASTECART_IN_PCROSS; FSTCART_PASTECART; SNDCART_PASTECART] THEN
        DISCH_TAC THEN
        ASM_CASES_TAC `pastecart (fstcart
          (z:real^(1,(1,N)finite_sum)finite_sum)) (fstcart(sndcart z)) IN
          (kg:real^(1,1)finite_sum->bool)` THENL
         [SUBGOAL_THEN `(b:real^N->complex)(sndcart(sndcart
           (z:real^(1,(1,N)finite_sum)finite_sum))) = Cx(&0)`
          SUBST1_TAC THENL
           [MP_TAC(ISPEC `{x:real^N | ~(b x = Cx(&0))}` CLOSURE_SUBSET) THEN
            REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
            FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[FSTCART_PASTECART;
              SNDCART_PASTECART; PASTECART_FST_SND] o SPECL
              [`fstcart (z:real^(1,(1,N)finite_sum)finite_sum):real^1`;
               `fstcart(sndcart (z:real^(1,(1,N)finite_sum)finite_sum)):real^1`;
               `sndcart(sndcart (z:real^(1,(1,N)finite_sum)finite_sum)):real^N`]
                 o
              REWRITE_RULE[NOT_EXISTS_THM]) THEN
            REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; PASTECART_FST_SND]
              THEN
            ASM_SMT_TAC[];
            REWRITE_TAC[RE_CX; VECTOR_MUL_LZERO; COMPLEX_VEC_0]];
          ASM_SIMP_TAC[GSYM COMPLEX_VEC_0; VECTOR_MUL_RZERO]]]];
    SUBGOAL_THEN `Re((b:real^N->complex)(vec 0)) = &1` ASSUME_TAC THENL
     [SUBGOAL_THEN `(b:real^N->complex)(vec 0) = Cx(&1)` SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[NORM_0; REAL_POS];
        REWRITE_TAC[RE_CX]];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sup")
      (LABEL_TAC "inv"))) THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`\q:real^(1,(1,N)finite_sum)finite_sum.
       (abi:(real^1->complex)->real^1->complex)
          (\x. Re((b:real^N->complex)(sndcart(sndcart q))) %
               (G:real^(1,1)finite_sum->complex)(pastecart x (fstcart(sndcart
                 q)))) (fstcart q)`;
        `\q:real^(1,1)finite_sum. pastecart (fstcart q) (pastecart (sndcart q)
          (vec 0:real^N))`;
        `vec 0:real^(1,(1,N)finite_sum)finite_sum`]
          SMOOTH_ON_COMPOSE_AFFINE_UNIV) THEN
      ASM_REWRITE_TAC[VECTOR_ADD_LID; FSTCART_PASTECART; SNDCART_PASTECART;
                      VECTOR_MUL_LID; ETA_AX] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[linear; PASTECART_ADD; GSYM PASTECART_CMUL; FSTCART_ADD;
                  SNDCART_ADD; FSTCART_CMUL; SNDCART_CMUL; VECTOR_ADD_RID;
                  VECTOR_MUL_RZERO];
      X_GEN_TAC `R:real` THEN DISCH_TAC THEN USE_THEN "sup" (MP_TAC o SPEC
        `R:real`) THEN ANTS_TAC THENL
       [REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[GSYM COMPLEX_VEC_0;
         VECTOR_MUL_RZERO];
        DISCH_TAC THEN X_GEN_TAC `p:real^1` THEN X_GEN_TAC `xi:real^1` THEN
          DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`pastecart (p:real^1) (vec 0:real^N)`;
          `xi:real^1`]) THEN
        ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_MUL_LID;
          ETA_AX]];
      X_GEN_TAC `eta0:real^1` THEN X_GEN_TAC `p:real^1` THEN
      REMOVE_THEN "inv" (MP_TAC o SPECL [`eta0:real^1`; `pastecart (p:real^1)
        (vec 0:real^N)`]) THEN
      ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_MUL_LID;
        ETA_AX]]]);;

let ARL_TAIL = prove
 (`!K:real^(1,M)finite_sum->complex.
     (?k. compact k /\ !z. ~(z IN k) ==> K z = Cx(&0))
     ==> ?R. !p xi. R <= drop xi ==> K(pastecart xi p) = Cx(&0)`,
  GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `k:real^(1,M)finite_sum->bool`
    STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[BOUNDED_POS] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN EXISTS_TAC `(B:real)
    + &1` THEN
  X_GEN_TAC `p:real^M` THEN X_GEN_TAC `xi:real^1` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `pastecart (xi:real^1) (p:real^M)`) THEN
    ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`xi:real^1`; `p:real^M`] NORM_LE_PASTECART) THEN
  REWRITE_TAC[NORM_1] THEN ASM_REAL_ARITH_TAC);;

let ARL_SMOOTH_CONT = prove
 (`!s (f:real^M->real^N). smooth_on s f ==> f continuous_on s`,
  REWRITE_TAC[smooth_on] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `[]:num list`) THEN
  REWRITE_TAC[ALL; higher_partial] THEN SIMP_TAC[]);;

let ARL_I_SPLIT = prove
 (`!(W:(real^1->complex)->real^1->complex)
   (abi:(real^1->complex)->real^1->complex)
    (iop:(real^2->complex)->real^2^2->complex) (h:real^2->complex).
     (!f. smooth_on (:real^1) f /\ (?k. compact k /\ !x. ~(x IN k) ==> f x =
       Cx(&0)) /\
          (!x. f(--x) = f x) ==> !x. W f (lift(x pow 2)) = f(lift x)) /\
     (!H:real^(1,1)finite_sum->complex. smooth_on (:real^(1,1)finite_sum) H /\
          (?k. compact k /\ !z. ~(z IN k) ==> H z = Cx(&0))
          ==> smooth_on (:real^(1,1)finite_sum) (\q. W (\x. H(pastecart x
            (sndcart q))) (fstcart q)) /\
              (?k. compact k /\ !q. ~(q IN k) ==> W (\x. H(pastecart x (sndcart
                q))) (fstcart q) = Cx(&0))) /\
     (!G:real^(1,1)finite_sum->complex.
        smooth_on (:real^(1,1)finite_sum) G /\ (?k. compact k /\ !z. ~(z IN k)
          ==> G z = Cx(&0))
        ==> smooth_on (:real^(1,1)finite_sum) (\q. abi (\xi. G(pastecart xi
          (sndcart q))) (fstcart q)) /\
            (!R. (!p xi. R <= drop xi ==> G(pastecart xi p) = Cx(&0))
                 ==> !p xi. R <= drop xi ==> abi (\xi'. G(pastecart xi' p)) xi =
                   Cx(&0)) /\
            (!eta0 p. (\xi. abi (\xi'. G(pastecart xi' p)) xi / Cx(sqrt(drop xi
              - drop eta0)))
                        absolutely_integrable_on {xi | drop eta0 < drop xi} /\
                      integral {xi | drop eta0 < drop xi}
                        (\xi. abi (\xi'. G(pastecart xi' p)) xi / Cx(sqrt(drop
                          xi - drop eta0))) =
                      G(pastecart eta0 p))) /\
     (!h M. iop h M = abi (\xi. W (\u. W (\v. h(vector[(drop u + drop v) / &2;
       (drop u - drop v) / &2]))
                                     (lift(drop xi - &2 * det M)))
                               (lift(drop xi + &2 * det M)))
                        (lift(M$1$1 pow 2 + M$1$2 pow 2 + M$2$1 pow 2 + M$2$2
                          pow 2))) /\
     smooth_on (:real^2) h /\ (?k. compact k /\ !x. ~(x IN k) ==> h x = Cx(&0))
       /\
     (!a1 a2. h(vector[a2;a1]) = h(vector[a1;a2])) /\ (!a1 a2.
       h(vector[--a1;--a2]) = h(vector[a1;a2]))
     ==> !a1 a2. ~(a1 * a2 = &0) ==> split_transform (iop h) a1 a2 =
       h(vector[a1;a2])`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "weven") (CONJUNCTS_THEN2 (LABEL_TAC
    "wfam")
    (CONJUNCTS_THEN2 (LABEL_TAC "afam") (CONJUNCTS_THEN2 (LABEL_TAC "idef")
    (CONJUNCTS_THEN2 (LABEL_TAC "hsm") (CONJUNCTS_THEN2 (LABEL_TAC "hcpt")
    (CONJUNCTS_THEN2 (LABEL_TAC "swap") (LABEL_TAC "even")))))))) THEN
  MP_TAC(ISPECL [`W:(real^1->complex)->real^1->complex`; `h:real^2->complex`]
    ARL_KH_EVAL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "eval")] THEN
  REMOVE_THEN "swap" (K ALL_TAC) THEN REMOVE_THEN "even" (K ALL_TAC) THEN
  MP_TAC(ISPECL [`W:(real^1->complex)->real^1->complex`; `h:real^2->complex`]
    ARL_KK1) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
                    ASSUME_TAC (K ALL_TAC)))] THEN
  MP_TAC(BETA_RULE(ISPEC `\q:real^(1,1)finite_sum.
    (W:(real^1->complex)->real^1->complex) (\u. W (\v.
    (h:real^2->complex)(vector[(drop u + drop v) / &2; (drop u - drop v) / &2]))
    (sndcart q)) (fstcart q)` ARL_GG1)) THEN REWRITE_TAC[FSTCART_PASTECART;
    SNDCART_PASTECART] THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gsm") (LABEL_TAC
                    "gcpt"))] THEN
  USE_THEN "afam" (MP_TAC o BETA_RULE o ISPEC `\z:real^(1,1)finite_sum.
    (W:(real^1->complex)->real^1->complex) (\u. W (\v.
    (h:real^2->complex)(vector[(drop u + drop v) / &2; (drop u - drop v) / &2]))
    (lift(drop(fstcart z) - &2 * drop(sndcart z)))) (lift(drop(fstcart z) + &2 *
    drop(sndcart z)))`) THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "asm") (CONJUNCTS_THEN2 (LABEL_TAC
    "asup") (LABEL_TAC "ainv"))) THEN
  MP_TAC(BETA_RULE(ISPEC `\z:real^(1,1)finite_sum.
    (W:(real^1->complex)->real^1->complex) (\u. W (\v.
    (h:real^2->complex)(vector[(drop u + drop v) / &2; (drop u - drop v) / &2]))
    (lift(drop(fstcart z) - &2 * drop(sndcart z)))) (lift(drop(fstcart z) + &2 *
    drop(sndcart z)))` ARL_TAIL)) THEN REWRITE_TAC[FSTCART_PASTECART;
    SNDCART_PASTECART] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(X_CHOOSE_TAC `R:real`)]
    THEN
  USE_THEN "asup" (MP_TAC o SPEC `R:real`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "tail")] THEN
  X_GEN_TAC `a1:real` THEN X_GEN_TAC `a2:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`(iop:(real^2->complex)->real^2^2->complex) h`;
    `\x d. (abi:(real^1->complex)->real^1->complex) (\xi.
      (W:(real^1->complex)->real^1->complex) (\u. W (\v.
      (h:real^2->complex)(vector[(drop u + drop v) / &2; (drop u - drop v) /
      &2])) (lift(drop xi - &2 * d))) (lift(drop xi + &2 * d))) (lift x)`;
    `a1:real`; `a2:real`] ARL_SPLIT_INVARIANT) THEN
  USE_THEN "idef" (fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[ASSUME
    `~((a1:real) * a2 = &0)`] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`(abi:(real^1->complex)->real^1->complex) (\xi.
    (W:(real^1->complex)->real^1->complex) (\u. W (\v.
    (h:real^2->complex)(vector[(drop u + drop v) / &2; (drop u - drop v) / &2]))
    (lift(drop xi - &2 * (a1 * a2)))) (lift(drop xi + &2 * (a1 * a2))))`;
    `(a1:real) pow 2 + a2 pow 2`; `R:real`] ARL_SINGULAR) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC ARL_SMOOTH_CONT THEN
      MP_TAC(ISPECL [`\q:real^(1,1)finite_sum.
        (abi:(real^1->complex)->real^1->complex) (\xi.
        (W:(real^1->complex)->real^1->complex) (\u. W (\v.
        (h:real^2->complex)(vector[(drop u + drop v) / &2; (drop u - drop v) /
        &2])) (lift(drop xi - &2 * drop(sndcart q)))) (lift(drop xi + &2 *
        drop(sndcart q)))) (fstcart q)`; `\x:real^1. pastecart x (vec
        0:real^1)`;
                     `pastecart (vec 0:real^1) (lift(a1 * a2))`]
                       SMOOTH_ON_COMPOSE_AFFINE_UNIV) THEN
      USE_THEN "asm" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[PASTECART_ADD; VECTOR_ADD_LID; VECTOR_ADD_RID;
        FSTCART_PASTECART; SNDCART_PASTECART;
                  LIFT_DROP; ETA_AX] THEN
      ANTS_TAC THENL
       [REWRITE_TAC[linear; PASTECART_ADD; GSYM PASTECART_CMUL; VECTOR_ADD_RID;
         VECTOR_MUL_RZERO];
        DISCH_THEN MATCH_ACCEPT_TAC];
      X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
      USE_THEN "tail" (MP_TAC o SPECL [`lift(a1 * a2)`; `t:real^1`]) THEN
      REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM
        ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[REAL_ADD_ASSOC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "ainv" (MP_TAC o CONJUNCT2 o SPECL [`lift((a1:real) pow 2 + a2 pow
    2)`; `lift((a1:real) * a2)`]) THEN
  REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "eval" (MP_TAC o SPECL [`a1 + a2:real`; `a1 - a2:real`]) THEN
  REWRITE_TAC[REAL_ARITH `(a1 + a2:real) pow 2 = (a1 pow 2 + a2 pow 2) + &2 *
    (a1 * a2) /\
                (a1 - a2:real) pow 2 = (a1 pow 2 + a2 pow 2) - &2 * (a1 * a2) /\
                ((a1 + a2) + (a1 - a2)) / &2 = a1 /\ ((a1 + a2) - (a1 - a2)) /
                  &2 = a2`]);;

let ARL_I_SO2 = prove
 (`!(W:(real^1->complex)->real^1->complex)
   (abi:(real^1->complex)->real^1->complex)
    (iop:(real^2->complex)->real^2^2->complex).
     (!h M. iop h M = abi (\xi. W (\u. W (\v. h(vector[(drop u + drop v) / &2;
       (drop u - drop v) / &2]))
                                     (lift(drop xi - &2 * det M)))
                               (lift(drop xi + &2 * det M)))
                        (lift(M$1$1 pow 2 + M$1$2 pow 2 + M$2$1 pow 2 + M$2$2
                          pow 2)))
     ==> !h. so2_bi_weight 0 (iop h)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN REWRITE_TAC[so2_bi_weight]
    THEN
  MAP_EVERY X_GEN_TAC [`s:real`; `t:real`; `g:real^2^2`] THEN
  MP_TAC(ISPECL [`s:real`; `t:real`; `g:real^2^2`;
    `ring_mat2 (cos s) (sin s) (--(sin s)) (cos s) ** (g:real^2^2) **
     ring_mat2 (cos t) (sin t) (--(sin t)) (cos t)`] ARL_SO2_INV) THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_MUL_LZERO; COMPLEX_MUL_RZERO; CEXP_0; COMPLEX_MUL_LID]);;

let ARL_I_LOCAL = prove
 (`!(W:(real^1->complex)->real^1->complex)
   (abi:(real^1->complex)->real^1->complex)
    (iop:(real^2->complex)->real^2^2->complex) (h:real^2->complex)
    (M:real^2^2).
     (!f. smooth_on (:real^1) f /\ (?k. compact k /\ !x. ~(x IN k) ==> f x =
       Cx(&0)) /\
          (!x. f(--x) = f x) ==> !x. W f (lift(x pow 2)) = f(lift x)) /\
     (!H:real^(1,1)finite_sum->complex. smooth_on (:real^(1,1)finite_sum) H /\
          (?k. compact k /\ !z. ~(z IN k) ==> H z = Cx(&0))
          ==> smooth_on (:real^(1,1)finite_sum) (\q. W (\x. H(pastecart x
            (sndcart q))) (fstcart q)) /\
              (?k. compact k /\ !q. ~(q IN k) ==> W (\x. H(pastecart x (sndcart
                q))) (fstcart q) = Cx(&0))) /\
     (!G:real^(1,1)finite_sum->complex.
        smooth_on (:real^(1,1)finite_sum) G /\ (?k. compact k /\ !z. ~(z IN k)
          ==> G z = Cx(&0))
        ==> smooth_on (:real^(1,1)finite_sum) (\q. abi (\xi. G(pastecart xi
          (sndcart q))) (fstcart q)) /\
            (!R. (!p xi. R <= drop xi ==> G(pastecart xi p) = Cx(&0))
                 ==> !p xi. R <= drop xi ==> abi (\xi'. G(pastecart xi' p)) xi =
                   Cx(&0)) /\
            (!eta0 p. (\xi. abi (\xi'. G(pastecart xi' p)) xi / Cx(sqrt(drop xi
              - drop eta0)))
                        absolutely_integrable_on {xi | drop eta0 < drop xi} /\
                      integral {xi | drop eta0 < drop xi}
                        (\xi. abi (\xi'. G(pastecart xi' p)) xi / Cx(sqrt(drop
                          xi - drop eta0))) =
                      G(pastecart eta0 p))) /\
     (!h M. iop h M = abi (\xi. W (\u. W (\v. h(vector[(drop u + drop v) / &2;
       (drop u - drop v) / &2]))
                                     (lift(drop xi - &2 * det M)))
                               (lift(drop xi + &2 * det M)))
                        (lift(M$1$1 pow 2 + M$1$2 pow 2 + M$2$1 pow 2 + M$2$2
                          pow 2))) /\
     smooth_on (:real^2) h /\ (?k. compact k /\ !x. ~(x IN k) ==> h x = Cx(&0))
       /\
     (!a1 a2. h(vector[a2;a1]) = h(vector[a1;a2])) /\ (!a1 a2.
       h(vector[--a1;--a2]) = h(vector[a1;a2])) /\
     (!b:real^2. b$1 * b$2 = det M /\ M$1$1 pow 2 + M$1$2 pow 2 + M$2$1 pow 2 +
       M$2$2 pow 2 <= b$1 pow 2 + b$2 pow 2 ==> h b = Cx(&0))
     ==> iop h M = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "weven") (CONJUNCTS_THEN2 (LABEL_TAC
    "wfam")
    (CONJUNCTS_THEN2 (LABEL_TAC "afam") (CONJUNCTS_THEN2 (LABEL_TAC "idef")
    (CONJUNCTS_THEN2 (LABEL_TAC "hsm") (CONJUNCTS_THEN2 (LABEL_TAC "hcpt")
    (CONJUNCTS_THEN2 (LABEL_TAC "swap") (CONJUNCTS_THEN2 (LABEL_TAC "even")
      (LABEL_TAC "hvan"))))))))) THEN
  MP_TAC(ISPECL [`W:(real^1->complex)->real^1->complex`; `h:real^2->complex`]
    ARL_KH_EVAL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "eval")] THEN
  REMOVE_THEN "swap" (K ALL_TAC) THEN REMOVE_THEN "even" (K ALL_TAC) THEN
  MP_TAC(ISPECL [`W:(real^1->complex)->real^1->complex`; `h:real^2->complex`]
    ARL_KK1) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
                    ASSUME_TAC (K ALL_TAC)))] THEN
  MP_TAC(BETA_RULE(ISPEC `\q:real^(1,1)finite_sum.
    (W:(real^1->complex)->real^1->complex) (\u. W (\v.
    (h:real^2->complex)(vector[(drop u + drop v) / &2; (drop u - drop v) / &2]))
    (sndcart q)) (fstcart q)` ARL_GG1)) THEN REWRITE_TAC[FSTCART_PASTECART;
    SNDCART_PASTECART] THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gsm") (LABEL_TAC
                    "gcpt"))] THEN
  MP_TAC(BETA_RULE(ISPEC `\z:real^(1,1)finite_sum.
    (W:(real^1->complex)->real^1->complex) (\u. W (\v.
    (h:real^2->complex)(vector[(drop u + drop v) / &2; (drop u - drop v) / &2]))
    (lift(drop(fstcart z) - &2 * drop(sndcart z)))) (lift(drop(fstcart z) + &2 *
    drop(sndcart z)))` ARL_SLICES)) THEN REWRITE_TAC[FSTCART_PASTECART;
    SNDCART_PASTECART] THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                  DISCH_THEN(MP_TAC o SPEC `lift(det(M:real^2^2))` o CONJUNCT1)]
                    THEN
  REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gsl")
    (LABEL_TAC "gslc")) THEN
  USE_THEN "idef" (fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(BETA_RULE(ISPECL [`abi:(real^1->complex)->real^1->complex`; `\xi.
    (W:(real^1->complex)->real^1->complex) (\u. W (\v.
    (h:real^2->complex)(vector[(drop u + drop v) / &2; (drop u - drop v) / &2]))
    (lift(drop xi - &2 * det(M:real^2^2)))) (lift(drop xi + &2 * det M))`;
     `(M:real^2^2)$1$1 pow 2 + M$1$2 pow 2 + M$2$1 pow 2 + M$2$2 pow 2`]
       ARL_ABI_LOCAL)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "afam" (fun th -> GEN_TAC THEN
        DISCH_THEN(fun h -> ACCEPT_TAC(CONJUNCT1(CONJUNCT2(MATCH_MP th h)))));
      USE_THEN "gsl" ACCEPT_TAC; USE_THEN "gslc" ACCEPT_TAC;
      X_GEN_TAC `xi:real^1` THEN DISCH_TAC THEN
      MP_TAC(ISPEC `M:real^2^2` ARL_SUMSQ_DET) THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`drop xi`; `det(M:real^2^2)`] ARL_IMAGE_PT) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(fun ip ->
        USE_THEN "eval" (MP_TAC o SPECL [`sqrt(drop xi + &2 * det(M:real^2^2))`;
                                         `sqrt(drop xi - &2 *
                              det(M:real^2^2))`]) THEN
        REWRITE_TAC[ip] THEN DISCH_THEN SUBST1_TAC THEN
        USE_THEN "hvan" MATCH_MP_TAC THEN REWRITE_TAC[VECTOR_2; ip] THEN
          ASM_REWRITE_TAC[])]];
    DISCH_THEN(MP_TAC o SPEC `lift((M:real^2^2)$1$1 pow 2 + M$1$2 pow 2 + M$2$1
      pow 2 + M$2$2 pow 2)`) THEN REWRITE_TAC[LIFT_DROP; REAL_LE_REFL]]);;

let ARL_I_LINEAR = prove
 (`!(W:(real^1->complex)->real^1->complex)
   (abi:(real^1->complex)->real^1->complex)
    (iop:(real^2->complex)->real^2^2->complex).
     (!f g a b. smooth_on (:real^1) f /\ (?k. compact k /\ !x. ~(x IN k) ==> f x
       = Cx(&0)) /\
                smooth_on (:real^1) g /\ (?k. compact k /\ !x. ~(x IN k) ==> g x
                  = Cx(&0))
                ==> W (\x. a * f x + b * g x) = (\x. a * W f x + b * W g x)) /\
     (!f g. smooth_on (:real^1) f /\ (?k. compact k /\ !x. ~(x IN k) ==> f x =
       Cx(&0)) /\
            smooth_on (:real^1) g /\ (?k. compact k /\ !x. ~(x IN k) ==> g x =
              Cx(&0))
            ==> !a b. abi (\xi. a * f xi + b * g xi) = (\xi. a * abi f xi + b *
              abi g xi)) /\
     (!H:real^(1,1)finite_sum->complex. smooth_on (:real^(1,1)finite_sum) H /\
          (?k. compact k /\ !z. ~(z IN k) ==> H z = Cx(&0))
          ==> smooth_on (:real^(1,1)finite_sum) (\q. W (\x. H(pastecart x
            (sndcart q))) (fstcart q)) /\
              (?k. compact k /\ !q. ~(q IN k) ==> W (\x. H(pastecart x (sndcart
                q))) (fstcart q) = Cx(&0))) /\
     (!h M. iop h M = abi (\xi. W (\u. W (\v. h(vector[(drop u + drop v) / &2;
       (drop u - drop v) / &2]))
                                     (lift(drop xi - &2 * det M)))
                               (lift(drop xi + &2 * det M)))
                        (lift(M$1$1 pow 2 + M$1$2 pow 2 + M$2$1 pow 2 + M$2$2
                          pow 2)))
     ==> !f g. smooth_on (:real^2) f /\ (?k. compact k /\ !x. ~(x IN k) ==> f x
       = Cx(&0)) /\
               smooth_on (:real^2) g /\ (?k. compact k /\ !x. ~(x IN k) ==> g x
                 = Cx(&0))
               ==> !a b. iop (\x. a * f x + b * g x) = (\M. a * iop f M + b *
                 iop g M)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "wlin") (CONJUNCTS_THEN2 (LABEL_TAC
    "alin")
    (CONJUNCTS_THEN2 (LABEL_TAC "wfam") (LABEL_TAC "idef")))) THEN
  X_GEN_TAC `f:real^2->complex` THEN X_GEN_TAC `g:real^2->complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`W:(real^1->complex)->real^1->complex`; `f:real^2->complex`]
    ARL_KK1) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "f1") (LABEL_TAC "f2"))))] THEN
  MP_TAC(BETA_RULE(ISPEC `\q:real^(1,1)finite_sum.
    (W:(real^1->complex)->real^1->complex) (\u. W (\v.
    (f:real^2->complex)(vector[(drop u + drop v) / &2; (drop u - drop v) / &2]))
    (sndcart q)) (fstcart q)` ARL_GG1)) THEN REWRITE_TAC[FSTCART_PASTECART;
    SNDCART_PASTECART] THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(BETA_RULE(ISPEC `\z:real^(1,1)finite_sum.
    (W:(real^1->complex)->real^1->complex) (\u. W (\v.
    (f:real^2->complex)(vector[(drop u + drop v) / &2; (drop u - drop v) / &2]))
    (lift(drop(fstcart z) - &2 * drop(sndcart z)))) (lift(drop(fstcart z) + &2 *
    drop(sndcart z)))` ARL_SLICES)) THEN REWRITE_TAC[FSTCART_PASTECART;
    SNDCART_PASTECART] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "f3" o
    CONJUNCT1)] THEN
  MP_TAC(ISPECL [`W:(real^1->complex)->real^1->complex`; `g:real^2->complex`]
    ARL_KK1) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "g1") (LABEL_TAC "g2"))))] THEN
  MP_TAC(BETA_RULE(ISPEC `\q:real^(1,1)finite_sum.
    (W:(real^1->complex)->real^1->complex) (\u. W (\v.
    (g:real^2->complex)(vector[(drop u + drop v) / &2; (drop u - drop v) / &2]))
    (sndcart q)) (fstcart q)` ARL_GG1)) THEN REWRITE_TAC[FSTCART_PASTECART;
    SNDCART_PASTECART] THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(BETA_RULE(ISPEC `\z:real^(1,1)finite_sum.
    (W:(real^1->complex)->real^1->complex) (\u. W (\v.
    (g:real^2->complex)(vector[(drop u + drop v) / &2; (drop u - drop v) / &2]))
    (lift(drop(fstcart z) - &2 * drop(sndcart z)))) (lift(drop(fstcart z) + &2 *
    drop(sndcart z)))` ARL_SLICES)) THEN REWRITE_TAC[FSTCART_PASTECART;
    SNDCART_PASTECART] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "g3" o
    CONJUNCT1)] THEN
  X_GEN_TAC `a:complex` THEN X_GEN_TAC `b:complex` THEN REWRITE_TAC[FUN_EQ_THM]
    THEN
  X_GEN_TAC `M:real^2^2` THEN USE_THEN "idef" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `!u:real^1. (W:(real^1->complex)->real^1->complex) (\v. a *
    (f:real^2->complex)(vector[(drop u + drop v) / &2; (drop u - drop v) / &2])
    + b * (g:real^2->complex)(vector[(drop u + drop v) / &2; (drop u - drop v) /
    &2])) =
      (\y. a * W (\v. (f:real^2->complex)(vector[(drop u + drop v) / &2; (drop u
        - drop v) / &2])) y + b * W (\v. (g:real^2->complex)(vector[(drop u +
        drop v) / &2; (drop u - drop v) / &2])) y)` (fun th -> REWRITE_TAC[th])
        THENL
   [X_GEN_TAC `u:real^1` THEN USE_THEN "wlin" (fun th -> MP_TAC(BETA_RULE(ISPECL
      [`\v:real^1. (f:real^2->complex)(vector[(drop u + drop v) / &2; (drop u -
        drop v) / &2])`; `\v:real^1. (g:real^2->complex)(vector[(drop u + drop
        v) / &2; (drop u - drop v) / &2])`; `a:complex`; `b:complex`] th))) THEN
    USE_THEN "f1" (fun th -> REWRITE_TAC[th]) THEN USE_THEN "g1" (fun th ->
      REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `!y2:real^1. (W:(real^1->complex)->real^1->complex) (\u. a * W
    (\v. (f:real^2->complex)(vector[(drop u + drop v) / &2; (drop u - drop v) /
    &2])) y2 + b * W (\v. (g:real^2->complex)(vector[(drop u + drop v) / &2;
    (drop u - drop v) / &2])) y2) =
      (\y. a * W (\u. W (\v. (f:real^2->complex)(vector[(drop u + drop v) / &2;
        (drop u - drop v) / &2])) y2) y + b * W (\u. W (\v.
        (g:real^2->complex)(vector[(drop u + drop v) / &2; (drop u - drop v) /
        &2])) y2) y)` (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `y2:real^1` THEN USE_THEN "wlin" (fun th ->
     MP_TAC(BETA_RULE(ISPECL
      [`\u:real^1. (W:(real^1->complex)->real^1->complex) (\v.
        (f:real^2->complex)(vector[(drop u + drop v) / &2; (drop u - drop v) /
        &2])) y2`; `\u:real^1. (W:(real^1->complex)->real^1->complex) (\v.
        (g:real^2->complex)(vector[(drop u + drop v) / &2; (drop u - drop v) /
        &2])) y2`; `a:complex`; `b:complex`] th))) THEN
    USE_THEN "f2" (fun th -> REWRITE_TAC[th]) THEN USE_THEN "g2" (fun th ->
      REWRITE_TAC[th]);
    ALL_TAC] THEN
  USE_THEN "alin" (fun th -> MP_TAC(BETA_RULE(ISPECL [`\xi.
    (W:(real^1->complex)->real^1->complex) (\u. W (\v.
    (f:real^2->complex)(vector[(drop u + drop v) / &2; (drop u - drop v) / &2]))
    (lift(drop xi - &2 * det(M:real^2^2)))) (lift(drop xi + &2 * det M))`; `\xi.
    (W:(real^1->complex)->real^1->complex) (\u. W (\v.
    (g:real^2->complex)(vector[(drop u + drop v) / &2; (drop u - drop v) / &2]))
    (lift(drop xi - &2 * det(M:real^2^2)))) (lift(drop xi + &2 * det M))`] th)))
    THEN
  ANTS_TAC THENL
   [USE_THEN "f3" (MP_TAC o SPEC `lift(det(M:real^2^2))`) THEN
    USE_THEN "g3" (MP_TAC o SPEC `lift(det(M:real^2^2))`) THEN
      REWRITE_TAC[LIFT_DROP] THEN SMT_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

let ARL_I_SMOOTH = prove
 (`!(W:(real^1->complex)->real^1->complex)
   (abi:(real^1->complex)->real^1->complex)
    (iop:(real^2->complex)->real^2^2->complex)
      (H:real^(2,N)finite_sum->complex).
     (!G:real^(1,(1,N)finite_sum)finite_sum->complex.
        smooth_on (:real^(1,(1,N)finite_sum)finite_sum) G /\ (?k. compact k /\
          !z. ~(z IN k) ==> G z = Cx(&0))
        ==> smooth_on (:real^(1,(1,N)finite_sum)finite_sum) (\q. W (\x.
          G(pastecart x (sndcart q))) (fstcart q)) /\
            (?k. compact k /\ !q. ~(q IN k) ==> W (\x. G(pastecart x (sndcart
              q))) (fstcart q) = Cx(&0))) /\
     (!G:real^(1,(1,N)finite_sum)finite_sum->complex.
        smooth_on (:real^(1,(1,N)finite_sum)finite_sum) G /\ (?k. compact k /\
          !z. ~(z IN k) ==> G z = Cx(&0))
        ==> smooth_on (:real^(1,(1,N)finite_sum)finite_sum) (\q. abi (\xi.
          G(pastecart xi (sndcart q))) (fstcart q))) /\
     (!h M. iop h M = abi (\xi. W (\u. W (\v. h(vector[(drop u + drop v) / &2;
       (drop u - drop v) / &2]))
                                     (lift(drop xi - &2 * det M)))
                               (lift(drop xi + &2 * det M)))
                        (lift(M$1$1 pow 2 + M$1$2 pow 2 + M$2$1 pow 2 + M$2$2
                          pow 2))) /\
     smooth_on (:real^(2,N)finite_sum) H /\ (?k. compact k /\ !z. ~(z IN k) ==>
       H z = Cx(&0))
     ==> smooth_on (:real^(4,N)finite_sum)
           (\q. iop (\a. H(pastecart a (sndcart q)))
                    (ring_mat2 ((fstcart q:real^4)$1) ((fstcart q:real^4)$2)
                      ((fstcart q:real^4)$3)
                               ((fstcart q:real^4)$4)))`,
  INTRO_TAC "!W abi iop H; wf af id hs hc" THEN
  MP_TAC(ISPECL [`W:(real^1->complex)->real^1->complex`;
    `H:real^(2,N)finite_sum->complex`] ARL_KKN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (BETA_RULE(ISPEC
   `\q:real^(1,(1,N)finite_sum)finite_sum.
     (W:(real^1->complex)->real^1->complex)
      (\u. W (\v. (H:real^(2,N)finite_sum->complex)(pastecart (vector[(drop u +
        drop v) / &2; (drop u - drop v) / &2])
                     (sndcart(sndcart q)))) (fstcart(sndcart q))) (fstcart q)`
                       ARL_GGN))) THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP] THEN DISCH_TAC
    THEN
  USE_THEN "af" (MP_TAC o BETA_RULE o ISPEC
   `\z:real^(1,(1,N)finite_sum)finite_sum.
     (W:(real^1->complex)->real^1->complex)
      (\u. W (\v. (H:real^(2,N)finite_sum->complex)(pastecart (vector[(drop u +
        drop v) / &2; (drop u - drop v) / &2])
                     (sndcart(sndcart z))))
             (lift(drop(fstcart z) - &2 * drop(fstcart(sndcart z)))))
      (lift(drop(fstcart z) + &2 * drop(fstcart(sndcart z))))`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP] THEN
  DISCH_THEN(MP_TAC o BETA_RULE o MATCH_MP ARL_SMOOTH_ON_COMPOSE_UNIV o CONJ
    ARL_POLYMAP) THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP] THEN
  USE_THEN "id" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; DET_2]);;

let ARL_DET_SUPPORT = prove
 (`!k0:real^(2,N)finite_sum->bool.
     compact k0 /\ (!z. z IN k0 ==> ~((fstcart z:real^2)$1 * (fstcart
       z:real^2)$2 = &0))
     ==> ?k:real^(4,N)finite_sum->bool.
           compact k /\
           (!q. q IN k
                ==> ~((fstcart q:real^4)$1 * (fstcart q:real^4)$4 - (fstcart
                  q:real^4)$2 * (fstcart q:real^4)$3 =
                      &0)) /\
           (!q b:real^2.
                b$1 * b$2 = (fstcart q:real^4)$1 * (fstcart q:real^4)$4 -
                  (fstcart q:real^4)$2 * (fstcart q:real^4)$3 /\
                (fstcart q:real^4)$1 pow 2 + (fstcart q:real^4)$2 pow 2 +
                  (fstcart q:real^4)$3 pow 2 +
                (fstcart q:real^4)$4 pow 2 <= b$1 pow 2 + b$2 pow 2 /\
                pastecart b (sndcart q) IN k0
                ==> q IN k)`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`IMAGE (\z:real^(2,N)finite_sum. lift((fstcart z:real^2)$1 *
    (fstcart z:real^2)$2)) k0`;
                 `vec 0:real^1`] SEPARATE_POINT_CLOSED) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC COMPACT_IMP_CLOSED THEN MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE
       THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC CONTINUOUS_ON_MUL THEN
        REWRITE_TAC[o_DEF] THEN
      CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_LIFT_COMPONENT_COMPOSE THEN
      SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_FSTCART];
      REWRITE_TAC[IN_IMAGE; GSYM LIFT_NUM; LIFT_EQ] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_IMAGE; DIST_0; NORM_LIFT] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[BOUNDED_POS] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `{q:real^(4,N)finite_sum |
     (\z:real^(4,N)finite_sum. pastecart (lift((fstcart z:real^4)$1 pow 2 +
       (fstcart z:real^4)$2 pow 2 +
                           (fstcart z:real^4)$3 pow 2 + (fstcart z:real^4)$4 pow
                             2))
         (pastecart (lift((fstcart z:real^4)$1 * (fstcart z:real^4)$4 - (fstcart
           z:real^4)$2 * (fstcart z:real^4)$3))
                    (sndcart z:real^N))) q IN
     {x:real^1 | drop x <= B pow 2} PCROSS
     (({y:real^1 | drop y >= d} UNION {y:real^1 | drop y <= --d}) PCROSS
      IMAGE (sndcart:real^(2,N)finite_sum->real^N) k0)}` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[COMPACT_EQ_BOUNDED_CLOSED] THEN CONJ_TAC THENL
     [REWRITE_TAC[BOUNDED_POS; IN_ELIM_THM] THEN BETA_TAC THEN
      REWRITE_TAC[PASTECART_IN_PCROSS; IN_ELIM_THM; LIFT_DROP; IN_IMAGE;
        IN_UNION] THEN
      EXISTS_TAC `&2 * (B:real)` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      X_GEN_TAC `q:real^(4,N)finite_sum` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
        (X_CHOOSE_THEN `z:real^(2,N)finite_sum` (CONJUNCTS_THEN2 ASSUME_TAC
          ASSUME_TAC)))) THEN
      MP_TAC(ISPECL [`fstcart(q:real^(4,N)finite_sum)`;
        `sndcart(q:real^(4,N)finite_sum)`] NORM_PASTECART_LE) THEN
      REWRITE_TAC[PASTECART_FST_SND] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPEC `z:real^(2,N)finite_sum` NORM_SNDCART) THEN
      FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(z:real^(2,N)finite_sum) IN
        k0`)) THEN
      SUBGOAL_THEN `norm(fstcart(q:real^(4,N)finite_sum)) <= B` MP_TAC THENL
       [REWRITE_TAC[NORM_LE_SQUARE; DOT_4] THEN ASM_REAL_ARITH_TAC; ALL_TAC]
         THEN
      REAL_ARITH_TAC;
      MATCH_MP_TAC CONTINUOUS_CLOSED_PREIMAGE_UNIV THEN CONJ_TAC THENL
       [MP_TAC(MATCH_MP ARL_SMOOTH_CONT ARL_POLYMAP) THEN
        SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV];
        REPEAT(MATCH_MP_TAC CLOSED_PCROSS THEN CONJ_TAC) THEN
        ASM_SIMP_TAC[CLOSED_UNION; COMPACT_IMP_CLOSED; COMPACT_LINEAR_IMAGE;
          LINEAR_SNDCART] THEN
        REWRITE_TAC[drop; CLOSED_HALFSPACE_COMPONENT_LE;
          CLOSED_HALFSPACE_COMPONENT_GE] THEN
        MATCH_MP_TAC CLOSED_UNION THEN
        REWRITE_TAC[CLOSED_HALFSPACE_COMPONENT_LE;
          CLOSED_HALFSPACE_COMPONENT_GE]]];
    REWRITE_TAC[IN_ELIM_THM] THEN BETA_TAC THEN
    REWRITE_TAC[PASTECART_IN_PCROSS; IN_ELIM_THM; LIFT_DROP; IN_UNION] THEN
    REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`q:real^(4,N)finite_sum`; `b:real^2`] THEN STRIP_TAC
      THEN
    REWRITE_TAC[IN_ELIM_THM] THEN BETA_TAC THEN
    REWRITE_TAC[PASTECART_IN_PCROSS; IN_ELIM_THM; LIFT_DROP; IN_UNION; IN_IMAGE]
      THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o C MATCH_MP
      (ASSUME `pastecart (b:real^2) (sndcart(q:real^(4,N)finite_sum)) IN k0`)))
        THEN
    REWRITE_TAC[FSTCART_PASTECART] THEN REPEAT DISCH_TAC THEN
    MP_TAC(ISPEC `pastecart (b:real^2) (sndcart(q:real^(4,N)finite_sum))`
      NORM_FSTCART) THEN
    REWRITE_TAC[FSTCART_PASTECART] THEN DISCH_TAC THEN
    SUBGOAL_THEN `norm(b:real^2) pow 2 <= B pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[NORM_POS_LE] THEN
       ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[NORM_POW_2; DOT_2] THEN DISCH_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
      EXISTS_TAC `pastecart (b:real^2) (sndcart(q:real^(4,N)finite_sum))` THEN
      ASM_REWRITE_TAC[SNDCART_PASTECART]]]);;

let ARL_I_SUPPORT = prove
 (`!(W:(real^1->complex)->real^1->complex)
   (abi:(real^1->complex)->real^1->complex)
    (iop:(real^2->complex)->real^2^2->complex)
    (H:real^(2,N)finite_sum->complex).
     (!f. smooth_on (:real^1) f /\ (?k. compact k /\ !x. ~(x IN k) ==> f x =
       Cx(&0)) /\
          (!x. f(--x) = f x) ==> !x. W f (lift(x pow 2)) = f(lift x)) /\
     (!H:real^(1,1)finite_sum->complex. smooth_on (:real^(1,1)finite_sum) H /\
          (?k. compact k /\ !z. ~(z IN k) ==> H z = Cx(&0))
          ==> smooth_on (:real^(1,1)finite_sum) (\q. W (\x. H(pastecart x
            (sndcart q))) (fstcart q)) /\
              (?k. compact k /\ !q. ~(q IN k) ==> W (\x. H(pastecart x (sndcart
                q))) (fstcart q) = Cx(&0))) /\
     (!G:real^(1,1)finite_sum->complex.
        smooth_on (:real^(1,1)finite_sum) G /\ (?k. compact k /\ !z. ~(z IN k)
          ==> G z = Cx(&0))
        ==> smooth_on (:real^(1,1)finite_sum) (\q. abi (\xi. G(pastecart xi
          (sndcart q))) (fstcart q)) /\
            (!R. (!p xi. R <= drop xi ==> G(pastecart xi p) = Cx(&0))
                 ==> !p xi. R <= drop xi ==> abi (\xi'. G(pastecart xi' p)) xi =
                   Cx(&0)) /\
            (!eta0 p. (\xi. abi (\xi'. G(pastecart xi' p)) xi / Cx(sqrt(drop xi
              - drop eta0)))
                        absolutely_integrable_on {xi | drop eta0 < drop xi} /\
                      integral {xi | drop eta0 < drop xi}
                        (\xi. abi (\xi'. G(pastecart xi' p)) xi / Cx(sqrt(drop
                          xi - drop eta0))) =
                      G(pastecart eta0 p))) /\
     (!h M. iop h M = abi (\xi. W (\u. W (\v. h(vector[(drop u + drop v) / &2;
       (drop u - drop v) / &2]))
                                     (lift(drop xi - &2 * det M)))
                               (lift(drop xi + &2 * det M)))
                        (lift(M$1$1 pow 2 + M$1$2 pow 2 + M$2$1 pow 2 + M$2$2
                          pow 2))) /\
     smooth_on (:real^(2,N)finite_sum) H /\
     (?k. compact k /\ (!z. z IN k ==> ~((fstcart z:real^2)$1 * (fstcart
       z:real^2)$2 = &0)) /\
          (!z. ~(z IN k) ==> H z = Cx(&0))) /\
     (!a1 a2 p. H(pastecart (vector[a2;a1]) p) = H(pastecart (vector[a1;a2]) p))
       /\
     (!a1 a2 p. H(pastecart (vector[--a1;--a2]) p) = H(pastecart (vector[a1;a2])
       p))
     ==> ?k:real^(4,N)finite_sum->bool.
           compact k /\
           (!q. q IN k
                ==> ~((fstcart q:real^4)$1 * (fstcart q:real^4)$4 - (fstcart
                  q:real^4)$2 * (fstcart q:real^4)$3 =
                      &0)) /\
           (!q. ~(q IN k)
                ==> iop (\a. H(pastecart a (sndcart q)))
                        (ring_mat2 ((fstcart q:real^4)$1) ((fstcart q:real^4)$2)
                          ((fstcart q:real^4)$3)
                                   ((fstcart q:real^4)$4)) = Cx(&0))`,
  INTRO_TAC "!W abi iop H; we wf af id hs hk hsw hev" THEN
  REMOVE_THEN "hk" (X_CHOOSE_THEN `k0:real^(2,N)finite_sum->bool`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `H:real^(2,N)finite_sum->complex` ARL_SLICES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `k0:real^(2,N)finite_sum->bool` THEN
     ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k0:real^(2,N)finite_sum->bool` ARL_DET_SUPPORT) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `k:real^(4,N)finite_sum->bool` THEN
    STRIP_TAC THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `q:real^(4,N)finite_sum` THEN DISCH_TAC THEN
  MATCH_MP_TAC ARL_I_LOCAL THEN
  MAP_EVERY EXISTS_TAC [`W:(real^1->complex)->real^1->complex`;
    `abi:(real^1->complex)->real^1->complex`] THEN
  ASM_REWRITE_TAC[DET_2; RING_MAT2_COMPONENT] THEN
  X_GEN_TAC `b:real^2` THEN STRIP_TAC THEN
  ASM_CASES_TAC `pastecart (b:real^2) (sndcart(q:real^(4,N)finite_sum)) IN k0`
    THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`q:real^(4,N)finite_sum`; `b:real^2`]) THEN
     ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[]]);;

let EXISTS_LINEAR_ENTRYSLICE_ARCHWEIGHTCHAR_ZERO_SPLITTRANSFORM_EQ =
  prove
 (`?iop:(real^2->complex)->real^2^2->complex.
  (!f g. smooth_on (:real^2) f /\ (?k. compact k /\ !x. ~(x IN k) ==> f x =
    Cx(&0)) /\
         smooth_on (:real^2) g /\ (?k. compact k /\ !x. ~(x IN k) ==> g x =
           Cx(&0))
         ==> !a b. iop (\x. a * f x + b * g x) = (\M. a * iop f M + b * iop g
           M)) /\
  (!H:real^(2,N)finite_sum->complex.
     smooth_on (:real^(2,N)finite_sum) H /\
     (?k. compact k /\ (!z. z IN k ==> ~(fstcart z$1 * fstcart z$2 = &0)) /\
          (!z. ~(z IN k) ==> H z = Cx(&0))) /\
     (!a1 a2 p. H(pastecart (vector[a2;a1]) p) = H(pastecart (vector[a1;a2]) p))
       /\
     (!a1 a2 p. H(pastecart (vector[--a1;--a2]) p) = H(pastecart (vector[a1;a2])
       p))
     ==> smooth_on (:real^(4,N)finite_sum)
           (\q. iop (\a. H(pastecart a (sndcart q)))
                    (ring_mat2 (fstcart q$1) (fstcart q$2) (fstcart q$3)
                      (fstcart q$4))) /\
         (?k:real^(4,N)finite_sum->bool. compact k /\
              (!q:real^(4,N)finite_sum. q IN k ==> ~(fstcart q$1 * fstcart q$4 -
                fstcart q$2 * fstcart q$3 = &0)) /\
              (!q:real^(4,N)finite_sum. ~(q IN k)
                   ==> iop (\a. H(pastecart a (sndcart q)))
                         (ring_mat2 (fstcart q$1) (fstcart q$2) (fstcart q$3)
                           (fstcart q$4)) = Cx(&0))) /\
         (!p. so2_bi_weight 0 (\M. iop (\a. H(pastecart a p)) M)) /\
         (!p a1 a2. ~(a1 * a2 = &0)
                    ==> split_transform (\M. iop (\a. H(pastecart a p)) M) a1 a2
                      =
                        H(pastecart (vector[a1;a2]) p)))`,
  MP_TAC(INST_TYPE [`:(1,N)finite_sum`,`:N`]
    EXISTS_ABELINVERSE_LINEAR_CONTDIFF_EQ_ZERO_OF_LE_INTEGRAL_DIV_SQRT_SUB_EQ)
    THEN
  DISCH_THEN(X_CHOOSE_THEN `abi:(real^1->complex)->real^1->complex`
    (CONJUNCTS_THEN2 (LABEL_TAC "al") (LABEL_TAC "af"))) THEN
  MP_TAC(INST_TYPE [`:(1,N)finite_sum`,`:N`]
    EXISTS_LINEAR_SMOOTH_COMPACT_APPLY_SQ_EVEN_ODD) THEN
  DISCH_THEN(X_CHOOSE_THEN `W:(real^1->complex)->real^1->complex`
    (CONJUNCTS_THEN2 (LABEL_TAC "wl") (CONJUNCTS_THEN2 (LABEL_TAC "w1")
      (LABEL_TAC "wf")))) THEN
  USE_THEN "wf" (LABEL_TAC "wf1" o MATCH_MP ARL_WFAM_RESTRICT) THEN
  USE_THEN "af" (LABEL_TAC "af1" o MATCH_MP ARL_AFAM_RESTRICT) THEN
  SUBGOAL_THEN `!f. smooth_on (:real^1) f /\ (?k. compact k /\ !x. ~(x IN k) ==>
    f x = Cx(&0)) /\
                    (!x. f(--x) = f x) ==> !x.
                      (W:(real^1->complex)->real^1->complex) f (lift(x pow 2)) =
                      f(lift x)`
    (LABEL_TAC "we") THENL
   [USE_THEN "w1" (fun w1 -> GEN_TAC THEN DISCH_THEN(fun h ->
      ACCEPT_TAC(MP (CONJUNCT1(CONJUNCT2(CONJUNCT2(MATCH_MP w1 (CONJ (CONJUNCT1
        h) (CONJUNCT1(CONJUNCT2 h)))))))
                    (CONJUNCT2(CONJUNCT2 h)))));
    ALL_TAC] THEN
  SUBGOAL_THEN `?iop:(real^2->complex)->real^2^2->complex. !h M. iop h M =
                        (abi:(real^1->complex)->real^1->complex) (\xi.
                          (W:(real^1->complex)->real^1->complex) (\u. W (\v.
                          h(vector[(drop u + drop v) / &2; (drop u - drop v) /
                          &2]))
                                     (lift(drop xi - &2 * det M)))
                               (lift(drop xi + &2 * det M)))
                        (lift(M$1$1 pow 2 + M$1$2 pow 2 + M$2$1 pow 2 + M$2$2
                          pow 2))`
    (X_CHOOSE_THEN `iop:(real^2->complex)->real^2^2->complex` (LABEL_TAC "id"))
      THENL
   [EXISTS_TAC `\(h:real^2->complex) (M:real^2^2).
     (abi:(real^1->complex)->real^1->complex) (\xi.
     (W:(real^1->complex)->real^1->complex) (\u. W (\v. h(vector[(drop u + drop
     v) / &2; (drop u - drop v) / &2]))
                                     (lift(drop xi - &2 * det M)))
                               (lift(drop xi + &2 * det M)))
                        (lift(M$1$1 pow 2 + M$1$2 pow 2 + M$2$1 pow 2 + M$2$2
                          pow 2))` THEN REPEAT GEN_TAC THEN BETA_TAC THEN
                          REFL_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `iop:(real^2->complex)->real^2^2->complex` THEN CONJ_TAC THENL
   [MATCH_MP_TAC ARL_I_LINEAR THEN
    MAP_EVERY EXISTS_TAC [`W:(real^1->complex)->real^1->complex`;
      `abi:(real^1->complex)->real^1->complex`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `H:real^(2,N)finite_sum->complex` THEN INTRO_TAC "hs hk hsw hev"
    THEN
  SUBGOAL_THEN `?k. compact k /\ !z. ~(z IN k) ==>
    (H:real^(2,N)finite_sum->complex) z = Cx(&0)` (LABEL_TAC "hc")
  THENL [USE_THEN "hk" MP_TAC THEN MATCH_MP_TAC MONO_EXISTS THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `H:real^(2,N)finite_sum->complex` ARL_SLICES) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "sl" o CONJUNCT1) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ARL_I_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`W:(real^1->complex)->real^1->complex`;
      `abi:(real^1->complex)->real^1->complex`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "af" (fun af -> GEN_TAC THEN DISCH_THEN(fun h ->
        ACCEPT_TAC(CONJUNCT1(MATCH_MP af h))));
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    MATCH_MP_TAC ARL_I_SUPPORT THEN
    MAP_EVERY EXISTS_TAC [`W:(real^1->complex)->real^1->complex`;
      `abi:(real^1->complex)->real^1->complex`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "id" (fun id -> REWRITE_TAC[ETA_AX; MATCH_MP ARL_I_SO2 id]);
    MAP_EVERY X_GEN_TAC [`p:real^N`; `a1:real`; `a2:real`] THEN
      REWRITE_TAC[ETA_AX] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`W:(real^1->complex)->real^1->complex`;
      `abi:(real^1->complex)->real^1->complex`;
                   `iop:(real^2->complex)->real^2^2->complex`; `\a:real^2.
                     (H:real^(2,N)finite_sum->complex)(pastecart a p)`]
                  ARL_I_SPLIT) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [USE_THEN "sl" (MP_TAC o SPEC `p:real^N`) THEN STRIP_TAC THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_REWRITE_TAC[];
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

let EXISTS_LINEAR_ENTRYSLICE_ARCHWEIGHTCHAR_ONE_SPLITTRANSFORM_EQ =
  let ARL_W1_SO2 = prove
 (`!w:real^2^2->complex.
     (!M:real^2^2. w M = Cx(M$1$1 + M$2$2) + ii * Cx(M$1$2 - M$2$1))
     ==> !s t (g:real^2^2).
           w(ring_mat2 (cos s) (sin s) (--(sin s)) (cos s) ** g **
             ring_mat2 (cos t) (sin t) (--(sin t)) (cos t)) =
           cexp(ii * Cx(&1 * (s + t))) * w g`,
  GEN_TAC THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REPEAT GEN_TAC THEN
  SIMP_TAC[matrix_mul; LAMBDA_BETA; DIMINDEX_2; ARITH; SUM_2;
           RING_MAT2_COMPONENT] THEN
  REWRITE_TAC[CEXP_EULER; GSYM CX_COS; GSYM CX_SIN; REAL_MUL_LID;
              COS_ADD; SIN_ADD] THEN
  REWRITE_TAC[COMPLEX_EQ; complex_mul; RE; IM; RE_ADD; IM_ADD; RE_CX; IM_CX;
              RE_II; IM_II] THEN
  CONJ_TAC THEN CONV_TAC REAL_RING) in
  let ARL_SPLIT_WEIGHT = prove
 (`!(ff:real^2^2->complex) m a1 a2.
     so2_bi_weight m ff /\ ~(a1 * a2 = &0)
     ==> split_transform ff a1 a2 =
         integral (:real^1) (\u:real^1. ff(ring_mat2 a1 (drop u) (&0) a2))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[so2_bi_weight] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[split_transform] THEN
  SUBGOAL_THEN
   `!th:real^1 u:real^1.
      (ff:real^2^2->complex)
       (ring_mat2 (cos(drop th)) (sin(drop th)) (--(sin(drop th)))
          (cos(drop th)) ** ring_mat2 a1 (drop u) (&0) a2 **
        ring_mat2 (cos(drop th)) (--(sin(drop th))) (sin(drop th))
          (cos(drop th))) =
      ff(ring_mat2 a1 (drop u) (&0) a2)`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT GEN_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`drop th`; `--(drop th)`; `ring_mat2 a1 (drop u) (&0) a2:real^2^2`]) THEN
    REWRITE_TAC[COS_NEG; SIN_NEG; REAL_NEG_NEG; REAL_ADD_RINV;
                REAL_MUL_RZERO; COMPLEX_MUL_RZERO; CEXP_0; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  REWRITE_TAC[INTEGRAL_CONST] THEN
  SIMP_TAC[CONTENT_1; LIFT_DROP; REAL_LE_MUL; PI_POS_LE; REAL_POS] THEN
  REWRITE_TAC[COMPLEX_CMUL; COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
  SUBGOAL_THEN `&1 / (&2 * pi) * (&2 * pi - &0) = &1`
   (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LID]) THEN
  MP_TAC PI_POS THEN CONV_TAC REAL_FIELD) in
  let ARL_ODD_INTEGRAL = prove
 (`!f:real^1->complex.
     f integrable_on (:real^1) /\ (!u. f(--u) = --f u)
     ==> integral (:real^1) f = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^1->complex`; `(:real^1)`] INTEGRAL_REFLECT_GEN) THEN
  SUBGOAL_THEN `IMAGE (--) (:real^1) = (:real^1)` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN MESON_TAC[VECTOR_NEG_NEG];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_NEG] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN VECTOR_ARITH_TAC) in
  let ARL_SLICE_INTEGRABLE = prove
 (`!(G:real^(4,N)finite_sum->complex) (c:real^1->complex) a1 a2 (p:real^N).
     G continuous_on (:real^(4,N)finite_sum) /\
     (?k. compact k /\ !q. ~(q IN k) ==> G q = Cx(&0)) /\
     c continuous_on (:real^1)
     ==> (\u:real^1. c u * G(pastecart (vector[a1; drop u; &0; a2]) p))
         integrable_on (:real^1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `k:real^(4,N)finite_sum->bool`
     STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[bounded] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
  SUBGOAL_THEN
   `(\u:real^1. pastecart (vector[a1; drop u; &0; a2]:real^4) (p:real^N))
    continuous_on (:real^1)` ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN REWRITE_TAC[CONTINUOUS_ON_CONST]
     THEN
    ONCE_REWRITE_TAC[CONTINUOUS_ON_COMPONENTWISE_LIFT] THEN
    REWRITE_TAC[DIMINDEX_4; FORALL_4; VECTOR_4; LIFT_DROP] THEN
    REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRABLE_ON_SUPERSET THEN
  EXISTS_TAC `interval[--lift B,lift B]` THEN
  REWRITE_TAC[SUBSET_UNIV] THEN CONJ_TAC THENL
   [X_GEN_TAC `u:real^1` THEN REWRITE_TAC[IN_INTERVAL_1; DROP_NEG; LIFT_DROP]
     THEN
    DISCH_TAC THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
    MATCH_MP_TAC(COMPLEX_RING `z = Cx(&0) ==> w * z = Cx(&0)`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `pastecart (vector[a1; drop u; &0; a2]:real^4) (p:real^N)`) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `abs(drop u) <= x /\ ~(abs(drop u) <= B) ==> ~(x <=
      B)`) THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `norm(vector[a1; drop u; &0; a2]:real^4)` THEN
    REWRITE_TAC[NORM_LE_PASTECART] THEN
    MP_TAC(ISPECL [`vector[a1; drop u; &0; a2]:real^4`; `2`] COMPONENT_LE_NORM)
      THEN
    REWRITE_TAC[DIMINDEX_4; VECTOR_4] THEN ARITH_TAC;
    MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
    REWRITE_TAC[SUBSET_UNIV] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]]) in
  let ARL_HP_POLYMAP = prove
 (`smooth_on (:real^(2,N)finite_sum)
     (\z. pastecart (lift(((fstcart z:real^2)$1 + (fstcart z:real^2)$2) pow 2))
            (pastecart (lift((fstcart z:real^2)$1 - (fstcart z:real^2)$2))
                       (sndcart z:real^N)))`,
  SUBGOAL_THEN `!i. smooth_on (:real^(2,N)finite_sum)
                      (\z. lift((fstcart z:real^2)$i))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC ARL_SMOOTH_LINEAR THEN
    REWRITE_TAC[OPEN_UNIV; linear; FSTCART_ADD; FSTCART_CMUL;
                VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; LIFT_ADD;
                  LIFT_CMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_on (:real^(2,N)finite_sum)
      (\z. lift(((fstcart z:real^2)$1 + (fstcart z:real^2)$2) pow 2)) /\
    smooth_on (:real^(2,N)finite_sum)
      (\z. lift((fstcart z:real^2)$1 - (fstcart z:real^2)$2))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[REAL_POW_2] THEN MATCH_MP_TAC SMOOTH_ON_MUL THEN
      REWRITE_TAC[OPEN_UNIV; LIFT_ADD] THEN REPEAT CONJ_TAC THEN
      MATCH_MP_TAC SMOOTH_ON_ADD THEN ASM_REWRITE_TAC[OPEN_UNIV];
      REWRITE_TAC[LIFT_SUB; VECTOR_ARITH `x - y:real^1 = x + --(&1) % y`] THEN
      MATCH_MP_TAC SMOOTH_ON_ADD THEN
      ASM_SIMP_TAC[OPEN_UNIV; SMOOTH_ON_CMUL_UNIV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z:real^(2,N)finite_sum.
       pastecart (lift(((fstcart z:real^2)$1 + (fstcart z:real^2)$2) pow 2))
        (pastecart (lift((fstcart z:real^2)$1 - (fstcart z:real^2)$2))
                   (sndcart z:real^N))) =
    (\z. (\v:real^1. pastecart v (vec 0:real^(1,N)finite_sum))
           (lift(((fstcart z:real^2)$1 + (fstcart z:real^2)$2) pow 2)) +
         ((\w:real^1. pastecart (vec 0:real^1) (pastecart w (vec 0:real^N)))
           (lift((fstcart z:real^2)$1 - (fstcart z:real^2)$2)) +
          (\y:real^(2,N)finite_sum. pastecart (vec 0:real^1)
                 (pastecart (vec 0:real^1) (sndcart y))) z))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; PASTECART_ADD; VECTOR_ADD_LID; VECTOR_ADD_RID];
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC SMOOTH_ON_ADD THEN
         CONJ_TAC THENL [MATCH_ACCEPT_TAC OPEN_UNIV; CONJ_TAC]) THENL
   [MATCH_MP_TAC SMOOTH_ON_LINEAR_COMPOSE_LEFT_UNIV THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[linear; PASTECART_ADD; GSYM PASTECART_CMUL; VECTOR_ADD_RID;
                VECTOR_MUL_RZERO];
    MATCH_MP_TAC SMOOTH_ON_LINEAR_COMPOSE_LEFT_UNIV THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[linear; PASTECART_ADD; GSYM PASTECART_CMUL; VECTOR_ADD_RID;
                VECTOR_ADD_LID; VECTOR_MUL_RZERO];
    REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC ARL_SMOOTH_LINEAR THEN
    REWRITE_TAC[OPEN_UNIV; linear; PASTECART_ADD; GSYM PASTECART_CMUL;
                VECTOR_ADD_RID; VECTOR_ADD_LID; VECTOR_MUL_RZERO; SNDCART_ADD;
                SNDCART_CMUL]]) in
  let ARL_HP_SMOOTH = prove
 (`!(W:(real^1->complex)->real^1->complex) (H:real^(2,N)finite_sum->complex).
     (!G:real^(1,(1,N)finite_sum)finite_sum->complex.
        smooth_on (:real^(1,(1,N)finite_sum)finite_sum) G /\
        (?k. compact k /\ !z. ~(z IN k) ==> G z = Cx(&0))
        ==> smooth_on (:real^(1,(1,N)finite_sum)finite_sum)
              (\q. W (\x. G(pastecart x (sndcart q))) (fstcart q)) /\
            (?k. compact k /\
                 !q. ~(q IN k)
                     ==> W (\x. G(pastecart x (sndcart q))) (fstcart q) =
                         Cx(&0))) /\
     smooth_on (:real^(2,N)finite_sum) H /\
     (?k. compact k /\ !z. ~(z IN k) ==> H z = Cx(&0))
     ==> smooth_on (:real^(2,N)finite_sum)
           (\z. W (\u. H(pastecart
                   (vector[(drop u + ((fstcart z:real^2)$1 - (fstcart
                     z:real^2)$2)) / &2;
                           (drop u - ((fstcart z:real^2)$1 - (fstcart
                             z:real^2)$2)) / &2])
                   (sndcart z)))
                  (lift(((fstcart z:real^2)$1 + (fstcart z:real^2)$2) pow 2)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `G = \y:real^(1,(1,N)finite_sum)finite_sum.
          (H:real^(2,N)finite_sum->complex)
          (pastecart (vector[(drop(fstcart y) + drop(fstcart(sndcart y))) / &2;
                             (drop(fstcart y) - drop(fstcart(sndcart y))) / &2])
                     (sndcart(sndcart y)))` THEN
  SUBGOAL_THEN
   `smooth_on (:real^(1,(1,N)finite_sum)finite_sum) G /\
    (?k. compact k /\ !z. ~(z IN k) ==> G z = Cx(&0))`
  ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN
    MP_TAC(ISPECL
     [`H:real^(2,N)finite_sum->complex`;
      `\y:real^(1,(1,N)finite_sum)finite_sum.
         pastecart (vector[(drop(fstcart y) + drop(fstcart(sndcart y))) / &2;
                           (drop(fstcart y) - drop(fstcart(sndcart y))) /
                             &2]:real^2)
                   (sndcart(sndcart y):real^N)`;
      `\z:real^(2,N)finite_sum.
         pastecart (lift((fstcart z:real^2)$1 + (fstcart z:real^2)$2))
          (pastecart (lift((fstcart z:real^2)$1 - (fstcart z:real^2)$2))
                     (sndcart z:real^N))`] ARL_LINCOMP) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[linear] THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
      REWRITE_TAC[PASTECART_ADD; GSYM PASTECART_CMUL; PASTECART_INJ] THEN
      REWRITE_TAC[FSTCART_ADD; SNDCART_ADD; FSTCART_CMUL; SNDCART_CMUL;
                  DROP_ADD; DROP_CMUL] THEN
      REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
                  VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
      REAL_ARITH_TAC;
      REWRITE_TAC[linear] THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
      REWRITE_TAC[PASTECART_ADD; GSYM PASTECART_CMUL; PASTECART_INJ] THEN
      REWRITE_TAC[FSTCART_ADD; SNDCART_ADD; FSTCART_CMUL; SNDCART_CMUL;
                  VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
      REWRITE_TAC[GSYM LIFT_ADD; GSYM LIFT_CMUL; LIFT_EQ] THEN
      REAL_ARITH_TAC;
      GEN_TAC THEN REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_2]
        THEN
      REWRITE_TAC[REAL_ARITH `(a + b) / &2 + (a - b) / &2 = a`;
                  REAL_ARITH `(a + b) / &2 - (a - b) / &2 = b`;
                  LIFT_DROP; PASTECART_FST_SND]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `G:real^(1,(1,N)finite_sum)finite_sum->complex`)
    THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  SUBGOAL_THEN
   `(\z:real^(2,N)finite_sum. (W:(real^1->complex)->real^1->complex)
       (\u. (H:real^(2,N)finite_sum->complex) (pastecart
             (vector[(drop u + ((fstcart z:real^2)$1 - (fstcart z:real^2)$2)) /
               &2;
                     (drop u - ((fstcart z:real^2)$1 - (fstcart z:real^2)$2)) /
                       &2])
             (sndcart z)))
       (lift(((fstcart z:real^2)$1 + (fstcart z:real^2)$2) pow 2))) =
    (\z. (\q. W (\x. G(pastecart x (sndcart q))) (fstcart q))
         ((\z. pastecart (lift(((fstcart z:real^2)$1 + (fstcart z:real^2)$2) pow
           2))
            (pastecart (lift((fstcart z:real^2)$1 - (fstcart z:real^2)$2))
                       (sndcart z:real^N))) z))`
  SUBST1_TAC THENL
   [EXPAND_TAC "G" THEN
    REWRITE_TAC[FUN_EQ_THM; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP];
    ALL_TAC] THEN
  MATCH_MP_TAC ARL_SMOOTH_ON_COMPOSE_UNIV THEN
  ASM_REWRITE_TAC[ARL_HP_POLYMAP]) in
  let ARL_HP_G = prove
 (`!H:real^(2,N)finite_sum->complex.
     smooth_on (:real^(2,N)finite_sum) H /\
     (?k. compact k /\ !z. ~(z IN k) ==> H z = Cx(&0))
     ==> smooth_on (:real^(1,(1,N)finite_sum)finite_sum)
           (\y. (H:real^(2,N)finite_sum->complex)
          (pastecart (vector[(drop(fstcart y) + drop(fstcart(sndcart y))) / &2;
                             (drop(fstcart y) - drop(fstcart(sndcart y))) / &2])
                     (sndcart(sndcart y)))) /\
         (?k. compact k /\
              !y:real^(1,(1,N)finite_sum)finite_sum. ~(y IN k) ==>
                (H:real^(2,N)finite_sum->complex)
          (pastecart (vector[(drop(fstcart y) + drop(fstcart(sndcart y))) / &2;
                             (drop(fstcart y) - drop(fstcart(sndcart y))) / &2])
                     (sndcart(sndcart y))) = Cx(&0))`,
  GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
   [`H:real^(2,N)finite_sum->complex`;
    `\y:real^(1,(1,N)finite_sum)finite_sum.
       pastecart (vector[(drop(fstcart y) + drop(fstcart(sndcart y))) / &2;
                         (drop(fstcart y) - drop(fstcart(sndcart y))) /
                           &2]:real^2)
                 (sndcart(sndcart y):real^N)`;
    `\z:real^(2,N)finite_sum.
       pastecart (lift((fstcart z:real^2)$1 + (fstcart z:real^2)$2))
        (pastecart (lift((fstcart z:real^2)$1 - (fstcart z:real^2)$2))
                   (sndcart z:real^N))`] ARL_LINCOMP) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[linear] THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[PASTECART_ADD; GSYM PASTECART_CMUL; PASTECART_INJ] THEN
    REWRITE_TAC[FSTCART_ADD; SNDCART_ADD; FSTCART_CMUL; SNDCART_CMUL;
                DROP_ADD; DROP_CMUL] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
                VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[linear] THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[PASTECART_ADD; GSYM PASTECART_CMUL; PASTECART_INJ] THEN
    REWRITE_TAC[FSTCART_ADD; SNDCART_ADD; FSTCART_CMUL; SNDCART_CMUL;
                VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
    REWRITE_TAC[GSYM LIFT_ADD; GSYM LIFT_CMUL; LIFT_EQ] THEN
    REAL_ARITH_TAC;
    GEN_TAC THEN REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_2]
      THEN
    REWRITE_TAC[REAL_ARITH `(a + b) / &2 + (a - b) / &2 = a`;
                REAL_ARITH `(a + b) / &2 - (a - b) / &2 = b`;
                LIFT_DROP; PASTECART_FST_SND]]) in
  let ARL_HP_ODD = prove
 (`!(W:(real^1->complex)->real^1->complex) (H:real^(2,N)finite_sum->complex).
     (!f. smooth_on (:real^1) f /\
          (?k. compact k /\ !x. ~(x IN k) ==> f x = Cx(&0)) /\
          (!x. f(--x) = --(f x))
          ==> !x. Cx x * W f (lift(x pow 2)) = f(lift x)) /\
     smooth_on (:real^(2,N)finite_sum) H /\
     (?k. compact k /\ !z. ~(z IN k) ==> H z = Cx(&0)) /\
     (!a1 a2 p. H(pastecart (vector[a2;a1]) p) = H(pastecart (vector[a1;a2]) p))
       /\
     (!a1 a2 p. H(pastecart (vector[--a1;--a2]) p) =
                --H(pastecart (vector[a1;a2]) p))
     ==> !a1 a2 (p:real^N).
           H(pastecart (vector[a1;a2]) p) =
           Cx(a1 + a2) *
           W (\u. H(pastecart (vector[(drop u + (a1 - a2)) / &2;
                                      (drop u - (a1 - a2)) / &2]) p))
             (lift((a1 + a2) pow 2))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "wo") (CONJUNCTS_THEN2 (LABEL_TAC "hs")
   (CONJUNCTS_THEN2 (LABEL_TAC "hk") (CONJUNCTS_THEN2 (LABEL_TAC "sw")
     (LABEL_TAC "od"))))) THEN
  REPEAT GEN_TAC THEN
  REMOVE_THEN "wo" (MP_TAC o SPEC
   `\u:real^1. (H:real^(2,N)finite_sum->complex)
      (pastecart (vector[(drop u + (a1 - a2)) / &2;
                         (drop u - (a1 - a2)) / &2]) (p:real^N))`) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPEC `H:real^(2,N)finite_sum->complex` ARL_HP_G) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP ARL_SLICES) THEN
    DISCH_THEN(MP_TAC o SPEC `pastecart (lift(a1 - a2)) (p:real^N)` o CONJUNCT1)
      THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `u:real^1` THEN REWRITE_TAC[DROP_NEG] THEN
    SUBGOAL_THEN
     `vector[(--drop u + (a1 - a2)) / &2; (--drop u - (a1 - a2)) / &2]:real^2 =
      vector[--((drop u - (a1 - a2)) / &2); --((drop u + (a1 - a2)) / &2)]`
    SUBST1_TAC THENL
     [AP_TERM_TAC THEN REWRITE_TAC[CONS_11] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "od" (fun th -> REWRITE_TAC[th]) THEN AP_TERM_TAC THEN
    USE_THEN "sw" (ACCEPT_TAC o SPECL
     [`(drop u + (a1 - a2)) / &2`; `(drop u - (a1 - a2)) / &2`; `p:real^N`]);
    DISCH_THEN(MP_TAC o SPEC `a1 + a2:real`) THEN REWRITE_TAC[LIFT_DROP] THEN
    REWRITE_TAC[REAL_ARITH `((a1 + a2) + (a1 - a2)) / &2 = a1`;
                REAL_ARITH `((a1 + a2) - (a1 - a2)) / &2 = a2`] THEN
    MESON_TAC[]]) in
  let ARL_HP_SYM = prove
 (`!(W:(real^1->complex)->real^1->complex) (H:real^(2,N)finite_sum->complex).
     (!a1 a2 p. H(pastecart (vector[a2;a1]) p) = H(pastecart (vector[a1;a2]) p))
     ==> !a1 a2 (p:real^N).
           W (\u. H(pastecart (vector[(drop u + (a2 - a1)) / &2;
                                      (drop u - (a2 - a1)) / &2]) p))
             (lift((a2 + a1) pow 2)) =
           W (\u. H(pastecart (vector[(drop u + (a1 - a2)) / &2;
                                      (drop u - (a1 - a2)) / &2]) p))
             (lift((a1 + a2) pow 2)) /\
           W (\u. H(pastecart (vector[(drop u + (--a1 - --a2)) / &2;
                                      (drop u - (--a1 - --a2)) / &2]) p))
             (lift((--a1 + --a2) pow 2)) =
           W (\u. H(pastecart (vector[(drop u + (a1 - a2)) / &2;
                                      (drop u - (a1 - a2)) / &2]) p))
             (lift((a1 + a2) pow 2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  CONJ_TAC THEN BINOP_TAC THEN
  TRY(AP_TERM_TAC THEN CONV_TAC REAL_RING THEN NO_TAC) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `u:real^1` THENL
   [SUBGOAL_THEN
     `vector[(drop u + (a2 - a1)) / &2; (drop u - (a2 - a1)) / &2]:real^2 =
      vector[(drop u - (a1 - a2)) / &2; (drop u + (a1 - a2)) / &2]`
    SUBST1_TAC;
    SUBGOAL_THEN
     `vector[(drop u + (--a1 - --a2)) / &2;
             (drop u - (--a1 - --a2)) / &2]:real^2 =
      vector[(drop u - (a1 - a2)) / &2; (drop u + (a1 - a2)) / &2]`
    SUBST1_TAC] THEN
  TRY(AP_TERM_TAC THEN REWRITE_TAC[CONS_11] THEN REAL_ARITH_TAC THEN NO_TAC)
    THEN
  FIRST_ASSUM(ACCEPT_TAC o SPECL
   [`(drop u + (a1 - a2)) / &2`; `(drop u - (a1 - a2)) / &2`; `p:real^N`])) in
  let ARL_ZERO_OFF_LINE = prove
 (`!(g:real^(2,N)finite_sum->complex) k.
     compact k /\ g continuous_on (:real^(2,N)finite_sum) /\
     (!z. ~(z IN k) /\ ~((fstcart z:real^2)$1 + (fstcart z:real^2)$2 = &0)
          ==> g z = Cx(&0))
     ==> !z. ~(z IN k) ==> g z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`g:real^(2,N)finite_sum->complex`;
                 `{z:real^(2,N)finite_sum | ~(z IN k) /\
                     ~((fstcart z:real^2)$1 + (fstcart z:real^2)$2 = &0)}`;
                 `Cx(&0)`] CONTINUOUS_CONSTANT_ON_CLOSURE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
      ASM_SIMP_TAC[IN_ELIM_THM]];
    DISCH_TAC] THEN
  X_GEN_TAC `z:real^(2,N)finite_sum` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[CLOSURE_APPROACHABLE; IN_ELIM_THM] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `open((:real^(2,N)finite_sum) DIFF k)` MP_TAC THENL
   [ASM_SIMP_TAC[OPEN_DIFF; OPEN_UNIV; COMPACT_IMP_CLOSED]; ALL_TAC] THEN
  REWRITE_TAC[OPEN_CONTAINS_BALL] THEN
  DISCH_THEN(MP_TAC o SPEC `z:real^(2,N)finite_sum`) THEN
  ASM_REWRITE_TAC[IN_DIFF; IN_UNIV; SUBSET; IN_BALL] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `(fstcart(z:real^(2,N)finite_sum))$1 +
                 (fstcart(z:real^(2,N)finite_sum))$2 = &0` THENL
   [ALL_TAC;
    EXISTS_TAC `z:real^(2,N)finite_sum` THEN ASM_REWRITE_TAC[DIST_REFL]] THEN
  EXISTS_TAC `z + (min d e / &2) % pastecart (basis 1:real^2) (vec 0:real^N)`
    THEN
  SUBGOAL_THEN
   `dist(z:real^(2,N)finite_sum,
         z + (min d e / &2) % pastecart (basis 1:real^2) (vec 0:real^N)) <=
    min d e / &2`
  ASSUME_TAC THENL
   [REWRITE_TAC[dist; VECTOR_ARITH `z - (z + x):real^N = --x`; NORM_NEG;
                NORM_MUL] THEN
    MP_TAC(ISPECL [`basis 1:real^2`; `vec 0:real^N`] NORM_PASTECART_LE) THEN
    SIMP_TAC[NORM_BASIS; DIMINDEX_2; ARITH; NORM_0] THEN DISCH_TAC THEN
    SUBGOAL_THEN `abs(min d e / &2) = min (d:real) e / &2` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[FSTCART_ADD; FSTCART_CMUL; FSTCART_PASTECART;
                VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
    SIMP_TAC[BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN ASM_REAL_ARITH_TAC;
    ONCE_REWRITE_TAC[DIST_SYM] THEN ASM_REAL_ARITH_TAC]) in
  let ARL_HP_SUPPORT = prove
 (`!(W:(real^1->complex)->real^1->complex) (H:real^(2,N)finite_sum->complex) k.
     (!f. smooth_on (:real^1) f /\
          (?k. compact k /\ !x. ~(x IN k) ==> f x = Cx(&0)) /\
          (!x. f(--x) = --(f x))
          ==> !x. Cx x * W f (lift(x pow 2)) = f(lift x)) /\
     (!G:real^(1,(1,N)finite_sum)finite_sum->complex.
        smooth_on (:real^(1,(1,N)finite_sum)finite_sum) G /\
        (?k. compact k /\ !z. ~(z IN k) ==> G z = Cx(&0))
        ==> smooth_on (:real^(1,(1,N)finite_sum)finite_sum)
              (\q. W (\x. G(pastecart x (sndcart q))) (fstcart q)) /\
            (?k. compact k /\
                 !q. ~(q IN k)
                     ==> W (\x. G(pastecart x (sndcart q))) (fstcart q) =
                         Cx(&0))) /\
     smooth_on (:real^(2,N)finite_sum) H /\
     compact k /\ (!z. ~(z IN k) ==> H z = Cx(&0)) /\
     (!a1 a2 p. H(pastecart (vector[a2;a1]) p) = H(pastecart (vector[a1;a2]) p))
       /\
     (!a1 a2 p. H(pastecart (vector[--a1;--a2]) p) =
                --H(pastecart (vector[a1;a2]) p))
     ==> !z. ~(z IN k)
             ==> W (\u. H(pastecart
                   (vector[(drop u + ((fstcart z:real^2)$1 - (fstcart
                     z:real^2)$2)) / &2;
                           (drop u - ((fstcart z:real^2)$1 - (fstcart
                             z:real^2)$2)) / &2])
                   (sndcart z)))
                  (lift(((fstcart z:real^2)$1 + (fstcart z:real^2)$2) pow 2)) =
                 Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ARL_ZERO_OFF_LINE THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC ARL_SMOOTH_CONT THEN MATCH_MP_TAC ARL_HP_SMOOTH THEN
    (REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
     EXISTS_TAC `k:real^(2,N)finite_sum->bool` THEN CONJ_TAC THEN
     FIRST_ASSUM ACCEPT_TAC);
    X_GEN_TAC `z:real^(2,N)finite_sum` THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`W:(real^1->complex)->real^1->complex`;
                 `H:real^(2,N)finite_sum->complex`] ARL_HP_ODD) THEN
  ANTS_TAC THENL
   [(REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
     EXISTS_TAC `k:real^(2,N)finite_sum->bool` THEN CONJ_TAC THEN
     FIRST_ASSUM ACCEPT_TAC); ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`(fstcart(z:real^(2,N)finite_sum))$1`;
                             `(fstcart(z:real^(2,N)finite_sum))$2`;
                             `sndcart(z:real^(2,N)finite_sum)`]) THEN
  SUBGOAL_THEN
   `pastecart (vector[(fstcart(z:real^(2,N)finite_sum))$1;
                      (fstcart(z:real^(2,N)finite_sum))$2])
              (sndcart(z:real^(2,N)finite_sum)) = z`
  SUBST1_TAC THENL
   [REWRITE_TAC[PASTECART_EQ; FSTCART_PASTECART; SNDCART_PASTECART] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `H(z:real^(2,N)finite_sum) = Cx(&0)` SUBST1_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (is_neg o lhand o snd o strip_forall o
     concl) o
      check (is_forall o concl)) THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONV_TAC(LAND_CONV SYM_CONV) THEN REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ] THEN
  MATCH_MP_TAC(TAUT `~p ==> (p \/ q ==> q)`) THEN FIRST_ASSUM ACCEPT_TAC) in
  let ARL_HP_COMPACT = prove
 (`!(W:(real^1->complex)->real^1->complex) (f:real^2->complex).
     (!G:real^(1,1)finite_sum->complex.
        smooth_on (:real^(1,1)finite_sum) G /\
        (?k. compact k /\ !z. ~(z IN k) ==> G z = Cx(&0))
        ==> smooth_on (:real^(1,1)finite_sum)
              (\q. W (\x. G(pastecart x (sndcart q))) (fstcart q)) /\
            (?k. compact k /\
                 !q. ~(q IN k)
                     ==> W (\x. G(pastecart x (sndcart q))) (fstcart q) =
                         Cx(&0))) /\
     smooth_on (:real^2) f /\ (?k. compact k /\ !x. ~(x IN k) ==> f x = Cx(&0))
     ==> smooth_on (:real^2)
           (\a. W (\u. f(vector[(drop u + (a$1 - a$2)) / &2;
                                (drop u - (a$1 - a$2)) / &2]))
                  (lift((a$1 + a$2) pow 2))) /\
         (?k. compact k /\
              !a:real^2. ~(a IN k)
                  ==> W (\u. f(vector[(drop u + (a$1 - a$2)) / &2;
                                      (drop u - (a$1 - a$2)) / &2]))
                        (lift((a$1 + a$2) pow 2)) = Cx(&0))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `smooth_on (:real^2)
      (\a:real^2. pastecart (lift((a$1 + a$2) pow 2)) (lift(a$1 - a$2)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `!i. smooth_on (:real^2) (\a:real^2. lift(a$i))` ASSUME_TAC
     THENL
     [GEN_TAC THEN MATCH_MP_TAC ARL_SMOOTH_LINEAR THEN
      REWRITE_TAC[OPEN_UNIV; linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                  LIFT_ADD; LIFT_CMUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `smooth_on (:real^2) (\a:real^2. lift((a$1 + a$2) pow 2)) /\
      smooth_on (:real^2) (\a:real^2. lift(a$1 - a$2))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[REAL_POW_2] THEN MATCH_MP_TAC SMOOTH_ON_MUL THEN
        REWRITE_TAC[OPEN_UNIV; LIFT_ADD] THEN REPEAT CONJ_TAC THEN
        MATCH_MP_TAC SMOOTH_ON_ADD THEN ASM_REWRITE_TAC[OPEN_UNIV];
        REWRITE_TAC[LIFT_SUB; VECTOR_ARITH `x - y:real^1 = x + --(&1) % y`] THEN
        MATCH_MP_TAC SMOOTH_ON_ADD THEN
        ASM_SIMP_TAC[OPEN_UNIV; SMOOTH_ON_CMUL_UNIV]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\a:real^2. pastecart (lift((a$1 + a$2) pow 2)) (lift(a$1 - a$2))) =
      (\a. (\v:real^1. pastecart v (vec 0:real^1)) (lift((a$1 + a$2) pow 2)) +
           (\w:real^1. pastecart (vec 0:real^1) w) (lift(a$1 - a$2)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; PASTECART_ADD; VECTOR_ADD_LID; VECTOR_ADD_RID];
      ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_ON_ADD THEN
    CONJ_TAC THENL [MATCH_ACCEPT_TAC OPEN_UNIV; CONJ_TAC] THEN
    MATCH_MP_TAC SMOOTH_ON_LINEAR_COMPOSE_LEFT_UNIV THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[linear; PASTECART_ADD; GSYM PASTECART_CMUL; VECTOR_ADD_RID;
                VECTOR_ADD_LID; VECTOR_MUL_RZERO];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "wf") STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`f:real^2->complex`;
    `\y:real^(1,1)finite_sum.
       vector[(drop(fstcart y) + drop(sndcart y)) / &2;
              (drop(fstcart y) - drop(sndcart y)) / &2]:real^2`;
    `\a:real^2. pastecart (lift(a$1 + a$2)) (lift(a$1 - a$2))`] ARL_LINCOMP)
      THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      EXISTS_TAC `k:real^2->bool` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[linear] THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
      REWRITE_TAC[FSTCART_ADD; SNDCART_ADD; FSTCART_CMUL; SNDCART_CMUL;
                  DROP_ADD; DROP_CMUL] THEN
      REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
                  VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
      REAL_ARITH_TAC;
      REWRITE_TAC[linear] THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
      REWRITE_TAC[PASTECART_ADD; GSYM PASTECART_CMUL; PASTECART_INJ] THEN
      REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
      REWRITE_TAC[GSYM LIFT_ADD; GSYM LIFT_CMUL; LIFT_EQ] THEN
      REAL_ARITH_TAC;
      GEN_TAC THEN REWRITE_TAC[VECTOR_2] THEN
      REWRITE_TAC[REAL_ARITH `(a + b) / &2 + (a - b) / &2 = a`;
                  REAL_ARITH `(a + b) / &2 - (a - b) / &2 = b`;
                  LIFT_DROP; PASTECART_FST_SND]];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> USE_THEN "wf" (MP_TAC o C MATCH_MP th)) THEN
  BETA_TAC THEN REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `k1:real^(1,1)finite_sum->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "k1z")))) THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP ARL_SMOOTH_ON_COMPOSE_UNIV o CONJ
     (ASSUME `smooth_on (:real^2)
        (\a:real^2. pastecart (lift((a$1 + a$2) pow 2)) (lift(a$1 - a$2)))`))
          THEN
    BETA_TAC THEN REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP]
      THEN
    DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `k1:real^(1,1)finite_sum->bool` COMPACT_IMP_BOUNDED) THEN
  ASM_REWRITE_TAC[BOUNDED_POS] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
    "kb"))) THEN
  EXISTS_TAC `cball(vec 0:real^2, &2 * B + &2)` THEN
  REWRITE_TAC[COMPACT_CBALL; IN_CBALL_0; REAL_NOT_LE] THEN
  X_GEN_TAC `a:real^2` THEN DISCH_TAC THEN
  USE_THEN "k1z" (MP_TAC o SPEC
    `pastecart (lift(((a:real^2)$1 + a$2) pow 2)) (lift(a$1 -
      a$2)):real^(1,1)finite_sum`) THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  DISCH_THEN(fun th -> USE_THEN "kb" (MP_TAC o C MATCH_MP th)) THEN
  MP_TAC(ISPEC `pastecart (lift(((a:real^2)$1 + a$2) pow 2)) (lift(a$1 -
    a$2)):real^(1,1)finite_sum`
               NORM_FSTCART) THEN
  MP_TAC(ISPEC `pastecart (lift(((a:real^2)$1 + a$2) pow 2)) (lift(a$1 -
    a$2)):real^(1,1)finite_sum`
               NORM_SNDCART) THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; NORM_LIFT] THEN
  MP_TAC(ISPEC `a:real^2` NORM_LE_L1) THEN REWRITE_TAC[DIMINDEX_2; SUM_2] THEN
  MP_TAC(SPEC `abs((a:real^2)$1 + a$2) - &1` REAL_LE_POW_2) THEN
  MP_TAC(SPEC `(a:real^2)$1 + a$2` REAL_POW2_ABS) THEN
  UNDISCH_TAC `&2 * B + &2 < norm(a:real^2)` THEN UNDISCH_TAC `&0 < (B:real)`
    THEN
  REWRITE_TAC[REAL_POW_2] THEN REAL_ARITH_TAC) in
  let ARL_HP_SLICE = prove
 (`!f:real^2->complex.
     smooth_on (:real^2) f /\ (?k. compact k /\ !x. ~(x IN k) ==> f x = Cx(&0))
     ==> !c. smooth_on (:real^1)
               (\u. f(vector[(drop u + c) / &2; (drop u - c) / &2])) /\
             (?k. compact k /\
                  !u. ~(u IN k)
                      ==> f(vector[(drop u + c) / &2; (drop u - c) / &2]) =
                        Cx(&0))`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:real^2->complex`;
    `\y:real^(1,1)finite_sum.
       vector[(drop(fstcart y) + drop(sndcart y)) / &2;
              (drop(fstcart y) - drop(sndcart y)) / &2]:real^2`;
    `\a:real^2. pastecart (lift(a$1 + a$2)) (lift(a$1 - a$2))`] ARL_LINCOMP)
      THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      EXISTS_TAC `k:real^2->bool` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[linear] THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
      REWRITE_TAC[FSTCART_ADD; SNDCART_ADD; FSTCART_CMUL; SNDCART_CMUL;
                  DROP_ADD; DROP_CMUL] THEN
      REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
                  VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
      REAL_ARITH_TAC;
      REWRITE_TAC[linear] THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
      REWRITE_TAC[PASTECART_ADD; GSYM PASTECART_CMUL; PASTECART_INJ] THEN
      REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
      REWRITE_TAC[GSYM LIFT_ADD; GSYM LIFT_CMUL; LIFT_EQ] THEN
      REAL_ARITH_TAC;
      GEN_TAC THEN REWRITE_TAC[VECTOR_2] THEN
      REWRITE_TAC[REAL_ARITH `(a + b) / &2 + (a - b) / &2 = a`;
                  REAL_ARITH `(a + b) / &2 - (a - b) / &2 = b`;
                  LIFT_DROP; PASTECART_FST_SND]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP ARL_SLICES) THEN
  BETA_TAC THEN REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
  DISCH_THEN(fun th -> X_GEN_TAC `c:real` THEN MP_TAC(SPEC `lift c` th)) THEN
  REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN ACCEPT_TAC) in
  let ARL_HP_LINEAR = prove
 (`!(W:(real^1->complex)->real^1->complex).
     (!f g a b. smooth_on (:real^1) f /\ (?k. compact k /\ !x. ~(x IN k) ==> f x
       = Cx(&0)) /\
                smooth_on (:real^1) g /\ (?k. compact k /\ !x. ~(x IN k) ==> g x
                  = Cx(&0))
                ==> W (\x. a * f x + b * g x) = (\x. a * W f x + b * W g x))
     ==> !f g. smooth_on (:real^2) f /\ (?k. compact k /\ !x. ~(x IN k) ==> f x
       = Cx(&0)) /\
               smooth_on (:real^2) g /\ (?k. compact k /\ !x. ~(x IN k) ==> g x
                 = Cx(&0))
               ==> !a b v:real^2.
                     W (\u. a * f(vector[(drop u + (v$1 - v$2)) / &2;
                                         (drop u - (v$1 - v$2)) / &2]) +
                            b * g(vector[(drop u + (v$1 - v$2)) / &2;
                                         (drop u - (v$1 - v$2)) / &2]))
                       (lift((v$1 + v$2) pow 2)) =
                     a * W (\u. f(vector[(drop u + (v$1 - v$2)) / &2;
                                         (drop u - (v$1 - v$2)) / &2]))
                           (lift((v$1 + v$2) pow 2)) +
                     b * W (\u. g(vector[(drop u + (v$1 - v$2)) / &2;
                                         (drop u - (v$1 - v$2)) / &2]))
                           (lift((v$1 + v$2) pow 2))`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MAP_EVERY X_GEN_TAC [`a:complex`; `b:complex`; `v:real^2`] THEN
  MP_TAC(SPEC `f:real^2->complex` ARL_HP_SLICE) THEN
  MP_TAC(SPEC `g:real^2->complex` ARL_HP_SLICE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `(v:real^2)$1 - v$2`) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o SPEC `(v:real^2)$1 - v$2`) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
    [`\u. (f:real^2->complex)(vector[(drop u + ((v:real^2)$1 - v$2)) / &2;
                                     (drop u - (v$1 - v$2)) / &2])`;
     `\u. (g:real^2->complex)(vector[(drop u + ((v:real^2)$1 - v$2)) / &2;
                                     (drop u - (v$1 - v$2)) / &2])`;
     `a:complex`; `b:complex`]) THEN
  ANTS_TAC THENL
   [BETA_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]) in
  let ARL_W1_TIMES = prove
 (`!(w:real^2^2->complex) (F0:real^2^2->complex).
     (!M:real^2^2. w M = Cx(M$1$1 + M$2$2) + ii * Cx(M$1$2 - M$2$1)) /\
     so2_bi_weight 0 F0
     ==> so2_bi_weight 1 (\M. w M * F0 M)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP ARL_W1_SO2) MP_TAC) THEN
  REWRITE_TAC[so2_bi_weight] THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[REAL_MUL_LZERO; COMPLEX_MUL_RZERO; CEXP_0; COMPLEX_MUL_LID]
    THEN
  REWRITE_TAC[COMPLEX_MUL_AC]) in
  let ARL_SPLIT_ONE = prove
 (`!(F0:real^2^2->complex) (G:real^(4,N)finite_sum->complex) a1 a2 (p:real^N).
     so2_bi_weight 0 F0 /\ ~(a1 * a2 = &0) /\
     G continuous_on (:real^(4,N)finite_sum) /\
     (?k. compact k /\ !q. ~(q IN k) ==> G q = Cx(&0)) /\
     (!u. F0(ring_mat2 a1 (drop u) (&0) a2) =
          G(pastecart (vector[a1; drop u; &0; a2]) p)) /\
     (!u. F0(ring_mat2 a1 (--(drop u)) (&0) a2) =
          F0(ring_mat2 a1 (drop u) (&0) a2))
     ==> split_transform
           (\M. (Cx(M$1$1 + M$2$2) + ii * Cx(M$1$2 - M$2$1)) * F0 M) a1 a2 =
         Cx(a1 + a2) * split_transform F0 a1 a2`,
  REPEAT GEN_TAC THEN INTRO_TAC "w0 a12 gc gk fg fe" THEN
  SUBGOAL_THEN
   `so2_bi_weight 1
      (\M:real^2^2. (Cx(M$1$1 + M$2$2) + ii * Cx(M$1$2 - M$2$1)) * F0 M)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\M:real^2^2. Cx(M$1$1 + M$2$2) + ii * Cx(M$1$2 - M$2$1)`;
                   `F0:real^2^2->complex`] ARL_W1_TIMES) THEN
    USE_THEN "w0" (fun th -> REWRITE_TAC[th]) THEN TRY(DISCH_THEN ACCEPT_TAC);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\M:real^2^2. (Cx(M$1$1 + M$2$2) + ii * Cx(M$1$2 - M$2$1)) * F0 M`;
    `1`; `a1:real`; `a2:real`] ARL_SPLIT_WEIGHT) THEN
  MP_TAC(ISPECL [`F0:real^2^2->complex`; `0`; `a1:real`; `a2:real`]
    ARL_SPLIT_WEIGHT) THEN
  USE_THEN "w0" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "a12" (fun th -> REWRITE_TAC[th]) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  BETA_TAC THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; REAL_SUB_RZERO; COMPLEX_ADD_RDISTRIB] THEN
  SUBGOAL_THEN
   `!c:real^1->complex. c continuous_on (:real^1)
        ==> (\u. c u * F0(ring_mat2 a1 (drop u) (&0) a2)) integrable_on
          (:real^1)`
  (LABEL_TAC "int") THENL
   [GEN_TAC THEN DISCH_TAC THEN USE_THEN "fg" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC ARL_SLICE_INTEGRABLE THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\u:real^1. F0(ring_mat2 a1 (drop u) (&0) a2)) integrable_on (:real^1) /\
    (\u:real^1. Cx(a1 + a2) * F0(ring_mat2 a1 (drop u) (&0) a2))
      integrable_on (:real^1) /\
    (\u:real^1. (ii * Cx(drop u)) * F0(ring_mat2 a1 (drop u) (&0) a2))
      integrable_on (:real^1)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "int" (MP_TAC o SPEC `\u:real^1. Cx(&1)`) THEN
      REWRITE_TAC[CONTINUOUS_ON_CONST; COMPLEX_MUL_LID];
      USE_THEN "int" (MP_TAC o SPEC `\u:real^1. Cx(a1 + a2)`) THEN
      REWRITE_TAC[CONTINUOUS_ON_CONST];
      USE_THEN "int" (MP_TAC o SPEC `\u:real^1. ii * Cx(drop u)`) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_LMUL THEN
      MATCH_MP_TAC CONTINUOUS_ON_CX_DROP THEN REWRITE_TAC[CONTINUOUS_ON_ID]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\u:real^1. Cx(a1 + a2) * F0(ring_mat2 a1 (drop u) (&0) a2)`;
    `\u:real^1. (ii * Cx(drop u)) * F0(ring_mat2 a1 (drop u) (&0) a2)`;
    `(:real^1)`] INTEGRAL_ADD) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL
   [`\u:real^1. F0(ring_mat2 a1 (drop u) (&0) a2):complex`; `(:real^1)`;
    `Cx(a1 + a2)`] INTEGRAL_COMPLEX_LMUL) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC(COMPLEX_RING `y = Cx(&0) ==> x + y:complex = x`) THEN
  MATCH_MP_TAC ARL_ODD_INTEGRAL THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `u:real^1` THEN REWRITE_TAC[DROP_NEG; CX_NEG] THEN
  USE_THEN "fe" (fun th -> REWRITE_TAC[th]) THEN CONV_TAC COMPLEX_RING) in
  let ARL_W1_SMOOTH = prove
 (`!G4:real^(4,N)finite_sum->complex.
     smooth_on (:real^(4,N)finite_sum) G4
     ==> smooth_on (:real^(4,N)finite_sum)
           (\q. (Cx((fstcart q:real^4)$1 + (fstcart q:real^4)$4) +
                 ii * Cx((fstcart q:real^4)$2 - (fstcart q:real^4)$3)) * G4 q)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!i. smooth_on (:real^(4,N)finite_sum)
                      (\q. lift((fstcart q:real^4)$i))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC ARL_SMOOTH_LINEAR THEN
    REWRITE_TAC[OPEN_UNIV; linear; FSTCART_ADD; FSTCART_CMUL;
                VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; LIFT_ADD;
                  LIFT_CMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_on (:real^(4,N)finite_sum)
      (\q. lift((fstcart q:real^4)$1 + (fstcart q:real^4)$4)) /\
    smooth_on (:real^(4,N)finite_sum)
      (\q. lift((fstcart q:real^4)$2 - (fstcart q:real^4)$3))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[LIFT_ADD] THEN MATCH_MP_TAC SMOOTH_ON_ADD THEN
      ASM_REWRITE_TAC[OPEN_UNIV];
      REWRITE_TAC[LIFT_SUB; VECTOR_ARITH `x - y:real^1 = x + --(&1) % y`] THEN
      MATCH_MP_TAC SMOOTH_ON_ADD THEN
      ASM_SIMP_TAC[OPEN_UNIV; SMOOTH_ON_CMUL_UNIV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\q. (Cx((fstcart q:real^4)$1 + (fstcart q:real^4)$4) +
          ii * Cx((fstcart q:real^4)$2 - (fstcart q:real^4)$3)) *
         (G4:real^(4,N)finite_sum->complex) q) =
    (\q. drop(lift((fstcart q:real^4)$1 + (fstcart q:real^4)$4)) % G4 q +
         drop(lift((fstcart q:real^4)$2 - (fstcart q:real^4)$3)) % (ii * G4 q))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; LIFT_DROP; COMPLEX_CMUL] THEN GEN_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_ON_ADD THEN
  CONJ_TAC THENL [MATCH_ACCEPT_TAC OPEN_UNIV; CONJ_TAC] THEN
  MATCH_MP_TAC SMOOTH_ON_DROP_MUL_UNIV THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SMOOTH_ON_COMPLEX_LMUL_UNIV THEN ASM_REWRITE_TAC[]) in
  let ARL4_HPZ = `\z:real^(2,N)finite_sum.
   (W:(real^1->complex)->real^1->complex)
    (\u. (H:real^(2,N)finite_sum->complex)(pastecart
      (vector[(drop u + ((fstcart z:real^2)$1 - (fstcart z:real^2)$2)) / &2;
              (drop u - ((fstcart z:real^2)$1 - (fstcart z:real^2)$2)) / &2])
                (sndcart z)))
    (lift(((fstcart z:real^2)$1 + (fstcart z:real^2)$2) pow 2))` in
 prove
 (`?iop:(real^2->complex)->real^2^2->complex.
   (!f g. smooth_on (:real^2) f /\ (?k. compact k /\ !x. ~(x IN k) ==> f x =
     Cx(&0)) /\
          smooth_on (:real^2) g /\ (?k. compact k /\ !x. ~(x IN k) ==> g x =
            Cx(&0))
          ==> !a b. iop (\x. a * f x + b * g x) = (\M. a * iop f M + b * iop g
            M)) /\
   (!H:real^(2,N)finite_sum->complex.
      smooth_on (:real^(2,N)finite_sum) H /\
      (?k. compact k /\ (!z. z IN k ==> ~(fstcart z$1 * fstcart z$2 = &0)) /\
           (!z. ~(z IN k) ==> H z = Cx(&0))) /\
      (!a1 a2 p. H(pastecart (vector[a2;a1]) p) = H(pastecart (vector[a1;a2])
        p)) /\
      (!a1 a2 p. H(pastecart (vector[--a1;--a2]) p) = --H(pastecart
        (vector[a1;a2]) p))
      ==> smooth_on (:real^(4,N)finite_sum)
            (\q. iop (\a. H(pastecart a (sndcart q)))
                     (ring_mat2 (fstcart q$1) (fstcart q$2) (fstcart q$3)
                       (fstcart q$4))) /\
          (?k:real^(4,N)finite_sum->bool. compact k /\
               (!q:real^(4,N)finite_sum. q IN k ==> ~(fstcart q$1 * fstcart q$4
                 - fstcart q$2 * fstcart q$3 = &0)) /\
               (!q:real^(4,N)finite_sum. ~(q IN k)
                    ==> iop (\a. H(pastecart a (sndcart q)))
                          (ring_mat2 (fstcart q$1) (fstcart q$2) (fstcart q$3)
                            (fstcart q$4)) = Cx(&0))) /\
          (!p. so2_bi_weight 1 (\M. iop (\a. H(pastecart a p)) M)) /\
          (!p a1 a2. ~(a1 * a2 = &0)
                     ==> split_transform (\M. iop (\a. H(pastecart a p)) M) a1
                       a2 =
                         H(pastecart (vector[a1;a2]) p)))`,
  MP_TAC(INST_TYPE [`:(1,N)finite_sum`,`:N`]
    EXISTS_ABELINVERSE_LINEAR_CONTDIFF_EQ_ZERO_OF_LE_INTEGRAL_DIV_SQRT_SUB_EQ)
    THEN
  DISCH_THEN(X_CHOOSE_THEN `abi:(real^1->complex)->real^1->complex`
    (CONJUNCTS_THEN2 (LABEL_TAC "al") (LABEL_TAC "af"))) THEN
  MP_TAC(INST_TYPE [`:(1,N)finite_sum`,`:N`]
    EXISTS_LINEAR_SMOOTH_COMPACT_APPLY_SQ_EVEN_ODD) THEN
  DISCH_THEN(X_CHOOSE_THEN `W:(real^1->complex)->real^1->complex`
    (CONJUNCTS_THEN2 (LABEL_TAC "wl") (CONJUNCTS_THEN2 (LABEL_TAC "w1")
      (LABEL_TAC "wf")))) THEN
  USE_THEN "wf" (LABEL_TAC "wf1" o MATCH_MP ARL_WFAM_RESTRICT) THEN
  USE_THEN "af" (LABEL_TAC "af1" o MATCH_MP ARL_AFAM_RESTRICT) THEN
  SUBGOAL_THEN `!f. smooth_on (:real^1) f /\ (?k. compact k /\ !x. ~(x IN k) ==>
    f x = Cx(&0)) /\
                    (!x. f(--x) = f x) ==> !x.
                      (W:(real^1->complex)->real^1->complex) f (lift(x pow 2)) =
                      f(lift x)`
    (LABEL_TAC "we") THENL
   [USE_THEN "w1" (fun w1 -> GEN_TAC THEN DISCH_THEN(fun h ->
      ACCEPT_TAC(MP (CONJUNCT1(CONJUNCT2(CONJUNCT2(MATCH_MP w1 (CONJ (CONJUNCT1
        h) (CONJUNCT1(CONJUNCT2 h)))))))
                    (CONJUNCT2(CONJUNCT2 h)))));
    ALL_TAC] THEN
  SUBGOAL_THEN `?iop:(real^2->complex)->real^2^2->complex. !h M. iop h M =
                        (abi:(real^1->complex)->real^1->complex) (\xi.
                          (W:(real^1->complex)->real^1->complex) (\u. W (\v.
                          h(vector[(drop u + drop v) / &2; (drop u - drop v) /
                          &2]))
                                     (lift(drop xi - &2 * det M)))
                               (lift(drop xi + &2 * det M)))
                        (lift(M$1$1 pow 2 + M$1$2 pow 2 + M$2$1 pow 2 + M$2$2
                          pow 2))`
    (X_CHOOSE_THEN `iop:(real^2->complex)->real^2^2->complex` (LABEL_TAC "id"))
      THENL
   [EXISTS_TAC `\(h:real^2->complex) (M:real^2^2).
     (abi:(real^1->complex)->real^1->complex) (\xi.
     (W:(real^1->complex)->real^1->complex) (\u. W (\v. h(vector[(drop u + drop
     v) / &2; (drop u - drop v) / &2]))
                                     (lift(drop xi - &2 * det M)))
                               (lift(drop xi + &2 * det M)))
                        (lift(M$1$1 pow 2 + M$1$2 pow 2 + M$2$1 pow 2 + M$2$2
                          pow 2))` THEN REPEAT GEN_TAC THEN BETA_TAC THEN
                          REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!f. smooth_on (:real^1) f /\ (?k. compact k /\ !x. ~(x IN k) ==>
    f x = Cx(&0)) /\
                    (!x. f(--x) = --(f x))
                    ==> !x. Cx x * (W:(real^1->complex)->real^1->complex) f
                      (lift(x pow 2)) = f(lift x)`
    (LABEL_TAC "wo") THENL
   [USE_THEN "w1" (fun w1 -> GEN_TAC THEN DISCH_THEN(fun h ->
      ACCEPT_TAC(MP (CONJUNCT2(CONJUNCT2(CONJUNCT2(MATCH_MP w1 (CONJ (CONJUNCT1
        h) (CONJUNCT1(CONJUNCT2 h)))))))
                    (CONJUNCT2(CONJUNCT2 h)))));
    ALL_TAC] THEN
  MP_TAC(ISPECL [`W:(real^1->complex)->real^1->complex`;
    `abi:(real^1->complex)->real^1->complex`;
                 `iop:(real^2->complex)->real^2^2->complex`] ARL_I_LINEAR) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "il")] THEN
  EXISTS_TAC `\(h:real^2->complex) (M:real^2^2).
     (Cx(M$1$1 + M$2$2) + ii * Cx(M$1$2 - M$2$1)) *
     (iop:(real^2->complex)->real^2^2->complex)
       (\v:real^2. (W:(real^1->complex)->real^1->complex)
          (\u. h(vector[(drop u + (v$1 - v$2)) / &2; (drop u - (v$1 - v$2)) /
            &2]))
          (lift((v$1 + v$2) pow 2))) M` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
  [ MAP_EVERY X_GEN_TAC [`f:real^2->complex`; `g:real^2->complex`] THEN
    INTRO_TAC "fs fk gs gk" THEN MAP_EVERY X_GEN_TAC [`a:complex`; `b:complex`]
      THEN
    MP_TAC(ISPEC `W:(real^1->complex)->real^1->complex` ARL_HP_LINEAR) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`f:real^2->complex`; `g:real^2->complex`]) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`W:(real^1->complex)->real^1->complex`; `f:real^2->complex`]
      ARL_HP_COMPACT) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(LABEL_TAC "hf")] THEN
    MP_TAC(ISPECL [`W:(real^1->complex)->real^1->complex`; `g:real^2->complex`]
      ARL_HP_COMPACT) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(LABEL_TAC "hg")] THEN
    USE_THEN "il" (MP_TAC o SPECL [`\v:real^2.
      (W:(real^1->complex)->real^1->complex) (\u.
      (f:real^2->complex)(vector[(drop u + (v$1 - v$2)) / &2; (drop u - (v$1 -
      v$2)) / &2])) (lift((v$1 + v$2) pow 2))`;
                                   `\v:real^2.
                              (W:(real^1->complex)->real^1->complex) (\u.
                              (g:real^2->complex)(vector[(drop u + (v$1 - v$2))
                              / &2; (drop u - (v$1 - v$2)) / &2])) (lift((v$1 +
                              v$2) pow 2))`]) THEN
    ANTS_TAC THENL
     [BETA_TAC THEN USE_THEN "hf" (fun hf -> USE_THEN "hg" (fun hg ->
       REWRITE_TAC[hf; hg]));
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`a:complex`; `b:complex`]) THEN BETA_TAC THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
   X_GEN_TAC `H:real^(2,N)finite_sum->complex` THEN INTRO_TAC "hs hk hsw hod"
     THEN
    USE_THEN "hk" (X_CHOOSE_THEN `k:real^(2,N)finite_sum->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "kd") (LABEL_TAC
        "kz")))) THEN
    MP_TAC(ISPECL [`W:(real^1->complex)->real^1->complex`;
      `H:real^(2,N)finite_sum->complex`] ARL_HP_SMOOTH) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        EXISTS_TAC `k:real^(2,N)finite_sum->bool` THEN CONJ_TAC THEN FIRST_ASSUM
          ACCEPT_TAC];
      DISCH_THEN(LABEL_TAC "ps")] THEN
    MP_TAC(ISPECL [`W:(real^1->complex)->real^1->complex`;
      `H:real^(2,N)finite_sum->complex`; `k:real^(2,N)finite_sum->bool`]
      ARL_HP_SUPPORT) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(LABEL_TAC "pz")] THEN
    MP_TAC(ISPECL [`W:(real^1->complex)->real^1->complex`;
      `H:real^(2,N)finite_sum->complex`] ARL_HP_SYM) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "psym")] THEN
    REPEAT CONJ_TAC THENL
   [ REWRITE_TAC[RING_MAT2_COMPONENT] THEN MATCH_MP_TAC ARL_W1_SMOOTH THEN
     MP_TAC(ISPECL [`W:(real^1->complex)->real^1->complex`;
       `abi:(real^1->complex)->real^1->complex`;
       `iop:(real^2->complex)->real^2^2->complex`; ARL4_HPZ] ARL_I_SMOOTH) THEN
     ANTS_TAC THENL
      [BETA_TAC THEN REPEAT CONJ_TAC THENL
        [FIRST_ASSUM ACCEPT_TAC;
         USE_THEN "af" (fun af -> GEN_TAC THEN DISCH_THEN(fun h ->
           ACCEPT_TAC(CONJUNCT1(MATCH_MP af h))));
         FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
         EXISTS_TAC `k:real^(2,N)finite_sum->bool` THEN CONJ_TAC THEN
           FIRST_ASSUM ACCEPT_TAC];
       ALL_TAC] THEN
     BETA_TAC THEN REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
     DISCH_THEN ACCEPT_TAC;
    MP_TAC(ISPECL [`W:(real^1->complex)->real^1->complex`;
      `abi:(real^1->complex)->real^1->complex`;
      `iop:(real^2->complex)->real^2^2->complex`; ARL4_HPZ] ARL_I_SUPPORT) THEN
     ANTS_TAC THENL
      [BETA_TAC THEN REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_2]
        THEN
       REPEAT CONJ_TAC THENL
        [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
         FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
         EXISTS_TAC `k:real^(2,N)finite_sum->bool` THEN REPEAT CONJ_TAC THEN
           FIRST_ASSUM ACCEPT_TAC;
         USE_THEN "psym" (fun th -> MATCH_ACCEPT_TAC(GEN_ALL(CONJUNCT1(SPEC_ALL
           th))));
         USE_THEN "psym" (fun th -> MATCH_ACCEPT_TAC(GEN_ALL(CONJUNCT2(SPEC_ALL
           th))))];
       ALL_TAC] THEN
     BETA_TAC THEN REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
     DISCH_THEN(X_CHOOSE_THEN `k4:real^(4,N)finite_sum->bool` STRIP_ASSUME_TAC)
       THEN
     EXISTS_TAC `k4:real^(4,N)finite_sum->bool` THEN
     REPEAT CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
       ALL_TAC] THEN
     X_GEN_TAC `q:real^(4,N)finite_sum` THEN DISCH_TAC THEN
     MATCH_MP_TAC(COMPLEX_RING `y = Cx(&0) ==> x * y = Cx(&0)`) THEN
     FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    GEN_TAC THEN MATCH_MP_TAC ARL_W1_TIMES THEN CONJ_TAC THENL
      [REWRITE_TAC[];
       REWRITE_TAC[ETA_AX] THEN USE_THEN "id" (fun id -> REWRITE_TAC[MATCH_MP
         ARL_I_SO2 id])];
    MAP_EVERY X_GEN_TAC [`p:real^N`; `a1:real`; `a2:real`] THEN DISCH_TAC THEN
     MP_TAC(ISPECL [`W:(real^1->complex)->real^1->complex`;
       `abi:(real^1->complex)->real^1->complex`;
       `iop:(real^2->complex)->real^2^2->complex`; ARL4_HPZ] ARL_I_SMOOTH) THEN
     ANTS_TAC THENL
      [BETA_TAC THEN REPEAT CONJ_TAC THENL
        [FIRST_ASSUM ACCEPT_TAC;
         USE_THEN "af" (fun af -> GEN_TAC THEN DISCH_THEN(fun h ->
           ACCEPT_TAC(CONJUNCT1(MATCH_MP af h))));
         FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
         EXISTS_TAC `k:real^(2,N)finite_sum->bool` THEN CONJ_TAC THEN
           FIRST_ASSUM ACCEPT_TAC];
       ALL_TAC] THEN
     BETA_TAC THEN REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
     DISCH_THEN(LABEL_TAC "gsm") THEN
     MP_TAC(ISPECL [`W:(real^1->complex)->real^1->complex`;
       `abi:(real^1->complex)->real^1->complex`;
       `iop:(real^2->complex)->real^2^2->complex`; ARL4_HPZ] ARL_I_SUPPORT) THEN
     ANTS_TAC THENL
      [BETA_TAC THEN REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_2]
        THEN
       REPEAT CONJ_TAC THENL
        [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
         FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
         EXISTS_TAC `k:real^(2,N)finite_sum->bool` THEN REPEAT CONJ_TAC THEN
           FIRST_ASSUM ACCEPT_TAC;
         USE_THEN "psym" (fun th -> MATCH_ACCEPT_TAC(GEN_ALL(CONJUNCT1(SPEC_ALL
           th))));
         USE_THEN "psym" (fun th -> MATCH_ACCEPT_TAC(GEN_ALL(CONJUNCT2(SPEC_ALL
           th))))];
       ALL_TAC] THEN
     BETA_TAC THEN REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
     DISCH_THEN(LABEL_TAC "gsu") THEN
     MP_TAC(ISPEC ARL4_HPZ ARL_SLICES) THEN
     ANTS_TAC THENL
      [BETA_TAC THEN CONJ_TAC THENL
        [FIRST_ASSUM ACCEPT_TAC; EXISTS_TAC `k:real^(2,N)finite_sum->bool` THEN
          CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
       ALL_TAC] THEN
     DISCH_THEN(MP_TAC o SPEC `p:real^N` o CONJUNCT1) THEN
     BETA_TAC THEN REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
     DISCH_THEN(LABEL_TAC "hpp") THEN
     MP_TAC(ISPECL [`(iop:(real^2->complex)->real^2^2->complex) \v:real^2.
       (W:(real^1->complex)->real^1->complex) (\u.
       (H:real^(2,N)finite_sum->complex)(pastecart (vector[(drop u + (v$1 -
       v$2)) / &2; (drop u - (v$1 - v$2)) / &2]) (p:real^N))) (lift((v$1 + v$2)
       pow 2))`;
                    `\q:real^(4,N)finite_sum.
                      (iop:(real^2->complex)->real^2^2->complex) (\v:real^2.
                      (W:(real^1->complex)->real^1->complex) (\u.
                      (H:real^(2,N)finite_sum->complex)(pastecart (vector[(drop
                      u + (v$1 - v$2)) / &2; (drop u - (v$1 - v$2)) / &2])
                      (sndcart q))) (lift((v$1 + v$2) pow 2))) (ring_mat2
                      ((fstcart q:real^4)$1) ((fstcart q:real^4)$2) ((fstcart
                      q:real^4)$3) ((fstcart q:real^4)$4))`;
                    `a1:real`; `a2:real`; `p:real^N`] ARL_SPLIT_ONE) THEN
     ANTS_TAC THENL
      [REPEAT CONJ_TAC THENL
        [USE_THEN "id" (fun id -> REWRITE_TAC[MATCH_MP ARL_I_SO2 id]);
         FIRST_ASSUM ACCEPT_TAC;
         MATCH_MP_TAC ARL_SMOOTH_CONT THEN USE_THEN "gsm" ACCEPT_TAC;
         BETA_TAC THEN
         USE_THEN "gsu" (X_CHOOSE_THEN `k4:real^(4,N)finite_sum->bool`
           STRIP_ASSUME_TAC) THEN
         EXISTS_TAC `k4:real^(4,N)finite_sum->bool` THEN CONJ_TAC THEN
           FIRST_ASSUM ACCEPT_TAC;
         GEN_TAC THEN BETA_TAC THEN REWRITE_TAC[FSTCART_PASTECART;
           SNDCART_PASTECART; VECTOR_4];
         GEN_TAC THEN USE_THEN "id" (fun id -> REWRITE_TAC[id]) THEN
         REWRITE_TAC[DET_2; RING_MAT2_COMPONENT; REAL_MUL_RZERO; REAL_SUB_RZERO;
                     REAL_RING `(--x:real) pow 2 = x pow 2`]];
       ALL_TAC] THEN
     DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
     MP_TAC(ISPECL [`W:(real^1->complex)->real^1->complex`;
       `abi:(real^1->complex)->real^1->complex`;
       `iop:(real^2->complex)->real^2^2->complex`; `\v:real^2.
       (W:(real^1->complex)->real^1->complex) (\u.
       (H:real^(2,N)finite_sum->complex)(pastecart (vector[(drop u + (v$1 -
       v$2)) / &2; (drop u - (v$1 - v$2)) / &2]) (p:real^N))) (lift((v$1 + v$2)
       pow 2))`] ARL_I_SPLIT) THEN
     ANTS_TAC THENL
      [BETA_TAC THEN REWRITE_TAC[VECTOR_2] THEN REPEAT CONJ_TAC THENL
        [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
         FIRST_ASSUM ACCEPT_TAC;
         USE_THEN "hpp" (ACCEPT_TAC o CONJUNCT1); USE_THEN "hpp" (ACCEPT_TAC o
           CONJUNCT2);
         USE_THEN "psym" (fun th -> MATCH_ACCEPT_TAC(GEN_ALL(CONJUNCT1(SPEC_ALL
           th))));
         USE_THEN "psym" (fun th -> MATCH_ACCEPT_TAC(GEN_ALL(CONJUNCT2(SPEC_ALL
           th))))];
       ALL_TAC] THEN
     DISCH_THEN(MP_TAC o SPECL [`a1:real`; `a2:real`]) THEN
     ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
     BETA_TAC THEN REWRITE_TAC[VECTOR_2] THEN DISCH_THEN(fun th ->
       REWRITE_TAC[th]) THEN
     MP_TAC(ISPECL [`W:(real^1->complex)->real^1->complex`;
       `H:real^(2,N)finite_sum->complex`] ARL_HP_ODD) THEN
     ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
       EXISTS_TAC `k:real^(2,N)finite_sum->bool` THEN CONJ_TAC THEN FIRST_ASSUM
         ACCEPT_TAC;
       ALL_TAC] THEN
     DISCH_THEN(fun th -> MATCH_ACCEPT_TAC(GSYM th))]]);;

