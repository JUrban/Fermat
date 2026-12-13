(* ========================================================================= *)
(* Change of variables for the orbital-integral charts of GL_2(R): the split *)
(* product                                                                   *)
(* chart (a1,a2,th,x) and the elliptic product charts (r,th,y,x) push their  *)
(* densities forward to Lebesgue measure on the open sets of 2 x 2 real      *)
(* matrices (flattened to real^4: m00, m01, m10, m11) that they cover, up to *)
(* a null set; general tools: derivative rules in lift form (DIFF_LIFT_TAC)  *)
(* and CHART_PUSHFORWARD_DENSITY_BOREL_EQ (injective C^1 charts with a       *)
(* positive continuous Jacobian density).                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 18 of the 22 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Multivariate/measure.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/determinants.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Library/card.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/matrix_groups.ml";;
needs "Algebra/completion.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/integral.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/classgroup_group.ml";;
needs "FLT/measurespace.ml";;
needs "FLT/measureintegral.ml";;
needs "FLT/measureproduct.ml";;
needs "FLT/haarquotient.ml";;
needs "FLT/haarconstruct.ml";;
needs "FLT/realmatrices.ml";;
needs "FLT/gltopology.ml";;
needs "FLT/archcentrhaar.ml";;
type_invention_error := true;;

let archorbreal_saved_interface = !the_interface;;

prioritize_real();;

let HAS_DERIVATIVE_LIFT_COS_SIN_COMPONENT = prove
 (`!k (p:real^N).
     ((\x. lift(cos(x$k))) has_derivative (\h. --sin(p$k) % lift(h$k))) (at p)
         /\
     ((\x. lift(sin(x$k))) has_derivative (\h. cos(p$k) % lift(h$k))) (at p)`,
  REPEAT GEN_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`\x:real^N. lift(x$k)`; `lift o cos o drop`;
                   `\h:real^N. lift(h$k)`; `\h:real^1. --sin((p:real^N)$k) % h`;
                   `p:real^N`] DIFF_CHAIN_AT);
    MP_TAC(ISPECL [`\x:real^N. lift(x$k)`; `lift o sin o drop`;
                   `\h:real^N. lift(h$k)`; `\h:real^1. cos((p:real^N)$k) % h`;
                   `p:real^N`] DIFF_CHAIN_AT)] THEN
  REWRITE_TAC[HAS_DERIVATIVE_LIFT_COMPONENT] THEN
  REWRITE_TAC[GSYM HAS_REAL_FRECHET_DERIVATIVE_AT; HAS_REAL_DERIVATIVE_COS;
              HAS_REAL_DERIVATIVE_SIN] THEN
  REWRITE_TAC[o_DEF; LIFT_DROP]);;

let HAS_DERIVATIVE_LIFT_RULES_AT = prove
 (`!p:real^N.
     (!c. ((\x:real^N. lift c) has_derivative (\h. lift(&0))) (at p)) /\
     (!k. ((\x:real^N. lift(x$k)) has_derivative (\h. lift(h$k))) (at p)) /\
     (!k. ((\x:real^N. lift(cos(x$k))) has_derivative
           (\h. lift(--sin(p$k) * h$k))) (at p)) /\
     (!k. ((\x:real^N. lift(sin(x$k))) has_derivative
           (\h. lift(cos(p$k) * h$k))) (at p)) /\
     (!f f'. ((\x. lift(f x)) has_derivative (\h. lift(f' h))) (at p)
             ==> ((\x. lift(--(f x))) has_derivative (\h. lift(--(f' h))))
                 (at p)) /\
     (!f f' g g'.
        ((\x. lift(f x)) has_derivative (\h. lift(f' h))) (at p) /\
        ((\x. lift(g x)) has_derivative (\h. lift(g' h))) (at p)
        ==> ((\x. lift(f x + g x)) has_derivative (\h. lift(f' h + g' h)))
            (at p)) /\
     (!f f' g g'.
        ((\x. lift(f x)) has_derivative (\h. lift(f' h))) (at p) /\
        ((\x. lift(g x)) has_derivative (\h. lift(g' h))) (at p)
        ==> ((\x. lift(f x - g x)) has_derivative (\h. lift(f' h - g' h)))
            (at p)) /\
     (!f f' g g'.
        ((\x. lift(f x)) has_derivative (\h. lift(f' h))) (at p) /\
        ((\x. lift(g x)) has_derivative (\h. lift(g' h))) (at p)
        ==> ((\x. lift(f x * g x)) has_derivative
             (\h. lift(f p * g' h + f' h * g p))) (at p))`,
  GEN_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[LIFT_NUM; HAS_DERIVATIVE_CONST];
    REWRITE_TAC[HAS_DERIVATIVE_LIFT_COMPONENT];
    GEN_TAC THEN REWRITE_TAC[LIFT_CMUL] THEN
    REWRITE_TAC[HAS_DERIVATIVE_LIFT_COS_SIN_COMPONENT];
    GEN_TAC THEN REWRITE_TAC[LIFT_CMUL] THEN
    REWRITE_TAC[HAS_DERIVATIVE_LIFT_COS_SIN_COMPONENT];
    REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_NEG] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP HAS_DERIVATIVE_NEG) THEN REWRITE_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_ADD] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP HAS_DERIVATIVE_ADD o
      CONJ (ASSUME `((\x. lift((f:real^N->real) x)) has_derivative
                     (\h. lift(f' h))) (at p)`)) THEN REWRITE_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_SUB] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP HAS_DERIVATIVE_SUB o
      CONJ (ASSUME `((\x. lift((f:real^N->real) x)) has_derivative
                     (\h. lift(f' h))) (at p)`)) THEN REWRITE_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_ADD; LIFT_CMUL] THEN
    MP_TAC(ISPECL [`f:real^N->real`; `f':real^N->real`;
                   `\x:real^N. lift(g x)`; `\h:real^N. lift(g' h)`;
                   `p:real^N`] HAS_DERIVATIVE_MUL_AT) THEN
    ASM_REWRITE_TAC[o_DEF]]);;

let HAS_DERIVATIVE_LIFT_INV_COMPONENT_AT = prove
 (`!(p:real^N) k.
     ~(p$k = &0)
     ==> ((\x:real^N. lift(inv(x$k))) has_derivative
          (\h. lift(--inv(p$k pow 2) * h$k))) (at p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_CMUL] THEN
  MP_TAC(ISPECL [`\x:real^N. lift(x$k)`; `lift o inv o drop`;
                 `\h:real^N. lift(h$k)`; `\h:real^1. --inv((p:real^N)$k pow 2)
                     % h`;
                 `p:real^N`] DIFF_CHAIN_AT) THEN
  REWRITE_TAC[HAS_DERIVATIVE_LIFT_COMPONENT] THEN
  REWRITE_TAC[GSYM HAS_REAL_FRECHET_DERIVATIVE_AT] THEN
  ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_INV_BASIC] THEN
  REWRITE_TAC[o_DEF; LIFT_DROP]);;

(* ML tactic DIFF_LIFT_TAC: (\x. lift e) has_derivative at p, e from x$k,
    cos/sin/inv. *)
let DIFF_LIFT_TAC =
  let rules p = CONJUNCTS(ISPEC p HAS_DERIVATIVE_LIFT_RULES_AT) in
  let dbody th = rand(body(rand(rator(concl th)))) in
  let bin r x h a b tha thb =
    let th = BETA_RULE(ISPECL [mk_abs(x,a); mk_abs(h,dbody tha);
                               mk_abs(x,b); mk_abs(h,dbody thb)] r) in
    MP th (CONJ tha thb) in
  let rec df rs x h e =
    let [rc; rk; rcos; rsin; rneg; radd; rsub; rmul] = rs in
    if not (vfree_in x e) then ISPEC e rc else
    match e with
      Comb(Comb(Const("$",_),y),k) when y = x -> ISPEC k rk
    | Comb(Const("cos",_),Comb(Comb(Const("$",_),y),k)) when y = x -> ISPEC k
        rcos
    | Comb(Const("sin",_),Comb(Comb(Const("$",_),y),k)) when y = x -> ISPEC k
        rsin
    | Comb(Const("real_neg",_),a) ->
        let tha = df rs x h a in
        MP (BETA_RULE(ISPECL [mk_abs(x,a); mk_abs(h,dbody tha)] rneg)) tha
    | Comb(Const("real_inv",_),Comb(Comb(Const("$",_),y),k)) when y = x ->
        let p = rand(rand(snd(dest_forall(concl rc)))) in
        UNDISCH(ISPECL [p; k] HAS_DERIVATIVE_LIFT_INV_COMPONENT_AT)
    | Comb(Comb(Const("real_add",_),a),b) -> bin radd x h a b (df rs x h a) (df
        rs x h b)
    | Comb(Comb(Const("real_sub",_),a),b) -> bin rsub x h a b (df rs x h a) (df
        rs x h b)
    | Comb(Comb(Const("real_mul",_),a),b) -> bin rmul x h a b (df rs x h a) (df
        rs x h b)
    | _ -> failwith ("DIFF_LIFT_TAC: " ^ string_of_term e) in
  fun (asl,w) ->
    let f = rand(rator(rator w)) and net = rand w in
    let p = rand net in
    let x,bd = dest_abs f in
    let h = mk_var("h",type_of x) in
    let th = df (rules p) x h (rand bd) in
    (MP_TAC th THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
     REWRITE_TAC[FUN_EQ_THM]) (asl,w);;

let SPLIT_PRODUCT_REAL4_HAS_DERIVATIVE = prove
 (`!p:real^4.
     ((\x:real^4. vector[x$1 * cos(x$3) + x$1 * x$4 * sin(x$3);
                         x$1 * x$4 * cos(x$3) - x$1 * sin(x$3);
                         x$2 * sin(x$3); x$2 * cos(x$3)]:real^4)
      has_derivative
      (\h. (vector[vector[cos(p$3) + p$4 * sin(p$3); &0;
                          p$1 * p$4 * cos(p$3) - p$1 * sin(p$3); p$1 *
                              sin(p$3)];
                   vector[p$4 * cos(p$3) - sin(p$3); &0;
                          --(p$1 * p$4 * sin(p$3)) - p$1 * cos(p$3); p$1 *
                              cos(p$3)];
                   vector[&0; sin(p$3); p$2 * cos(p$3); &0];
                   vector[&0; cos(p$3); --(p$2 * sin(p$3)); &0]]:real^4^4) **
                       h))
     (at p)`,
  GEN_TAC THEN ONCE_REWRITE_TAC[HAS_DERIVATIVE_COMPONENTWISE_AT] THEN
  REWRITE_TAC[DIMINDEX_4; FORALL_4; VECTOR_4] THEN
  SIMP_TAC[matrix_vector_mul; LAMBDA_BETA; DIMINDEX_4; ARITH; SUM_4; VECTOR_4]
      THEN
  REPEAT CONJ_TAC THEN DIFF_LIFT_TAC THEN GEN_TAC THEN
  REWRITE_TAC[LIFT_EQ] THEN CONV_TAC REAL_RING);;

let SPLIT_PRODUCT_REAL4_DET = prove
 (`!p:real^4.
     det(matrix(\h:real^4.
       (vector[vector[cos(p$3) + p$4 * sin(p$3); &0;
                      p$1 * p$4 * cos(p$3) - p$1 * sin(p$3); p$1 * sin(p$3)];
               vector[p$4 * cos(p$3) - sin(p$3); &0;
                      --(p$1 * p$4 * sin(p$3)) - p$1 * cos(p$3); p$1 *
                          cos(p$3)];
               vector[&0; sin(p$3); p$2 * cos(p$3); &0];
               vector[&0; cos(p$3); --(p$2 * sin(p$3)); &0]]:real^4^4) ** h)) =
     --(p$1 * p$2)`,
  GEN_TAC THEN REWRITE_TAC[MATRIX_OF_MATRIX_VECTOR_MUL; DET_4; VECTOR_4] THEN
  MP_TAC(SPEC `(p:real^4)$3` SIN_CIRCLE) THEN CONV_TAC REAL_RING);;

let SPLIT_PRODUCT_REAL4_INJECTIVE = prove
 (`!p q:real^4.
     (~(p$1 * p$2 = &0) /\ &0 < p$3 /\ p$3 < pi) /\
     (~(q$1 * q$2 = &0) /\ &0 < q$3 /\ q$3 < pi) /\
     (vector[p$1 * cos(p$3) + p$1 * p$4 * sin(p$3);
             p$1 * p$4 * cos(p$3) - p$1 * sin(p$3);
             p$2 * sin(p$3); p$2 * cos(p$3)]:real^4) =
     vector[q$1 * cos(q$3) + q$1 * q$4 * sin(q$3);
            q$1 * q$4 * cos(q$3) - q$1 * sin(q$3);
            q$2 * sin(q$3); q$2 * cos(q$3)]
     ==> p = q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4] THEN
  REWRITE_TAC[REAL_ENTIRE; DE_MORGAN_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < sin((p:real^4)$3) /\ &0 < sin((q:real^4)$3)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[SIN_POS_PI]; ALL_TAC] THEN
  SUBGOAL_THEN `abs((p:real^4)$2) = abs((q:real^4)$2)` MP_TAC THENL
   [REWRITE_TAC[REAL_EQ_SQUARE_ABS] THEN
    MP_TAC(SPEC `(p:real^4)$3` SIN_CIRCLE) THEN
    MP_TAC(SPEC `(q:real^4)$3` SIN_CIRCLE) THEN
    UNDISCH_TAC `(p:real^4)$2 * sin(p$3) = (q:real^4)$2 * sin(q$3)` THEN
    UNDISCH_TAC `(p:real^4)$2 * cos(p$3) = (q:real^4)$2 * cos(q$3)` THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_TAC o MATCH_MP (REAL_ARITH
    `abs(x:real) = abs y ==> x = y \/ x = --y`)) THENL
   [ALL_TAC;
    UNDISCH_TAC `(p:real^4)$2 * sin(p$3) = (q:real^4)$2 * sin(q$3)` THEN
    ASM_REWRITE_TAC[REAL_ARITH `--(y:real) * s = y * t <=> y * (s + t) = &0`]
        THEN
    REWRITE_TAC[REAL_ENTIRE] THEN
    ASM_SMT_TAC[REAL_NEG_EQ_0; REAL_LT_ADD; REAL_LT_IMP_NZ]] THEN
  SUBGOAL_THEN `sin((p:real^4)$3) = sin((q:real^4)$3) /\ cos(p$3) = cos(q$3)`
    STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_EQ_MUL_LCANCEL]; ALL_TAC] THEN
  SUBGOAL_THEN `(p:real^4)$3 = (q:real^4)$3` ASSUME_TAC THENL
   [MATCH_MP_TAC COS_INJ_PI THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `(p:real^4)$1 = (q:real^4)$1` ASSUME_TAC THENL
   [MP_TAC(SPEC `(q:real^4)$3` SIN_CIRCLE) THEN
    UNDISCH_TAC `(p:real^4)$1 * cos(p$3) + p$1 * p$4 * sin(p$3) =
                 (q:real^4)$1 * cos(q$3) + q$1 * q$4 * sin(q$3)` THEN
    UNDISCH_TAC `(p:real^4)$1 * p$4 * cos(p$3) - p$1 * sin(p$3) =
                 (q:real^4)$1 * q$4 * cos(q$3) - q$1 * sin(q$3)` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(p:real^4)$1 * cos(p$3) + p$1 * p$4 * sin(p$3) =
               (q:real^4)$1 * cos(q$3) + q$1 * q$4 * sin(q$3)` THEN
  ASM_REWRITE_TAC[REAL_EQ_ADD_LCANCEL; GSYM REAL_MUL_ASSOC] THEN
  ASM_SIMP_TAC[REAL_EQ_MUL_LCANCEL; REAL_EQ_MUL_RCANCEL; REAL_LT_IMP_NZ]);;

let SPLIT_PRODUCT_REAL4_IMAGE = prove
 (`IMAGE (\x:real^4. vector[x$1 * cos(x$3) + x$1 * x$4 * sin(x$3);
                            x$1 * x$4 * cos(x$3) - x$1 * sin(x$3);
                            x$2 * sin(x$3); x$2 * cos(x$3)]:real^4)
         {p:real^4 | ~(p$1 * p$2 = &0) /\ &0 < p$3 /\ p$3 < pi} =
   {y:real^4 | ~(y$1 * y$4 - y$2 * y$3 = &0) /\ ~(y$3 = &0)}`,
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `y:real^4` THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `p:real^4` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[VECTOR_4] THEN
    SUBGOAL_THEN `&0 < sin((p:real^4)$3)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[SIN_POS_PI]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(SPEC `(p:real^4)$3` SIN_CIRCLE) THEN
      UNDISCH_TAC `~((p:real^4)$1 * p$2 = &0)` THEN CONV_TAC REAL_RING;
      REWRITE_TAC[REAL_ENTIRE; DE_MORGAN_THM] THEN
      ASM_MESON_TAC[REAL_ENTIRE; REAL_LT_IMP_NZ]];
    ALL_TAC] THEN
  STRIP_TAC THEN
  ABBREV_TAC `r = sqrt((y:real^4)$3 pow 2 + y$4 pow 2)` THEN
  SUBGOAL_THEN `&0 < (r:real)` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN MATCH_MP_TAC SQRT_POS_LT THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < (a:real) /\ &0 <= b ==> &0 < a + b`) THEN
    ASM_REWRITE_TAC[REAL_LT_POW_2; REAL_LE_POW_2]; ALL_TAC] THEN
  SUBGOAL_THEN `r pow 2 = (y:real^4)$3 pow 2 + y$4 pow 2` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN MATCH_MP_TAC SQRT_POW_2 THEN
    MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
  ABBREV_TAC `(b:real) = if &0 < (y:real^4)$3 then r else --r` THEN
  SUBGOAL_THEN `&0 < (y:real^4)$3 * b` ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_MUL_POS_LT] THEN
    ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `b pow 2 = (y:real^4)$3 pow 2 + y$4 pow 2` ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_POW_NEG;
       ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((b:real) = &0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_MUL_RZERO; REAL_LT_REFL]; ALL_TAC] THEN
  ABBREV_TAC `s = (y:real^4)$3 / b` THEN ABBREV_TAC `c = (y:real^4)$4 / b` THEN
  SUBGOAL_THEN `(y:real^4)$3 = b * s /\ (y:real^4)$4 = b * c` STRIP_ASSUME_TAC
      THENL
   [MAP_EVERY EXPAND_TAC ["s"; "c"] THEN ASM_SIMP_TAC[REAL_DIV_LMUL]; ALL_TAC]
       THEN
  SUBGOAL_THEN `&0 < (s:real)` ASSUME_TAC THENL
   [SUBGOAL_THEN `s = ((y:real^4)$3 * b) / (b * b)` SUBST1_TAC THENL
     [EXPAND_TAC "s" THEN UNDISCH_TAC `~((b:real) = &0)` THEN CONV_TAC
         REAL_FIELD;
      MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[REAL_LT_SQUARE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:real) pow 2 + c pow 2 = &1` ASSUME_TAC THENL
   [UNDISCH_TAC `b pow 2 = (y:real^4)$3 pow 2 + y$4 pow 2` THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~((b:real) = &0)` THEN CONV_TAC
        REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `--(&1) < (c:real) /\ c < &1` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `abs((c:real)) < abs(&1)` MP_TAC THENL
     [REWRITE_TAC[REAL_LT_SQUARE_ABS; REAL_POW_ONE] THEN
      MP_TAC(SPECL [`s:real`; `2`] REAL_POW_LT) THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(s:real) pow 2 + c pow 2 = &1` THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(&1 - c pow 2) = s` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_UNIQUE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~((y:real^4)$1 * c - y$2 * s = &0)` ASSUME_TAC THENL
   [UNDISCH_TAC `~((y:real^4)$1 * y$4 - y$2 * y$3 = &0)` THEN
    ASM_REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[REAL_ARITH `y1 * (b:real) * c - y2 * b * s = b * (y1 * c -
        y2 *
        s)`;
                    REAL_MUL_RZERO]; ALL_TAC] THEN
  EXISTS_TAC `vector[(y:real^4)$1 * c - y$2 * s; b; acs c;
                     (y$1 * s + y$2 * c) / (y$1 * c - y$2 * s)]:real^4` THEN
  REWRITE_TAC[VECTOR_4; CART_EQ; DIMINDEX_4; FORALL_4] THEN
  ASM_SIMP_TAC[COS_ACS; SIN_ACS; REAL_LT_IMP_LE; ACS_BOUNDS_LT; REAL_ENTIRE]
      THEN
  REPEAT CONJ_TAC THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The pushforward of abs(a1 * a2) da1 da2 dth dx (a1 * a2 <> 0, 0 <         *)
(* th < pi) along (a1,a2,th,x) |-> UT(a1,a2,a1 x) * rotation(th)^-1 is       *)
(* Lebesgue measure on {det <> 0, m10 <> 0}, on the Borel sets (sets,        *)
(* finiteness and values).                                                   *)
(* ------------------------------------------------------------------------- *)

let ELLIPTIC_PRODUCT_REAL4_HAS_DERIVATIVE = prove
 (`!p:real^4.
     ~(p$3 = &0)
     ==> ((\x:real^4. vector[x$1 * cos(x$2) / x$3;
                             x$1 * sin(x$2) - x$1 * cos(x$2) * x$4 / x$3;
                             --(x$1 * sin(x$2)) / x$3;
                             x$1 * cos(x$2) + x$1 * sin(x$2) * x$4 /
                                 x$3]:real^4)
          has_derivative
          (\h. (vector
            [vector[cos(p$2) / p$3; --(p$1 * sin(p$2)) / p$3;
                    --(p$1 * cos(p$2)) / p$3 pow 2; &0];
             vector[sin(p$2) - cos(p$2) * p$4 / p$3;
                    p$1 * cos(p$2) + p$1 * sin(p$2) * p$4 / p$3;
                    p$1 * cos(p$2) * p$4 / p$3 pow 2; --(p$1 * cos(p$2)) / p$3];
             vector[--(sin(p$2)) / p$3; --(p$1 * cos(p$2)) / p$3;
                    p$1 * sin(p$2) / p$3 pow 2; &0];
             vector[cos(p$2) + sin(p$2) * p$4 / p$3;
                    --(p$1 * sin(p$2)) + p$1 * cos(p$2) * p$4 / p$3;
                    --(p$1 * sin(p$2) * p$4) / p$3 pow 2; p$1 * sin(p$2) / p$3]]
             :real^4^4) ** h))
         (at p)`,
  GEN_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC[HAS_DERIVATIVE_COMPONENTWISE_AT]
      THEN
  REWRITE_TAC[DIMINDEX_4; FORALL_4; VECTOR_4] THEN
  SIMP_TAC[matrix_vector_mul; LAMBDA_BETA; DIMINDEX_4; ARITH; SUM_4; VECTOR_4]
      THEN
  REWRITE_TAC[real_div] THEN REPEAT CONJ_TAC THEN DIFF_LIFT_TAC THEN GEN_TAC
      THEN
  REWRITE_TAC[LIFT_EQ] THEN UNDISCH_TAC `~((p:real^4)$3 = &0)` THEN
  CONV_TAC REAL_FIELD);;

let ELLIPTIC_PRODUCT_REAL4_DET = prove
 (`!p:real^4.
     ~(p$3 = &0)
     ==> det(matrix(\h:real^4. (vector
            [vector[cos(p$2) / p$3; --(p$1 * sin(p$2)) / p$3;
                    --(p$1 * cos(p$2)) / p$3 pow 2; &0];
             vector[sin(p$2) - cos(p$2) * p$4 / p$3;
                    p$1 * cos(p$2) + p$1 * sin(p$2) * p$4 / p$3;
                    p$1 * cos(p$2) * p$4 / p$3 pow 2; --(p$1 * cos(p$2)) / p$3];
             vector[--(sin(p$2)) / p$3; --(p$1 * cos(p$2)) / p$3;
                    p$1 * sin(p$2) / p$3 pow 2; &0];
             vector[cos(p$2) + sin(p$2) * p$4 / p$3;
                    --(p$1 * sin(p$2)) + p$1 * cos(p$2) * p$4 / p$3;
                    --(p$1 * sin(p$2) * p$4) / p$3 pow 2; p$1 * sin(p$2) / p$3]]
             :real^4^4) ** h)) =
         p$1 pow 3 / p$3 pow 4`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[MATRIX_OF_MATRIX_VECTOR_MUL; DET_4; VECTOR_4] THEN
  MP_TAC(SPEC `(p:real^4)$2` SIN_CIRCLE) THEN
  UNDISCH_TAC `~((p:real^4)$3 = &0)` THEN CONV_TAC REAL_FIELD);;

let ELLIPTIC_PRODUCT_REAL4_INJECTIVE = prove
 (`!p q:real^4.
     (&0 < p$1 /\ &0 < p$3 /\ &0 < p$2 /\ p$2 < &2 * pi) /\
     (&0 < q$1 /\ &0 < q$3 /\ &0 < q$2 /\ q$2 < &2 * pi) /\
     (vector[p$1 * cos(p$2) / p$3;
             p$1 * sin(p$2) - p$1 * cos(p$2) * p$4 / p$3;
             --(p$1 * sin(p$2)) / p$3;
             p$1 * cos(p$2) + p$1 * sin(p$2) * p$4 / p$3]:real^4) =
     vector[q$1 * cos(q$2) / q$3;
            q$1 * sin(q$2) - q$1 * cos(q$2) * q$4 / q$3;
            --(q$1 * sin(q$2)) / q$3;
            q$1 * cos(q$2) + q$1 * sin(q$2) * q$4 / q$3]
     ==> p = q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~((p:real^4)$3 = &0) /\ ~((q:real^4)$3 = &0) /\
                ~((p:real^4)$1 = &0) /\ ~((q:real^4)$1 = &0)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[REAL_LT_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `(p:real^4)$1 / p$3 = (q:real^4)$1 / q$3` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 < (a:real) /\ &0 < b /\ abs a = abs b ==> a =
       b`) THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_EQ_SQUARE_ABS] THEN
    MP_TAC(SPEC `(p:real^4)$2` SIN_CIRCLE) THEN
    MP_TAC(SPEC `(q:real^4)$2` SIN_CIRCLE) THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_neg o concl))) THEN
    CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `sin((p:real^4)$2) = sin((q:real^4)$2) /\ cos(p$2) = cos(q$2)`
    STRIP_ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_neg o concl))) THEN
    CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `(p:real^4)$2 = (q:real^4)$2` ASSUME_TAC THENL
   [MATCH_MP_TAC SIN_COS_INJ THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `(q:real^4)$2` SIN_CIRCLE) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_neg o concl))) THEN
  CONV_TAC REAL_FIELD);;

let SIN_COS_EXISTS_OPEN_0_2PI = prove
 (`!c s. c pow 2 + s pow 2 = &1 /\ ~(s = &0 /\ &0 < c)
         ==> ?t. &0 < t /\ t < &2 * pi /\ cos t = c /\ sin t = s`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP CIRCLE_SINCOS) THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `t0:real` SINCOS_PRINCIPAL_VALUE) THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:real` STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `&0 < (t1:real)` THENL
   [EXISTS_TAC `t1:real` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC PI_POS THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `(t1:real) = &0` THENL
   [SUBGOAL_THEN `(s:real) = &0 /\ (c:real) = &1` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SIN_0; COS_0]; ASM_MESON_TAC[REAL_LT_01]];
    ALL_TAC] THEN
  EXISTS_TAC `t1 + &2 * pi` THEN
  ASM_REWRITE_TAC[SIN_PERIODIC; COS_PERIODIC] THEN
  MP_TAC PI_POS THEN ASM_REAL_ARITH_TAC);;

let ELLIPTIC_PRODUCT_REAL4_IMAGE_SUBSET = prove
 (`!p:real^4. &0 < p$1 /\ &0 < p$3 /\ &0 < p$2 /\ p$2 < &2 * pi
   ==> &0 < (p$1 * cos(p$2) / p$3) *
            (p$1 * cos(p$2) + p$1 * sin(p$2) * p$4 / p$3) -
            (p$1 * sin(p$2) - p$1 * cos(p$2) * p$4 / p$3) *
            (--(p$1 * sin(p$2)) / p$3) /\
       ~(--(p$1 * sin(p$2)) / p$3 = &0 /\ &0 < p$1 * cos(p$2) / p$3)`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((p:real^4)$3 = &0) /\ ~((p:real^4)$1 = &0)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[REAL_LT_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(SPEC `(p:real^4)$2` SIN_CIRCLE) THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `((p:real^4)$1 * cos(p$2) / p$3) *
      (p$1 * cos(p$2) + p$1 * sin(p$2) * p$4 / p$3) -
      (p$1 * sin(p$2) - p$1 * cos(p$2) * p$4 / p$3) *
      (--(p$1 * sin(p$2)) / p$3) = p$1 pow 2 / p$3` SUBST1_TAC THENL
     [REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC REAL_FIELD;
      ASM_SIMP_TAC[REAL_LT_DIV; REAL_POW_LT]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_DIV_EQ_0; REAL_NEG_EQ_0; REAL_ENTIRE] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `cos((p:real^4)$2) = &1 \/ cos(p$2) = -- &1` MP_TAC THENL
   [UNDISCH_TAC `sin((p:real^4)$2) pow 2 + cos(p$2) pow 2 = &1` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  STRIP_TAC THENL
   [MP_TAC(SPECL [`(p:real^4)$2`; `&0:real`] SIN_COS_INJ) THEN
    ASM_REWRITE_TAC[SIN_0; COS_0; REAL_SUB_RZERO] THEN
    UNDISCH_TAC `&0 < (p:real^4)$2` THEN UNDISCH_TAC `(p:real^4)$2 < &2 * pi`
        THEN
    REAL_ARITH_TAC;
    UNDISCH_TAC `&0 < (p:real^4)$1 * cos(p$2) / p$3` THEN
    ASM_REWRITE_TAC[real_div; REAL_MUL_RNEG; REAL_MUL_RID] THEN
    MP_TAC(SPECL [`(p:real^4)$1`; `inv((p:real^4)$3)`] REAL_LT_MUL) THEN
    ASM_SIMP_TAC[REAL_LT_INV_EQ] THEN REAL_ARITH_TAC]);;

let ELLIPTIC_PRODUCT_REAL4_IMAGE = prove
 (`IMAGE (\x:real^4. vector[x$1 * cos(x$2) / x$3;
                            x$1 * sin(x$2) - x$1 * cos(x$2) * x$4 / x$3;
                            --(x$1 * sin(x$2)) / x$3;
                            x$1 * cos(x$2) + x$1 * sin(x$2) * x$4 / x$3]:real^4)
         {p:real^4 | &0 < p$1 /\ &0 < p$3 /\ &0 < p$2 /\ p$2 < &2 * pi} =
   {y:real^4 | &0 < y$1 * y$4 - y$2 * y$3 /\ ~(y$3 = &0 /\ &0 < y$1)}`,
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `y:real^4` THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `p:real^4` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[VECTOR_4] THEN
    MATCH_MP_TAC ELLIPTIC_PRODUCT_REAL4_IMAGE_SUBSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN
  ABBREV_TAC `rho = sqrt((y:real^4)$1 pow 2 + y$3 pow 2)` THEN
  SUBGOAL_THEN `~((y:real^4)$1 = &0 /\ y$3 = &0)` ASSUME_TAC THENL
   [STRIP_TAC THEN UNDISCH_TAC `&0 < (y:real^4)$1 * y$4 - y$2 * y$3` THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < rho /\ rho pow 2 = (y:real^4)$1 pow 2 + y$3 pow 2`
    STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "rho" THEN CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN
      FIRST_X_ASSUM(DISJ_CASES_TAC o REWRITE_RULE[DE_MORGAN_THM]) THENL
       [MATCH_MP_TAC(REAL_ARITH `&0 < (a:real) /\ &0 <= b ==> &0 < a + b`);
        MATCH_MP_TAC(REAL_ARITH `&0 <= (a:real) /\ &0 < b ==> &0 < a + b`)] THEN
      ASM_REWRITE_TAC[REAL_LT_POW_2; REAL_LE_POW_2];
      MATCH_MP_TAC SQRT_POW_2 THEN MATCH_MP_TAC REAL_LE_ADD THEN
      REWRITE_TAC[REAL_LE_POW_2]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`(y:real^4)$1 / rho`; `--((y:real^4)$3) / rho`]
    SIN_COS_EXISTS_OPEN_0_2PI) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `rho pow 2 = (y:real^4)$1 pow 2 + y$3 pow 2` THEN
      UNDISCH_TAC `&0 < (rho:real)` THEN CONV_TAC REAL_FIELD;
      ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_MUL_LZERO; REAL_DIV_EQ_0;
          REAL_NEG_EQ_0;
                   REAL_LT_IMP_NZ]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `d = (y:real^4)$1 * y$4 - y$2 * y$3` THEN
  SUBGOAL_THEN `&0 < (d:real)` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `vector[d / rho; t; d / rho pow 2;
                     (sin t * (y:real^4)$4 - cos t * y$2) / rho]:real^4` THEN
  REWRITE_TAC[VECTOR_4; CART_EQ; DIMINDEX_4; FORALL_4] THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_POW_LT] THEN
  SUBGOAL_THEN `~((rho:real) = &0) /\ ~((d:real) = &0)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_IMP_NZ]; ALL_TAC] THEN
  UNDISCH_TAC `cos t = (y:real^4)$1 / rho` THEN
  UNDISCH_TAC `sin t = --((y:real^4)$3) / rho` THEN
  UNDISCH_TAC `(y:real^4)$1 * y$4 - y$2 * y$3 = d` THEN
  UNDISCH_TAC `rho pow 2 = (y:real^4)$1 pow 2 + y$3 pow 2` THEN
  UNDISCH_TAC `&0 < (d:real)` THEN UNDISCH_TAC `&0 < (rho:real)` THEN
  CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The pushforward of r^3 / y^4 dr dth dy dx (r > 0, y > 0, 0 < th < 2 pi)   *)
(* along (r,th,y,x) |-> r [cos th, sin th; -sin th, cos th] [y x; 0 1]^-1 is *)
(* Lebesgue measure on {det > 0}, on the                                     *)
(* Borel sets (sets, finiteness and values).                                 *)
(* ------------------------------------------------------------------------- *)

let ELLIPTIC_PRODUCT_NEG_REAL4_HAS_DERIVATIVE = prove
 (`!p:real^4.
     ~(p$3 = &0)
     ==> ((\x:real^4. vector[x$1 * cos(x$2) / x$3;
                             --(x$1 * cos(x$2) * x$4 / x$3) - x$1 * sin(x$2);
                             --(x$1 * sin(x$2)) / x$3;
                             x$1 * sin(x$2) * x$4 / x$3 - x$1 *
                                 cos(x$2)]:real^4)
          has_derivative
          (\h. (vector
            [vector[cos(p$2) / p$3; --(p$1 * sin(p$2)) / p$3;
                    --(p$1 * cos(p$2)) / p$3 pow 2; &0];
             vector[--(cos(p$2) * p$4 / p$3) - sin(p$2);
                    p$1 * sin(p$2) * p$4 / p$3 - p$1 * cos(p$2);
                    p$1 * cos(p$2) * p$4 / p$3 pow 2; --(p$1 * cos(p$2) / p$3)];
             vector[--(sin(p$2)) / p$3; --(p$1 * cos(p$2)) / p$3;
                    p$1 * sin(p$2) / p$3 pow 2; &0];
             vector[sin(p$2) * p$4 / p$3 - cos(p$2);
                    p$1 * cos(p$2) * p$4 / p$3 + p$1 * sin(p$2);
                    --(p$1 * sin(p$2) * p$4) / p$3 pow 2; p$1 * sin(p$2) / p$3]]
             :real^4^4) ** h))
         (at p)`,
  GEN_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC[HAS_DERIVATIVE_COMPONENTWISE_AT]
      THEN
  REWRITE_TAC[DIMINDEX_4; FORALL_4; VECTOR_4] THEN
  SIMP_TAC[matrix_vector_mul; LAMBDA_BETA; DIMINDEX_4; ARITH; SUM_4; VECTOR_4]
      THEN
  REWRITE_TAC[real_div] THEN REPEAT CONJ_TAC THEN DIFF_LIFT_TAC THEN GEN_TAC
      THEN
  REWRITE_TAC[LIFT_EQ] THEN UNDISCH_TAC `~((p:real^4)$3 = &0)` THEN
  CONV_TAC REAL_FIELD);;

let ELLIPTIC_PRODUCT_NEG_REAL4_DET = prove
 (`!p:real^4.
     ~(p$3 = &0)
     ==> det(matrix(\h:real^4. (vector
            [vector[cos(p$2) / p$3; --(p$1 * sin(p$2)) / p$3;
                    --(p$1 * cos(p$2)) / p$3 pow 2; &0];
             vector[--(cos(p$2) * p$4 / p$3) - sin(p$2);
                    p$1 * sin(p$2) * p$4 / p$3 - p$1 * cos(p$2);
                    p$1 * cos(p$2) * p$4 / p$3 pow 2; --(p$1 * cos(p$2) / p$3)];
             vector[--(sin(p$2)) / p$3; --(p$1 * cos(p$2)) / p$3;
                    p$1 * sin(p$2) / p$3 pow 2; &0];
             vector[sin(p$2) * p$4 / p$3 - cos(p$2);
                    p$1 * cos(p$2) * p$4 / p$3 + p$1 * sin(p$2);
                    --(p$1 * sin(p$2) * p$4) / p$3 pow 2; p$1 * sin(p$2) / p$3]]
             :real^4^4) ** h)) =
         --(p$1 pow 3 / p$3 pow 4)`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[MATRIX_OF_MATRIX_VECTOR_MUL; DET_4; VECTOR_4] THEN
  MP_TAC(SPEC `(p:real^4)$2` SIN_CIRCLE) THEN
  UNDISCH_TAC `~((p:real^4)$3 = &0)` THEN CONV_TAC REAL_FIELD);;

let ELLIPTIC_PRODUCT_NEG_REAL4_INJECTIVE = prove
 (`!p q:real^4.
     (&0 < p$1 /\ &0 < p$3 /\ &0 < p$2 /\ p$2 < &2 * pi) /\
     (&0 < q$1 /\ &0 < q$3 /\ &0 < q$2 /\ q$2 < &2 * pi) /\
     (vector[p$1 * cos(p$2) / p$3;
             --(p$1 * cos(p$2) * p$4 / p$3) - p$1 * sin(p$2);
             --(p$1 * sin(p$2)) / p$3;
             p$1 * sin(p$2) * p$4 / p$3 - p$1 * cos(p$2)]:real^4) =
     vector[q$1 * cos(q$2) / q$3;
            --(q$1 * cos(q$2) * q$4 / q$3) - q$1 * sin(q$2);
            --(q$1 * sin(q$2)) / q$3;
            q$1 * sin(q$2) * q$4 / q$3 - q$1 * cos(q$2)]
     ==> p = q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~((p:real^4)$3 = &0) /\ ~((q:real^4)$3 = &0) /\
                ~((p:real^4)$1 = &0) /\ ~((q:real^4)$1 = &0)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[REAL_LT_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `(p:real^4)$1 / p$3 = (q:real^4)$1 / q$3` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 < (a:real) /\ &0 < b /\ abs a = abs b ==> a =
       b`) THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_EQ_SQUARE_ABS] THEN
    MP_TAC(SPEC `(p:real^4)$2` SIN_CIRCLE) THEN
    MP_TAC(SPEC `(q:real^4)$2` SIN_CIRCLE) THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_neg o concl))) THEN
    CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `sin((p:real^4)$2) = sin((q:real^4)$2) /\ cos(p$2) = cos(q$2)`
    STRIP_ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_neg o concl))) THEN
    CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `(p:real^4)$2 = (q:real^4)$2` ASSUME_TAC THENL
   [MATCH_MP_TAC SIN_COS_INJ THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `(q:real^4)$2` SIN_CIRCLE) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_neg o concl))) THEN
  CONV_TAC REAL_FIELD);;

let ELLIPTIC_PRODUCT_NEG_REAL4_IMAGE_SUBSET = prove
 (`!p:real^4. &0 < p$1 /\ &0 < p$3 /\ &0 < p$2 /\ p$2 < &2 * pi
   ==> (p$1 * cos(p$2) / p$3) *
            (p$1 * sin(p$2) * p$4 / p$3 - p$1 * cos(p$2)) -
            (--(p$1 * cos(p$2) * p$4 / p$3) - p$1 * sin(p$2)) *
            (--(p$1 * sin(p$2)) / p$3) < &0 /\
       ~(--(p$1 * sin(p$2)) / p$3 = &0 /\ &0 < p$1 * cos(p$2) / p$3)`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((p:real^4)$3 = &0) /\ ~((p:real^4)$1 = &0)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[REAL_LT_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(SPEC `(p:real^4)$2` SIN_CIRCLE) THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `((p:real^4)$1 * cos(p$2) / p$3) *
      (p$1 * sin(p$2) * p$4 / p$3 - p$1 * cos(p$2)) -
      (--(p$1 * cos(p$2) * p$4 / p$3) - p$1 * sin(p$2)) *
      (--(p$1 * sin(p$2)) / p$3) = --(p$1 pow 2 / p$3)` SUBST1_TAC THENL
     [REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC REAL_FIELD;
      ASM_SIMP_TAC[REAL_NEG_LT0; REAL_LT_DIV; REAL_POW_LT]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_DIV_EQ_0; REAL_NEG_EQ_0; REAL_ENTIRE] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `cos((p:real^4)$2) = &1 \/ cos(p$2) = -- &1` MP_TAC THENL
   [UNDISCH_TAC `sin((p:real^4)$2) pow 2 + cos(p$2) pow 2 = &1` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  STRIP_TAC THENL
   [MP_TAC(SPECL [`(p:real^4)$2`; `&0:real`] SIN_COS_INJ) THEN
    ASM_REWRITE_TAC[SIN_0; COS_0; REAL_SUB_RZERO] THEN
    UNDISCH_TAC `&0 < (p:real^4)$2` THEN UNDISCH_TAC `(p:real^4)$2 < &2 * pi`
        THEN
    REAL_ARITH_TAC;
    UNDISCH_TAC `&0 < (p:real^4)$1 * cos(p$2) / p$3` THEN
    ASM_REWRITE_TAC[real_div; REAL_MUL_RNEG; REAL_MUL_RID] THEN
    MP_TAC(SPECL [`(p:real^4)$1`; `inv((p:real^4)$3)`] REAL_LT_MUL) THEN
    ASM_SIMP_TAC[REAL_LT_INV_EQ] THEN REAL_ARITH_TAC]);;

let ELLIPTIC_PRODUCT_NEG_REAL4_IMAGE = prove
 (`IMAGE (\x:real^4. vector[x$1 * cos(x$2) / x$3;
                            --(x$1 * cos(x$2) * x$4 / x$3) - x$1 * sin(x$2);
                            --(x$1 * sin(x$2)) / x$3;
                            x$1 * sin(x$2) * x$4 / x$3 - x$1 * cos(x$2)]:real^4)
         {p:real^4 | &0 < p$1 /\ &0 < p$3 /\ &0 < p$2 /\ p$2 < &2 * pi} =
   {y:real^4 | y$1 * y$4 - y$2 * y$3 < &0 /\ ~(y$3 = &0 /\ &0 < y$1)}`,
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `y:real^4` THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `p:real^4` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[VECTOR_4] THEN
    MATCH_MP_TAC ELLIPTIC_PRODUCT_NEG_REAL4_IMAGE_SUBSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN
  ABBREV_TAC `rho = sqrt((y:real^4)$1 pow 2 + y$3 pow 2)` THEN
  SUBGOAL_THEN `~((y:real^4)$1 = &0 /\ y$3 = &0)` ASSUME_TAC THENL
   [STRIP_TAC THEN UNDISCH_TAC `(y:real^4)$1 * y$4 - y$2 * y$3 < &0` THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < rho /\ rho pow 2 = (y:real^4)$1 pow 2 + y$3 pow 2`
    STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "rho" THEN CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN
      FIRST_X_ASSUM(DISJ_CASES_TAC o REWRITE_RULE[DE_MORGAN_THM]) THENL
       [MATCH_MP_TAC(REAL_ARITH `&0 < (a:real) /\ &0 <= b ==> &0 < a + b`);
        MATCH_MP_TAC(REAL_ARITH `&0 <= (a:real) /\ &0 < b ==> &0 < a + b`)] THEN
      ASM_REWRITE_TAC[REAL_LT_POW_2; REAL_LE_POW_2];
      MATCH_MP_TAC SQRT_POW_2 THEN MATCH_MP_TAC REAL_LE_ADD THEN
      REWRITE_TAC[REAL_LE_POW_2]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`(y:real^4)$1 / rho`; `--((y:real^4)$3) / rho`]
    SIN_COS_EXISTS_OPEN_0_2PI) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `rho pow 2 = (y:real^4)$1 pow 2 + y$3 pow 2` THEN
      UNDISCH_TAC `&0 < (rho:real)` THEN CONV_TAC REAL_FIELD;
      ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_MUL_LZERO; REAL_DIV_EQ_0;
          REAL_NEG_EQ_0;
                   REAL_LT_IMP_NZ]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `d = --((y:real^4)$1 * y$4 - y$2 * y$3)` THEN
  SUBGOAL_THEN `&0 < (d:real)` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_REWRITE_TAC[REAL_NEG_GT0]; ALL_TAC] THEN
  EXISTS_TAC `vector[d / rho; t; d / rho pow 2;
                     (sin t * (y:real^4)$4 - cos t * y$2) / rho]:real^4` THEN
  REWRITE_TAC[VECTOR_4; CART_EQ; DIMINDEX_4; FORALL_4] THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_POW_LT] THEN
  SUBGOAL_THEN `~((rho:real) = &0) /\ ~((d:real) = &0)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_IMP_NZ]; ALL_TAC] THEN
  UNDISCH_TAC `cos t = (y:real^4)$1 / rho` THEN
  UNDISCH_TAC `sin t = --((y:real^4)$3) / rho` THEN
  UNDISCH_TAC `--((y:real^4)$1 * y$4 - y$2 * y$3) = d` THEN
  UNDISCH_TAC `rho pow 2 = (y:real^4)$1 pow 2 + y$3 pow 2` THEN
  UNDISCH_TAC `&0 < (d:real)` THEN UNDISCH_TAC `&0 < (rho:real)` THEN
  CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The same with [y x; 0 1] diag(1,-1) in place of [y x; 0 1]: the           *)
(* pushforward is Lebesgue measure on {det < 0}, on the Borel sets.          *)
(* ------------------------------------------------------------------------- *)

the_interface := archorbreal_saved_interface;;
