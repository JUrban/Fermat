(* ========================================================================= *)
(* Complex charts on the places of a complex algebraic curve: functions,     *)
(* coordinates and Kahler differentials read in a chart are analytic or      *)
(* meromorphic, with orders and residues given by the place valuations.      *)
(*                                                                           *)
(* Constants:                                                                *)
(*   curve_complex_charts      a chart structure (tp,src,cmap,cinv) on the   *)
(*                             places of a curve over complex_ring           *)
(*   curve_charts_meromorphic  each nonzero function read in a chart is      *)
(*                             meromorphic                                   *)
(*   curve_read_differential   a Kahler differential read in a chart         *)
(*                                                                           *)
(* Lemmas: CURVE_PLACE_DEGREE_COMPLEX (the places of a complex curve have    *)
(* degree 1), HOLOMORPHIC_LOCAL_COORDINATE_POW_AT (a holomorphic function    *)
(* with a zero of order n is locally the n-th power of a local coordinate),  *)
(* CURVE_COMPLEX_CHARTS_EVENTUALLY_MEM, CURVE_EVAL_SUB_CONST.                *)
(*                                                                           *)
(* Main theorems:                                                            *)
(*   CURVE_COMPLEX_CHARTS_READ_ANALYTIC                                      *)
(*   CURVE_COMPLEX_CHARTS_COORD_CENTER_ANALYTIC                              *)
(*   CURVE_COMPLEX_CHARTS_COORD_AGREE_ANALYTIC                               *)
(*   CURVE_COMPLEX_CHARTS_LOCAL_COORD_POW                                    *)
(*   CURVE_COMPLEX_CHARTS_ORD_ANALYTIC_ORDER                                 *)
(*   CURVE_READ_DIFFERENTIAL_POLE_RESIDUE                                    *)
(*   CURVE_READ_DIFFERENTIAL_SMUL_KAHLER_D                                   *)
(*   CURVE_COMPLEX_CHARTS_RESTRICT_CONTINUOUS                                *)
(*   CURVE_LOCAL_PARAM_AGREE                                                 *)
(*   CURVE_LOCAL_PARAM_FINITE_COVER                                          *)
(*   CURVE_COMPLEX_CHARTS_CONNECTED                                          *)
(*   CURVE_COMPLEX_CHARTS_MEROMORPHIC_EVAL                                   *)
(*                                                                           *)
(* The Laurent embedding of a place, local parameters, existence of the      *)
(* charts.                                                                   *)
(*                                                                           *)
(* Generic lemmas: LAURENT_ORD_MONOMORPHISM_INV,                             *)
(* COMPLEX_POWSER_BOUNDED_HOLOMORPHIC_ON_BALL,                               *)
(* COMPLEX_POWSER_BOUNDED_COEFF_DERIVATIVE,                                  *)
(* COMPLEX_POWSER_INFSUM_MUL_VAR_POW, COMPLEX_POWSER_ADD_MUL_BOUNDS,         *)
(* COMPLEX_POWSER_MUL_VAR_POW_BOUND, COMPLEX_LAURENT_DIV_POW_EQ_INFSUM,      *)
(* HAS_MEROMORPHIC_ORDER_COMPLEX_POWSER_VAR_POW_MUL,                         *)
(* HAS_MEROMORPHIC_ORDER_COMPLEX_LAURENT_DIV_POW,                            *)
(* COMPLEX_LAURENT_CONVERGENT_ADD, COMPLEX_LAURENT_CONVERGENT_MUL,           *)
(* MEROMORPHIC_EVENTUALLY_ZERO_ON_CONNECTED,                                 *)
(* MEROMORPHIC_EVENTUALLY_EQ_ON_CONNECTED.                                   *)
(* Curve lemmas: CURVE_PLACE_OF_MEROMORPHIC_ORDER,                           *)
(* CURVE_LAURENT_EMBEDDING_POWSER_ALGEBRAIC,                                 *)
(* CURVE_LAURENT_EMBEDDING_POWSER_BOUNDED, CURVE_MEROMORPHIC_REALIZATION,    *)
(* CURVE_CHART_IMAGES_SEPARATE_PLACES. Main theorems:                        *)
(* CURVE_PLACE_LAURENT_EMBEDDING, CURVE_LOCAL_PARAM_EXISTS,                  *)
(* CURVE_COMPLEX_CHARTS_EXIST.                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 32 of the 37 theorems of this file are kept.  *)

needs "Multivariate/cauchy.ml";;
needs "FLT/riemannsurface.ml";;
needs "FLT/complexresidues.ml";;
needs "FLT/laurentfield.ml";;
needs "FLT/curvehurwitz.ml";;
needs "FLT/curveplacevalues.ml";;
needs "FLT/curvetaylor.ml";;
needs "Multivariate/metric_lemmas.ml";;

let curve_complex_charts = new_definition
 `curve_complex_charts (l:B ring) (h:complex->B)
    (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
     cmap:(B->bool)->(B->bool)->complex,cinv:(B->bool)->complex->(B->bool)) <=>
        topspace tp = {w | curve_place (complex_ring,l) h w} /\
        complex_charted_space (tp,src,cmap,cinv)`;;
let curve_charts_meromorphic = new_definition
 `curve_charts_meromorphic (l:B ring) (h:complex->B)
    (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
     cmap:(B->bool)->(B->bool)->complex,cinv:(B->bool)->complex->(B->bool)) <=>
        !f v. f IN ring_carrier l /\ ~(f = ring_0 l) /\
              curve_place (complex_ring,l) h v
              ==> has_meromorphic_order
                    (\z. curve_eval (complex_ring,l) h (cinv v z) f)
                    (cmap v v) (curve_ord l v f)`;;
let curve_read_differential = new_definition
 `curve_read_differential (l:B ring) (h:complex->B)
    (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
     cmap:(B->bool)->(B->bool)->complex,cinv:(B->bool)->complex->(B->bool))
    (v:B->bool) (om:(B->B)->bool) (z:complex) =
        curve_eval (complex_ring,l) h (cinv v z)
          (curve_kahler_coeff (complex_ring,l) h (curve_uniformizer l v) om) *
        complex_derivative
          (\u. curve_eval (complex_ring,l) h (cinv v u)
                 (curve_uniformizer l v)) z`;;

let CURVE_PLACE_DEGREE_COMPLEX = prove
 (`!(l:B ring) (h:complex->B) w.
        field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
        curve_place (complex_ring,l) h w
        ==> curve_place_degree (complex_ring,l) h w = 1`,
  (* Twin of ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING, Multivariate/       *)
  (* complex_field.ml (not in this closure).                              *)
  let cxalg = prove
   (`algebraically_closed_field complex_ring`,
    REWRITE_TAC[algebraically_closed_field; FIELD_COMPLEX_RING] THEN
    X_GEN_TAC `p:(1->num)->complex` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[POLY_EVAL_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    MATCH_MP_TAC FTA THEN DISJ2_TAC THEN
    DISCH_THEN(MP_TAC o SPEC `poly_deg complex_ring (p:(1->num)->complex)`) THEN
    ASM_SIMP_TAC[IN_NUMSEG; LE_REFL; LE_1] THEN
    MP_TAC(ISPECL [`complex_ring`; `p:(1->num)->complex`] POLY_TOP_EQ_0) THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL; COMPLEX_RING_CLAUSES] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[POLY_DEG_0]) in
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN
  ASM_REWRITE_TAC[cxalg] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[curve_over]) THEN ASM_MESON_TAC[]);;

let HOLOMORPHIC_LOCAL_COORDINATE_POW_AT =
let ane2_lcp_ball = prove
 (`!(fr:complex->complex) (fa:complex->complex) (c:complex) (n:num)
         (e:real).
      ~(n = 0) /\ &0 < e /\ fa holomorphic_on ball(c,e) /\
      (!z. z IN ball(c,e) ==> ~(fa z = Cx(&0))) /\
      (!z. z IN ball(c,e) ==> fr z = (z - c) pow n * fa z)
      ==> ?t q qi r.
            open t /\ c IN t /\ t SUBSET ball(c,e) /\ &0 < r /\
            partial_homeomorphism (euclidean,euclidean) (t,q,qi) /\
            q holomorphic_on t /\ q c = Cx(&0) /\
            (!z. z IN t ==> ~(complex_derivative q z = Cx(&0))) /\
            IMAGE q t = ball(Cx(&0),r) /\
            (!z. z IN t ==> fr z = q z pow n)`,
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (MP_TAC(ISPEC `ball(c:complex,e)` CONTRACTIBLE_IMP_HOLOMORPHIC_LOG) THEN
  SIMP_TAC[CONVEX_IMP_CONTRACTIBLE; CONVEX_BALL] THEN
  DISCH_THEN(MP_TAC o SPEC `fa:complex->complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `lg:complex->complex` STRIP_ASSUME_TAC)) THEN
  (SUBGOAL_THEN
   `(\z:complex. cexp((lg:complex->complex) z / Cx(&n))) holomorphic_on
    ball(c,e)`
  ASSUME_TAC THENL
  [SUBGOAL_THEN
    `(\z:complex. cexp((lg:complex->complex) z / Cx(&n))) =
     cexp o (\z. lg z / Cx(&n))`
   SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN NO_TAC; ALL_TAC] THEN
   MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE THEN
   REWRITE_TAC[HOLOMORPHIC_ON_CEXP] THEN
   MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
   ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST; ETA_AX; CX_INJ; REAL_OF_NUM_EQ] THEN
   NO_TAC;
   ALL_TAC]) THEN
  (SUBGOAL_THEN
   `?q. q holomorphic_on ball(c:complex,e) /\ q c = Cx(&0) /\
        ~(complex_derivative q c = Cx(&0)) /\
        (!z. z IN ball(c,e) ==> (fr:complex->complex) z = q z pow n)`
  STRIP_ASSUME_TAC THENL
  [EXISTS_TAC
    `\z:complex. (z - c) * cexp((lg:complex->complex) z / Cx(&n))` THEN
   REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN
    REWRITE_TAC[HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST] THEN NO_TAC;
    REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO] THEN NO_TAC;
    SUBGOAL_THEN
     `((\z:complex. (z - c) * cexp((lg:complex->complex) z / Cx(&n)))
       has_complex_derivative cexp(lg c / Cx(&n))) (at c)`
    ASSUME_TAC THENL
    [MP_TAC(ISPECL
      [`\z:complex. z - c`; `Cx(&1) - Cx(&0)`;
       `\z:complex. cexp((lg:complex->complex) z / Cx(&n))`;
       `complex_derivative
          (\z:complex. cexp((lg:complex->complex) z / Cx(&n))) c`;
       `c:complex`] HAS_COMPLEX_DERIVATIVE_MUL_AT) THEN
     ANTS_TAC THENL
     [CONJ_TAC THENL
      [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_SUB THEN
       REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_ID; HAS_COMPLEX_DERIVATIVE_CONST] THEN
       NO_TAC;
       REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
       MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
       EXISTS_TAC `ball(c:complex,e)` THEN
       ASM_REWRITE_TAC[OPEN_BALL; CENTRE_IN_BALL] THEN NO_TAC];
      REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID;
                  COMPLEX_SUB_RZERO; COMPLEX_MUL_LID] THEN
      DISCH_THEN ACCEPT_TAC THEN NO_TAC];
     ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP HAS_COMPLEX_DERIVATIVE_DERIVATIVE th; CEXP_NZ]) THEN
    NO_TAC;
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[COMPLEX_POW_MUL; GSYM CEXP_N; COMPLEX_DIV_LMUL; CX_INJ;
                 REAL_OF_NUM_EQ] THEN NO_TAC];
   ALL_TAC]) THEN
  (UNDISCH_TAC
   `!z. z IN ball(c:complex,e)
        ==> (fr:complex->complex) z = (z - c) pow n * fa z` THEN
  DISCH_THEN(K ALL_TAC)) THEN
  (MP_TAC(ISPECL [`q:complex->complex`; `ball(c:complex,e)`; `c:complex`]
         HAS_COMPLEX_DERIVATIVE_LOCALLY_INJECTIVE) THEN
  ASM_REWRITE_TAC[OPEN_BALL; CENTRE_IN_BALL] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:complex->bool` STRIP_ASSUME_TAC)) THEN
  (SUBGOAL_THEN
   `open (t0 INTER ball(c:complex,e)) /\
    (q:complex->complex) holomorphic_on (t0 INTER ball(c,e)) /\
    c IN t0 INTER ball(c,e)`
  STRIP_ASSUME_TAC THENL
  [REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_INTER THEN ASM_REWRITE_TAC[OPEN_BALL] THEN NO_TAC;
    MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
    EXISTS_TAC `ball(c:complex,e)` THEN
    ASM_REWRITE_TAC[INTER_SUBSET] THEN NO_TAC;
    ASM_REWRITE_TAC[IN_INTER; CENTRE_IN_BALL] THEN NO_TAC];
   ALL_TAC]) THEN
  (MP_TAC(ISPECL [`q:complex->complex`; `t0 INTER ball(c:complex,e)`]
         HOLOMORPHIC_ON_INVERSE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
  [REWRITE_TAC[IN_INTER] THEN REPEAT STRIP_TAC THEN
   FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
   ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `qi:complex->complex` STRIP_ASSUME_TAC))) THEN
  (UNDISCH_TAC
   `!x x'. x IN t0 /\ x' IN t0 /\ (q:complex->complex) x' = q x
           ==> x' = x` THEN
  DISCH_THEN(K ALL_TAC)) THEN
  (SUBGOAL_THEN
   `!z. z IN t0 INTER ball(c:complex,e)
        ==> ~(complex_derivative (q:complex->complex) z = Cx(&0))`
  ASSUME_TAC THENL
  [REPEAT STRIP_TAC THEN
   UNDISCH_TAC
    `!z. z IN t0 INTER ball(c:complex,e)
         ==> complex_derivative (q:complex->complex) z *
             complex_derivative (qi:complex->complex) (q z) = Cx(&1)` THEN
   DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
   ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
   NO_TAC;
   ALL_TAC]) THEN
  (MP_TAC(ISPEC `IMAGE (q:complex->complex) (t0 INTER ball(c:complex,e))`
         OPEN_CONTAINS_BALL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `Cx(&0)`) THEN
  ANTS_TAC THENL
  [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `c:complex` THEN
   ASM_REWRITE_TAC[] THEN NO_TAC;
   DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC)]) THEN
  (SUBGOAL_THEN
   `(!y. y IN ball(Cx(&0),r)
         ==> (qi:complex->complex) y IN t0 INTER ball(c:complex,e)) /\
    (!y. y IN ball(Cx(&0),r) ==> (q:complex->complex) (qi y) = y)`
  STRIP_ASSUME_TAC THENL
  [REWRITE_TAC[AND_FORALL_THM] THEN X_GEN_TAC `y:complex` THEN
   REWRITE_TAC[TAUT `(p ==> q) /\ (p ==> r) <=> p ==> q /\ r`] THEN
   DISCH_TAC THEN
   SUBGOAL_THEN
    `(y:complex) IN IMAGE (q:complex->complex) (t0 INTER ball(c:complex,e))`
   MP_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[] THEN NO_TAC;
    ALL_TAC] THEN
   REWRITE_TAC[IN_IMAGE] THEN
   DISCH_THEN(X_CHOOSE_THEN `x:complex` STRIP_ASSUME_TAC) THEN
   ASM_SIMP_TAC[] THEN NO_TAC;
   ALL_TAC]) THEN
  (ABBREV_TAC
   `t = {z | z IN t0 INTER ball(c:complex,e) /\
             (q:complex->complex) z IN ball(Cx(&0),r)}`) THEN
  (SUBGOAL_THEN
   `!z:complex. z IN t <=>
                z IN t0 INTER ball(c,e) /\
                (q:complex->complex) z IN ball(Cx(&0),r)`
  ASSUME_TAC THENL
  [EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM] THEN NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN
   `open t /\ IMAGE (q:complex->complex) t = ball(Cx(&0),r) /\
    t SUBSET t0 INTER ball(c:complex,e)`
  STRIP_ASSUME_TAC THENL
  [REPEAT CONJ_TAC THENL
   [EXPAND_TAC "t" THEN MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
    ASM_SIMP_TAC[OPEN_BALL; HOLOMORPHIC_ON_IMP_CONTINUOUS_ON] THEN NO_TAC;
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `y:complex` THEN
    ASM_REWRITE_TAC[] THEN EQ_TAC THENL
    [DISCH_THEN(X_CHOOSE_THEN `x:complex` STRIP_ASSUME_TAC) THEN
     ASM_REWRITE_TAC[] THEN NO_TAC;
     DISCH_TAC THEN EXISTS_TAC `(qi:complex->complex) y` THEN
     ASM_SIMP_TAC[] THEN NO_TAC];
    ASM_REWRITE_TAC[SUBSET] THEN MESON_TAC[]];
   ALL_TAC]) THEN
  (SUBGOAL_THEN
   `(c:complex) IN t /\ t SUBSET ball(c,e) /\
    (q:complex->complex) holomorphic_on t /\ q continuous_on t /\
    (qi:complex->complex) continuous_on ball(Cx(&0),r) /\
    IMAGE qi (ball(Cx(&0),r)) SUBSET t /\
    (!x. x IN t ==> qi (q x) = x) /\
    (!z. z IN t ==> ~(complex_derivative q z = Cx(&0))) /\
    (!z. z IN t ==> (fr:complex->complex) z = q z pow n)`
  STRIP_ASSUME_TAC THENL
  [SUBGOAL_THEN `(q:complex->complex) holomorphic_on t` ASSUME_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
    EXISTS_TAC `t0 INTER ball(c:complex,e)` THEN ASM_REWRITE_TAC[] THEN
    NO_TAC;
    ALL_TAC] THEN
   REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[CENTRE_IN_BALL] THEN NO_TAC;
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `t0 INTER ball(c:complex,e)` THEN
    ASM_REWRITE_TAC[INTER_SUBSET] THEN NO_TAC;
    ASM_REWRITE_TAC[] THEN NO_TAC;
    ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON] THEN NO_TAC;
    MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
    EXISTS_TAC `IMAGE (q:complex->complex) (t0 INTER ball(c:complex,e))` THEN
    ASM_REWRITE_TAC[] THEN NO_TAC;
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[] THEN NO_TAC;
    ASM_SIMP_TAC[] THEN NO_TAC;
    ASM_SIMP_TAC[] THEN NO_TAC;
    ASM_SIMP_TAC[IN_INTER] THEN NO_TAC];
   ALL_TAC]) THEN
  (UNDISCH_TAC
   `!z:complex. z IN t <=>
                z IN t0 INTER ball(c,e) /\
                (q:complex->complex) z IN ball(Cx(&0),r)` THEN
  DISCH_THEN(K ALL_TAC)) THEN
  (MAP_EVERY EXISTS_TAC
   [`t:complex->bool`; `q:complex->complex`; `qi:complex->complex`;
    `r:real`] THEN
  ASM_REWRITE_TAC[partial_homeomorphism; GSYM OPEN_IN;
                  HOMEOMORPHIC_MAPS_EUCLIDEAN_SUBTOPOLOGY; HOMEOMORPHISM;
                  OPEN_BALL; SUBSET_REFL] THEN NO_TAC)) in
prove
 (`!(fr:complex->complex) (fa:complex->complex) (c:complex) (n:num)
         (P:complex->bool).
      ~(n = 0) /\ fa analytic_on {c} /\ ~(fa c = Cx(&0)) /\
      fr c = Cx(&0) /\ P c /\
      eventually (\w. P w /\ fr w = (w - c) pow n * fa w) (at c)
      ==> ?t q qi r.
            open t /\ c IN t /\ (!z. z IN t ==> P z) /\ &0 < r /\
            partial_homeomorphism (euclidean,euclidean) (t,q,qi) /\
            q holomorphic_on t /\ q c = Cx(&0) /\
            (!z. z IN t ==> ~(complex_derivative q z = Cx(&0))) /\
            IMAGE q t = ball(Cx(&0),r) /\
            (!z. z IN t ==> fr z = q z pow n)`,
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [EVENTUALLY_AT]) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC)) THEN
  (SUBGOAL_THEN `(fa:complex->complex) complex_differentiable at c`
  ASSUME_TAC THENL
  [MATCH_MP_TAC ANALYTIC_ON_IMP_DIFFERENTIABLE_AT THEN
   EXISTS_TAC `{c:complex}` THEN ASM_REWRITE_TAC[IN_SING] THEN NO_TAC;
   ALL_TAC]) THEN
  (FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [analytic_on]) THEN
  REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2] THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC)) THEN
  (MP_TAC(ISPECL [`fa:complex->complex`; `c:complex`; `Cx(&0)`]
         CONTINUOUS_AT_AVOID) THEN
  ASM_SIMP_TAC[COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT] THEN
  DISCH_THEN(X_CHOOSE_THEN `d3:real` STRIP_ASSUME_TAC)) THEN
  (SUBGOAL_THEN `?e. &0 < e /\ e <= d1 /\ e <= d2 /\ e <= (d3:real)`
  STRIP_ASSUME_TAC THENL
  [EXISTS_TAC `min d1 (min d2 (d3:real))` THEN
   ASM_REWRITE_TAC[REAL_LT_MIN; REAL_MIN_LE; REAL_LE_REFL] THEN NO_TAC;
   ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!z. z IN ball(c:complex,e)
        ==> (P:complex->bool) z /\
            (fr:complex->complex) z = (z - c) pow n * fa z`
  ASSUME_TAC THENL
  [X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_BALL] THEN DISCH_TAC THEN
   ASM_CASES_TAC `z:complex = c` THENL
   [ASM_REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_POW_ZERO; COMPLEX_MUL_LZERO] THEN
    NO_TAC;
    ALL_TAC] THEN
   FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[DIST_POS_LT] THEN
   MAP_EVERY UNDISCH_TAC [`dist(c:complex,z) < e`; `e <= (d1:real)`] THEN
   REWRITE_TAC[DIST_SYM] THEN REAL_ARITH_TAC;
   ALL_TAC]) THEN
  (MP_TAC(ISPECL [`fr:complex->complex`; `fa:complex->complex`;
                      `c:complex`; `n:num`; `e:real`] ane2_lcp_ball) THEN
  ANTS_TAC THENL
  [ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
    EXISTS_TAC `ball(c:complex,d2)` THEN
    ASM_SIMP_TAC[SUBSET_BALL] THEN NO_TAC;
    REWRITE_TAC[IN_BALL] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY UNDISCH_TAC [`dist(c:complex,z) < e`; `e <= (d3:real)`] THEN
    REAL_ARITH_TAC];
   ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:complex->bool`
   (X_CHOOSE_THEN `q:complex->complex`
    (X_CHOOSE_THEN `qi:complex->complex`
     (X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC))))) THEN
  (MAP_EVERY EXISTS_TAC
   [`t:complex->bool`; `q:complex->complex`; `qi:complex->complex`;
    `r:real`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `z:complex` o GEN_REWRITE_RULE I [SUBSET]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC));;

let CURVE_COMPLEX_CHARTS_READ_ANALYTIC = prove
 (`!(l:B ring) (h:complex->B) tp src cmap cinv v f.
      field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
      curve_complex_charts l h (tp,src,cmap,cinv) /\ hausdorff_space tp /\
      curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
      curve_place (complex_ring,l) h v /\ f IN v
      ==> (\z. curve_eval (complex_ring,l) h (cinv v z) f) analytic_on
          {cmap v v}`,
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (SUBGOAL_THEN
   `!w. curve_place (complex_ring,l) (h:complex->B) w
        ==> curve_place_degree (complex_ring,l) h w = 1`
  ASSUME_TAC THENL [ASM_MESON_TAC[CURVE_PLACE_DEGREE_COMPLEX]; ALL_TAC]) THEN
  (FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_complex_charts]))
    THEN
  (MP_TAC(ISPECL [`tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `v:B->bool`]
         COMPLEX_CHARTED_SPACE_CHART) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC) THEN
  (SUBGOAL_THEN
   `!z. z IN IMAGE ((cmap:(B->bool)->(B->bool)->complex) v) (src v)
        ==> curve_place (complex_ring,l) (h:complex->B) (cinv v z)`
  ASSUME_TAC THENL
  [REPEAT STRIP_TAC THEN
   SUBGOAL_THEN `(cinv:(B->bool)->complex->(B->bool)) v z IN topspace tp`
   MP_TAC THENL
   [ASM_SMT_TAC[OPEN_IN_SUBSET; SUBSET]; ASM_REWRITE_TAC[IN_ELIM_THM]];
   ALL_TAC]) THEN
  (SUBGOAL_THEN
   `?e. &0 < e /\
        ball((cmap:(B->bool)->(B->bool)->complex) v v,e) SUBSET
        IMAGE (cmap v) (src v)`
  STRIP_ASSUME_TAC THENL
  [ASM_SMT_TAC[OPEN_CONTAINS_BALL; FUN_IN_IMAGE]; ALL_TAC]) THEN
  (ABBREV_TAC `c0 = curve_eval (complex_ring,l) (h:complex->B) v f`) THEN
  (SUBGOAL_THEN `(cinv:(B->bool)->complex->(B->bool)) v (cmap v v) = v`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC]) THEN
  (MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v:B->bool`]
         CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
  (SUBGOAL_THEN `(h:complex->B) c0 IN v` ASSUME_TAC THENL
  [ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]; ALL_TAC]) THEN
  (SUBGOAL_THEN
   `(f:B) IN ring_carrier l /\ (h:complex->B) c0 IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
  [CONJ_TAC THEN
   MATCH_MP_TAC(SET_RULE `!s t (x:B). s SUBSET t /\ x IN s ==> x IN t`) THEN
   EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[];
   ALL_TAC]) THEN
  (ASM_CASES_TAC `f = (h:complex->B) c0`) THENL
  [(MATCH_MP_TAC ANALYTIC_AT_TRANSFORM THEN
  MAP_EVERY EXISTS_TAC [`\z:complex. (c0:complex)`; `e:real`] THEN
  ASM_REWRITE_TAC[ANALYTIC_ON_CONST] THEN
  X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `w IN IMAGE ((cmap:(B->bool)->(B->bool)->complex) v) (src v)`
  ASSUME_TAC THENL
  [MATCH_MP_TAC(SET_RULE
     `!s t (x:complex). s SUBSET t /\ x IN s ==> x IN t`) THEN
   EXISTS_TAC `ball((cmap:(B->bool)->(B->bool)->complex) v v,e)` THEN
   ASM_REWRITE_TAC[IN_BALL] THEN ASM_SMT_TAC[DIST_SYM];
   ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CURVE_EVAL_CONST THEN
  ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]);
   (SUBGOAL_THEN
   `ring_sub l f ((h:complex->B) c0) IN ring_carrier l /\
    ~(ring_sub l f (h c0) = ring_0 l) /\ ring_sub l f (h c0) IN v`
  STRIP_ASSUME_TAC THENL
  [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0; IN_SUBRING_SUB]; ALL_TAC]) THEN
   (SUBGOAL_THEN `&0 < curve_ord l v (ring_sub l f ((h:complex->B) c0))`
  ASSUME_TAC THENL
  [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v:B->bool`;
                  `f:B`; `c0:complex`] CURVE_EVAL_EQ_CONST) THEN
   ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
   ALL_TAC]) THEN
   (FIRST_ASSUM(MP_TAC o SPECL [`ring_sub l f ((h:complex->B) c0)`;
     `v:B->bool`] o
    GEN_REWRITE_RULE I [curve_charts_meromorphic]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_MEROMORPHIC_ORDER_POS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ga:complex->complex` STRIP_ASSUME_TAC)) THEN
   (FIRST_ASSUM(MP_TAC o
    SPECL [`ring_inv l (ring_sub l f ((h:complex->B) c0))`; `v:B->bool`] o
    GEN_REWRITE_RULE I [curve_charts_meromorphic]) THEN
  ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_MEROMORPHIC_ORDER_EVENTUALLY_NONZERO) THEN
  DISCH_TAC) THEN
   (SUBGOAL_THEN
   `!z. z IN IMAGE ((cmap:(B->bool)->(B->bool)->complex) v) (src v) /\
        ~(curve_eval (complex_ring,l) (h:complex->B) (cinv v z)
            (ring_inv l (ring_sub l f (h c0))) = Cx(&0))
        ==> curve_eval (complex_ring,l) h (cinv v z) f =
            curve_eval (complex_ring,l) h (cinv v z) (ring_sub l f (h c0)) +
            c0`
  ASSUME_TAC THENL
  [X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
   SUBGOAL_THEN
    `curve_place (complex_ring,l) (h:complex->B)
       ((cinv:(B->bool)->complex->(B->bool)) v z) /\
     curve_place_degree (complex_ring,l) h (cinv v z) = 1`
   STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
   SUBGOAL_THEN
    `ring_sub l f ((h:complex->B) c0) IN
     (cinv:(B->bool)->complex->(B->bool)) v z`
   ASSUME_TAC THENL
   [REFUTE_THEN ASSUME_TAC THEN
    SUBGOAL_THEN
     `&0 < curve_ord l ((cinv:(B->bool)->complex->(B->bool)) v z)
             (ring_inv l (ring_sub l f ((h:complex->B) c0)))`
    ASSUME_TAC THENL
    [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
                    `(cinv:(B->bool)->complex->(B->bool)) v z`;
                    `ring_sub l f ((h:complex->B) c0)`]
                   CURVE_PLACE_MEM_ORD) THEN
     MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
                    `(cinv:(B->bool)->complex->(B->bool)) v z`;
                    `ring_sub l f ((h:complex->B) c0)`] CURVE_ORD_INV) THEN
     ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
     ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv l (ring_sub l f ((h:complex->B) c0)) IN
      (cinv:(B->bool)->complex->(B->bool)) v z`
    ASSUME_TAC THENL
    [MATCH_MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`]
                    CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
     ASM_SIMP_TAC[RING_INV; INT_LT_IMP_LE];
     ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
                   `(cinv:(B->bool)->complex->(B->bool)) v z`;
                   `ring_inv l (ring_sub l f ((h:complex->B) c0))`]
           CURVE_EVAL_EQ_0) THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; COMPLEX_RING_CLAUSES;
                 INT_ARITH `!x:int. &1 <= x <=> &0 < x`];
    ALL_TAC] THEN
   SUBGOAL_THEN
    `(h:complex->B) c0 IN (cinv:(B->bool)->complex->(B->bool)) v z`
   ASSUME_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
                   `(cinv:(B->bool)->complex->(B->bool)) v z`]
           CURVE_PLACE_IMP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
   SUBGOAL_THEN
    `(f:B) = ring_add l (ring_sub l f (h c0)) ((h:complex->B) c0)`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
   [ASM_SIMP_TAC[RING_RULE `ring_add (r:B ring) (ring_sub r x y) y = x`];
    ALL_TAC] THEN
   MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
                  `(cinv:(B->bool)->complex->(B->bool)) v z`;
                  `ring_sub l f ((h:complex->B) c0)`; `(h:complex->B) c0`]
          CURVE_EVAL_ADD) THEN
   ASM_SIMP_TAC[COMPLEX_RING_CLAUSES] THEN
   DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
   AP_TERM_TAC THEN MATCH_MP_TAC CURVE_EVAL_CONST THEN
   ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
   ALL_TAC]) THEN
   (SUBGOAL_THEN
   `eventually
     (\z. z IN IMAGE ((cmap:(B->bool)->(B->bool)->complex) v) (src v))
     (at (cmap v v))`
  ASSUME_TAC THENL
  [MATCH_MP_TAC EVENTUALLY_AT_OF_BALL THEN EXISTS_TAC `e:real` THEN
   ASM_REWRITE_TAC[GSYM SUBSET];
   ALL_TAC]) THEN
   (SUBGOAL_THEN
   `eventually
     (\z. curve_eval (complex_ring,l) (h:complex->B)
            ((cinv:(B->bool)->complex->(B->bool)) v z) f = ga z + c0)
     (at ((cmap:(B->bool)->(B->bool)->complex) v v))`
  MP_TAC THENL
  [REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
     can (term_match [] `eventually (p:complex->bool) (net:complex net)`)
         (concl th)))) THEN
   REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
   MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
   REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
   ASM_SIMP_TAC[];
   ALL_TAC]) THEN
   (REWRITE_TAC[EVENTUALLY_AT] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC ANALYTIC_AT_TRANSFORM THEN
  MAP_EVERY EXISTS_TAC
   [`\z:complex. (ga:complex->complex) z + c0`; `d:real`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
  [MATCH_MP_TAC ANALYTIC_ON_ADD THEN
   ASM_REWRITE_TAC[ANALYTIC_ON_CONST; ETA_AX];
   ALL_TAC] THEN
  X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
  ASM_CASES_TAC `w = (cmap:(B->bool)->(B->bool)->complex) v v` THENL
  [ASM_REWRITE_TAC[COMPLEX_ADD_LID]; ASM_SMT_TAC[DIST_POS_LT]])]);;

let CURVE_COMPLEX_CHARTS_ORD_ANALYTIC_ORDER = prove
 (`!(l:B ring) (h:complex->B) tp src cmap cinv v w f c.
      field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
      curve_complex_charts l h (tp,src,cmap,cinv) /\
      complex_manifold (tp,src,cmap,cinv) /\ hausdorff_space tp /\
      curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
      curve_place (complex_ring,l) h v /\ curve_place (complex_ring,l) h w /\
      w IN src v /\ f IN w /\ ~(ring_sub l f (h c) = ring_0 l)
      ==> ~((\z. curve_eval (complex_ring,l) h (cinv v z) f - c) analytic_on
            {cmap v w} /\
            eventually
             (\z. curve_eval (complex_ring,l) h (cinv v z) f - c = Cx(&0))
             (at (cmap v w))) /\
          curve_ord l w (ring_sub l f (h c)) =
          &(analytic_order
             (\z. curve_eval (complex_ring,l) h (cinv v z) f - c)
             (cmap v w))`,
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (SUBGOAL_THEN
   `!p. curve_place (complex_ring,l) (h:complex->B) p
        ==> curve_place_degree (complex_ring,l) h p = 1`
  ASSUME_TAC THENL
  [ASM_MESON_TAC[CURVE_PLACE_DEGREE_COMPLEX] THEN NO_TAC; ALL_TAC]) THEN
  (FIRST_ASSUM(STRIP_ASSUME_TAC o
  GEN_REWRITE_RULE I [curve_complex_charts])) THEN
  (MP_TAC(ISPECL [`tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `v:B->bool`]
         COMPLEX_CHARTED_SPACE_CHART) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC) THEN
  (MP_TAC(ISPECL [`tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `w:B->bool`]
         COMPLEX_CHARTED_SPACE_CHART) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC) THEN
  (SUBGOAL_THEN
   `!z. z IN IMAGE ((cmap:(B->bool)->(B->bool)->complex) v) (src v)
        ==> curve_place (complex_ring,l) (h:complex->B) (cinv v z)`
  ASSUME_TAC THENL
  [REPEAT STRIP_TAC THEN
   SUBGOAL_THEN `(cinv:(B->bool)->complex->(B->bool)) v z IN topspace tp`
   MP_TAC THENL
   [ASM_SMT_TAC[OPEN_IN_SUBSET; SUBSET] THEN NO_TAC;
    ASM_REWRITE_TAC[IN_ELIM_THM]] THEN NO_TAC;
   ALL_TAC]) THEN
  (SUBGOAL_THEN
   `?e. &0 < e /\
        ball((cmap:(B->bool)->(B->bool)->complex) v w,e) SUBSET
        IMAGE (cmap v) (src v)`
  STRIP_ASSUME_TAC THENL
  [ASM_SMT_TAC[OPEN_CONTAINS_BALL; FUN_IN_IMAGE] THEN NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN
   `(cinv:(B->bool)->complex->(B->bool)) v (cmap v w) = w /\
    (cinv:(B->bool)->complex->(B->bool)) w (cmap w w) = w`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[] THEN NO_TAC; ALL_TAC]) THEN
  (MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w:B->bool`]
         CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
  (SUBGOAL_THEN
   `(f:B) IN ring_carrier l /\ (h:complex->B) c IN ring_carrier l /\
    ring_sub l f ((h:complex->B) c) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
  [SUBGOAL_THEN `(h:complex->B) c IN w` ASSUME_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN NO_TAC; ALL_TAC] THEN
   ASM_SMT_TAC[SUBSET; RING_SUB] THEN NO_TAC;
   ALL_TAC]) THEN
  (MP_TAC(ISPECL [`tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `v:B->bool`; `w:B->bool`;
                 `w:B->bool`] COMPLEX_MANIFOLD_TRANSITION_AT) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC) THEN
  (FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [EVENTUALLY_AT]) THEN
  REWRITE_TAC[o_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC)) THEN
  (SUBGOAL_THEN
   `!z. dist(z,(cmap:(B->bool)->(B->bool)->complex) v w) < d
        ==> (cinv:(B->bool)->complex->(B->bool)) w (cmap w (cinv v z)) =
            cinv v z`
  ASSUME_TAC THENL
  [X_GEN_TAC `z:complex` THEN
   ASM_CASES_TAC `z = (cmap:(B->bool)->(B->bool)->complex) v w` THENL
   [ASM_REWRITE_TAC[] THEN NO_TAC; ASM_SMT_TAC[DIST_POS_LT] THEN NO_TAC];
   ALL_TAC]) THEN
  (MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
                 `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `w:B->bool`; `f:B`]
         CURVE_COMPLEX_CHARTS_READ_ANALYTIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
  (SUBGOAL_THEN
   `(\z. curve_eval (complex_ring,l) (h:complex->B)
           ((cinv:(B->bool)->complex->(B->bool)) v z) f) analytic_on
    {(cmap:(B->bool)->(B->bool)->complex) v w}`
  ASSUME_TAC THENL
  [MATCH_MP_TAC ANALYTIC_AT_TRANSFORM THEN
   EXISTS_TAC
    `(\u. curve_eval (complex_ring,l) (h:complex->B)
            ((cinv:(B->bool)->complex->(B->bool)) w u) f) o
     ((cmap:(B->bool)->(B->bool)->complex) w o cinv v)` THEN
   EXISTS_TAC `d:real` THEN ASM_SIMP_TAC[o_THM] THEN
   MATCH_MP_TAC ANALYTIC_ON_COMPOSE THEN
   ASM_REWRITE_TAC[IMAGE_CLAUSES] THEN NO_TAC;
   ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!x. x IN ring_carrier l /\ ~(x = ring_0 l)
        ==> has_meromorphic_order
             (\z. curve_eval (complex_ring,l) (h:complex->B)
                    ((cinv:(B->bool)->complex->(B->bool)) v z) x)
             ((cmap:(B->bool)->(B->bool)->complex) v w) (curve_ord l w x)`
  ASSUME_TAC THENL
  [X_GEN_TAC `x:B` THEN STRIP_TAC THEN
   MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_EVENTUALLY_EQ THEN
   EXISTS_TAC
    `(\u. curve_eval (complex_ring,l) (h:complex->B)
            ((cinv:(B->bool)->complex->(B->bool)) w u) x) o
     ((cmap:(B->bool)->(B->bool)->complex) w o cinv v)` THEN
   CONJ_TAC THENL
   [MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_COMPOSE THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I
      [curve_charts_meromorphic]) THEN
    ASM_REWRITE_TAC[] THEN NO_TAC;
    ALL_TAC] THEN
   UNDISCH_TAC
    `eventually
      (\z. (cinv:(B->bool)->complex->(B->bool)) w
             (((cmap:(B->bool)->(B->bool)->complex) w o cinv v) z) =
           cinv v z)
      (at (cmap v w))` THEN
   MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
   SIMP_TAC[o_THM] THEN NO_TAC;
   ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!z. z IN IMAGE ((cmap:(B->bool)->(B->bool)->complex) v) (src v) /\
        ~(curve_eval (complex_ring,l) (h:complex->B) (cinv v z)
            (ring_inv l (ring_sub l f (h c))) = Cx(&0))
        ==> curve_eval (complex_ring,l) h (cinv v z) f =
            curve_eval (complex_ring,l) h (cinv v z) (ring_sub l f (h c)) +
            c`
  ASSUME_TAC THENL
  [X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
   SUBGOAL_THEN
    `curve_place (complex_ring,l) (h:complex->B)
       ((cinv:(B->bool)->complex->(B->bool)) v z) /\
     curve_place_degree (complex_ring,l) h (cinv v z) = 1`
   STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[] THEN NO_TAC; ALL_TAC] THEN
   SUBGOAL_THEN
    `ring_sub l f ((h:complex->B) c) IN
     (cinv:(B->bool)->complex->(B->bool)) v z`
   ASSUME_TAC THENL
   [REFUTE_THEN ASSUME_TAC THEN
    SUBGOAL_THEN
     `&0 < curve_ord l ((cinv:(B->bool)->complex->(B->bool)) v z)
             (ring_inv l (ring_sub l f ((h:complex->B) c)))`
    ASSUME_TAC THENL
    [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
                    `(cinv:(B->bool)->complex->(B->bool)) v z`;
                    `ring_sub l f ((h:complex->B) c)`]
                   CURVE_PLACE_MEM_ORD) THEN
     MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
                    `(cinv:(B->bool)->complex->(B->bool)) v z`;
                    `ring_sub l f ((h:complex->B) c)`] CURVE_ORD_INV) THEN
     ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
     ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv l (ring_sub l f ((h:complex->B) c)) IN
      (cinv:(B->bool)->complex->(B->bool)) v z`
    ASSUME_TAC THENL
    [MATCH_MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`]
                    CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
     ASM_SIMP_TAC[RING_INV; INT_LT_IMP_LE];
     ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
                   `(cinv:(B->bool)->complex->(B->bool)) v z`;
                   `ring_inv l (ring_sub l f ((h:complex->B) c))`]
           CURVE_EVAL_EQ_0) THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; COMPLEX_RING_CLAUSES;
                 INT_ARITH `!x:int. &1 <= x <=> &0 < x`];
    ALL_TAC] THEN
   SUBGOAL_THEN
    `(h:complex->B) c IN (cinv:(B->bool)->complex->(B->bool)) v z`
   ASSUME_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
                   `(cinv:(B->bool)->complex->(B->bool)) v z`]
           CURVE_PLACE_IMP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
   SUBGOAL_THEN
    `(f:B) = ring_add l (ring_sub l f (h c)) ((h:complex->B) c)`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
   [ASM_SIMP_TAC[RING_RULE `ring_add (r:B ring) (ring_sub r x y) y = x`];
    ALL_TAC] THEN
   MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
                  `(cinv:(B->bool)->complex->(B->bool)) v z`;
                  `ring_sub l f ((h:complex->B) c)`; `(h:complex->B) c`]
          CURVE_EVAL_ADD) THEN
   ASM_SIMP_TAC[COMPLEX_RING_CLAUSES] THEN
   DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
   AP_TERM_TAC THEN MATCH_MP_TAC CURVE_EVAL_CONST THEN
   ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
   ALL_TAC]) THEN
  (SUBGOAL_THEN
   `eventually
     (\z. z IN IMAGE ((cmap:(B->bool)->(B->bool)->complex) v) (src v))
     (at (cmap v w))`
  ASSUME_TAC THENL
  [MATCH_MP_TAC EVENTUALLY_AT_OF_BALL THEN EXISTS_TAC `e:real` THEN
   ASM_REWRITE_TAC[GSYM SUBSET] THEN NO_TAC;
   ALL_TAC]) THEN
  (SUBGOAL_THEN
   `has_meromorphic_order
     (\z. curve_eval (complex_ring,l) (h:complex->B)
            ((cinv:(B->bool)->complex->(B->bool)) v z) f - c)
     ((cmap:(B->bool)->(B->bool)->complex) v w)
     (curve_ord l w (ring_sub l f (h c)))`
  ASSUME_TAC THENL
  [MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_EVENTUALLY_EQ THEN
   EXISTS_TAC
    `\z. curve_eval (complex_ring,l) (h:complex->B)
           ((cinv:(B->bool)->complex->(B->bool)) v z) (ring_sub l f (h c))` THEN
   CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
   SUBGOAL_THEN
    `eventually
      (\z. ~(curve_eval (complex_ring,l) (h:complex->B)
               ((cinv:(B->bool)->complex->(B->bool)) v z)
               (ring_inv l (ring_sub l f (h c))) = Cx(&0)))
      (at ((cmap:(B->bool)->(B->bool)->complex) v w))`
   MP_TAC THENL
   [MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_EVENTUALLY_NONZERO THEN
    EXISTS_TAC
     `curve_ord l (w:B->bool) (ring_inv l (ring_sub l f ((h:complex->B) c)))`
    THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN NO_TAC;
    ALL_TAC] THEN
   UNDISCH_TAC
    `eventually
      (\z. z IN IMAGE ((cmap:(B->bool)->(B->bool)->complex) v) (src v))
      (at (cmap v w))` THEN
   REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
   MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
   X_GEN_TAC `z:complex` THEN BETA_TAC THEN STRIP_TAC THEN
   ASM_SIMP_TAC[COMPLEX_RING `(a + b) - b:complex = a`] THEN NO_TAC;
   ALL_TAC]) THEN
  (SUBGOAL_THEN
   `~(eventually
       (\z. curve_eval (complex_ring,l) (h:complex->B)
              ((cinv:(B->bool)->complex->(B->bool)) v z) f - c = Cx(&0))
       (at ((cmap:(B->bool)->(B->bool)->complex) v w)))`
  ASSUME_TAC THENL
  [FIRST_ASSUM(MP_TAC o MATCH_MP HAS_MEROMORPHIC_ORDER_EVENTUALLY_NONZERO) THEN
   REWRITE_TAC[TAUT `a ==> ~b <=> ~(b /\ a)`; GSYM EVENTUALLY_AND] THEN
   DISCH_THEN(MP_TAC o MATCH_MP EVENTUALLY_HAPPENS) THEN
   REWRITE_TAC[TRIVIAL_LIMIT_AT] THEN BETA_TAC THEN MESON_TAC[] THEN NO_TAC;
   ALL_TAC]) THEN
  (SUBGOAL_THEN
   `(\z. curve_eval (complex_ring,l) (h:complex->B)
           ((cinv:(B->bool)->complex->(B->bool)) v z) f - c) analytic_on
    {(cmap:(B->bool)->(B->bool)->complex) v w}`
  ASSUME_TAC THENL
  [MATCH_MP_TAC ANALYTIC_ON_SUB THEN
   ASM_REWRITE_TAC[ANALYTIC_ON_CONST] THEN NO_TAC;
   ALL_TAC]) THEN
  (CONJ_TAC THENL
  [ASM_REWRITE_TAC[] THEN NO_TAC;
   MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_UNIQUE THEN
   MAP_EVERY EXISTS_TAC
    [`\z. curve_eval (complex_ring,l) (h:complex->B)
            ((cinv:(B->bool)->complex->(B->bool)) v z) f - c`;
     `(cmap:(B->bool)->(B->bool)->complex) v w`] THEN
   ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_ANALYTIC THEN
   BETA_TAC THEN ASM_REWRITE_TAC[]]));;

let CURVE_COMPLEX_CHARTS_EVENTUALLY_MEM = prove
 (`!(l:B ring) (h:complex->B) tp src cmap cinv v g.
      field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
      curve_complex_charts l h (tp,src,cmap,cinv) /\
      curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
      curve_place (complex_ring,l) h v /\ g IN ring_carrier l
      ==> eventually
           (\z. z IN IMAGE (cmap v) (src v) /\
                curve_place (complex_ring,l) h (cinv v z) /\ g IN cinv v z)
           (at (cmap v v))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. curve_place (complex_ring,l) (h:complex->B) p
        ==> curve_place_degree (complex_ring,l) h p = 1`
  ASSUME_TAC THENL
  [ASM_MESON_TAC[CURVE_PLACE_DEGREE_COMPLEX] THEN NO_TAC; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_complex_charts]) THEN
  MP_TAC(ISPECL [`tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `v:B->bool`]
         COMPLEX_CHARTED_SPACE_CHART) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN IMAGE ((cmap:(B->bool)->(B->bool)->complex) v) (src v)
        ==> curve_place (complex_ring,l) (h:complex->B) (cinv v z)`
  ASSUME_TAC THENL
  [REPEAT STRIP_TAC THEN
   SUBGOAL_THEN `(cinv:(B->bool)->complex->(B->bool)) v z IN topspace tp`
   MP_TAC THENL
   [ASM_SMT_TAC[OPEN_IN_SUBSET; SUBSET] THEN NO_TAC;
    ASM_REWRITE_TAC[IN_ELIM_THM]] THEN NO_TAC;
   ALL_TAC] THEN
  SUBGOAL_THEN
   `?e. &0 < e /\
        ball((cmap:(B->bool)->(B->bool)->complex) v v,e) SUBSET
        IMAGE (cmap v) (src v)`
  STRIP_ASSUME_TAC THENL
  [ASM_SMT_TAC[OPEN_CONTAINS_BALL; FUN_IN_IMAGE] THEN NO_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v:B->bool`]
         CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `eventually (\z. z IN ball((cmap:(B->bool)->(B->bool)->complex) v v,e))
      (at (cmap v v))`
  ASSUME_TAC THENL
  [REWRITE_TAC[EVENTUALLY_AT] THEN EXISTS_TAC `e:real` THEN
   ASM_REWRITE_TAC[IN_BALL] THEN MESON_TAC[DIST_SYM] THEN NO_TAC;
   ALL_TAC] THEN
  ASM_CASES_TAC `g = ring_0 (l:B ring)` THENL
  [UNDISCH_TAC
    `eventually (\z. z IN ball((cmap:(B->bool)->(B->bool)->complex) v v,e))
       (at (cmap v v))` THEN
   MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
   X_GEN_TAC `z:complex` THEN BETA_TAC THEN DISCH_TAC THEN
   ASM_SMT_TAC[SUBSET; CURVE_PLACE_IMP] THEN NO_TAC;
   ALL_TAC] THEN
  SUBGOAL_THEN
   `!y z. y IN ring_carrier l /\ ~(y = ring_0 l) /\
          z IN IMAGE ((cmap:(B->bool)->(B->bool)->complex) v) (src v) /\
          ~(curve_eval (complex_ring,l) (h:complex->B)
              ((cinv:(B->bool)->complex->(B->bool)) v z) (ring_inv l y) =
            Cx(&0))
          ==> y IN cinv v z`
  ASSUME_TAC THENL
  [REPEAT STRIP_TAC THEN
   SUBGOAL_THEN
    `curve_place (complex_ring,l) (h:complex->B)
       ((cinv:(B->bool)->complex->(B->bool)) v z) /\
     curve_place_degree (complex_ring,l) h (cinv v z) = 1`
   STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[] THEN NO_TAC; ALL_TAC] THEN
   REFUTE_THEN ASSUME_TAC THEN
   SUBGOAL_THEN
    `&0 < curve_ord l ((cinv:(B->bool)->complex->(B->bool)) v z)
            (ring_inv l (y:B))`
   ASSUME_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
                   `(cinv:(B->bool)->complex->(B->bool)) v z`; `y:B`]
                  CURVE_PLACE_MEM_ORD) THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
                   `(cinv:(B->bool)->complex->(B->bool)) v z`; `y:B`]
                  CURVE_ORD_INV) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
   SUBGOAL_THEN
    `ring_inv l (y:B) IN (cinv:(B->bool)->complex->(B->bool)) v z`
   ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`]
                   CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_SIMP_TAC[RING_INV; INT_LT_IMP_LE] THEN NO_TAC;
    ALL_TAC] THEN
   MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
                  `(cinv:(B->bool)->complex->(B->bool)) v z`;
                  `ring_inv l (y:B)`] CURVE_EVAL_EQ_0) THEN
   ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; COMPLEX_RING_CLAUSES;
                INT_ARITH `!x:int. &1 <= x <=> &0 < x`] THEN NO_TAC;
   ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`ring_inv l (g:B)`; `v:B->bool`] o
    GEN_REWRITE_RULE I [curve_charts_meromorphic]) THEN
  ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_MEROMORPHIC_ORDER_EVENTUALLY_NONZERO) THEN
  UNDISCH_TAC
   `eventually (\z. z IN ball((cmap:(B->bool)->(B->bool)->complex) v v,e))
      (at (cmap v v))` THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `z:complex` THEN BETA_TAC THEN STRIP_TAC THEN
  ASM_SMT_TAC[SUBSET]);;

let CURVE_READ_DIFFERENTIAL_SMUL_KAHLER_D =
let ane2_inford = prove
 (`!fz tz (c:complex).
      fz analytic_on {c} /\ has_meromorphic_order tz c (&1) /\
      (!n. ?ez. ez analytic_on {c} /\
                eventually (\w. fz w = tz w pow n * ez w) (at c))
      ==> eventually (\w. fz w = Cx(&0)) (at c)`,
  REPEAT STRIP_TAC THEN REFUTE_THEN ASSUME_TAC THEN
  MP_TAC(ISPECL [`fz:complex->complex`; `c:complex`]
    HAS_MEROMORPHIC_ORDER_ANALYTIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `analytic_order (fz:complex->complex) c + 1`) THEN
  DISCH_THEN(X_CHOOSE_THEN `ez:complex->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(eventually (\w. (ez:complex->complex) w = Cx(&0)) (at c))`
  ASSUME_TAC THENL
  [DISCH_TAC THEN
   UNDISCH_TAC `~eventually (\w. (fz:complex->complex) w = Cx(&0)) (at c)` THEN
   REWRITE_TAC[] THEN
   UNDISCH_TAC
    `eventually (\w. (fz:complex->complex) w =
                     tz w pow (analytic_order fz c + 1) * ez w) (at c)` THEN
   UNDISCH_TAC `eventually (\w. (ez:complex->complex) w = Cx(&0)) (at c)` THEN
   REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
   MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
   SIMP_TAC[COMPLEX_MUL_RZERO] THEN NO_TAC;
   ALL_TAC] THEN
  MP_TAC(ISPECL [`ez:complex->complex`; `c:complex`]
    HAS_MEROMORPHIC_ORDER_ANALYTIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`tz:complex->complex`; `c:complex`; `&1:int`;
                 `analytic_order (fz:complex->complex) c + 1`]
    HAS_MEROMORPHIC_ORDER_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\w. (tz:complex->complex) w pow (analytic_order fz c + 1)`;
                 `ez:complex->complex`; `c:complex`;
                 `(&(analytic_order (fz:complex->complex) c + 1) * &1):int`;
                 `(&(analytic_order (ez:complex->complex) c)):int`]
    HAS_MEROMORPHIC_ORDER_MUL) THEN
  ASM_REWRITE_TAC[] THEN BETA_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `has_meromorphic_order (fz:complex->complex) c
     ((&(analytic_order fz c + 1) * &1) +
      &(analytic_order (ez:complex->complex) c))`
  ASSUME_TAC THENL
  [MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_EVENTUALLY_EQ THEN
   EXISTS_TAC
    `\w. (tz:complex->complex) w pow (analytic_order fz c + 1) * ez w` THEN
   BETA_TAC THEN ASM_REWRITE_TAC[] THEN
   ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN ASM_REWRITE_TAC[] THEN NO_TAC;
   ALL_TAC] THEN
  MP_TAC(ISPECL [`fz:complex->complex`; `c:complex`;
                 `(&(analytic_order (fz:complex->complex) c)):int`;
                 `((&(analytic_order (fz:complex->complex) c + 1) * &1) +
                   &(analytic_order (ez:complex->complex) c)):int`]
    HAS_MEROMORPHIC_ORDER_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
  MP_TAC(ISPEC `analytic_order (ez:complex->complex) c` INT_POS) THEN
  INT_ARITH_TAC) in
let ane2_evopen = prove
 (`!(pp:complex->bool) c.
      eventually pp (at c)
      ==> eventually (\z. ?e. &0 < e /\ !w. dist(w,z) < e ==> pp w) (at c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EVENTUALLY_AT] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:complex` THEN STRIP_TAC THEN BETA_TAC THEN
  EXISTS_TAC `min (dist(z:complex,c)) (d - dist(z,c))` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC `dist(w:complex,z) < min (dist(z,c)) (d - dist(z,c))` THEN
  UNDISCH_TAC `&0 < dist(z:complex,c)` THEN
  UNDISCH_TAC `dist(z:complex,c) < d` THEN
  NORM_ARITH_TAC) in
let ane2_r22km = prove
 (`!(l:B ring) (h:complex->B) x v g.
      field_extension (complex_ring,l) h /\
      transcendental_over (complex_ring,l) h x /\
      finite_extension
       (subfield_generated l
         (x INSERT IMAGE h (ring_carrier complex_ring)),l) I /\
      curve_place (complex_ring,l) h v /\ g IN v
      ==> curve_kahler_coeff (complex_ring,l) h (curve_uniformizer l v)
           (kahler_d (complex_ring,l) h g) IN v`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v:B->bool`]
    CURVE_UNIFORMIZER) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v:B->bool`]
    CURVE_PLACE_IMP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l /\ (g:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
  [ASM_SMT_TAC[transcendental_over; SUBSET] THEN NO_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= curve_ord l (v:B->bool) g` ASSUME_TAC THENL
  [ASM_CASES_TAC `g = ring_0 (l:B ring)` THEN
   ASM_REWRITE_TAC[CURVE_ORD_0; INT_LE_REFL] THEN
   ASM_SMT_TAC[CURVE_PLACE_MEM_ORD] THEN NO_TAC;
   ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`]
    CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
  ASM_REWRITE_TAC[CURVE_KAHLER_COEFF_IN_CARRIER] THEN
  MATCH_MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `x:B`;
                       `v:B->bool`; `curve_uniformizer l (v:B->bool)`;
                       `g:B`] CURVE_KAHLER_COEFF_D_INTEGRAL_CHAR0) THEN
  ASM_REWRITE_TAC[RING_CHAR_COMPLEX_RING]) in
let ane2_r22dec = prove
 (`!(l:B ring) (h:complex->B) v g.
      field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
      curve_place (complex_ring,l) h v /\ g IN v
      ==> ?a0 r. r IN v /\
                 g = ring_add l (h a0) (ring_mul l (curve_uniformizer l v) r)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `ut = curve_uniformizer l (v:B->bool)` THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v:B->bool`]
    CURVE_UNIFORMIZER) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v:B->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN STRIP_TAC THEN
  SUBGOAL_THEN `curve_place_degree (complex_ring,l) (h:complex->B) v = 1`
  ASSUME_TAC THENL
  [ASM_MESON_TAC[CURVE_PLACE_DEGREE_COMPLEX] THEN NO_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(ut = ring_0 (l:B ring))` ASSUME_TAC THENL
  [DISCH_TAC THEN UNDISCH_TAC `curve_ord l (v:B->bool) ut = &1` THEN
   ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC THEN NO_TAC;
   ALL_TAC] THEN
  ABBREV_TAC `a0 = curve_eval (complex_ring,l) (h:complex->B) v g` THEN
  EXISTS_TAC `a0:complex` THEN
  SUBGOAL_THEN `(g:B) IN ring_carrier l /\ (h:complex->B) a0 IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SUBSET] THEN NO_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `g = (h:complex->B) a0` THENL
  [EXISTS_TAC `ring_0 (l:B ring)` THEN
   ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO] THEN NO_TAC;
   ALL_TAC] THEN
  SUBGOAL_THEN `&0 < curve_ord l (v:B->bool) (ring_sub l g ((h:complex->B) a0))`
  ASSUME_TAC THENL
  [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v:B->bool`;
                  `g:B`; `a0:complex`] CURVE_EVAL_EQ_CONST) THEN
   ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN NO_TAC;
   ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_sub l g ((h:complex->B) a0) = ring_0 l) /\
    ring_sub l g (h a0) IN ring_carrier l /\
    ring_inv l (ut:B) IN ring_carrier l /\ ~(ring_inv l (ut:B) = ring_0 l)`
  STRIP_ASSUME_TAC THENL
  [ASM_SIMP_TAC[RING_SUB_EQ_0; RING_SUB; RING_INV; FIELD_INV_EQ_0] THEN NO_TAC;
   ALL_TAC] THEN
  EXISTS_TAC
   `ring_mul l (ring_inv l ut) (ring_sub l g ((h:complex->B) a0))` THEN
  CONJ_TAC THENL
  [MATCH_MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`]
     CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
   ASM_SIMP_TAC[RING_MUL] THEN
   MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v:B->bool`;
                  `ring_inv l (ut:B)`; `ring_sub l g ((h:complex->B) a0)`]
     CURVE_ORD_MUL) THEN
   MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v:B->bool`;
                  `ut:B`] CURVE_ORD_INV) THEN
   ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
   DISCH_THEN SUBST1_TAC THEN
   UNDISCH_TAC
    `&0 < curve_ord l (v:B->bool) (ring_sub l g ((h:complex->B) a0))` THEN
   INT_ARITH_TAC;
   ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV; RING_MUL_LID;
               RING_RULE `ring_add (r:B ring) y (ring_sub r x y) = x`]) in
let ane2_r22kl = prove
 (`!(l:B ring) (h:complex->B) x v a0 r.
      field_extension (complex_ring,l) h /\
      transcendental_over (complex_ring,l) h x /\
      finite_extension
       (subfield_generated l
         (x INSERT IMAGE h (ring_carrier complex_ring)),l) I /\
      curve_place (complex_ring,l) h v /\ r IN ring_carrier l
      ==> curve_kahler_coeff (complex_ring,l) h (curve_uniformizer l v)
           (kahler_d (complex_ring,l) h
             (ring_add l (h a0) (ring_mul l (curve_uniformizer l v) r))) =
          ring_add l
           (ring_mul l (curve_uniformizer l v)
             (curve_kahler_coeff (complex_ring,l) h (curve_uniformizer l v)
               (kahler_d (complex_ring,l) h r)))
           r`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `ut = curve_uniformizer l (v:B->bool)` THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v:B->bool`]
    CURVE_UNIFORMIZER) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v:B->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN STRIP_TAC THEN
  SUBGOAL_THEN `perfect_field complex_ring` ASSUME_TAC THENL
  [SIMP_TAC[PERFECT_FIELD_CHAR_0; RING_CHAR_COMPLEX_RING] THEN
   ASM_MESON_TAC[field_extension] THEN NO_TAC;
   ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
  [ASM_SMT_TAC[transcendental_over] THEN NO_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `algebraic_extension
     (subfield_generated l
       (x INSERT IMAGE (h:complex->B) (ring_carrier complex_ring)),l) I`
  ASSUME_TAC THENL
  [ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN NO_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(h:complex->B) a0 IN ring_carrier l` ASSUME_TAC THENL
  [ASM_MESON_TAC[SUBSET] THEN NO_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`]
    DERIVATION_KAHLER_D) THEN
  ANTS_TAC THENL
  [ASM_SMT_TAC[field_extension; ring_monomorphism] THEN NO_TAC;
   DISCH_TAC] THEN
  SUBGOAL_THEN
   `kahler_d (complex_ring,l) (h:complex->B) r IN
    group_carrier(FST(kahler_module (complex_ring,l) h)) /\
    kahler_d (complex_ring,l) h ut IN
    group_carrier(FST(kahler_module (complex_ring,l) h))`
  STRIP_ASSUME_TAC THENL
  [ASM_SMT_TAC[DERIVATION_IN_CARRIER] THEN NO_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `SND(kahler_module (complex_ring,l) (h:complex->B)) ut
      (kahler_d (complex_ring,l) h r) IN
    group_carrier(FST(kahler_module (complex_ring,l) h)) /\
    SND(kahler_module (complex_ring,l) h) r
      (kahler_d (complex_ring,l) h ut) IN
    group_carrier(FST(kahler_module (complex_ring,l) h))`
  STRIP_ASSUME_TAC THENL
  [ASM_SMT_TAC[MODULE_SMUL_GEN; MODULE_KAHLER_MODULE] THEN NO_TAC;
   ALL_TAC] THEN
  SUBGOAL_THEN
   `kahler_d (complex_ring,l) (h:complex->B)
      (ring_add l (h a0) (ring_mul l ut r)) =
    group_mul (FST(kahler_module (complex_ring,l) h))
     (SND(kahler_module (complex_ring,l) h) ut (kahler_d (complex_ring,l) h r))
     (SND(kahler_module (complex_ring,l) h) r
       (kahler_d (complex_ring,l) h ut))`
  SUBST1_TAC THENL
  [FIRST_ASSUM(fun th ->
     ASM_SIMP_TAC[MATCH_MP DERIVATION_ADD th; MATCH_MP DERIVATION_MUL th;
                  MATCH_MP DERIVATION_ALGEBRA_MAP th; RING_MUL;
                  COMPLEX_RING_CLAUSES; IN_UNIV; GROUP_MUL_LID; GROUP_MUL]) THEN
   NO_TAC;
   ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `x:B`;
     `v:B->bool`; `ut:B`;
     `SND(kahler_module (complex_ring,l) (h:complex->B)) ut
        (kahler_d (complex_ring,l) h r)`;
     `SND(kahler_module (complex_ring,l) (h:complex->B)) r
        (kahler_d (complex_ring,l) h ut)`] CURVE_KAHLER_COEFF_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `x:B`;
     `v:B->bool`; `ut:B`; `ut:B`;
     `kahler_d (complex_ring,l) (h:complex->B) r`]
     CURVE_KAHLER_COEFF_SMUL_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `x:B`;
     `v:B->bool`; `ut:B`] CURVE_KAHLER_D_UNIFORMIZER_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `ut:B`; `r:B`]
     CURVE_KAHLER_COEFF_SMUL_D_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC) in
let ane2_r22mem = prove
 (`!(l:B ring) (h:complex->B) tp src cmap cinv v g.
      field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
      curve_complex_charts l h (tp,src,cmap,cinv) /\ hausdorff_space tp /\
      curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
      curve_place (complex_ring,l) h v /\ g IN ring_carrier l
      ==> eventually
           (\z. z IN IMAGE (cmap v) (src v) /\
                curve_place (complex_ring,l) h (cinv v z) /\ g IN cinv v z)
           (at (cmap v v))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_COMPLEX_CHARTS_EVENTUALLY_MEM THEN
  EXISTS_TAC `tp:(B->bool)topology` THEN ASM_REWRITE_TAC[]) in
let ane2_r22an = prove
 (`!(l:B ring) (h:complex->B) x tp src cmap cinv v g.
      field_extension (complex_ring,l) h /\
      transcendental_over (complex_ring,l) h x /\
      finite_extension
       (subfield_generated l
         (x INSERT IMAGE h (ring_carrier complex_ring)),l) I /\
      curve_over (complex_ring,l) h /\
      curve_complex_charts l h (tp,src,cmap,cinv) /\ hausdorff_space tp /\
      curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
      curve_place (complex_ring,l) h v /\ g IN v
      ==> (\z. complex_derivative
                (\u. curve_eval (complex_ring,l) h (cinv v u) g) z -
               curve_eval (complex_ring,l) h (cinv v z)
                (curve_kahler_coeff (complex_ring,l) h (curve_uniformizer l v)
                  (kahler_d (complex_ring,l) h g)) *
               complex_derivative
                (\u. curve_eval (complex_ring,l) h (cinv v u)
                       (curve_uniformizer l v)) z)
          analytic_on {cmap v v}`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ANALYTIC_ON_SUB THEN CONJ_TAC THENL
  [REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC ANALYTIC_COMPLEX_DERIVATIVE THEN
   MATCH_MP_TAC CURVE_COMPLEX_CHARTS_READ_ANALYTIC THEN
   ASM_MESON_TAC[] THEN NO_TAC;
   ALL_TAC] THEN
  MATCH_MP_TAC ANALYTIC_ON_MUL THEN CONJ_TAC THENL
  [MATCH_MP_TAC CURVE_COMPLEX_CHARTS_READ_ANALYTIC THEN
   ASM_MESON_TAC[ane2_r22km] THEN NO_TAC;
   ALL_TAC] THEN
  REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC ANALYTIC_COMPLEX_DERIVATIVE THEN
  MATCH_MP_TAC CURVE_COMPLEX_CHARTS_READ_ANALYTIC THEN
  ASM_SMT_TAC[CURVE_UNIFORMIZER]) in
let ane2_r22st = prove
 (`!(l:B ring) (h:complex->B) x tp src cmap cinv v a0 r.
      field_extension (complex_ring,l) h /\
      transcendental_over (complex_ring,l) h x /\
      finite_extension
       (subfield_generated l
         (x INSERT IMAGE h (ring_carrier complex_ring)),l) I /\
      curve_over (complex_ring,l) h /\
      curve_complex_charts l h (tp,src,cmap,cinv) /\ hausdorff_space tp /\
      curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
      curve_place (complex_ring,l) h v /\ r IN v
      ==> eventually
           (\z. complex_derivative
                 (\u. curve_eval (complex_ring,l) h (cinv v u)
      (ring_add l (h a0) (ring_mul l (curve_uniformizer l v) r))) z -
                curve_eval (complex_ring,l) h (cinv v z)
      (curve_kahler_coeff (complex_ring,l) h (curve_uniformizer l v)
        (kahler_d (complex_ring,l) h (ring_add l (h a0) (ring_mul l
          (curve_uniformizer l v) r)))) *
                complex_derivative (\u. curve_eval (complex_ring,l) h (cinv v u)
      (curve_uniformizer l v)) z =
                curve_eval (complex_ring,l) h (cinv v z)
      (curve_uniformizer l v) *
                (complex_derivative (\u. curve_eval (complex_ring,l) h (cinv
                  v u)
      r) z -
                 curve_eval (complex_ring,l) h (cinv v z)
      (curve_kahler_coeff (complex_ring,l) h (curve_uniformizer l v)
        (kahler_d (complex_ring,l) h r)) *
                 complex_derivative (\u. curve_eval (complex_ring,l) h (cinv
                   v u)
      (curve_uniformizer l v)) z))
           (at (cmap v v))`,
  (REPEAT GEN_TAC THEN ABBREV_TAC `ut = curve_uniformizer l (v:B->bool)`
  THEN
  STRIP_TAC) THEN
  (SUBGOAL_THEN
   `!p. curve_place (complex_ring,l) (h:complex->B) p
        ==> curve_place_degree (complex_ring,l) h p = 1`
  ASSUME_TAC THENL
  [ASM_MESON_TAC[CURVE_PLACE_DEGREE_COMPLEX] THEN NO_TAC; ALL_TAC]) THEN
  (MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v:B->bool`]
    CURVE_UNIFORMIZER) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v:B->bool`]
    CURVE_PLACE_IMP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
  (SUBGOAL_THEN `(r:B) IN ring_carrier l` ASSUME_TAC THENL
  [ASM_MESON_TAC[SUBSET] THEN NO_TAC; ALL_TAC]) THEN
  (MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `v:B->bool`;
                 `a0:complex`; `r:B`] ane2_r22kl) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC) THEN
  (ABBREV_TAC `kr = curve_kahler_coeff (complex_ring,l) (h:complex->B) ut
                    (kahler_d (complex_ring,l) h r)`) THEN
  (SUBGOAL_THEN `(kr:B) IN v` ASSUME_TAC THENL
  [EXPAND_TAC "kr" THEN EXPAND_TAC "ut" THEN MATCH_MP_TAC ane2_r22km THEN
   ASM_SMT_TAC[] THEN NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN `(kr:B) IN ring_carrier l` ASSUME_TAC THENL
  [ASM_SMT_TAC[SUBSET] THEN NO_TAC; ALL_TAC]) THEN
  (MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
                 `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `v:B->bool`; `ut:B`]
         CURVE_COMPLEX_CHARTS_READ_ANALYTIC) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
                 `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `v:B->bool`; `r:B`]
         CURVE_COMPLEX_CHARTS_READ_ANALYTIC) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ANALYTIC_AT_BALL] THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `e2:real` STRIP_ASSUME_TAC)) THEN
  (SUBGOAL_THEN
   `eventually
     (\z. z IN ball((cmap:(B->bool)->(B->bool)->complex) v v,min e1 e2))
     (at (cmap v v))`
  ASSUME_TAC THENL
  [REWRITE_TAC[EVENTUALLY_AT] THEN EXISTS_TAC `min e1 e2:real` THEN
   ASM_REWRITE_TAC[IN_BALL; REAL_LT_MIN] THEN MESON_TAC[DIST_SYM] THEN NO_TAC;
   ALL_TAC]) THEN
  (MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
                 `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `v:B->bool`; `ut:B`]
         ane2_r22mem) THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
                 `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `v:B->bool`; `r:B`]
         ane2_r22mem) THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
                 `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `v:B->bool`; `kr:B`]
         ane2_r22mem) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  DISCH_THEN(MP_TAC o BETA_RULE o MATCH_MP ane2_evopen) THEN
  UNDISCH_TAC
   `eventually
     (\z. z IN ball((cmap:(B->bool)->(B->bool)->complex) v v,min e1 e2))
     (at (cmap v v))` THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `z:complex` THEN BETA_TAC THEN STRIP_TAC) THEN
  (SUBGOAL_THEN
   `!w. dist(w,z) < e
        ==> curve_place (complex_ring,l) (h:complex->B)
              ((cinv:(B->bool)->complex->(B->bool)) v w) /\
            ut IN cinv v w /\ r IN cinv v w /\ kr IN cinv v w /\
            h a0 IN cinv v w /\ ring_mul l ut r IN cinv v w /\
            ring_mul l ut kr IN cinv v w`
  ASSUME_TAC THENL
  [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
   FIRST_X_ASSUM(MP_TAC o SPEC `w:complex`) THEN ASM_REWRITE_TAC[] THEN
   STRIP_TAC THEN
   MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
                  `(cinv:(B->bool)->complex->(B->bool)) v w`]
     CURVE_PLACE_IMP) THEN
   ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; subring_of] THEN
   STRIP_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC;
   ALL_TAC]) THEN
  (SUBGOAL_THEN
   `(\u. curve_eval (complex_ring,l) (h:complex->B)
      ((cinv:(B->bool)->complex->(B->bool)) v u) r) complex_differentiable at
        z /\
    (\u. curve_eval (complex_ring,l) h (cinv v u)
      ut) complex_differentiable at z`
  STRIP_ASSUME_TAC THENL
  [CONJ_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THENL
   [EXISTS_TAC `ball((cmap:(B->bool)->(B->bool)->complex) v v,e1)`;
    EXISTS_TAC `ball((cmap:(B->bool)->(B->bool)->complex) v v,e2)`] THEN
   ASM_REWRITE_TAC[OPEN_BALL] THEN
   UNDISCH_TAC
    `z IN ball((cmap:(B->bool)->(B->bool)->complex) v v,min e1 e2)` THEN
   REWRITE_TAC[IN_BALL; REAL_LT_MIN] THEN MESON_TAC[] THEN NO_TAC;
   ALL_TAC]) THEN
  (SUBGOAL_THEN
   `complex_derivative
      (\u. curve_eval (complex_ring,l) (h:complex->B)
      ((cinv:(B->bool)->complex->(B->bool)) v u) (ring_add l (h a0) (ring_mul
        l ut r))) z =
    Cx(&0) + (curve_eval (complex_ring,l) h (cinv v z)
      ut * complex_derivative (\u. curve_eval (complex_ring,l) h (cinv v u)
      r) z +
              complex_derivative (\u. curve_eval (complex_ring,l) h (cinv v u)
      ut) z * curve_eval (complex_ring,l) h (cinv v z)
      r)`
  SUBST1_TAC THENL
  [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
   MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_AT THEN
   EXISTS_TAC `\u. a0 + curve_eval (complex_ring,l) (h:complex->B)
      ((cinv:(B->bool)->complex->(B->bool)) v u) ut * curve_eval
        (complex_ring,l) h (cinv v u)
      r` THEN EXISTS_TAC `e:real` THEN
   ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN BETA_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:complex`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[CURVE_EVAL_ADD; CURVE_EVAL_MUL; CURVE_EVAL_CONST;
                 COMPLEX_RING_CLAUSES; IN_UNIV] THEN NO_TAC;
    ALL_TAC] THEN
   MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_ADD THEN
   REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_CONST] THEN
   MP_TAC(ISPECL [`\u. curve_eval (complex_ring,l) (h:complex->B)
      ((cinv:(B->bool)->complex->(B->bool)) v u) ut`; `complex_derivative
        (\u. curve_eval (complex_ring,l) (h:complex->B)
      ((cinv:(B->bool)->complex->(B->bool)) v u) ut) z`;
                  `\u. curve_eval (complex_ring,l) (h:complex->B)
      ((cinv:(B->bool)->complex->(B->bool)) v u) r`; `complex_derivative (\u.
        curve_eval (complex_ring,l) (h:complex->B)
      ((cinv:(B->bool)->complex->(B->bool)) v u) r) z`;
                  `z:complex`] HAS_COMPLEX_DERIVATIVE_MUL_AT) THEN
   ASM_REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
   BETA_TAC THEN DISCH_THEN ACCEPT_TAC THEN NO_TAC;
   ALL_TAC]) THEN
  (FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
  ASM_REWRITE_TAC[DIST_REFL] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CURVE_EVAL_ADD; CURVE_EVAL_MUL; COMPLEX_RING_CLAUSES] THEN
  CONV_TAC COMPLEX_RING)) in
let ane2_r22pw = prove
 (`!(l:B ring) (h:complex->B) x tp src cmap cinv v.
      field_extension (complex_ring,l) h /\
      transcendental_over (complex_ring,l) h x /\
      finite_extension
       (subfield_generated l
         (x INSERT IMAGE h (ring_carrier complex_ring)),l) I /\
      curve_over (complex_ring,l) h /\
      curve_complex_charts l h (tp,src,cmap,cinv) /\ hausdorff_space tp /\
      curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
      curve_place (complex_ring,l) h v
      ==> !n g. g IN v
          ==> ?ez. ez analytic_on {cmap v v} /\
                   eventually
                    (\z. complex_derivative
                          (\u. curve_eval (complex_ring,l) h (cinv v u) g) z -
                         curve_eval (complex_ring,l) h (cinv v z)
                          (curve_kahler_coeff (complex_ring,l) h
                            (curve_uniformizer l v)
                            (kahler_d (complex_ring,l) h g)) *
                         complex_derivative
                          (\u. curve_eval (complex_ring,l) h (cinv v u)
                                 (curve_uniformizer l v)) z =
                         curve_eval (complex_ring,l) h (cinv v z)
                          (curve_uniformizer l v) pow n * ez z)
                    (at (cmap v v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
  [X_GEN_TAC `g:B` THEN DISCH_TAC THEN
   EXISTS_TAC
    `\z. complex_derivative
          (\u. curve_eval (complex_ring,l) (h:complex->B)
                 ((cinv:(B->bool)->complex->(B->bool)) v u) g) z -
         curve_eval (complex_ring,l) h (cinv v z)
          (curve_kahler_coeff (complex_ring,l) h (curve_uniformizer l v)
            (kahler_d (complex_ring,l) h g)) *
         complex_derivative
          (\u. curve_eval (complex_ring,l) h (cinv v u)
                 (curve_uniformizer l v)) z` THEN
   BETA_TAC THEN REWRITE_TAC[complex_pow; COMPLEX_MUL_LID; EVENTUALLY_TRUE] THEN
   MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`;
                  `tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
                  `cmap:(B->bool)->(B->bool)->complex`;
                  `cinv:(B->bool)->complex->(B->bool)`; `v:B->bool`; `g:B`]
         ane2_r22an) THEN
   ASM_REWRITE_TAC[] THEN NO_TAC;
   ALL_TAC] THEN
  X_GEN_TAC `g:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `v:B->bool`; `g:B`]
         ane2_r22dec) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:complex` (X_CHOOSE_THEN `r:B`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `r:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:complex->complex`
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  EXISTS_TAC `e1:complex->complex` THEN ASM_REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`;
                 `tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `v:B->bool`;
                 `a0:complex`; `r:B`]
         ane2_r22st) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `z:complex` THEN BETA_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[complex_pow; COMPLEX_MUL_ASSOC]) in
let ane2_cv = [`tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
               `cmap:(B->bool)->(B->bool)->complex`;
               `cinv:(B->bool)->complex->(B->bool)`; `v:B->bool`] in
let ane2_dft =
 `\z. complex_derivative
       (\u. curve_eval (complex_ring,l) (h:complex->B)
              ((cinv:(B->bool)->complex->(B->bool)) v u) f) z -
      curve_eval (complex_ring,l) h (cinv v z)
       (curve_kahler_coeff (complex_ring,l) h (curve_uniformizer l v)
         (kahler_d (complex_ring,l) h f)) *
      complex_derivative
       (\u. curve_eval (complex_ring,l) h (cinv v u)
              (curve_uniformizer l v)) z` in
let ane2_tz =
 `\z. curve_eval (complex_ring,l) (h:complex->B)
        ((cinv:(B->bool)->complex->(B->bool)) v z) (curve_uniformizer l v)` in
let ane2_kf =
 `curve_kahler_coeff (complex_ring,l) (h:complex->B) (curve_uniformizer l v)
    (kahler_d (complex_ring,l) h f)` in
prove
 (`!(l:B ring) (h:complex->B) x tp src cmap cinv v f a.
      field_extension (complex_ring,l) h /\
      transcendental_over (complex_ring,l) h x /\
      finite_extension
       (subfield_generated l
         (x INSERT IMAGE h (ring_carrier complex_ring)),l) I /\
      curve_over (complex_ring,l) h /\
      curve_complex_charts l h (tp,src,cmap,cinv) /\ hausdorff_space tp /\
      curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
      curve_place (complex_ring,l) h v /\ f IN v /\ a IN ring_carrier l
      ==> eventually
           (\z. curve_read_differential l h (tp,src,cmap,cinv) v
                 (SND(kahler_module (complex_ring,l) h) a
                   (kahler_d (complex_ring,l) h f)) z =
                curve_eval (complex_ring,l) h (cinv v z) a *
                complex_derivative
                 (\u. curve_eval (complex_ring,l) h (cinv v u) f) z)
           (at (cmap v v)) /\
          (a IN v
           ==> eventually
                (\z. curve_read_differential l h (tp,src,cmap,cinv) v
                      (SND(kahler_module (complex_ring,l) h) a
                        (kahler_d (complex_ring,l) h f)) z =
                     curve_eval (complex_ring,l) h (cinv v z) a *
                     complex_derivative
                      (\u. curve_eval (complex_ring,l) h (cinv v u) f) z)
                (at (cmap v v)) /\
               curve_read_differential l h (tp,src,cmap,cinv) v
                (SND(kahler_module (complex_ring,l) h) a
                  (kahler_d (complex_ring,l) h f)) (cmap v v) =
               curve_eval (complex_ring,l) h (cinv v (cmap v v)) a *
               complex_derivative
                (\u. curve_eval (complex_ring,l) h (cinv v u) f)
                (cmap v v))`,
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (SUBGOAL_THEN
   `!p. curve_place (complex_ring,l) (h:complex->B) p
        ==> curve_place_degree (complex_ring,l) h p = 1`
  ASSUME_TAC THENL
  [ASM_MESON_TAC[CURVE_PLACE_DEGREE_COMPLEX] THEN NO_TAC; ALL_TAC]) THEN
  (MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v:B->bool`]
         CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN STRIP_TAC) THEN
  (MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v:B->bool`]
         CURVE_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
  (SUBGOAL_THEN `(f:B) IN ring_carrier l` ASSUME_TAC THENL
  [ASM_MESON_TAC[SUBSET] THEN NO_TAC; ALL_TAC]) THEN
  (FIRST_ASSUM(STRIP_ASSUME_TAC o
  GEN_REWRITE_RULE I [curve_complex_charts])) THEN
  (MP_TAC(ISPECL ane2_cv COMPLEX_CHARTED_SPACE_CHART) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC) THEN
  (SUBGOAL_THEN `(cinv:(B->bool)->complex->(B->bool)) v (cmap v v) = v`
  ASSUME_TAC THENL [ASM_SMT_TAC[] THEN NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN `~(curve_uniformizer l v = ring_0 (l:B ring))`
  ASSUME_TAC THENL
  [DISCH_TAC THEN
   UNDISCH_TAC `curve_ord l (v:B->bool) (curve_uniformizer l v) = &1` THEN
   ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC THEN NO_TAC;
   ALL_TAC]) THEN
  (MP_TAC(BETA_RULE(ISPECL [ane2_dft; ane2_tz;
         `(cmap:(B->bool)->(B->bool)->complex) v v`] ane2_inford)) THEN
  ANTS_TAC THENL
  [REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL ([`l:B ring`; `h:complex->B`; `x:B`] @ ane2_cv @
      [`f:B`]) ane2_r22an) THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    FIRST_ASSUM(MP_TAC o
      SPECL [`curve_uniformizer l (v:B->bool)`; `v:B->bool`] o
      GEN_REWRITE_RULE I [curve_charts_meromorphic]) THEN
    ASM_REWRITE_TAC[] THEN NO_TAC;
    GEN_TAC THEN
    MP_TAC(ISPECL ([`l:B ring`; `h:complex->B`; `x:B`] @ ane2_cv)
      ane2_r22pw) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`n:num`; `f:B`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC] THEN NO_TAC;
   DISCH_THEN(fun th -> ASSUME_TAC th THEN
     LABEL_TAC "evd" (REWRITE_RULE[COMPLEX_SUB_0] th))]) THEN
  (MP_TAC(BETA_RULE(ISPECL [ane2_dft; `\z:complex. Cx(&0)`;
         `(cmap:(B->bool)->(B->bool)->complex) v v`]
         ANALYTIC_AT_EVENTUALLY_EQ_AT)) THEN
  ANTS_TAC THENL
  [REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL ([`l:B ring`; `h:complex->B`; `x:B`] @ ane2_cv @
      [`f:B`]) ane2_r22an) THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    REWRITE_TAC[ANALYTIC_ON_CONST] THEN NO_TAC;
    FIRST_ASSUM ACCEPT_TAC] THEN NO_TAC;
   REWRITE_TAC[COMPLEX_SUB_0] THEN DISCH_TAC]) THEN
  (MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `v:B->bool`; `f:B`]
         ane2_r22km) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; DISCH_TAC]) THEN
  (SUBGOAL_THEN
   `curve_kahler_coeff (complex_ring,l) (h:complex->B) (curve_uniformizer l v)
     (kahler_d (complex_ring,l) h f) IN ring_carrier l`
  ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET] THEN NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN `perfect_field complex_ring` ASSUME_TAC THENL
  [SIMP_TAC[PERFECT_FIELD_CHAR_0; RING_CHAR_COMPLEX_RING] THEN
   ASM_SMT_TAC[field_extension] THEN NO_TAC;
   ALL_TAC]) THEN
  (SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
  [ASM_SMT_TAC[transcendental_over] THEN NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN
   `algebraic_extension
     (subfield_generated l
       (x INSERT IMAGE (h:complex->B) (ring_carrier complex_ring)),l) I`
  ASSUME_TAC THENL
  [ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN NO_TAC; ALL_TAC]) THEN
  (MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`]
    DERIVATION_KAHLER_D) THEN
  ANTS_TAC THENL
  [ASM_SMT_TAC[field_extension; ring_monomorphism] THEN NO_TAC;
   DISCH_TAC]) THEN
  (SUBGOAL_THEN
   `kahler_d (complex_ring,l) (h:complex->B) f IN
    group_carrier(FST(kahler_module (complex_ring,l) h))` ASSUME_TAC THENL
  [ASM_SMT_TAC[DERIVATION_IN_CARRIER] THEN NO_TAC; ALL_TAC]) THEN
  (REWRITE_TAC[curve_read_differential] THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `x:B`;
                 `v:B->bool`; `curve_uniformizer l (v:B->bool)`; `a:B`;
                 `kahler_d (complex_ring,l) (h:complex->B) f`]
         CURVE_KAHLER_COEFF_SMUL_GEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; DISCH_THEN SUBST1_TAC]) THEN
  (MATCH_MP_TAC(TAUT `p /\ (r ==> q) ==> p /\ (r ==> p /\ q)`) THEN
  CONJ_TAC) THENL
  [(MP_TAC(ISPECL ([`l:B ring`; `h:complex->B`] @ ane2_cv @ [ane2_kf])
         ane2_r22mem) THEN
  MP_TAC(ISPECL ([`l:B ring`; `h:complex->B`] @ ane2_cv @ [`a:B`])
         ane2_r22mem) THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "evd" MP_TAC THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `z:complex` THEN BETA_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CURVE_EVAL_MUL; COMPLEX_RING_CLAUSES] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC]);
   (DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[CURVE_EVAL_MUL; COMPLEX_RING_CLAUSES] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC])]);;

let CURVE_COMPLEX_CHARTS_RESTRICT_CONTINUOUS =
let ane2_r22mem = prove
 (`!(l:B ring) (h:complex->B) tp src cmap cinv v g.
      field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
      curve_complex_charts l h (tp,src,cmap,cinv) /\ hausdorff_space tp /\
      curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
      curve_place (complex_ring,l) h v /\ g IN ring_carrier l
      ==> eventually
           (\z. z IN IMAGE (cmap v) (src v) /\
                curve_place (complex_ring,l) h (cinv v z) /\ g IN cinv v z)
           (at (cmap v v))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_COMPLEX_CHARTS_EVENTUALLY_MEM THEN
  EXISTS_TAC `tp:(B->bool)topology` THEN ASM_REWRITE_TAC[]) in
let ane2_r18res = prove
 (`!(l:B ring) (l2:C ring) (h:complex->B) (j:B->C) w.
      field_extension (complex_ring,l) h /\
      field_extension (complex_ring,l2) (j o h) /\
      curve_over (complex_ring,l) h /\ algebraic_extension (l,l2) j /\
      curve_place (complex_ring,l2) (j o h) w
      ==> curve_place (complex_ring,l) h
           {y | y IN ring_carrier l /\ j y IN w} /\
          !g. g IN {y | y IN ring_carrier l /\ j y IN w}
              ==> curve_eval (complex_ring,l2) (j o h) w (j g) =
                  curve_eval (complex_ring,l) h
                   {y | y IN ring_carrier l /\ j y IN w} g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. curve_place (complex_ring,l) (h:complex->B) p
        ==> curve_place_degree (complex_ring,l) h p = 1`
  ASSUME_TAC THENL
  [ASM_MESON_TAC[CURVE_PLACE_DEGREE_COMPLEX] THEN NO_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (l:B ring,l2:C ring) j` ASSUME_TAC THENL
  [ASM_SMT_TAC[algebraic_extension] THEN NO_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_place (complex_ring,l) (h:complex->B)
     {y | y IN ring_carrier l /\ (j:B->C) y IN w}`
  ASSUME_TAC THENL
  [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `l2:C ring`; `h:complex->B`;
                  `j:B->C`; `w:C->bool`] CURVE_PLACE_RESTRICT) THEN
   ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC THEN NO_TAC;
   ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:B` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC CURVE_EVAL_RESTRICT THEN ASM_SIMP_TAC[IN_ELIM_THM]) in
let ane2_r18ev = prove
 (`!(l:B ring) (h:complex->B) tp src cmap cinv v u e.
      field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
      curve_complex_charts l h (tp,src,cmap,cinv) /\ hausdorff_space tp /\
      curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
      curve_place (complex_ring,l) h v /\ u IN v /\ &0 < e
      ==> ?ov. open_in tp ov /\ v IN ov /\
               !y. y IN ov
                   ==> curve_place (complex_ring,l) h y /\ u IN y /\
                       dist(curve_eval (complex_ring,l) h y u,
                            curve_eval (complex_ring,l) h v u) < e`,
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (SUBGOAL_THEN
   `!p. curve_place (complex_ring,l) (h:complex->B) p
        ==> curve_place_degree (complex_ring,l) h p = 1`
  ASSUME_TAC THENL
  [ASM_MESON_TAC[CURVE_PLACE_DEGREE_COMPLEX] THEN NO_TAC; ALL_TAC]) THEN
  (FIRST_ASSUM(STRIP_ASSUME_TAC o
         GEN_REWRITE_RULE I [curve_complex_charts]) THEN
  SUBGOAL_THEN `(v:B->bool) IN topspace tp` ASSUME_TAC THENL
  [ASM_REWRITE_TAC[IN_ELIM_THM] THEN NO_TAC; ALL_TAC]) THEN
  (MP_TAC(ISPECL [`tp:(B->bool)topology`;
                 `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `v:B->bool`]
         COMPLEX_CHARTED_SPACE_CHART) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
  (SUBGOAL_THEN
   `continuous_map (subtopology tp ((src:(B->bool)->(B->bool)->bool) v),
                    euclidean)
                   ((cmap:(B->bool)->(B->bool)->complex) v)`
  ASSUME_TAC THENL
  [FIRST_ASSUM(MP_TAC o SPEC `v:B->bool` o
     GEN_REWRITE_RULE I [complex_charted_space]) THEN
   ASM_REWRITE_TAC[IN_ELIM_THM] THEN
   REWRITE_TAC[partial_homeomorphism; homeomorphic_maps;
               CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
   MESON_TAC[] THEN NO_TAC; ALL_TAC]) THEN
  (MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
                 `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `v:B->bool`; `u:B`]
         CURVE_COMPLEX_CHARTS_READ_ANALYTIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\z. curve_eval (complex_ring,l) (h:complex->B)
           ((cinv:(B->bool)->complex->(B->bool)) v z) u) continuous
    at ((cmap:(B->bool)->(B->bool)->complex) v v)`
  MP_TAC THENL
  [MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
   MATCH_MP_TAC ANALYTIC_ON_IMP_DIFFERENTIABLE_AT THEN
   EXISTS_TAC `{(cmap:(B->bool)->(B->bool)->complex) v v}` THEN
   ASM_REWRITE_TAC[IN_SING] THEN NO_TAC; ALL_TAC]) THEN
  (REWRITE_TAC[continuous_at] THEN DISCH_THEN(MP_TAC o SPEC `e:real`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d1f")))) THEN
  (SUBGOAL_THEN `(u:B) IN ring_carrier l` ASSUME_TAC THENL
  [ASM_SMT_TAC[CURVE_PLACE_IMP; SUBSET] THEN NO_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
                 `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `v:B->bool`; `u:B`]
         ane2_r22mem) THEN
  ASM_REWRITE_TAC[EVENTUALLY_AT] THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d2f")))) THEN
  (EXISTS_TAC
   `{y | y IN topspace (subtopology tp ((src:(B->bool)->(B->bool)->bool) v)) /\
         (cmap:(B->bool)->(B->bool)->complex) v y IN
         ball(cmap v v,min d1 d2)}`) THEN
  (CONJ_TAC THENL
  [MATCH_MP_TAC OPEN_IN_TRANS_FULL THEN
   EXISTS_TAC `(src:(B->bool)->(B->bool)->bool) v` THEN
   ASM_REWRITE_TAC[] THEN
   MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
   EXISTS_TAC `euclidean:complex topology` THEN
   REWRITE_TAC[ETA_AX] THEN
   ASM_REWRITE_TAC[GSYM OPEN_IN; OPEN_BALL] THEN NO_TAC; ALL_TAC]) THEN
  (CONJ_TAC THENL
  [REWRITE_TAC[IN_ELIM_THM; TOPSPACE_SUBTOPOLOGY; IN_INTER; CENTRE_IN_BALL] THEN
   ASM_REWRITE_TAC[IN_ELIM_THM; REAL_LT_MIN] THEN NO_TAC; ALL_TAC]) THEN
  (X_GEN_TAC `y:B->bool` THEN
  REWRITE_TAC[IN_ELIM_THM; TOPSPACE_SUBTOPOLOGY; IN_INTER; IN_BALL;
              REAL_LT_MIN] THEN
  STRIP_TAC) THEN
  (SUBGOAL_THEN `curve_place (complex_ring,l) (h:complex->B) y`
  ASSUME_TAC THENL
  [UNDISCH_TAC `(y:B->bool) IN topspace tp` THEN
   ASM_REWRITE_TAC[IN_ELIM_THM] THEN NO_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(cinv:(B->bool)->complex->(B->bool)) v
      ((cmap:(B->bool)->(B->bool)->complex) v y) = y /\
    cinv v (cmap v v) = v`
  STRIP_ASSUME_TAC THENL
  [ASM_SMT_TAC[] THEN NO_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[]) THEN
  (ASM_CASES_TAC `y:B->bool = v` THENL
  [ASM_REWRITE_TAC[DIST_REFL] THEN NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN
   `~((cmap:(B->bool)->(B->bool)->complex) v y = cmap v v)`
  ASSUME_TAC THENL
  [ASM_SMT_TAC[] THEN NO_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < dist((cmap:(B->bool)->(B->bool)->complex) v y,cmap v v) /\
    dist(cmap v y,cmap v v) < d1 /\ dist(cmap v y,cmap v v) < d2`
  STRIP_ASSUME_TAC THENL
  [CONJ_TAC THENL
   [MATCH_MP_TAC DIST_POS_LT THEN ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
   ONCE_REWRITE_TAC[DIST_SYM] THEN ASM_REWRITE_TAC[] THEN NO_TAC;
   ALL_TAC]) THEN
  (USE_THEN "d2f"
   (MP_TAC o SPEC `(cmap:(B->bool)->(B->bool)->complex) v y`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `(u:B) IN y` ASSUME_TAC THENL
  [ASM_SMT_TAC[] THEN NO_TAC; ALL_TAC]) THEN
  (USE_THEN "d1f"
   (MP_TAC o SPEC `(cmap:(B->bool)->(B->bool)->complex) v y`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[])) in
let ane2_r18sep = prove
 (`!(l:B ring) (h:complex->B) v v0.
      field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
      curve_place (complex_ring,l) h v /\ curve_place (complex_ring,l) h v0 /\
      ~(v = v0)
      ==> ?f. f IN v /\ f IN v0 /\
              curve_eval (complex_ring,l) h v f = Cx(&0) /\
              ~(curve_eval (complex_ring,l) h v0 f = Cx(&0))`,
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (SUBGOAL_THEN
   `curve_place_degree (complex_ring,l) (h:complex->B) v = 1 /\
    curve_place_degree (complex_ring,l) h v0 = 1`
  STRIP_ASSUME_TAC THENL
  [ASM_MESON_TAC[CURVE_PLACE_DEGREE_COMPLEX] THEN NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN `?q:B. q IN v0 /\ ~(q IN v)` STRIP_ASSUME_TAC THENL
  [ASM_MESON_TAC[CURVE_PLACE_SUBSET_EQ; SUBSET] THEN NO_TAC; ALL_TAC]) THEN
  (MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v:B->bool`]
         CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v0:B->bool`]
         CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN REPEAT STRIP_TAC) THEN
  (SUBGOAL_THEN `(q:B) IN ring_carrier l /\ ~(q = ring_0 l)`
  STRIP_ASSUME_TAC THENL
  [ASM_MESON_TAC[SUBSET] THEN NO_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `curve_ord (l:B ring) v q < &0` ASSUME_TAC THENL
  [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v:B->bool`;
                  `q:B`] CURVE_PLACE_MEM_ORD) THEN
   ASM_REWRITE_TAC[] THEN INT_ARITH_TAC THEN NO_TAC; ALL_TAC]) THEN
  (ABBREV_TAC
   `cq = Cx(&1) - curve_eval (complex_ring,l) (h:complex->B) v0 q` THEN
  ABBREV_TAC `u = ring_add l (q:B) ((h:complex->B) cq)`) THEN
  (SUBGOAL_THEN
   `(h:complex->B) cq IN ring_carrier l /\ curve_ord l v (h cq) = &0`
  STRIP_ASSUME_TAC THENL
  [CONJ_TAC THENL [ASM_MESON_TAC[SUBSET] THEN NO_TAC; ALL_TAC] THEN
   MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v:B->bool`;
                  `cq:complex`] CURVE_ORD_CONST) THEN
   ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN
   `(u:B) IN ring_carrier l /\ u IN v0 /\ curve_ord l v u = curve_ord l v q`
  STRIP_ASSUME_TAC THENL
  [EXPAND_TAC "u" THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_ADD THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v:B->bool`;
                   `q:B`; `(h:complex->B) cq`] CURVE_ORD_ADD_SMALL) THEN
    ASM_REWRITE_TAC[] THEN NO_TAC];
   ALL_TAC]) THEN
  (SUBGOAL_THEN `~((u:B) = ring_0 l)` ASSUME_TAC THENL
  [DISCH_TAC THEN
   UNDISCH_TAC `curve_ord (l:B ring) v u = curve_ord l v q` THEN
   ASM_REWRITE_TAC[CURVE_ORD_0] THEN
   UNDISCH_TAC `curve_ord (l:B ring) v q < &0` THEN INT_ARITH_TAC THEN NO_TAC;
   ALL_TAC]) THEN
  (SUBGOAL_THEN
   `curve_eval (complex_ring,l) (h:complex->B) v0 u = Cx(&1)`
  ASSUME_TAC THENL
  [EXPAND_TAC "u" THEN
   MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v0:B->bool`;
                  `q:B`; `(h:complex->B) cq`] CURVE_EVAL_ADD) THEN
   ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
   MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v0:B->bool`;
                  `cq:complex`] CURVE_EVAL_CONST) THEN
   ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
   DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "cq" THEN
   CONV_TAC COMPLEX_RING THEN NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN `curve_ord (l:B ring) v0 u = &0` ASSUME_TAC THENL
  [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v0:B->bool`;
                  `u:B`] CURVE_PLACE_MEM_ORD) THEN
   MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v0:B->bool`;
                  `u:B`] CURVE_EVAL_EQ_0) THEN
   ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
   INT_ARITH_TAC THEN NO_TAC; ALL_TAC]) THEN
  (EXISTS_TAC `ring_inv l (u:B)` THEN
  SUBGOAL_THEN
   `ring_inv l (u:B) IN ring_carrier l /\ ~(ring_inv l u = ring_0 l) /\
    curve_ord l v (ring_inv l u) = --(curve_ord l v q) /\
    curve_ord l v0 (ring_inv l u) = &0`
  STRIP_ASSUME_TAC THENL
  [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
   MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v:B->bool`;
                  `u:B`] CURVE_ORD_INV) THEN
   MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v0:B->bool`;
                  `u:B`] CURVE_ORD_INV) THEN
   ASM_REWRITE_TAC[INT_NEG_0] THEN REPEAT DISCH_TAC THEN
   ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN `ring_inv l (u:B) IN v /\ ring_inv l u IN v0`
  STRIP_ASSUME_TAC THENL
  [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v:B->bool`;
                  `ring_inv l (u:B)`] CURVE_PLACE_MEM_ORD) THEN
   MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v0:B->bool`;
                  `ring_inv l (u:B)`] CURVE_PLACE_MEM_ORD) THEN
   ASM_REWRITE_TAC[INT_LE_REFL] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
   DISCH_THEN SUBST1_TAC THEN
   UNDISCH_TAC `curve_ord (l:B ring) v q < &0` THEN INT_ARITH_TAC THEN NO_TAC;
   ALL_TAC] THEN
  ASM_REWRITE_TAC[]) THEN
  (MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v:B->bool`;
                 `ring_inv l (u:B)`] CURVE_EVAL_EQ_0) THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v0:B->bool`;
                 `ring_inv l (u:B)`] CURVE_EVAL_NONZERO) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `curve_ord (l:B ring) v q < &0` THEN INT_ARITH_TAC)) in
let ane2_r18na = prove
 (`!z. ~(z = Cx(&0)) ==> &0 < norm z / &2`,
  SIMP_TAC[REAL_HALF; COMPLEX_NORM_NZ]) in
let ane2_r18nb = prove
 (`!x y:complex. dist(x,Cx(&0)) < norm y / &2 /\ dist(x,y) < norm y / &2
                 ==> F`,
  REWRITE_TAC[dist; COMPLEX_SUB_RZERO] THEN NORM_ARITH_TAC) in
let ane2_r18tp = prove
 (`!(l:B ring) (h:complex->B) tp src cmap cinv v.
      curve_complex_charts l h (tp,src,cmap,cinv)
      ==> (v IN topspace tp <=> curve_place (complex_ring,l) h v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_complex_charts] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]) in
prove
 (`!(l:B ring) (l2:C ring) (h:complex->B) (j:B->C)
   tp src cmap cinv tp2 src2 cmap2 cinv2.
      field_extension (complex_ring,l) h /\
      field_extension (complex_ring,l2) (j o h) /\
      curve_over (complex_ring,l) h /\ curve_over (complex_ring,l2) (j o h) /\
      curve_complex_charts l h (tp,src,cmap,cinv) /\
      compact_space tp /\ hausdorff_space tp /\
      curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
      curve_complex_charts l2 (j o h) (tp2,src2,cmap2,cinv2) /\
      hausdorff_space tp2 /\
      curve_charts_meromorphic l2 (j o h) (tp2,src2,cmap2,cinv2) /\
      algebraic_extension (l,l2) j
      ==> continuous_map (tp2,tp)
           (\w. {y | y IN ring_carrier l /\ j y IN w})`,
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (SUBGOAL_THEN
   `!w. w IN topspace tp2
        ==> curve_place (complex_ring,l) (h:complex->B)
              {y | y IN ring_carrier l /\ (j:B->C) y IN w} /\
            (!x. x IN {y | y IN ring_carrier l /\ j y IN w}
                 ==> curve_eval (complex_ring,l2) (j o h) w (j x) =
                     curve_eval (complex_ring,l) h
                       {y | y IN ring_carrier l /\ j y IN w} x)`
  (LABEL_TAC "rho") THENL
  [X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
   MATCH_MP_TAC ane2_r18res THEN ASM_REWRITE_TAC[] THEN
   ASM_SMT_TAC[ane2_r18tp] THEN NO_TAC; ALL_TAC]) THEN
  (REWRITE_TAC[continuous_map] THEN CONJ_TAC THENL
  [X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
   USE_THEN "rho"
    (MP_TAC o C MATCH_MP (ASSUME `(w:C->bool) IN topspace tp2`)) THEN
   DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_SMT_TAC[ane2_r18tp] THEN NO_TAC;
   ALL_TAC]) THEN
  (X_GEN_TAC `opu:(B->bool)->bool` THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [OPEN_IN_SUBOPEN] THEN
  X_GEN_TAC `w0:C->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC) THEN
  (USE_THEN "rho"
   (MP_TAC o C MATCH_MP (ASSUME `(w0:C->bool) IN topspace tp2`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ev0")) THEN
  SUBGOAL_THEN
   `curve_place (complex_ring,l2) ((j:B->C) o (h:complex->B)) w0`
  ASSUME_TAC THENL
  [ASM_SMT_TAC[ane2_r18tp] THEN NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!v. v IN topspace tp DIFF opu
        ==> ?ov nv. open_in tp ov /\ v IN ov /\ open_in tp2 nv /\
                    (w0:C->bool) IN nv /\
                    !w. w IN nv
                        ==> ~({y | y IN ring_carrier l /\ (j:B->C) y IN w}
                              IN ov)`
  MP_TAC) THENL
  [(X_GEN_TAC `v:B->bool` THEN REWRITE_TAC[IN_DIFF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `curve_place (complex_ring,l) (h:complex->B) v` ASSUME_TAC THENL
  [ASM_SMT_TAC[ane2_r18tp] THEN NO_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `~((v:B->bool) = {y | y IN ring_carrier l /\ (j:B->C) y IN w0})`
  ASSUME_TAC THENL
  [ASM_SMT_TAC[] THEN NO_TAC; ALL_TAC]) THEN
   (MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `v:B->bool`;
                 `{y | y IN ring_carrier l /\ (j:B->C) y IN w0}`]
         ane2_r18sep) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(j:B->C) f IN w0` ASSUME_TAC THENL
  [UNDISCH_TAC `(f:B) IN {y | y IN ring_carrier l /\ (j:B->C) y IN w0}` THEN
   REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[] THEN NO_TAC; ALL_TAC]) THEN
   (MP_TAC(ISPEC
   `curve_eval (complex_ring,l) (h:complex->B)
      {y | y IN ring_carrier l /\ (j:B->C) y IN w0} f` ane2_r18na) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
   (MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
                 `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `v:B->bool`; `f:B`;
                 `norm(curve_eval (complex_ring,l) (h:complex->B)
                   {y | y IN ring_carrier l /\ (j:B->C) y IN w0} f) / &2`]
         ane2_r18ev) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ov:(B->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ovf"))))) THEN
   (MP_TAC(ISPECL [`l2:C ring`; `(j:B->C) o (h:complex->B)`;
                 `tp2:(C->bool)topology`;
                 `src2:(C->bool)->(C->bool)->bool`;
                 `cmap2:(C->bool)->(C->bool)->complex`;
                 `cinv2:(C->bool)->complex->(C->bool)`; `w0:C->bool`;
                 `(j:B->C) f`;
                 `norm(curve_eval (complex_ring,l) (h:complex->B)
                   {y | y IN ring_carrier l /\ (j:B->C) y IN w0} f) / &2`]
         ane2_r18ev) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `nv:(C->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nvf"))))) THEN
   (MAP_EVERY EXISTS_TAC [`ov:(B->bool)->bool`; `nv:(C->bool)->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN DISCH_TAC) THEN
   (USE_THEN "ovf"
   (MP_TAC o SPEC `{y | y IN ring_carrier l /\ (j:B->C) y IN w}`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  USE_THEN "nvf" (MP_TAC o SPEC `w:C->bool`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))
    THEN
   (SUBGOAL_THEN
   `curve_eval (complex_ring,l2) ((j:B->C) o (h:complex->B)) w (j f) =
    curve_eval (complex_ring,l) h {y | y IN ring_carrier l /\ j y IN w} f /\
    curve_eval (complex_ring,l2) (j o h) w0 (j f) =
    curve_eval (complex_ring,l) h {y | y IN ring_carrier l /\ j y IN w0} f`
  STRIP_ASSUME_TAC THENL
  [CONJ_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `l2:C ring`; `h:complex->B`; `j:B->C`;
                   `w:C->bool`] ane2_r18res) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
    ASM_REWRITE_TAC[] THEN NO_TAC;
    USE_THEN "ev0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC];
   ALL_TAC] THEN
  ASM_REWRITE_TAC[]) THEN
   (MP_TAC(ISPECL
   [`curve_eval (complex_ring,l) (h:complex->B)
      {y | y IN ring_carrier l /\ (j:B->C) y IN w} f`;
    `curve_eval (complex_ring,l) (h:complex->B)
      {y | y IN ring_carrier l /\ (j:B->C) y IN w0} f`] ane2_r18nb) THEN
  ASM_REWRITE_TAC[]);
   (DISCH_THEN(X_CHOOSE_THEN `oo:(B->bool)->(B->bool)->bool`
   (X_CHOOSE_THEN `nn:(B->bool)->(C->bool)->bool` (LABEL_TAC "onv")) o
   REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])) THEN
   (SUBGOAL_THEN `compact_in tp (topspace tp DIFF (opu:(B->bool)->bool))`
  MP_TAC THENL
  [MATCH_MP_TAC CLOSED_IN_COMPACT_SPACE THEN ASM_REWRITE_TAC[] THEN
   MATCH_MP_TAC CLOSED_IN_DIFF THEN ASM_REWRITE_TAC[CLOSED_IN_TOPSPACE] THEN
   NO_TAC; ALL_TAC] THEN
  REWRITE_TAC[compact_in] THEN
  DISCH_THEN(MP_TAC o SPEC
   `IMAGE (oo:(B->bool)->(B->bool)->bool) (topspace tp DIFF opu)` o
   CONJUNCT2) THEN
  ANTS_TAC THENL
  [REWRITE_TAC[FORALL_IN_IMAGE; SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN
   ASM_SMT_TAC[] THEN NO_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:((B->bool)->bool)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`oo:(B->bool)->(B->bool)->bool`;
                 `topspace tp DIFF (opu:(B->bool)->bool)`;
                 `cv:((B->bool)->bool)->bool`] FINITE_SUBSET_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `fs:(B->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))))
     THEN
   (ASM_CASES_TAC `fs:(B->bool)->bool = {}` THENL
  [EXISTS_TAC `topspace tp2:(C->bool)->bool` THEN
   REWRITE_TAC[OPEN_IN_TOPSPACE; SUBSET; IN_ELIM_THM] THEN
   UNDISCH_TAC
    `topspace tp DIFF opu SUBSET
     UNIONS (IMAGE (oo:(B->bool)->(B->bool)->bool) fs)` THEN
   ASM_REWRITE_TAC[IMAGE_CLAUSES; UNIONS_0; SUBSET; IN_DIFF; NOT_IN_EMPTY] THEN
   ASM_SMT_TAC[ane2_r18tp] THEN NO_TAC; ALL_TAC]) THEN
   (EXISTS_TAC `INTERS (IMAGE (nn:(B->bool)->(C->bool)->bool) fs)` THEN
  REPEAT CONJ_TAC THENL
  [MATCH_MP_TAC OPEN_IN_INTERS THEN
   ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE] THEN
   ASM_SMT_TAC[SUBSET] THEN NO_TAC;
   REWRITE_TAC[INTERS_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[SUBSET] THEN
   NO_TAC;
   ALL_TAC]) THEN
   (REWRITE_TAC[SUBSET; INTERS_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?v1:B->bool. v1 IN fs` STRIP_ASSUME_TAC THENL
  [ASM_SMT_TAC[MEMBER_NOT_EMPTY] THEN NO_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(w:C->bool) IN topspace tp2` ASSUME_TAC THENL
  [ASM_SMT_TAC[OPEN_IN_SUBSET; SUBSET] THEN NO_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `{y | y IN ring_carrier l /\ (j:B->C) y IN w} IN topspace tp`
  ASSUME_TAC THENL
  [ASM_SMT_TAC[ane2_r18tp] THEN NO_TAC; ALL_TAC]) THEN
   (ASM_CASES_TAC `{y | y IN ring_carrier l /\ (j:B->C) y IN w} IN opu` THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `topspace tp DIFF opu SUBSET
    UNIONS (IMAGE (oo:(B->bool)->(B->bool)->bool) fs)` THEN
  REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM; IN_DIFF] THEN
  DISCH_THEN(MP_TAC o SPEC `{y | y IN ring_carrier l /\ (j:B->C) y IN w}`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v2:B->bool` STRIP_ASSUME_TAC) THEN
  USE_THEN "onv" (MP_TAC o SPEC `v2:B->bool`) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[SUBSET] THEN NO_TAC; ALL_TAC] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `w:C->bool`) THEN
  ASM_SMT_TAC[])]);;

let CURVE_LOCAL_PARAM_AGREE =
let ane2_r10nb = prove
 (`!(a:complex) r y. &0 < r /\ y IN ball(a,r)
      ==> eventually (\w. w IN ball(a,r) /\ ~(w = a)) (at y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EVENTUALLY_AT; IN_BALL] THEN STRIP_TAC THEN
  ASM_CASES_TAC `y:complex = a` THENL
  [FIRST_X_ASSUM SUBST_ALL_TAC THEN EXISTS_TAC `r:real` THEN
   ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:complex` THEN STRIP_TAC THEN
   CONJ_TAC THENL
   [ASM_MESON_TAC[DIST_SYM] THEN NO_TAC;
    DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[DIST_REFL; REAL_LT_REFL]];
   EXISTS_TAC `min (r - dist(a:complex,y)) (dist(a:complex,y))` THEN
   REWRITE_TAC[REAL_LT_MIN] THEN
   SUBGOAL_THEN `&0 < dist(a:complex,y)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIST_POS_LT] THEN NO_TAC; ALL_TAC] THEN
   ASM_REWRITE_TAC[REAL_SUB_LT] THEN X_GEN_TAC `x:complex` THEN STRIP_TAC THEN
   CONJ_TAC THENL
   [UNDISCH_TAC `dist(x:complex,y) < r - dist(a,y)` THEN CONV_TAC NORM_ARITH;
    DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[DIST_SYM; REAL_LT_REFL]]]) in
let ane2_r10ev0 = prove
 (`!(f:complex->complex) z.
      eventually (\w. f w = Cx(&0)) (at z) /\
      eventually (\w. ~(f w = Cx(&0))) (at z) ==> F`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM EVENTUALLY_AND] THEN
  DISCH_THEN(MP_TAC o MATCH_MP EVENTUALLY_HAPPENS) THEN
  REWRITE_TAC[TRIVIAL_LIMIT_AT] THEN MESON_TAC[]) in
let ane2_r10d1 = prove
 (`!(s:complex->complex) z.
      s analytic_on {z} /\ has_meromorphic_order s z (&1)
      ==> ~(complex_derivative s z = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `analytic_order (s:complex->complex) z = 1` MP_TAC THENL
  [MP_TAC(ISPECL [`s:complex->complex`; `z:complex`]
     HAS_MEROMORPHIC_ORDER_ANALYTIC) THEN
   ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL [`s:complex->complex`; `z:complex`] ane2_r10ev0) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_EVENTUALLY_NONZERO THEN
    EXISTS_TAC `&1:int` THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    DISCH_TAC THEN
    MP_TAC(ISPECL [`s:complex->complex`; `z:complex`;
                   `&(analytic_order (s:complex->complex) z):int`; `&1:int`]
       HAS_MEROMORPHIC_ORDER_UNIQUE) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ]];
   REWRITE_TAC[analytic_order] THEN COND_CASES_TAC THENL
   [POP_ASSUM(MP_TAC o CONJUNCT2) THEN
    GEN_REWRITE_TAC LAND_CONV [MINIMAL] THEN
    REWRITE_TAC[GSYM HIGHER_COMPLEX_DERIVATIVE_1] THEN MESON_TAC[];
    REWRITE_TAC[ARITH_RULE `~(0 = 1)`]]]) in
let ane2_r10id = prove
 (`!(D:complex->complex) z r.
      &0 < r /\ (!u. u IN ball(z,r) ==> meromorphic_at D u) /\
      eventually (\w. D w = Cx(&0)) (at z)
      ==> !u. u IN ball(z,r) ==> eventually (\w. D w = Cx(&0)) (at u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\u. eventually (\w. (D:complex->complex) w = Cx(&0)) (at u)`;
                 `ball(z:complex,r)`] CONNECTED_INDUCTION_SIMPLE) THEN
  REWRITE_TAC[CONNECTED_BALL] THEN ANTS_TAC THENL
  [X_GEN_TAC `a:complex` THEN DISCH_TAC THEN
   SUBGOAL_THEN
    `?d. &0 < d /\
         ((!x. &0 < dist(x:complex,a) /\ dist(x,a) < d
               ==> (D:complex->complex) x = Cx(&0)) \/
          (!x. &0 < dist(x,a) /\ dist(x,a) < d ==> ~(D x = Cx(&0))))`
   (X_CHOOSE_THEN `d:real` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THENL
   [MP_TAC(ISPECL [`D:complex->complex`; `a:complex`] MEROMORPHIC_AT_CASES) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[] THEN NO_TAC; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
    [REWRITE_TAC[EVENTUALLY_AT] THEN MESON_TAC[] THEN NO_TAC;
     DISCH_THEN(X_CHOOSE_THEN `n:int`
       (MP_TAC o MATCH_MP HAS_MEROMORPHIC_ORDER_EVENTUALLY_NONZERO)) THEN
     REWRITE_TAC[EVENTUALLY_AT] THEN MESON_TAC[]];
    ALL_TAC] THEN
   EXISTS_TAC `ball(z:complex,r) INTER ball(a,d)` THEN
   ASM_SIMP_TAC[OPEN_IN_OPEN_INTER; OPEN_BALL; IN_INTER; CENTRE_IN_BALL] THEN
   MAP_EVERY X_GEN_TAC [`x:complex`; `y:complex`] THEN STRIP_TAC THEN
   FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
   [MATCH_MP_TAC EVENTUALLY_MONO THEN
    EXISTS_TAC `\w. w IN ball(a:complex,d) /\ ~(w = a)` THEN
    ASM_SIMP_TAC[ane2_r10nb] THEN REWRITE_TAC[IN_BALL] THEN
    ASM_MESON_TAC[DIST_SYM; DIST_POS_LT] THEN NO_TAC;
    MATCH_MP_TAC(TAUT `F ==> p`) THEN
    MATCH_MP_TAC(ISPECL [`D:complex->complex`; `x:complex`] ane2_r10ev0) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EVENTUALLY_MONO THEN
    EXISTS_TAC `\w. w IN ball(a:complex,d) /\ ~(w = a)` THEN
    ASM_SIMP_TAC[ane2_r10nb] THEN REWRITE_TAC[IN_BALL] THEN
    ASM_MESON_TAC[DIST_SYM; DIST_POS_LT]];
   DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
   ASM_REWRITE_TAC[CENTRE_IN_BALL] THEN MESON_TAC[]]) in
let ane2_r10ind = prove
 (`!(D:B->complex->complex) (sx:B->bool) (k:complex->complex) z.
      has_meromorphic_order k z (&1) /\
      (!f. f IN sx ==> D f analytic_on {z}) /\
      (!f. f IN sx
           ==> eventually (\w. D f w = Cx(&0)) (at z) \/
               ?f1. f1 IN sx /\ eventually (\w. D f w = k w * D f1 w) (at z))
      ==> !f. f IN sx ==> eventually (\w. D f w = Cx(&0)) (at z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "an") (LABEL_TAC "st"))) THEN
  SUBGOAL_THEN
   `!N f n. f IN sx /\ has_meromorphic_order ((D:B->complex->complex) f) z n
            ==> &N <= n`
  ASSUME_TAC THENL
  [INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`(D:B->complex->complex) f`; `z:complex`; `n:int`]
      HAS_MEROMORPHIC_ORDER_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `(D:B->complex->complex) f` THEN
    ASM_SIMP_TAC[EVENTUALLY_TRUE] THEN NO_TAC;
    ALL_TAC] THEN
   REPEAT STRIP_TAC THEN
   USE_THEN "st" (MP_TAC o C MP (ASSUME `(f:B) IN sx`) o SPEC `f:B`) THEN
   STRIP_TAC THENL
   [MATCH_MP_TAC(TAUT `F ==> p`) THEN
    MATCH_MP_TAC(ISPECL [`(D:B->complex->complex) f`; `z:complex`]
      ane2_r10ev0) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_EVENTUALLY_NONZERO THEN
    EXISTS_TAC `n:int` THEN ASM_REWRITE_TAC[ETA_AX] THEN NO_TAC;
    ALL_TAC] THEN
   ASM_CASES_TAC
    `eventually (\w. (D:B->complex->complex) f1 w = Cx(&0)) (at z)` THENL
   [MATCH_MP_TAC(TAUT `F ==> p`) THEN
    MATCH_MP_TAC(ISPECL [`(D:B->complex->complex) f`; `z:complex`]
      ane2_r10ev0) THEN
    CONJ_TAC THENL
    [UNDISCH_TAC
      `eventually (\w. (D:B->complex->complex) f1 w = Cx(&0)) (at z)` THEN
     UNDISCH_TAC
      `eventually (\w. (D:B->complex->complex) f w = k w * D f1 w) (at z)` THEN
     REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
     MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
     REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
     ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN NO_TAC;
     MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_EVENTUALLY_NONZERO THEN
     EXISTS_TAC `n:int` THEN ASM_REWRITE_TAC[ETA_AX] THEN NO_TAC];
    ALL_TAC] THEN
   MP_TAC(ISPECL [`(D:B->complex->complex) f1`; `z:complex`]
     HAS_MEROMORPHIC_ORDER_ANALYTIC) THEN
   ANTS_TAC THENL [ASM_SIMP_TAC[] THEN NO_TAC; DISCH_TAC] THEN
   SUBGOAL_THEN
    `(n:int) = &1 + &(analytic_order ((D:B->complex->complex) f1) z)`
   SUBST1_TAC THENL
   [MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_UNIQUE THEN
    EXISTS_TAC `(D:B->complex->complex) f` THEN EXISTS_TAC `z:complex` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_EVENTUALLY_EQ THEN
    EXISTS_TAC `\w. (k:complex->complex) w * (D:B->complex->complex) f1 w` THEN
    CONJ_TAC THENL
    [MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_MUL THEN
     ASM_REWRITE_TAC[ETA_AX] THEN NO_TAC;
     REWRITE_TAC[] THEN
     UNDISCH_TAC
      `eventually (\w. (D:B->complex->complex) f w = k w * D f1 w) (at z)` THEN
     MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN MESON_TAC[]];
    ALL_TAC] THEN
   FIRST_X_ASSUM(MP_TAC o SPECL
     [`f1:B`; `&(analytic_order ((D:B->complex->complex) f1) z):int`]) THEN
   ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC;
   ALL_TAC] THEN
  X_GEN_TAC `f:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`(D:B->complex->complex) f`; `z:complex`]
    MEROMORPHIC_AT_CASES) THEN
  ANTS_TAC THENL
  [ASM_SIMP_TAC[MEROMORPHIC_AT_ANALYTIC] THEN NO_TAC; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC (X_CHOOSE_TAC `n:int`)) THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPECL [`num_of_int n + 1`; `f:B`; `n:int`] th) THEN
    MP_TAC(SPECL [`0`; `f:B`; `n:int`] th)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `~p ==> p ==> q`) THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_ADD; INT_OF_NUM_OF_INT] THEN INT_ARITH_TAC) in
let ane2_r10ev = prove
 (`!(l:B ring) (h:complex->B) w t c.
      field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
      curve_place (complex_ring,l) h w /\ t IN ring_carrier l /\
      curve_ord l w (ring_sub l t (h c)) = &1
      ==> t IN w /\ curve_eval (complex_ring,l) h w t = c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(t:B = h(c:complex))` ASSUME_TAC THENL
  [DISCH_THEN SUBST_ALL_TAC THEN
   UNDISCH_TAC `curve_ord l w (ring_sub l ((h:complex->B) c) (h c)) = &1` THEN
   ASM_SIMP_TAC[RING_SUB_REFL; CURVE_ORD_0; INT_OF_NUM_EQ; ARITH_EQ] THEN
   NO_TAC;
   ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w:B->bool`;
                 `t:B`; `c:complex`] CURVE_EVAL_EQ_CONST) THEN
  ASM_SIMP_TAC[CURVE_PLACE_DEGREE_COMPLEX; COMPLEX_RING_CLAUSES; IN_UNIV;
               INT_OF_NUM_LT; ARITH]) in
let ane2_r10mem = prove
 (`!(l:B ring) (h:complex->B) (gam:complex->(B->bool)) (u:complex->bool) f z0.
      (!z. curve_place (complex_ring,l) h (gam z)) /\
      (!f z. f IN ring_carrier l /\ ~(f = ring_0 l) /\ z IN u
             ==> has_meromorphic_order
                  (\w. curve_eval (complex_ring,l) h (gam w) f) z
                  (curve_ord l (gam z) f) /\
                 (&0 <= curve_ord l (gam z) f
                  ==> (\w. curve_eval (complex_ring,l) h (gam w) f)
                      analytic_on {z})) /\
      eventually (\z. z IN u) (at z0) /\ z0 IN u /\
      f IN ring_carrier l /\ ~(f = ring_0 l)
      ==> eventually (\z. f IN gam z) (at z0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `has_meromorphic_order
     (\w. curve_eval (complex_ring,l) (h:complex->B)
            ((gam:complex->(B->bool)) w) f) z0 (curve_ord l (gam z0) f)`
  MP_TAC THENL [ASM_MESON_TAC[] THEN NO_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_MEROMORPHIC_ORDER_EVENTUALLY_ANALYTIC) THEN
  UNDISCH_TAC `eventually (\z. (z:complex) IN u) (at z0)` THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
                 `(gam:complex->(B->bool)) z`; `f:B`] CURVE_PLACE_MEM_ORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`\w. curve_eval (complex_ring,l) (h:complex->B)
           ((gam:complex->(B->bool)) w) f`;
    `z:complex`; `curve_ord l ((gam:complex->(B->bool)) z) (f:B)`]
   HAS_MEROMORPHIC_ORDER_NONNEG) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[] THEN NO_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  EXISTS_TAC `\w. curve_eval (complex_ring,l) (h:complex->B)
                    ((gam:complex->(B->bool)) w) f` THEN
  ASM_REWRITE_TAC[EVENTUALLY_TRUE]) in
let ane2_r10st = prove
 (`!(l:B ring) (h:complex->B) (gam1:complex->(B->bool))
   (gam2:complex->(B->bool)) (q:complex->complex) t z1 z2 f.
   field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
   (!z. curve_place (complex_ring,l) h (gam1 z)) /\
   (!z. curve_place (complex_ring,l) h (gam2 z)) /\
   t IN ring_carrier l /\ ~(ring_sub l t (h z1) = ring_0 l) /\
   curve_ord l (gam1 z1) (ring_sub l t (h z1)) = &1 /\
   (!x. x IN ring_carrier l /\ ~(x = ring_0 l)
        ==> eventually (\w. x IN gam2 w /\ x IN gam1 (q w)) (at z2)) /\
   eventually (\w. t IN gam1 (q w) /\
                   curve_eval (complex_ring,l) h (gam1 (q w)) t =
                   curve_eval (complex_ring,l) h (gam2 w)
                    (ring_sub l t (h z1)) + z1) (at z2) /\
   f IN ring_carrier l /\ f IN gam1 z1
   ==> eventually (\w. curve_eval (complex_ring,l) h (gam2 w) f -
                       curve_eval (complex_ring,l) h (gam1 (q w)) f = Cx(&0))
                  (at z2) \/
       ?f1. (f1 IN ring_carrier l /\ f1 IN gam1 z1) /\
            eventually (\w. curve_eval (complex_ring,l) h (gam2 w) f -
                            curve_eval (complex_ring,l) h (gam1 (q w)) f =
                            curve_eval (complex_ring,l) h (gam2 w)
                             (ring_sub l t (h z1)) *
                            (curve_eval (complex_ring,l) h (gam2 w) f1 -
                             curve_eval (complex_ring,l) h (gam1 (q w)) f1))
                       (at z2)`,
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
  [ASM_SMT_TAC[CURVE_PLACE_IMP] THEN NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN
  `!(a:complex) z. (h:complex->B) a IN ring_carrier l /\
     h a IN (gam1:complex->(B->bool)) z /\ h a IN (gam2:complex->(B->bool)) z`
  ASSUME_TAC THENL
  [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`]
     CURVE_PLACE_IMP) THEN
   REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; SUBSET] THEN
   ASM_SMT_TAC[] THEN NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN
  `!z (x:B) y.
     (x IN (gam1:complex->(B->bool)) z /\ y IN gam1 z
      ==> ring_mul l x y IN gam1 z) /\
     (x IN (gam2:complex->(B->bool)) z /\ y IN gam2 z
      ==> ring_mul l x y IN gam2 z)`
  ASSUME_TAC THENL
  [ASM_SMT_TAC[IN_SUBRING_MUL; CURVE_PLACE_IMP] THEN NO_TAC; ALL_TAC]) THEN
  (ABBREV_TAC `c = curve_eval (complex_ring,l) (h:complex->B)
                      ((gam1:complex->(B->bool)) z1) f` THEN
  ASM_CASES_TAC `f = (h:complex->B) c` THENL
  [DISJ1_TAC THEN UNDISCH_TAC `f = (h:complex->B) c` THEN
   DISCH_THEN SUBST1_TAC THEN
   ASM_SIMP_TAC[CURVE_EVAL_CONST; COMPLEX_RING_CLAUSES; IN_UNIV;
                COMPLEX_SUB_REFL; EVENTUALLY_TRUE] THEN NO_TAC;
   ALL_TAC]) THEN
  (SUBGOAL_THEN
  `&0 < curve_ord l ((gam1:complex->(B->bool)) z1)
          (ring_sub l f ((h:complex->B) c))` ASSUME_TAC THENL
  [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
                  `(gam1:complex->(B->bool)) z1`; `f:B`; `c:complex`]
     CURVE_EVAL_EQ_CONST) THEN
   ASM_SIMP_TAC[CURVE_PLACE_DEGREE_COMPLEX; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
   NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN
  `ring_sub l t ((h:complex->B) z1) IN ring_carrier l /\
   ring_sub l f (h c) IN ring_carrier l /\
   ~(ring_sub l f (h c) = ring_0 l) /\
   ring_inv l (ring_sub l t (h z1)) IN ring_carrier l /\
   ~(ring_inv l (ring_sub l t (h z1)) = ring_0 l)` STRIP_ASSUME_TAC THENL
  [ASM_SIMP_TAC[RING_SUB; RING_INV; RING_SUB_EQ_0; FIELD_INV_EQ_0] THEN
   NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN
  `?f1. f1 IN ring_carrier l /\ f1 IN (gam1:complex->(B->bool)) z1 /\
        ~(f1 = ring_0 l) /\
        f = ring_add l ((h:complex->B) c) (ring_mul l (ring_sub l t (h z1)) f1)`
  STRIP_ASSUME_TAC) THENL
  [(EXISTS_TAC `ring_mul l (ring_inv l (ring_sub l t ((h:complex->B) z1)))
                 (ring_sub l f (h c))` THEN
   SUBGOAL_THEN
    `~(ring_mul l (ring_inv l (ring_sub l t ((h:complex->B) z1)))
         (ring_sub l f (h c)) = ring_0 l)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN
    NO_TAC; ALL_TAC] THEN
   ASM_SIMP_TAC[RING_MUL] THEN CONJ_TAC) THENL
   [(MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
    `(gam1:complex->(B->bool)) z1`;
    `ring_mul l (ring_inv l (ring_sub l t ((h:complex->B) z1)))
       (ring_sub l f (h c))`] CURVE_PLACE_MEM_ORD) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])) THEN
    (MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
    `(gam1:complex->(B->bool)) z1`;
    `ring_inv l (ring_sub l t ((h:complex->B) z1))`;
    `ring_sub l f ((h:complex->B) c)`] CURVE_ORD_MUL) THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
    `(gam1:complex->(B->bool)) z1`;
    `ring_sub l t ((h:complex->B) z1)`] CURVE_ORD_INV) THEN
  ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]) THEN
    (UNDISCH_TAC `&0 < curve_ord l ((gam1:complex->(B->bool)) z1)
                        (ring_sub l f ((h:complex->B) c))` THEN
    INT_ARITH_TAC);
    (ASM_SIMP_TAC[RING_MUL_ASSOC; FIELD_MUL_RINV; RING_MUL_LID; RING_INV] THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(RING_RULE `ring_add r a (ring_sub r x a) = (x:B)`) THEN
    ASM_REWRITE_TAC[])];
   (DISJ2_TAC THEN EXISTS_TAC `f1:B` THEN ASM_REWRITE_TAC[]) THEN
   (FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `ring_sub l t ((h:complex->B) z1)` th) THEN
    MP_TAC(SPEC `f1:B` th)) THEN
  ASM_SIMP_TAC[RING_SUB] THEN
  UNDISCH_TAC
   `eventually (\w. t IN (gam1:complex->(B->bool)) ((q:complex->complex) w) /\
                    curve_eval (complex_ring,l) (h:complex->B) (gam1 (q w)) t =
                    curve_eval (complex_ring,l) h
                     ((gam2:complex->(B->bool)) w) (ring_sub l t (h z1)) + z1)
               (at z2)` THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `w:complex` THEN REWRITE_TAC[] THEN STRIP_TAC) THEN
   (MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
    `(gam1:complex->(B->bool)) ((q:complex->complex) w)`;
    `ring_sub l t ((h:complex->B) z1)`; `(h:complex->B) z1`]
    CURVE_EVAL_ADD) THEN
  ASM_SIMP_TAC[CURVE_PLACE_DEGREE_COMPLEX;
               RING_RULE `ring_add r (ring_sub r x y) y = (x:B)`;
               CURVE_EVAL_CONST; COMPLEX_RING_CLAUSES; IN_UNIV;
               COMPLEX_EQ_ADD_RCANCEL] THEN DISCH_TAC) THEN
   (ASM_SIMP_TAC[CURVE_EVAL_ADD; CURVE_EVAL_MUL; CURVE_EVAL_CONST;
                    CURVE_PLACE_DEGREE_COMPLEX; COMPLEX_RING_CLAUSES;
                    IN_UNIV] THEN
  CONV_TAC COMPLEX_RING)]) in
let ane2_r10ball = prove
 (`!P (z:complex). eventually P (at z) /\ P z
     ==> ?r. &0 < r /\ !w. w IN ball(z,r) ==> P w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EVENTUALLY_AT; IN_BALL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC)
    ASSUME_TAC) THEN
  EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
  ASM_CASES_TAC `w:complex = z` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[DIST_SYM; DIST_POS_LT]) in
let ane2_r10msub = prove
 (`!(f:complex->complex) g z.
      meromorphic_at f z /\ meromorphic_at g z
      ==> meromorphic_at (\w. f w - g w) z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\w. (f:complex->complex) w - g w) =
                (\w. f w + (\w. --Cx(&1) * g w) w)` SUBST1_TAC THENL
  [REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING THEN NO_TAC;
   ALL_TAC] THEN
  MATCH_MP_TAC MEROMORPHIC_AT_ADD THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MEROMORPHIC_AT_MUL THEN
  ASM_SIMP_TAC[MEROMORPHIC_AT_ANALYTIC; ANALYTIC_ON_CONST]) in
let ane2_r10dq = prove
 (`!(s:complex->complex) q z c.
      s analytic_on {z} /\ ~(complex_derivative s z = Cx(&0)) /\
      (!w. q w = s w + c)
      ==> ?r. &0 < r /\
              !u. u IN ball(z,r)
                  ==> q analytic_on {u} /\
                      ~(complex_derivative q u = Cx(&0))`,
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (SUBGOAL_THEN `q = \w. (s:complex->complex) w + c` SUBST1_TAC THENL
  [ASM_REWRITE_TAC[FUN_EQ_THM] THEN NO_TAC; ALL_TAC]) THEN
  (FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ANALYTIC_AT_BALL]) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC)) THEN
  (MP_TAC(ISPECL [`\w:complex. ~(complex_derivative s w = Cx(&0))`;
                 `z:complex`] ane2_r10ball) THEN
  REWRITE_TAC[] THEN ANTS_TAC) THENL
  [(ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ANALYTIC_AT_EVENTUALLY_NONZERO THEN
   ASM_SIMP_TAC[ANALYTIC_COMPLEX_DERIVATIVE; ETA_AX] THEN NO_TAC);
   (DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min e d:real` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  X_GEN_TAC `u:complex` THEN REWRITE_TAC[IN_BALL; REAL_LT_MIN] THEN
  STRIP_TAC) THEN
   (SUBGOAL_THEN `(s:complex->complex) analytic_on {u}` ASSUME_TAC THENL
  [MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN EXISTS_TAC `ball(z:complex,e)` THEN
   ASM_SIMP_TAC[ANALYTIC_ON_OPEN; OPEN_BALL; SING_SUBSET; IN_BALL] THEN
   NO_TAC; ALL_TAC]) THEN
   (SUBGOAL_THEN `(s:complex->complex) complex_differentiable at u`
  ASSUME_TAC THENL
  [MATCH_MP_TAC ANALYTIC_ON_IMP_DIFFERENTIABLE_AT THEN
   EXISTS_TAC `{u:complex}` THEN ASM_REWRITE_TAC[IN_SING] THEN NO_TAC;
   ALL_TAC]) THEN
   (CONJ_TAC THENL
  [MATCH_MP_TAC ANALYTIC_ON_ADD THEN ASM_REWRITE_TAC[ANALYTIC_ON_CONST] THEN
   NO_TAC; ALL_TAC]) THEN
   (ASM_SIMP_TAC[COMPLEX_DERIVATIVE_ADD; COMPLEX_DIFFERENTIABLE_CONST;
               COMPLEX_DERIVATIVE_CONST; COMPLEX_ADD_RID] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_BALL])]) in
let ane2_r10pl = prove
 (`!k (l:B ring) (h:A->B) w1 w2.
      curve_place (k,l) h w1 /\ curve_place (k,l) h w2 /\
      (!x. x IN ring_carrier l /\ ~(x = ring_0 l)
           ==> curve_ord l w1 x = curve_ord l w2 x)
      ==> w1 = w2`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_SUBSET_EQ THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
  ASM_REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
  [ASM_SMT_TAC[CURVE_PLACE_IMP; SUBSET] THEN NO_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `x = ring_0(l:B ring)` THENL
  [ASM_MESON_TAC[CURVE_PLACE_IMP] THEN NO_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w1:B->bool`; `x:B`]
    CURVE_PLACE_MEM_ORD) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w2:B->bool`; `x:B`]
    CURVE_PLACE_MEM_ORD) THEN
  ASM_SIMP_TAC[]) in
let ane2_r10loc = prove
 (`!(l:B ring) (h:complex->B) (gam1:complex->(B->bool))
    (gam2:complex->(B->bool)) (q:complex->complex) (u1:complex->bool)
    (u2:complex->bool) z1 u.
    field_extension (complex_ring,l) h /\
    (!z. curve_place (complex_ring,l) h (gam1 z)) /\
    (!z. curve_place (complex_ring,l) h (gam2 z)) /\
    (!f z. f IN ring_carrier l /\ ~(f = ring_0 l) /\ z IN u1
           ==> has_meromorphic_order
                (\w. curve_eval (complex_ring,l) h (gam1 w) f) z
                (curve_ord l (gam1 z) f) /\
               (&0 <= curve_ord l (gam1 z) f
                ==> (\w. curve_eval (complex_ring,l) h (gam1 w) f)
                    analytic_on {z})) /\
    (!f z. f IN ring_carrier l /\ ~(f = ring_0 l) /\ z IN u2
           ==> has_meromorphic_order
                (\w. curve_eval (complex_ring,l) h (gam2 w) f) z
                (curve_ord l (gam2 z) f) /\
               (&0 <= curve_ord l (gam2 z) f
                ==> (\w. curve_eval (complex_ring,l) h (gam2 w) f)
                    analytic_on {z})) /\
    u IN u2 /\ q u IN u1 /\ q analytic_on {u} /\
    ~(complex_derivative q u = Cx(&0)) /\
    (!f. f IN ring_carrier l /\ f IN gam1 z1
         ==> eventually (\w. curve_eval (complex_ring,l) h (gam2 w) f -
                             curve_eval (complex_ring,l) h (gam1 (q w)) f =
                             Cx(&0)) (at u))
    ==> gam2 u = gam1 (q u)`,
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
  [ASM_SMT_TAC[CURVE_PLACE_IMP] THEN NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN
  `!x. x IN ring_carrier l /\ ~(x = ring_0 l) /\
        x IN (gam1:complex->(B->bool)) z1
        ==> curve_ord l ((gam2:complex->(B->bool)) u) x =
            curve_ord l (gam1 ((q:complex->complex) u)) x`
  ASSUME_TAC THENL
  [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_UNIQUE THEN
   EXISTS_TAC `\w. curve_eval (complex_ring,l) (h:complex->B)
     ((gam1:complex->(B->bool)) ((q:complex->complex) w)) x` THEN
   EXISTS_TAC `u:complex` THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_EVENTUALLY_EQ THEN
    EXISTS_TAC `\w. curve_eval (complex_ring,l) (h:complex->B)
      ((gam2:complex->(B->bool)) w) x` THEN
    CONJ_TAC THENL [ASM_SMT_TAC[] THEN NO_TAC; ALL_TAC] THEN
    REWRITE_TAC[] THEN ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
    ASM_SIMP_TAC[] THEN NO_TAC;
    MP_TAC(ISPECL
     [`\w. curve_eval (complex_ring,l) (h:complex->B)
        ((gam1:complex->(B->bool)) w) x`; `q:complex->complex`; `u:complex`;
      `curve_ord l ((gam1:complex->(B->bool)) ((q:complex->complex) u)) x`]
     HAS_MEROMORPHIC_ORDER_COMPOSE) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[] THEN NO_TAC];
   ALL_TAC]) THEN
  (MATCH_MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`]
    ane2_r10pl) THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN STRIP_TAC) THEN
  (ASM_CASES_TAC `(x:B) IN (gam1:complex->(B->bool)) z1` THENL
  [ASM_SMT_TAC[] THEN NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN `ring_inv l (x:B) IN ring_carrier l /\
                ~(ring_inv l x = ring_0 l)` STRIP_ASSUME_TAC THENL
  [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN `ring_inv l (x:B) IN (gam1:complex->(B->bool)) z1`
  ASSUME_TAC THENL
  [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
      `(gam1:complex->(B->bool)) z1`; `x:B`] CURVE_PLACE_MEM_ORD) THEN
   ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
   MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
      `(gam1:complex->(B->bool)) z1`; `x:B`] CURVE_ORD_INV) THEN
   ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
   MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
      `(gam1:complex->(B->bool)) z1`; `ring_inv l (x:B)`]
      CURVE_PLACE_MEM_ORD) THEN
   ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
   UNDISCH_TAC `~(&0 <= curve_ord l ((gam1:complex->(B->bool)) z1) (x:B))` THEN
   INT_ARITH_TAC THEN NO_TAC; ALL_TAC]) THEN
  (MP_TAC(SPEC `ring_inv l (x:B)` (ASSUME
  `!x. x IN ring_carrier l /\ ~(x = ring_0 l) /\
        x IN (gam1:complex->(B->bool)) z1
        ==> curve_ord l ((gam2:complex->(B->bool)) u) x =
            curve_ord l (gam1 ((q:complex->complex) u)) x`)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
    `(gam2:complex->(B->bool)) u`; `x:B`] CURVE_ORD_INV) THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
    `(gam1:complex->(B->bool)) ((q:complex->complex) u)`; `x:B`]
    CURVE_ORD_INV) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC)) in
let ane2_r10sa = RING_RULE `ring_add (r:B ring) (ring_sub r x y) y = x` in
let ane2_hm u th =
  is_forall(concl th) && free_in u (concl th) &&
  can (find_term (fun t -> is_const t &&
         fst(dest_const t) = "has_meromorphic_order")) (concl th) in
prove
 (`!(l:B ring) (h:complex->B) (gam1:complex->(B->bool))
   (gam2:complex->(B->bool)) t (u1:complex->bool) (u2:complex->bool) z1 z2.
      field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
      (!z. curve_place (complex_ring,l) h (gam1 z)) /\
      (!z. curve_place (complex_ring,l) h (gam2 z)) /\
      t IN ring_carrier l /\
      eventually (\z. z IN u1) (at z1) /\ z1 IN u1 /\
      eventually (\z. z IN u2) (at z2) /\ z2 IN u2 /\
      gam2 z2 = gam1 z1 /\
      (!z. z IN u1 ==> curve_ord l (gam1 z) (ring_sub l t (h z)) = &1) /\
      (!f z. f IN ring_carrier l /\ ~(f = ring_0 l) /\ z IN u1
             ==> has_meromorphic_order
                  (\w. curve_eval (complex_ring,l) h (gam1 w) f) z
                  (curve_ord l (gam1 z) f) /\
                 (&0 <= curve_ord l (gam1 z) f
                  ==> (\w. curve_eval (complex_ring,l) h (gam1 w) f)
                      analytic_on {z})) /\
      (!f z. f IN ring_carrier l /\ ~(f = ring_0 l) /\ z IN u2
             ==> has_meromorphic_order
                  (\w. curve_eval (complex_ring,l) h (gam2 w) f) z
                  (curve_ord l (gam2 z) f) /\
                 (&0 <= curve_ord l (gam2 z) f
                  ==> (\w. curve_eval (complex_ring,l) h (gam2 w) f)
                      analytic_on {z}))
      ==> eventually
           (\z. gam2 z = gam1 (curve_eval (complex_ring,l) h (gam2 z) t))
           (at z2) /\
          gam2 z2 = gam1 (curve_eval (complex_ring,l) h (gam2 z2) t)`,
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (FIRST_X_ASSUM(LABEL_TAC "h1" o check (ane2_hm `u1:complex->bool`)) THEN
  FIRST_X_ASSUM(LABEL_TAC "h2" o check (ane2_hm `u2:complex->bool`))) THEN
  (SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
  [ASM_SMT_TAC[CURVE_PLACE_IMP] THEN NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN
  `!(a:complex) z. (h:complex->B) a IN ring_carrier l /\
     h a IN (gam1:complex->(B->bool)) z /\ h a IN (gam2:complex->(B->bool)) z`
  ASSUME_TAC THENL
  [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`]
     CURVE_PLACE_IMP) THEN
   REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; SUBSET] THEN
   ASM_SMT_TAC[] THEN NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN
  `!z. curve_place_degree (complex_ring,l) (h:complex->B)
         ((gam1:complex->(B->bool)) z) = 1 /\
       curve_place_degree (complex_ring,l) h
         ((gam2:complex->(B->bool)) z) = 1`
  ASSUME_TAC THENL
  [GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC CURVE_PLACE_DEGREE_COMPLEX THEN
   ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN
  `!z. curve_eval (complex_ring,l) (h:complex->B)
         ((gam1:complex->(B->bool)) z) (ring_0 l) = Cx(&0) /\
       curve_eval (complex_ring,l) h
         ((gam2:complex->(B->bool)) z) (ring_0 l) = Cx(&0)`
  ASSUME_TAC THENL
  [MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 (MATCH_MP
     FIELD_EXTENSION_IMP_HOMOMORPHISM
     (ASSUME `field_extension (complex_ring,l) (h:complex->B)`))) THEN
   REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
   ASM_SIMP_TAC[CURVE_EVAL_CONST; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
   NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN
  `curve_ord l ((gam1:complex->(B->bool)) z1)
     (ring_sub l t ((h:complex->B) z1)) = &1`
  ASSUME_TAC THENL
  [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN
  `ring_sub l t ((h:complex->B) z1) IN ring_carrier l /\
   ~(ring_sub l t (h z1) = ring_0 l)` STRIP_ASSUME_TAC THENL
  [CONJ_TAC THENL [ASM_SIMP_TAC[RING_SUB] THEN NO_TAC; ALL_TAC] THEN
   DISCH_TAC THEN
   UNDISCH_TAC `curve_ord l ((gam1:complex->(B->bool)) z1)
     (ring_sub l t ((h:complex->B) z1)) = &1` THEN
   ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC THEN NO_TAC; ALL_TAC]) THEN
  (MP_TAC(ISPECL [`l:B ring`; `h:complex->B`;
    `(gam1:complex->(B->bool)) z1`; `t:B`; `z1:complex`] ane2_r10ev) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; STRIP_TAC]) THEN
  (SUBGOAL_THEN
  `ring_sub l t ((h:complex->B) z1) IN (gam1:complex->(B->bool)) z1`
  ASSUME_TAC THENL
  [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
      `(gam1:complex->(B->bool)) z1`; `ring_sub l t ((h:complex->B) z1)`]
      CURVE_PLACE_MEM_ORD) THEN
   ASM_REWRITE_TAC[INT_ARITH `&0:int <= &1`] THEN NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN
  `curve_eval (complex_ring,l) (h:complex->B) ((gam1:complex->(B->bool)) z1)
     (ring_sub l t (h z1)) = Cx(&0)` ASSUME_TAC THENL
  [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
      `(gam1:complex->(B->bool)) z1`; `ring_sub l t ((h:complex->B) z1)`]
      CURVE_EVAL_EQ_0) THEN
   ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; INT_LE_REFL] THEN NO_TAC; ALL_TAC])
     THEN
  (CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[] THEN NO_TAC]) THEN
  (USE_THEN "h2" (MP_TAC o SPECL [`ring_sub l t ((h:complex->B) z1)`;
    `z2:complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_ARITH `&0:int <= &1`] THEN STRIP_TAC) THEN
  (SUBGOAL_THEN
  `~(complex_derivative (\w. curve_eval (complex_ring,l) (h:complex->B)
       ((gam2:complex->(B->bool)) w) (ring_sub l t (h z1))) z2 = Cx(&0))`
  ASSUME_TAC THENL
  [MATCH_MP_TAC ane2_r10d1 THEN ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN
  `?q:complex->complex.
     (!w. curve_eval (complex_ring,l) (h:complex->B)
            ((gam2:complex->(B->bool)) w) (ring_sub l t (h z1)) + z1 = q w) /\
     q z2 = z1`
  (X_CHOOSE_THEN `q:complex->complex` STRIP_ASSUME_TAC) THENL
  [EXISTS_TAC `\w. curve_eval (complex_ring,l) (h:complex->B)
            ((gam2:complex->(B->bool)) w) (ring_sub l t (h z1)) + z1` THEN
   REWRITE_TAC[] THEN ASM_REWRITE_TAC[COMPLEX_ADD_LID] THEN NO_TAC;
   ALL_TAC]) THEN
  (MP_TAC(ISPECL [`\w. curve_eval (complex_ring,l) (h:complex->B)
      ((gam2:complex->(B->bool)) w) (ring_sub l t (h z1))`;
    `q:complex->complex`; `z2:complex`; `z1:complex`] ane2_r10dq) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r1:real` STRIP_ASSUME_TAC)) THEN
  (SUBGOAL_THEN
  `(q:complex->complex) analytic_on {z2} /\
   ~(complex_derivative q z2 = Cx(&0))` STRIP_ASSUME_TAC THENL
  [ASM_SIMP_TAC[CENTRE_IN_BALL] THEN NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN `eventually (\w. (q:complex->complex) w IN u1) (at z2)`
  ASSUME_TAC THENL
  [MP_TAC(ISPECL [`\z:complex. z IN u1`; `q:complex->complex`; `z2:complex`]
     EVENTUALLY_AT_COMPOSE_ANALYTIC) THEN
   REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
   NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN
  `!x. x IN ring_carrier l /\ ~(x = ring_0 l)
       ==> eventually (\w. x IN (gam2:complex->(B->bool)) w /\
              x IN (gam1:complex->(B->bool)) ((q:complex->complex) w))
            (at z2)`
  ASSUME_TAC THENL
  [X_GEN_TAC `x:B` THEN STRIP_TAC THEN REWRITE_TAC[EVENTUALLY_AND] THEN
   CONJ_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `gam2:complex->(B->bool)`;
      `u2:complex->bool`; `x:B`; `z2:complex`] ane2_r10mem) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
    DISCH_THEN ACCEPT_TAC;
    MP_TAC(ISPECL [`\z:complex. (x:B) IN (gam1:complex->(B->bool)) z`;
      `q:complex->complex`; `z2:complex`] EVENTUALLY_AT_COMPOSE_ANALYTIC) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `gam1:complex->(B->bool)`;
      `u1:complex->bool`; `x:B`; `z1:complex`] ane2_r10mem) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
    DISCH_THEN ACCEPT_TAC];
   ALL_TAC]) THEN
  (SUBGOAL_THEN
  `eventually (\w. t IN (gam1:complex->(B->bool)) ((q:complex->complex) w) /\
     curve_eval (complex_ring,l) (h:complex->B) (gam1 (q w)) t =
     curve_eval (complex_ring,l) h ((gam2:complex->(B->bool)) w)
       (ring_sub l t (h z1)) + z1) (at z2)`
  ASSUME_TAC THENL
  [MATCH_MP_TAC EVENTUALLY_MONO THEN
   EXISTS_TAC `\w. (q:complex->complex) w IN u1` THEN
   ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
   MP_TAC(ISPECL [`l:B ring`; `h:complex->B`;
     `(gam1:complex->(B->bool)) ((q:complex->complex) w)`; `t:B`;
     `(q:complex->complex) w`] ane2_r10ev) THEN
   ANTS_TAC THENL [ASM_SIMP_TAC[] THEN NO_TAC; DISCH_THEN ACCEPT_TAC];
   ALL_TAC]) THEN
  (SUBGOAL_THEN
  `eventually (\w. curve_eval (complex_ring,l) (h:complex->B)
     ((gam2:complex->(B->bool)) w) t = (q:complex->complex) w) (at z2)`
  ASSUME_TAC THENL
  [MATCH_MP_TAC EVENTUALLY_MONO THEN
   EXISTS_TAC `\w. ring_sub l t ((h:complex->B) z1) IN
                   (gam2:complex->(B->bool)) w` THEN
   CONJ_TAC THENL
   [REWRITE_TAC[] THEN X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
      `(gam2:complex->(B->bool)) w`; `ring_sub l t ((h:complex->B) z1)`;
      `(h:complex->B) z1`] CURVE_EVAL_ADD) THEN
    ASM_SIMP_TAC[ane2_r10sa; CURVE_EVAL_CONST; COMPLEX_RING_CLAUSES;
                 IN_UNIV] THEN
    NO_TAC;
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `gam2:complex->(B->bool)`;
      `u2:complex->bool`; `ring_sub l t ((h:complex->B) z1)`; `z2:complex`]
      ane2_r10mem) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
    DISCH_THEN ACCEPT_TAC];
   ALL_TAC]) THEN
  (MP_TAC(ISPECL [`\w. w IN u2 /\ (q:complex->complex) w IN u1 /\
     curve_eval (complex_ring,l) (h:complex->B)
       ((gam2:complex->(B->bool)) w) t = q w`; `z2:complex`]
     ane2_r10ball) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
  [ASM_REWRITE_TAC[EVENTUALLY_AND] THEN NO_TAC;
   DISCH_THEN(X_CHOOSE_THEN `r2:real` STRIP_ASSUME_TAC)]) THEN
  (MP_TAC(ISPECL
   [`\(f:B) (w:complex). curve_eval (complex_ring,l) (h:complex->B)
       ((gam2:complex->(B->bool)) w) f -
       curve_eval (complex_ring,l) h
       ((gam1:complex->(B->bool)) ((q:complex->complex) w)) f`;
    `{f:B | f IN ring_carrier l /\ f IN (gam1:complex->(B->bool)) z1}`;
    `\w. curve_eval (complex_ring,l) (h:complex->B)
       ((gam2:complex->(B->bool)) w) (ring_sub l t (h z1))`;
    `z2:complex`] ane2_r10ind) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
  [REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN NO_TAC;
    X_GEN_TAC `f:B` THEN STRIP_TAC THEN
    ASM_CASES_TAC `f = ring_0 (l:B ring)` THENL
    [ASM_REWRITE_TAC[COMPLEX_SUB_REFL; ANALYTIC_ON_CONST] THEN NO_TAC;
     ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
      `(gam1:complex->(B->bool)) z1`; `f:B`] CURVE_PLACE_MEM_ORD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC ANALYTIC_ON_SUB THEN CONJ_TAC THENL
    [USE_THEN "h2" (MP_TAC o SPECL [`f:B`; `z2:complex`]) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
     DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN NO_TAC;
     MP_TAC(ISPECL [`q:complex->complex`;
       `\w. curve_eval (complex_ring,l) (h:complex->B)
          ((gam1:complex->(B->bool)) w) f`; `{z2:complex}`]
       ANALYTIC_ON_COMPOSE) THEN
     REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
     ASM_REWRITE_TAC[IMAGE_CLAUSES] THEN
     USE_THEN "h1" (MP_TAC o SPECL [`f:B`; `z1:complex`]) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
     DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
     NO_TAC];
    X_GEN_TAC `f:B` THEN STRIP_TAC THEN MATCH_MP_TAC ane2_r10st THEN
    ASM_REWRITE_TAC[] THEN NO_TAC];
   DISCH_TAC]) THEN
  (SUBGOAL_THEN
  `!u. u IN ball(z2,min r1 r2)
       ==> u IN u2 /\ (q:complex->complex) u IN u1 /\
           curve_eval (complex_ring,l) (h:complex->B)
             ((gam2:complex->(B->bool)) u) t = q u /\
           q analytic_on {u} /\ ~(complex_derivative q u = Cx(&0))`
  ASSUME_TAC THENL
  [GEN_TAC THEN REWRITE_TAC[BALL_MIN_INTER; IN_INTER] THEN STRIP_TAC THEN
   ASM_SIMP_TAC[] THEN NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN
  `!f u. f IN ring_carrier l /\ f IN (gam1:complex->(B->bool)) z1 /\
         u IN ball(z2,min r1 r2)
         ==> meromorphic_at (\w. curve_eval (complex_ring,l) (h:complex->B)
                ((gam2:complex->(B->bool)) w) f -
                curve_eval (complex_ring,l) h
                (gam1 ((q:complex->complex) w)) f) u`
  ASSUME_TAC THENL
  [REPEAT GEN_TAC THEN STRIP_TAC THEN
   SUBGOAL_THEN `(u:complex) IN u2 /\ (q:complex->complex) u IN u1 /\
     q analytic_on {u} /\ ~(complex_derivative q u = Cx(&0))`
     STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[] THEN NO_TAC; ALL_TAC] THEN
   ASM_CASES_TAC `f = ring_0 (l:B ring)` THENL
   [ASM_REWRITE_TAC[COMPLEX_SUB_REFL] THEN
    MATCH_MP_TAC MEROMORPHIC_AT_ANALYTIC THEN
    REWRITE_TAC[ANALYTIC_ON_CONST] THEN NO_TAC; ALL_TAC] THEN
   MATCH_MP_TAC ane2_r10msub THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_IMP_MEROMORPHIC_AT THEN
    EXISTS_TAC `curve_ord l ((gam2:complex->(B->bool)) u) f` THEN
    USE_THEN "h2" (MP_TAC o SPECL [`f:B`; `u:complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    MP_TAC(ISPECL [`\w. curve_eval (complex_ring,l) (h:complex->B)
       ((gam1:complex->(B->bool)) w) f`; `q:complex->complex`; `u:complex`]
       MEROMORPHIC_AT_COMPOSE) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_IMP_MEROMORPHIC_AT THEN
    EXISTS_TAC `curve_ord l ((gam1:complex->(B->bool))
      ((q:complex->complex) u)) f` THEN
    USE_THEN "h1" (MP_TAC o SPECL [`f:B`; `(q:complex->complex) u`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
   ALL_TAC]) THEN
  (SUBGOAL_THEN
  `!f u. f IN ring_carrier l /\ f IN (gam1:complex->(B->bool)) z1 /\
         u IN ball(z2,min r1 r2)
         ==> eventually (\w. curve_eval (complex_ring,l) (h:complex->B)
                ((gam2:complex->(B->bool)) w) f -
                curve_eval (complex_ring,l) h
                (gam1 ((q:complex->complex) w)) f = Cx(&0)) (at u)`
  ASSUME_TAC THENL
  [REPEAT GEN_TAC THEN STRIP_TAC THEN
   MP_TAC(ISPECL [`\w. curve_eval (complex_ring,l) (h:complex->B)
                ((gam2:complex->(B->bool)) w) f -
                curve_eval (complex_ring,l) h
                (gam1 ((q:complex->complex) w)) f`;
     `z2:complex`; `min (r1:real) r2`] ane2_r10id) THEN
   REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MIN] THEN NO_TAC;
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC];
   ALL_TAC]) THEN
  (MATCH_MP_TAC EVENTUALLY_AT_OF_BALL THEN EXISTS_TAC `min (r1:real) r2` THEN
  ASM_REWRITE_TAC[REAL_LT_MIN] THEN X_GEN_TAC `u:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(u:complex) IN u2 /\ (q:complex->complex) u IN u1 /\
     curve_eval (complex_ring,l) (h:complex->B)
       ((gam2:complex->(B->bool)) u) t = q u /\
     q analytic_on {u} /\ ~(complex_derivative q u = Cx(&0))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[] THEN NO_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `gam1:complex->(B->bool)`;
    `gam2:complex->(B->bool)`; `q:complex->complex`; `u1:complex->bool`;
    `u2:complex->bool`; `z1:complex`; `u:complex`] ane2_r10loc) THEN
  ANTS_TAC THENL
  [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN NO_TAC; DISCH_THEN ACCEPT_TAC]));;

let CURVE_EVAL_SUB_CONST = prove
 (`!(l:B ring) (h:complex->B) (p:B->bool) (y:B) (c:complex).
      field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
      curve_place (complex_ring,l) h p /\ y IN p
      ==> ring_sub l y (h c) IN p /\
          curve_eval (complex_ring,l) h p (ring_sub l y (h c)) =
          curve_eval (complex_ring,l) h p y - c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `(h:complex->B)(--c) IN p` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub l (y:B) (h(c:complex)) = ring_add l y (h(--c))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_sub] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`]
      RING_HOMOMORPHISM_NEG) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM; COMPLEX_RING_CLAUSES;
                 IN_UNIV];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `p:B->bool`;
                 `y:B`; `(h:complex->B)(--c)`] CURVE_EVAL_ADD) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[CURVE_PLACE_DEGREE_COMPLEX]; DISCH_THEN
    SUBST1_TAC] THEN
  ASM_SIMP_TAC[CURVE_EVAL_CONST; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  CONV_TAC COMPLEX_RING);;

let CURVE_LOCAL_PARAM_FINITE_COVER =
let ane2_cx_algclosed = prove
 (`algebraically_closed_field complex_ring`,
  REWRITE_TAC[algebraically_closed_field; FIELD_COMPLEX_RING] THEN
  X_GEN_TAC `p:(1->num)->complex` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[POLY_EVAL_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  MATCH_MP_TAC FTA THEN DISJ2_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `poly_deg complex_ring (p:(1->num)->complex)`) THEN
  ASM_SIMP_TAC[IN_NUMSEG; LE_REFL; LE_1] THEN
  MP_TAC(ISPECL [`complex_ring`; `p:(1->num)->complex`] POLY_TOP_EQ_0) THEN
  ASM_REWRITE_TAC[RING_POLYNOMIAL; COMPLEX_RING_CLAUSES] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[POLY_DEG_0]) in
let ane2_r8min = prove
 (`!(s:A->bool) (p:A->real).
      FINITE s /\ (!i. i IN s ==> &0 < p i)
      ==> ?d. &0 < d /\ !i. i IN s ==> d <= p i`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `s:A->bool = {}` THENL
   [EXISTS_TAC `&1:real` THEN ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `IMAGE (p:A->real) s` INF_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE; IN_IMAGE] THEN
  STRIP_TAC THEN EXISTS_TAC `inf(IMAGE (p:A->real) s)` THEN
  ASM_MESON_TAC[]) in
let ane2_r8roots = prove
 (`!(n:num) (a:complex).
      ~(n = 0) /\ ~(a = Cx(&0))
      ==> ?U. U HAS_SIZE n /\ !b. b IN U ==> b pow n = a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:complex`; `n:num`] EXISTS_COMPLEX_ROOT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b0:complex`) THEN
  SUBGOAL_THEN `~(b0 = Cx(&0))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `(b0:complex) pow n = a` THEN
    ASM_REWRITE_TAC[COMPLEX_POW_ZERO] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `IMAGE (\z. b0 * z) {z:complex | z pow n = Cx(&1)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
    ASM_SIMP_TAC[HAS_SIZE_COMPLEX_ROOTS_UNITY; COMPLEX_EQ_MUL_LCANCEL; LE_1];
    REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[COMPLEX_POW_MUL; COMPLEX_MUL_RID]]) in
let ane2_r8inj = prove
 (`!(l:B ring) (h:complex->B) (gam:complex->(B->bool)) (t:B) (rr:real)
    (z1:complex) (z2:complex).
      field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
      t IN ring_carrier l /\
      (!z. z IN ball(Cx(&0),rr)
           ==> curve_place (complex_ring,l) h (gam z) /\
               curve_ord l (gam z) (ring_sub l t (h z)) = &1) /\
      z1 IN ball(Cx(&0),rr) /\ z2 IN ball(Cx(&0),rr) /\ gam z1 = gam z2
      ==> z1 = z2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN ball(Cx(&0),rr)
        ==> curve_eval (complex_ring,l) (h:complex->B)
             ((gam:complex->(B->bool)) z) (t:B) = z`
   (fun th -> ASM_MESON_TAC[th]) THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((t:B) = (h:complex->B) z)` ASSUME_TAC THENL
   [DISCH_THEN(fun th -> UNDISCH_TAC
      `curve_ord l ((gam:complex->(B->bool)) z)
         (ring_sub l (t:B) ((h:complex->B) z)) = &1` THEN
      REWRITE_TAC[GSYM th]) THEN
    ASM_SIMP_TAC[RING_SUB_REFL; CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
    `(gam:complex->(B->bool)) z`; `t:B`; `z:complex`] CURVE_EVAL_EQ_CONST) THEN
  ASM_SIMP_TAC[CURVE_PLACE_DEGREE_COMPLEX; COMPLEX_RING_CLAUSES; IN_UNIV;
               INT_ARITH `&0:int < &1`]) in
let ane2_r8pre = prove
 (`!(fg:complex->complex) (n:num) (r:real).
      fg analytic_on {Cx(&0)} /\ fg(Cx(&0)) = Cx(&0) /\
      has_meromorphic_order fg (Cx(&0)) (&n) /\ ~(n = 0) /\ &0 < r
      ==> ?ep. &0 < ep /\
                !a. ~(a = Cx(&0)) /\ norm a < ep
                    ==> ?U. FINITE U /\ n <= CARD U /\
                            !u. u IN U ==> norm u < r /\ fg u = a`,
  (REPEAT STRIP_TAC) THEN
  (SUBGOAL_THEN
  `~(eventually (\w. (fg:complex->complex) w = Cx(&0)) (at (Cx(&0))))`
  ASSUME_TAC THENL
  [DISCH_TAC THEN
   FIRST_ASSUM(MP_TAC o MATCH_MP HAS_MEROMORPHIC_ORDER_EVENTUALLY_NONZERO) THEN
   UNDISCH_TAC
    `eventually (\w. (fg:complex->complex) w = Cx(&0)) (at (Cx(&0)))` THEN
   REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
   DISCH_THEN(MP_TAC o MATCH_MP EVENTUALLY_HAPPENS) THEN
   REWRITE_TAC[TRIVIAL_LIMIT_AT] THEN BETA_TAC THEN MESON_TAC[] THEN NO_TAC;
   ALL_TAC]) THEN
  (SUBGOAL_THEN `analytic_order (fg:complex->complex) (Cx(&0)) = n`
  ASSUME_TAC THENL
  [MP_TAC(ISPECL [`fg:complex->complex`; `Cx(&0)`]
     HAS_MEROMORPHIC_ORDER_ANALYTIC) THEN
   ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
   MP_TAC(ISPECL [`fg:complex->complex`; `Cx(&0)`;
     `(&(analytic_order (fg:complex->complex) (Cx(&0))):int)`; `(&n:int)`]
     HAS_MEROMORPHIC_ORDER_UNIQUE) THEN
   ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN NO_TAC;
   ALL_TAC]) THEN
  (MP_TAC(ISPECL [`fg:complex->complex`; `Cx(&0)`]
    ANALYTIC_ORDER_FACTOR) THEN
  ASM_REWRITE_TAC[COMPLEX_SUB_RZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `fa:complex->complex`
   (X_CHOOSE_THEN `r0:real` STRIP_ASSUME_TAC))) THEN
  (SUBGOAL_THEN
  `(fa:complex->complex) analytic_on {Cx(&0)} /\ ~(fa(Cx(&0)) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
  [CONJ_TAC THENL
   [MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN EXISTS_TAC `ball(Cx(&0),r0)` THEN
    ASM_SIMP_TAC[ANALYTIC_ON_OPEN; OPEN_BALL; SING_SUBSET; CENTRE_IN_BALL];
    ASM_MESON_TAC[CENTRE_IN_BALL]] THEN NO_TAC;
   ALL_TAC]) THEN
  (SUBGOAL_THEN
  `eventually (\w. w IN ball(Cx(&0),min r r0) /\
                   (fg:complex->complex) w =
                   (w - Cx(&0)) pow n * (fa:complex->complex) w)
              (at (Cx(&0)))`
  ASSUME_TAC THENL
  [MATCH_MP_TAC EVENTUALLY_AT_OF_BALL THEN EXISTS_TAC `min (r:real) r0` THEN
   ASM_REWRITE_TAC[REAL_LT_MIN; BALL_MIN_INTER; IN_INTER;
                   COMPLEX_SUB_RZERO] THEN
   ASM_SMT_TAC[] THEN NO_TAC;
   ALL_TAC]) THEN
  (MP_TAC(ISPECL [`fg:complex->complex`; `fa:complex->complex`; `Cx(&0)`;
   `n:num`; `\w:complex. w IN ball(Cx(&0),min r r0)`]
     HOLOMORPHIC_LOCAL_COORDINATE_POW_AT) THEN
  BETA_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[CENTRE_IN_BALL; REAL_LT_MIN] THEN NO_TAC;
                  ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:complex->bool`
   (X_CHOOSE_THEN `q:complex->complex`
   (X_CHOOSE_THEN `qi:complex->complex` (X_CHOOSE_THEN `rq:real`
     STRIP_ASSUME_TAC))))) THEN
  (EXISTS_TAC `(rq:real) pow n` THEN ASM_SIMP_TAC[REAL_POW_LT] THEN
  X_GEN_TAC `a:complex` THEN STRIP_TAC) THEN
  (MP_TAC(SPECL [`n:num`; `a:complex`] ane2_r8roots) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `U0:complex->bool` STRIP_ASSUME_TAC)) THEN
  (SUBGOAL_THEN `!b:complex. b IN U0 ==> b IN ball(Cx(&0),rq)`
  ASSUME_TAC THENL
  [X_GEN_TAC `b:complex` THEN DISCH_TAC THEN
   REWRITE_TAC[COMPLEX_IN_BALL_0] THEN
   MATCH_MP_TAC REAL_POW_LT2_REV THEN EXISTS_TAC `n:num` THEN
   ASM_SIMP_TAC[REAL_LT_IMP_LE; GSYM COMPLEX_NORM_POW] THEN
   ASM_MESON_TAC[] THEN NO_TAC;
   ALL_TAC]) THEN
  (EXISTS_TAC `IMAGE (qi:complex->complex) U0` THEN
  MP_TAC(ISPECL [`euclidean:complex topology`; `euclidean:complex topology`;
    `t:complex->bool`; `q:complex->complex`; `qi:complex->complex`]
    PARTIAL_HOMEOMORPHISM_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
  (SUBGOAL_THEN `IMAGE (qi:complex->complex) U0 HAS_SIZE n` MP_TAC THENL
  [MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
   ASM_SMT_TAC[] THEN NO_TAC;
   ALL_TAC] THEN
  REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[LE_REFL] THEN
  REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `b:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(qi:complex->complex) b IN t /\ q(qi b) = b`
   STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[] THEN NO_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
  [SUBGOAL_THEN `(qi:complex->complex) b IN ball(Cx(&0),min r r0)` MP_TAC
   THENL [ASM_SMT_TAC[] THEN NO_TAC; ALL_TAC] THEN
   REWRITE_TAC[COMPLEX_IN_BALL_0] THEN REAL_ARITH_TAC;
   ASM_SIMP_TAC[]])) in
let ane2_r8cont = prove
 (`!(fr:complex->complex) (e:real).
      fr analytic_on {Cx(&0)} /\ &0 < e
      ==> ?d. &0 < d /\
              !u. norm u < d
                  ==> fr analytic_on {u} /\ norm(fr u - fr(Cx(&0))) < e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(fr:complex->complex) continuous at (Cx(&0))` MP_TAC THENL
   [MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
    MATCH_MP_TAC ANALYTIC_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `{Cx(&0)}` THEN ASM_REWRITE_TAC[IN_SING] THEN NO_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[continuous_at] THEN DISCH_THEN(MP_TAC o SPEC `e:real`) THEN
  ASM_REWRITE_TAC[dist; COMPLEX_SUB_RZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ANALYTIC_AT_BALL]) THEN
  DISCH_THEN(X_CHOOSE_THEN `e0:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min (d1:real) e0` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  X_GEN_TAC `u:complex` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN EXISTS_TAC `ball(Cx(&0),e0)` THEN
  ASM_SIMP_TAC[ANALYTIC_ON_OPEN; OPEN_BALL; SING_SUBSET; COMPLEX_IN_BALL_0]) in
let ane2_r8reg = prove
 (`!(l:B ring) (h:complex->B) (rho:(B->bool)->real)
    (gam:(B->bool)->complex->(B->bool)) (p:B->bool) (y:B) (e:real).
      (!v z. curve_place (complex_ring,l) h v
             ==> curve_place (complex_ring,l) h (gam v z)) /\
      (!v. curve_place (complex_ring,l) h v ==> &0 < rho v) /\
      (!v. curve_place (complex_ring,l) h v ==> gam v (Cx(&0)) = v) /\
      (!v f z. curve_place (complex_ring,l) h v /\
               f IN ring_carrier l /\ ~(f = ring_0 l) /\
               z IN ball(Cx(&0),rho v)
               ==> has_meromorphic_order
                    (\u. curve_eval (complex_ring,l) h (gam v u) f) z
                    (curve_ord l (gam v z) f) /\
                   (&0 <= curve_ord l (gam v z) f
                    ==> (\u. curve_eval (complex_ring,l) h (gam v u) f)
                        analytic_on {z})) /\
      curve_place (complex_ring,l) h p /\
      y IN ring_carrier l /\ ~(y = ring_0 l) /\ y IN p /\ &0 < e
      ==> ?d. &0 < d /\ d < rho p /\
              !u. norm u < d
                  ==> y IN gam p u /\
                      norm(curve_eval (complex_ring,l) h (gam p u) y -
                           curve_eval (complex_ring,l) h p y) < e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (rho:(B->bool)->real) p /\ gam p (Cx(&0)) = p`
   STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[] THEN NO_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ball(Cx(&0),(rho:(B->bool)->real) p)
        ==> has_meromorphic_order
             (\u. curve_eval (complex_ring,l) (h:complex->B) (gam p u) (y:B))
             z (curve_ord l (gam p z) y) /\
            (&0 <= curve_ord l (gam p z) y
             ==> (\u. curve_eval (complex_ring,l) h (gam p u) y)
                 analytic_on {z})`
   (LABEL_TAC "ch") THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`p:B->bool`; `y:B`; `z:complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= curve_ord l (p:B->bool) (y:B)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `p:B->bool`;
                   `y:B`] CURVE_PLACE_MEM_ORD) THEN
    ASM_REWRITE_TAC[] THEN NO_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\u. curve_eval (complex_ring,l) (h:complex->B) (gam (p:B->bool) u)
          (y:B)) analytic_on {Cx(&0)}`
   ASSUME_TAC THENL
   [USE_THEN "ch" (MP_TAC o SPEC `Cx(&0)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[CENTRE_IN_BALL] THEN NO_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\u:complex. curve_eval (complex_ring,l) (h:complex->B)
                  (gam (p:B->bool) u) (y:B)`;
    `e:real`] ane2_r8cont) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min d ((rho:(B->bool)->real) p / &2)` THEN
  REPEAT CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `u:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `norm(u:complex) < d /\ norm u < (rho:(B->bool)->real) p`
   STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[] THEN NO_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
                 `(gam:(B->bool)->complex->(B->bool)) p u`;
                 `y:B`] CURVE_PLACE_MEM_ORD) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[] THEN NO_TAC; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "ch" (MP_TAC o SPEC `u:complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[COMPLEX_IN_BALL_0] THEN NO_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_MEROMORPHIC_ORDER_NONNEG o CONJUNCT1) THEN
  DISCH_THEN SUBST1_TAC THEN
  EXISTS_TAC `\u:complex. curve_eval (complex_ring,l) (h:complex->B)
                (gam (p:B->bool) u) (y:B)` THEN
  REWRITE_TAC[EVENTUALLY_TRUE] THEN ASM_SIMP_TAC[]) in
let ane2_r8ar = prove
 (`!(x:complex) (y:complex) (z:complex).
      norm(x - y) < &1 /\ norm z < inv(norm y + &1) ==> norm(x * z) < &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  SUBGOAL_THEN `&0 < norm(y:complex) + &1` ASSUME_TAC THENL
   [MP_TAC(ISPEC `y:complex` NORM_POS_LE) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LTE_TRANS THEN
  EXISTS_TAC `(norm(y:complex) + &1) * inv(norm y + &1)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `norm(x - y:complex) < &1` THEN
    CONV_TAC NORM_ARITH;
    ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ; REAL_LE_REFL]]) in
let ane2_r8sep = prove
 (`!(l:B ring) (h:complex->B) (rho:(B->bool)->real)
    (gam:(B->bool)->complex->(B->bool)) (v:B->bool) (w:B->bool).
      field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
      (!v z. curve_place (complex_ring,l) h v
             ==> curve_place (complex_ring,l) h (gam v z)) /\
      (!v. curve_place (complex_ring,l) h v ==> &0 < rho v) /\
      (!v. curve_place (complex_ring,l) h v ==> gam v (Cx(&0)) = v) /\
      (!v f z. curve_place (complex_ring,l) h v /\
               f IN ring_carrier l /\ ~(f = ring_0 l) /\
               z IN ball(Cx(&0),rho v)
               ==> has_meromorphic_order
                    (\u. curve_eval (complex_ring,l) h (gam v u) f) z
                    (curve_ord l (gam v z) f) /\
                   (&0 <= curve_ord l (gam v z) f
                    ==> (\u. curve_eval (complex_ring,l) h (gam v u) f)
                        analytic_on {z})) /\
      curve_place (complex_ring,l) h v /\ curve_place (complex_ring,l) h w /\
      ~(v = w)
      ==> ?d. &0 < d /\
              !u u'. norm u < d /\ norm u' < d ==> ~(gam v u = gam w u')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?s:B. s IN v /\ ~(s IN w)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v:B->bool`;
                   `w:B->bool`] CURVE_PLACE_SUBSET_EQ) THEN
    ASM_REWRITE_TAC[SUBSET] THEN MESON_TAC[] THEN NO_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:B) IN ring_carrier l /\ ~(s = ring_0 l)`
   STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v:B->bool`]
      CURVE_PLACE_IMP) THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w:B->bool`]
      CURVE_PLACE_IMP) THEN
    ASM_REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[] THEN NO_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_ord l (w:B->bool) (s:B) < &0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w:B->bool`;
                   `s:B`] CURVE_PLACE_MEM_ORD) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv l (s:B) IN ring_carrier l /\
                &0 < curve_ord l (w:B->bool) (ring_inv l s)`
   STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV] THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w:B->bool`;
                   `s:B`] CURVE_ORD_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `curve_ord l (w:B->bool) (s:B) < &0` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_inv l (s:B) = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `&0 < curve_ord l (w:B->bool) (ring_inv l (s:B))` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv l (s:B) IN (w:B->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w:B->bool`;
                   `ring_inv l (s:B)`] CURVE_PLACE_MEM_ORD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `&0 < curve_ord l (w:B->bool) (ring_inv l (s:B))` THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_eval (complex_ring,l) (h:complex->B) (w:B->bool)
                  (ring_inv l (s:B)) = Cx(&0)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w:B->bool`;
                   `ring_inv l (s:B)`] CURVE_EVAL_EQ_0) THEN
    ASM_SIMP_TAC[CURVE_PLACE_DEGREE_COMPLEX; COMPLEX_RING_CLAUSES] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    UNDISCH_TAC `&0 < curve_ord l (w:B->bool) (ring_inv l (s:B))` THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `rho:(B->bool)->real`;
    `(gam:(B->bool)->complex->(B->bool))`; `v:B->bool`; `s:B`;
    `&1:real`] ane2_r8reg) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_LT_01] THEN NO_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `rho:(B->bool)->real`;
    `(gam:(B->bool)->complex->(B->bool))`; `w:B->bool`; `ring_inv l (s:B)`;
    `inv(norm(curve_eval (complex_ring,l) (h:complex->B) (v:B->bool) (s:B)) +
         &1)`] ane2_r8reg) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN
    MP_TAC(ISPEC `curve_eval (complex_ring,l) (h:complex->B) (v:B->bool)
                    (s:B)` NORM_POS_LE) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_SUB_RZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min (d1:real) d2` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  MAP_EVERY X_GEN_TAC [`u:complex`; `u':complex`] THEN STRIP_TAC THEN
  DISCH_THEN(fun eq ->
    SUBGOAL_THEN
     `ring_inv l (s:B) IN (gam:(B->bool)->complex->(B->bool)) v u /\
      norm(curve_eval (complex_ring,l) (h:complex->B) (gam v u)
            (ring_inv l s)) <
      inv(norm(curve_eval (complex_ring,l) h v s) + &1)`
     STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[eq] THEN ASM_SIMP_TAC[] THEN NO_TAC; ALL_TAC]) THEN
  SUBGOAL_THEN
   `(s:B) IN (gam:(B->bool)->complex->(B->bool)) v u /\
    norm(curve_eval (complex_ring,l) (h:complex->B) (gam v u) s -
         curve_eval (complex_ring,l) h v s) < &1`
   STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[] THEN NO_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_place (complex_ring,l) (h:complex->B)
     ((gam:(B->bool)->complex->(B->bool)) v u)`
   ASSUME_TAC THENL [ASM_SMT_TAC[] THEN NO_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_eval (complex_ring,l) (h:complex->B)
     ((gam:(B->bool)->complex->(B->bool)) v u) (s:B) *
    curve_eval (complex_ring,l) h (gam v u) (ring_inv l s) = Cx(&1)`
   ASSUME_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
      `(gam:(B->bool)->complex->(B->bool)) v u`; `s:B`; `ring_inv l (s:B)`]
      CURVE_EVAL_MUL) THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
      `(gam:(B->bool)->complex->(B->bool)) v u`] CURVE_EVAL_1) THEN
    MP_TAC(ISPECL [`l:B ring`; `s:B`] FIELD_MUL_RINV) THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v:B->bool`]
      CURVE_PLACE_IMP) THEN
    ASM_SIMP_TAC[CURVE_PLACE_DEGREE_COMPLEX; COMPLEX_RING_CLAUSES] THEN
    NO_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`curve_eval (complex_ring,l) (h:complex->B)
      ((gam:(B->bool)->complex->(B->bool)) v u) (s:B)`;
    `curve_eval (complex_ring,l) (h:complex->B) (v:B->bool) (s:B)`;
    `curve_eval (complex_ring,l) (h:complex->B)
      ((gam:(B->bool)->complex->(B->bool)) v u)
      (ring_inv l (s:B))`] ane2_r8ar) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC) in
let ane2_r8count = prove
 (`!(s:C->bool) (zt:A->bool) (uu:A->B->bool) (fp:A->B->C)
    (oa:C->int) (oc:A->int).
      FINITE s /\ FINITE zt /\ (!w. w IN zt ==> FINITE(uu w)) /\
      isum s oa = isum zt oc /\
      (!y. y IN s ==> &1 <= oa y) /\
      (!w. w IN zt ==> oc w <= &(CARD(uu w))) /\
      (!w u. w IN zt /\ u IN uu w ==> fp w u IN s) /\
      (!w u w' u'. w IN zt /\ u IN uu w /\ w' IN zt /\ u' IN uu w' /\
                   fp w u = fp w' u' ==> w = w' /\ u = u')
      ==> !y. y IN s ==> ?w u. w IN zt /\ u IN uu w /\ fp w u = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `pr = {w,u | (w:A) IN zt /\ (u:B) IN uu w}` THEN
  SUBGOAL_THEN `FINITE (pr:A#B->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "pr" THEN MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!q. q IN pr <=> FST q IN zt /\ SND (q:A#B) IN uu (FST q)`
  ASSUME_TAC THENL
   [EXPAND_TAC "pr" THEN REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
    REWRITE_TAC[FST; SND]; ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD (IMAGE (\q. (fp:A->B->C) (FST q) (SND q)) pr) = CARD (pr:A#B->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_IMAGE_INJ THEN
    ASM_REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ; FST; SND] THEN
    ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (\q. (fp:A->B->C) (FST q) (SND q)) pr SUBSET s`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; FST; SND] THEN
    ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `CARD(s:C->bool) <= CARD(pr:A#B->bool)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
    SUBGOAL_THEN `isum (s:C->bool) (\y. &1) = &(CARD s) /\
                  isum (pr:A#B->bool) (\q. &1) = &(CARD pr)`
    (CONJUNCTS_THEN (SUBST1_TAC o SYM)) THENL
     [ASM_SIMP_TAC[ISUM_CONST; INT_MUL_RID]; ALL_TAC] THEN
    TRANS_TAC INT_LE_TRANS `isum (s:C->bool) oa` THEN CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_LE THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC INT_LE_TRANS
     `isum (zt:A->bool) (\w. isum ((uu:A->B->bool) w) (\u. &1))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_LE THEN ASM_SIMP_TAC[ISUM_CONST; INT_MUL_RID];
      ALL_TAC] THEN
    MATCH_MP_TAC INT_EQ_IMP_LE THEN
    MP_TAC(BETA_RULE(ISPECL [`zt:A->bool`; `uu:A->B->bool`;
      `\(w:A) (u:B). (&1:int)`] ISUM_ISUM_PRODUCT)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (\q. (fp:A->B->C) (FST q) (SND q)) pr = s`
  MP_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM LE_ANTISYM] THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC LE_TRANS
     `CARD (IMAGE (\q. (fp:A->B->C) (FST q) (SND q)) pr)` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[LE_REFL];
      MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  ASM_REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; FST; SND] THEN MESON_TAC[]) in
let ane2_eqimp = TAUT `(p <=> q) <=> (p ==> q) /\ (q ==> p)` in
let ane2_r8fib = prove
 (`!(l:B ring) (h:complex->B) x (rho:(B->bool)->real)
   (gam:(B->bool)->complex->(B->bool)) (tv:(B->bool)->B) (c:complex).
      field_extension (complex_ring,l) h /\
      transcendental_over (complex_ring,l) h x /\
      finite_extension
       (subfield_generated l
         (x INSERT IMAGE h (ring_carrier complex_ring)),l) I /\
      curve_over (complex_ring,l) h /\
      (!v z. curve_place (complex_ring,l) h v
             ==> curve_place (complex_ring,l) h (gam v z)) /\
      (!v. curve_place (complex_ring,l) h v ==> tv v IN ring_carrier l) /\
      (!v. curve_place (complex_ring,l) h v ==> &0 < rho v) /\
      (!v. curve_place (complex_ring,l) h v ==> gam v (Cx(&0)) = v) /\
      (!v z. curve_place (complex_ring,l) h v /\ z IN ball(Cx(&0),rho v)
             ==> curve_ord l (gam v z) (ring_sub l (tv v) (h z)) = &1) /\
      (!v f z. curve_place (complex_ring,l) h v /\
               f IN ring_carrier l /\ ~(f = ring_0 l) /\
               z IN ball(Cx(&0),rho v)
               ==> has_meromorphic_order
                    (\u. curve_eval (complex_ring,l) h (gam v u) f) z
                    (curve_ord l (gam v z) f) /\
                   (&0 <= curve_ord l (gam v z) f
                    ==> (\u. curve_eval (complex_ring,l) h (gam v u) f)
                        analytic_on {z}))
      ==> ?ep (zt:(B->bool)->bool).
            &0 < ep /\ FINITE zt /\
            (!w. w IN zt ==> curve_place (complex_ring,l) h w) /\
            !a w'. norm(a - c) < ep /\ curve_place (complex_ring,l) h w' /\
                   x IN w' /\ curve_eval (complex_ring,l) h w' x = a
                   ==> ?w u. w IN zt /\ norm u < rho w / &2 /\ gam w u = w'`,
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (FIRST_X_ASSUM(LABEL_TAC "mer" o
  check (fun th -> length(fst(strip_forall(concl th))) = 3))) THEN
  (FIRST_X_ASSUM(LABEL_TAC "tvo" o
  check (fun th -> length(fst(strip_forall(concl th))) = 2 &&
                   can (find_term ((=) `tv:(B->bool)->B`)) (concl th)))) THEN
  (SUBGOAL_THEN `!a:complex. a IN ring_carrier complex_ring` ASSUME_TAC
  THENL [REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
  [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER) THEN
   NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN `!a:complex. ~((x:B) = (h:complex->B) a)` ASSUME_TAC THENL
  [GEN_TAC THEN MATCH_MP_TAC(ISPECL [`complex_ring`; `l:B ring`;
     `h:complex->B`] TRANSCENDENTAL_OVER_NE_IMAGE) THEN
   ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN `!a. (h:complex->B) a IN ring_carrier l` ASSUME_TAC THENL
  [MP_TAC(ISPECL [`h:complex->B`; `complex_ring`; `l:B ring`]
     FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
   ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
   SIMP_TAC[] THEN NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN
  `!a:complex. ring_sub l (x:B) ((h:complex->B) a) IN ring_carrier l /\
               ~(ring_sub l x (h a) = ring_0 l)` ASSUME_TAC THENL
  [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN `~((x:B) = ring_0 l)` ASSUME_TAC THENL
  [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`]
     RING_HOMOMORPHISM_0) THEN
   ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
   REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
   DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN NO_TAC;
   ALL_TAC]) THEN
  (MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `x:B`;
    `c:complex`] CURVE_ZEROS_SUM_ALGCLOSED) THEN
  ASM_REWRITE_TAC[ane2_cx_algclosed] THEN
  DISCH_THEN(X_CHOOSE_THEN `zt:(B->bool)->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2
      (fun th -> LABEL_TAC "ztm" (REWRITE_RULE[ane2_eqimp; FORALL_AND_THM] th))
      ASSUME_TAC)))) THEN
  (SUBGOAL_THEN
  `!w. w IN zt
       ==> curve_place (complex_ring,l) h w /\ (x:B) IN w /\
           curve_eval (complex_ring,l) h w x = c /\
           &0 < curve_ord l w (ring_sub l x (h c)) /\
           &0 < (rho:(B->bool)->real) w /\
           (gam:(B->bool)->complex->(B->bool)) w (Cx(&0)) = w`
  (LABEL_TAC "ztc") THENL
  [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
   USE_THEN "ztm" (MP_TAC o C MATCH_MP (ASSUME `(w:B->bool) IN zt`) o
     CONJUNCT1) THEN
   STRIP_TAC THEN ASM_SIMP_TAC[] THEN
   MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w:B->bool`;
     `x:B`; `c:complex`] CURVE_EVAL_EQ_CONST) THEN
   ASM_SIMP_TAC[CURVE_PLACE_DEGREE_COMPLEX] THEN NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN
  `!w:B->bool. w IN zt
       ==> ?d. &0 < d /\ !u:complex. norm u < d ==> (x:B) IN gam w u`
  MP_TAC THENL
  [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
   USE_THEN "ztc" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(w:B->bool) IN zt`))
   THEN
   MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `rho:(B->bool)->real`;
     `gam:(B->bool)->complex->(B->bool)`; `w:B->bool`; `x:B`; `(&1:real)`]
     ane2_r8reg) THEN
   ASM_REWRITE_TAC[REAL_LT_01] THEN MESON_TAC[] THEN NO_TAC;
   DISCH_THEN(X_CHOOSE_THEN `dr:(B->bool)->real` (LABEL_TAC "drp") o
     REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])]) THEN
  (SUBGOAL_THEN
  `!v w. v IN zt /\ w IN zt /\ ~(v = w)
         ==> ?d. &0 < d /\
                 !u u'. norm u < d /\ norm u' < d
                        ==> ~((gam:(B->bool)->complex->(B->bool)) v u =
                              gam w u')`
  MP_TAC THENL
  [MAP_EVERY X_GEN_TAC [`v:B->bool`; `w:B->bool`] THEN STRIP_TAC THEN
   USE_THEN "ztc" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(v:B->bool) IN zt`))
   THEN
   USE_THEN "ztc" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(w:B->bool) IN zt`))
   THEN
   MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `rho:(B->bool)->real`;
     `gam:(B->bool)->complex->(B->bool)`; `v:B->bool`; `w:B->bool`]
     ane2_r8sep) THEN
   ASM_REWRITE_TAC[] THEN MESON_TAC[] THEN NO_TAC;
   DISCH_THEN(X_CHOOSE_THEN `ds:(B->bool)->(B->bool)->real` (LABEL_TAC "dsp") o
     REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])]) THEN
  (MP_TAC(ISPECL [`(zt:(B->bool)->bool) CROSS zt`;
    `\q:(B->bool)#(B->bool).
       min (min (rho(FST q) / &2) (dr(FST q)))
           (if FST q = SND q then &1 else ds (FST q) (SND q))`] ane2_r8min)
  THEN ANTS_TAC THENL
  [CONJ_TAC THENL [ASM_SIMP_TAC[FINITE_CROSS]; ALL_TAC] THEN
   REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; FST; SND] THEN
   MAP_EVERY X_GEN_TAC [`v:B->bool`; `w:B->bool`] THEN STRIP_TAC THEN
   USE_THEN "ztc" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(v:B->bool) IN zt`))
   THEN
   USE_THEN "drp" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(v:B->bool) IN zt`))
   THEN
   REWRITE_TAC[REAL_LT_MIN; REAL_HALF] THEN ASM_REWRITE_TAC[] THEN
   COND_CASES_TAC THEN REWRITE_TAC[REAL_LT_01] THEN
   USE_THEN "dsp" (MP_TAC o SPECL [`v:B->bool`; `w:B->bool`]) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]] THEN NO_TAC;
   DISCH_THEN(X_CHOOSE_THEN `dl:real` STRIP_ASSUME_TAC)]) THEN
  (SUBGOAL_THEN
  `(!w:B->bool. w IN zt ==> dl <= rho w / &2 /\ dl <= dr w) /\
   (!(v:B->bool) (w:B->bool). v IN zt /\ w IN zt /\ ~(v = w)
                              ==> dl <= ds v w)`
  (CONJUNCTS_THEN2 (LABEL_TAC "dl1") (LABEL_TAC "dl2")) THENL
  [CONJ_TAC THENL
    [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
     FIRST_X_ASSUM(MP_TAC o SPEC `(w:B->bool,w:B->bool)`) THEN
     ASM_REWRITE_TAC[IN_CROSS; FST; SND; REAL_LE_MIN] THEN SIMP_TAC[];
     MAP_EVERY X_GEN_TAC [`v:B->bool`; `w:B->bool`] THEN STRIP_TAC THEN
     FIRST_X_ASSUM(MP_TAC o SPEC `(v:B->bool,w:B->bool)`) THEN
     ASM_REWRITE_TAC[IN_CROSS; FST; SND; REAL_LE_MIN] THEN SIMP_TAC[]] THEN
   NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN
  `!w. w IN zt
       ==> ?e. &0 < e /\
               !b. ~(b = Cx(&0)) /\ norm b < e
                   ==> ?U. FINITE U /\
                           num_of_int(curve_ord l w
                             (ring_sub l (x:B) (h(c:complex)))) <= CARD U /\
                           !u. u IN U
                               ==> norm u < dl /\
                                   curve_eval (complex_ring,l) h
                                    ((gam:(B->bool)->complex->(B->bool)) w u)
                                    (ring_sub l x (h c)) = b`
  MP_TAC THENL
  [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
   USE_THEN "ztc" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(w:B->bool) IN zt`))
   THEN
   USE_THEN "mer" (MP_TAC o SPECL [`w:B->bool`;
     `ring_sub l (x:B) (h(c:complex))`; `Cx(&0)`]) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[CENTRE_IN_BALL] THEN NO_TAC; ALL_TAC] THEN
   SUBGOAL_THEN `(gam:(B->bool)->complex->(B->bool)) w (Cx(&0)) = w`
    (fun th -> REWRITE_TAC[th]) THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
   STRIP_TAC THEN
   SUBGOAL_THEN
    `&(num_of_int(curve_ord l w (ring_sub l (x:B) (h(c:complex))))) =
     curve_ord l w (ring_sub l x (h c))` ASSUME_TAC THENL
    [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_SIMP_TAC[INT_LT_IMP_LE];
     ALL_TAC] THEN
   MP_TAC(ISPECL [`\u. curve_eval (complex_ring,l) h
                        ((gam:(B->bool)->complex->(B->bool)) w u)
                        (ring_sub l (x:B) (h(c:complex)))`;
     `num_of_int(curve_ord l (w:B->bool) (ring_sub l (x:B) (h(c:complex))))`;
     `dl:real`] ane2_r8pre) THEN
   ANTS_TAC THENL
    [REPEAT CONJ_TAC THENL
      [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[INT_LT_IMP_LE];
       REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
       MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `w:B->bool`; `x:B`;
         `c:complex`] CURVE_EVAL_SUB_CONST) THEN
       ASM_REWRITE_TAC[COMPLEX_SUB_REFL] THEN SIMP_TAC[];
       ASM_REWRITE_TAC[];
       REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN ASM_REWRITE_TAC[] THEN
       UNDISCH_TAC `&0 < curve_ord l w (ring_sub l (x:B) (h(c:complex)))` THEN
       INT_ARITH_TAC;
       ASM_REWRITE_TAC[]];
     REWRITE_TAC[] THEN MESON_TAC[]] THEN NO_TAC;
   DISCH_THEN(X_CHOOSE_THEN `ee:(B->bool)->real` (LABEL_TAC "eep") o
     GEN_REWRITE_RULE I [SKOLEM_THM] o
     GEN_REWRITE_RULE ONCE_DEPTH_CONV [RIGHT_IMP_EXISTS_THM])]) THEN
  (MP_TAC(ISPECL [`zt:(B->bool)->bool`; `ee:(B->bool)->real`] ane2_r8min)
  THEN ANTS_TAC THENL
  [ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
   USE_THEN "eep" (MP_TAC o C MATCH_MP (ASSUME `(w:B->bool) IN zt`)) THEN
   SIMP_TAC[] THEN NO_TAC;
   DISCH_THEN(X_CHOOSE_THEN `eps:real` STRIP_ASSUME_TAC)]) THEN
  (MAP_EVERY EXISTS_TAC [`eps:real`; `zt:(B->bool)->bool`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
  [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
   USE_THEN "ztc" (MP_TAC o C MATCH_MP (ASSUME `(w:B->bool) IN zt`)) THEN
   SIMP_TAC[] THEN NO_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:complex`; `w':B->bool`] THEN STRIP_TAC) THEN
  (ASM_CASES_TAC `a:complex = c` THENL
  [FIRST_X_ASSUM SUBST_ALL_TAC THEN
   EXISTS_TAC `w':B->bool` THEN EXISTS_TAC `Cx(&0)` THEN
   REPEAT CONJ_TAC THENL
    [USE_THEN "ztm" (MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
     MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w':B->bool`;
       `x:B`; `c:complex`] CURVE_EVAL_EQ_CONST) THEN
     ASM_SIMP_TAC[CURVE_PLACE_DEGREE_COMPLEX];
     ASM_SIMP_TAC[COMPLEX_NORM_0; REAL_HALF];
     ASM_SIMP_TAC[]] THEN NO_TAC;
   ALL_TAC]) THEN
  (SUBGOAL_THEN
  `!w. w IN zt
       ==> ?U. FINITE U /\
               num_of_int(curve_ord l w
                 (ring_sub l (x:B) (h(c:complex)))) <= CARD U /\
               !u. u IN U
                   ==> norm u < dl /\
                       curve_eval (complex_ring,l) h
                        ((gam:(B->bool)->complex->(B->bool)) w u)
                        (ring_sub l x (h c)) = a - c`
  MP_TAC THENL
  [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
   USE_THEN "eep" (MP_TAC o C MATCH_MP (ASSUME `(w:B->bool) IN zt`)) THEN
   DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
   ASM_REWRITE_TAC[COMPLEX_SUB_0] THEN
   MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `eps:real` THEN
   ASM_SIMP_TAC[] THEN NO_TAC;
   DISCH_THEN(X_CHOOSE_THEN `uu:(B->bool)->complex->bool` (LABEL_TAC "uup") o
     REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])]) THEN
  (MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `x:B`;
    `a:complex`] CURVE_ZEROS_SUM_ALGCLOSED) THEN
  ASM_REWRITE_TAC[ane2_cx_algclosed] THEN
  DISCH_THEN(X_CHOOSE_THEN `sa:(B->bool)->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2
      (fun th -> LABEL_TAC "sam" (REWRITE_RULE[ane2_eqimp; FORALL_AND_THM] th))
      ASSUME_TAC)))) THEN
  (MP_TAC(ISPECL [`sa:(B->bool)->bool`; `zt:(B->bool)->bool`;
    `uu:(B->bool)->complex->bool`; `gam:(B->bool)->complex->(B->bool)`;
    `\w:B->bool. curve_ord l w (ring_sub l (x:B) (h(a:complex)))`;
    `\w:B->bool. curve_ord l w (ring_sub l (x:B) (h(c:complex)))`]
    ane2_r8count) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [REPEAT CONJ_TAC; ALL_TAC]) THENL
  [(ASM_REWRITE_TAC[] THEN NO_TAC);
   (ASM_REWRITE_TAC[] THEN NO_TAC);
   (X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  USE_THEN "uup" (MP_TAC o C MATCH_MP (ASSUME `(w:B->bool) IN zt`)) THEN
  SIMP_TAC[] THEN NO_TAC);
   (ASM_REWRITE_TAC[] THEN NO_TAC);
   (X_GEN_TAC `y:B->bool` THEN DISCH_TAC THEN
  USE_THEN "sam" (MP_TAC o C MATCH_MP (ASSUME `(y:B->bool) IN sa`) o CONJUNCT1)
  THEN STRIP_TAC THEN POP_ASSUM MP_TAC THEN INT_ARITH_TAC);
   (X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  USE_THEN "ztc" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(w:B->bool) IN zt`))
  THEN
  USE_THEN "uup" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(w:B->bool) IN zt`))
  THEN
  MP_TAC(ISPEC `curve_ord l w (ring_sub l (x:B) (h(c:complex)))`
    INT_OF_NUM_OF_INT) THEN
  ASM_SIMP_TAC[INT_LT_IMP_LE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_LE] THEN NO_TAC);
   (MAP_EVERY X_GEN_TAC [`w:B->bool`; `u:complex`] THEN STRIP_TAC THEN
  USE_THEN "ztc" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(w:B->bool) IN zt`))
  THEN
  USE_THEN "uup" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(w:B->bool) IN zt`))
  THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP
    (ASSUME `(u:complex) IN (uu:(B->bool)->complex->bool) w`))
  THEN
  SUBGOAL_THEN `(x:B) IN gam (w:B->bool) (u:complex)` ASSUME_TAC THENL
   [USE_THEN "drp" (MP_TAC o C MATCH_MP (ASSUME `(w:B->bool) IN zt`)) THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `dl:real` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "dl1" (MP_TAC o C MATCH_MP (ASSUME `(w:B->bool) IN zt`)) THEN
    SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_place (complex_ring,l) h
                 ((gam:(B->bool)->complex->(B->bool)) w u)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_eval (complex_ring,l) h
                 ((gam:(B->bool)->complex->(B->bool)) w u) (x:B) = a`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `h:complex->B`;
      `(gam:(B->bool)->complex->(B->bool)) w u`; `x:B`; `c:complex`]
      CURVE_EVAL_SUB_CONST) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN POP_ASSUM MP_TAC THEN
    CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  USE_THEN "sam" (MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
    `(gam:(B->bool)->complex->(B->bool)) w u`; `x:B`; `a:complex`]
    CURVE_EVAL_EQ_CONST) THEN
  ASM_SIMP_TAC[CURVE_PLACE_DEGREE_COMPLEX] THEN NO_TAC);
   (MAP_EVERY X_GEN_TAC [`w1:B->bool`; `u1:complex`; `w2:B->bool`;
    `u2:complex`] THEN STRIP_TAC THEN
  USE_THEN "uup" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(w1:B->bool) IN zt`))
  THEN
  USE_THEN "uup" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(w2:B->bool) IN zt`))
  THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP
    (ASSUME `(u2:complex) IN (uu:(B->bool)->complex->bool) w2`))
  THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP
    (ASSUME `(u1:complex) IN (uu:(B->bool)->complex->bool) w1`))
  THEN ASM_CASES_TAC `w1:B->bool = w2` THENL
  [ALL_TAC;
   SUBGOAL_THEN `norm(u1:complex) < ds (w1:B->bool) (w2:B->bool) /\
                 norm(u2:complex) < ds w1 w2` STRIP_ASSUME_TAC THENL
    [USE_THEN "dl2" (MP_TAC o SPECL [`w1:B->bool`; `w2:B->bool`]) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
     UNDISCH_TAC `norm(u1:complex) < dl` THEN
     UNDISCH_TAC `norm(u2:complex) < dl` THEN REAL_ARITH_TAC;
     ALL_TAC] THEN
   USE_THEN "dsp" (MP_TAC o SPECL [`w1:B->bool`; `w2:B->bool`]) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
   DISCH_THEN(MP_TAC o SPECL [`u1:complex`; `u2:complex`] o CONJUNCT2) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
   ASM_REWRITE_TAC[] THEN NO_TAC]) THEN
   (FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
  USE_THEN "ztc" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(w2:B->bool) IN zt`))
  THEN
  USE_THEN "dl1" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(w2:B->bool) IN zt`))
  THEN
  MATCH_MP_TAC(ISPECL [`l:B ring`; `h:complex->B`;
    `(gam:(B->bool)->complex->(B->bool)) w2`; `(tv:(B->bool)->B) w2`;
    `(rho:(B->bool)->real) w2`] ane2_r8inj) THEN
  REPEAT CONJ_TAC THENL
  [ASM_REWRITE_TAC[];
   ASM_REWRITE_TAC[];
   ASM_SIMP_TAC[];
   X_GEN_TAC `z:complex` THEN DISCH_TAC THEN CONJ_TAC THENL
    [ASM_SIMP_TAC[];
     USE_THEN "tvo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
   REWRITE_TAC[IN_BALL; dist; COMPLEX_SUB_LZERO; NORM_NEG] THEN
   UNDISCH_TAC `norm(u1:complex) < dl` THEN
   UNDISCH_TAC `dl <= rho(w2:B->bool) / &2` THEN
   UNDISCH_TAC `&0 < (rho:(B->bool)->real) w2` THEN REAL_ARITH_TAC;
   REWRITE_TAC[IN_BALL; dist; COMPLEX_SUB_LZERO; NORM_NEG] THEN
   UNDISCH_TAC `norm(u2:complex) < dl` THEN
   UNDISCH_TAC `dl <= rho(w2:B->bool) / &2` THEN
   UNDISCH_TAC `&0 < (rho:(B->bool)->real) w2` THEN REAL_ARITH_TAC;
   ASM_REWRITE_TAC[]] THEN NO_TAC);
   (DISCH_THEN(MP_TAC o SPEC `w':B->bool`) THEN ANTS_TAC THENL
  [USE_THEN "sam" (MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
   MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w':B->bool`;
     `x:B`; `a:complex`] CURVE_EVAL_EQ_CONST) THEN
   ASM_SIMP_TAC[CURVE_PLACE_DEGREE_COMPLEX] THEN NO_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B->bool` (X_CHOOSE_THEN `u:complex`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `w:B->bool` THEN EXISTS_TAC `u:complex` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `dl:real` THEN CONJ_TAC THENL
  [USE_THEN "uup" (MP_TAC o C MATCH_MP (ASSUME `(w:B->bool) IN zt`)) THEN
   DISCH_THEN(MP_TAC o C MATCH_MP
     (ASSUME `(u:complex) IN (uu:(B->bool)->complex->bool) w`) o
     CONJUNCT2 o CONJUNCT2) THEN SIMP_TAC[];
   USE_THEN "dl1" (MP_TAC o C MATCH_MP (ASSUME `(w:B->bool) IN zt`)) THEN
   SIMP_TAC[]] THEN NO_TAC)]) in
prove
 (`!(l:B ring) (h:complex->B) x (rho:(B->bool)->real)
   (gam:(B->bool)->complex->(B->bool)) (tv:(B->bool)->B).
      field_extension (complex_ring,l) h /\
      transcendental_over (complex_ring,l) h x /\
      finite_extension
       (subfield_generated l
         (x INSERT IMAGE h (ring_carrier complex_ring)),l) I /\
      curve_over (complex_ring,l) h /\
      (!v z. curve_place (complex_ring,l) h v
             ==> curve_place (complex_ring,l) h (gam v z)) /\
      (!v. curve_place (complex_ring,l) h v ==> tv v IN ring_carrier l) /\
      (!v. curve_place (complex_ring,l) h v ==> &0 < rho v) /\
      (!v. curve_place (complex_ring,l) h v ==> gam v (Cx(&0)) = v) /\
      (!v z. curve_place (complex_ring,l) h v /\ z IN ball(Cx(&0),rho v)
             ==> curve_ord l (gam v z) (ring_sub l (tv v) (h z)) = &1) /\
      (!v f z. curve_place (complex_ring,l) h v /\
               f IN ring_carrier l /\ ~(f = ring_0 l) /\
               z IN ball(Cx(&0),rho v)
               ==> has_meromorphic_order
                    (\u. curve_eval (complex_ring,l) h (gam v u) f) z
                    (curve_ord l (gam v z) f) /\
                   (&0 <= curve_ord l (gam v z) f
                    ==> (\u. curve_eval (complex_ring,l) h (gam v u) f)
                        analytic_on {z}))
      ==> ?vs (r:(B->bool)->real).
            FINITE vs /\
            (!v. v IN vs ==> curve_place (complex_ring,l) h v) /\
            (!v. v IN vs ==> &0 <= r v /\ r v < rho v) /\
            !w. curve_place (complex_ring,l) h w
                ==> ?v z. v IN vs /\ norm z <= r v /\ gam v z = w`,
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (SUBGOAL_THEN `!a:complex. a IN ring_carrier complex_ring` ASSUME_TAC
  THENL [REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN `(x:B) IN ring_carrier l /\ field (l:B ring)`
  STRIP_ASSUME_TAC THENL
  [CONJ_TAC THENL
    [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER);
     UNDISCH_TAC `field_extension (complex_ring,l) (h:complex->B)` THEN
     SIMP_TAC[field_extension]] THEN NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN `!a:complex. ~((x:B) = (h:complex->B) a)` ASSUME_TAC THENL
  [GEN_TAC THEN MATCH_MP_TAC(ISPECL [`complex_ring`; `l:B ring`;
     `h:complex->B`] TRANSCENDENTAL_OVER_NE_IMAGE) THEN
   ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN
  `(h:complex->B)(Cx(&0)) = ring_0 l /\ ~((x:B) = ring_0 l) /\
   ring_sub l x (h(Cx(&0))) = x`
  (CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC) THENL
  [SUBGOAL_THEN `(h:complex->B)(Cx(&0)) = ring_0 l` ASSUME_TAC THENL
    [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`]
       RING_HOMOMORPHISM_0) THEN
     ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM; COMPLEX_RING_CLAUSES];
     ALL_TAC] THEN
   ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
    [UNDISCH_TAC `!a:complex. ~((x:B) = (h:complex->B) a)` THEN
     DISCH_THEN(MP_TAC o SPEC `Cx(&0)`) THEN ASM_REWRITE_TAC[];
     ASM_SIMP_TAC[RING_SUB_RZERO]] THEN NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN
  `transcendental_over (complex_ring,l) h (ring_inv l (x:B)) /\
   finite_extension
    (subfield_generated l
      (ring_inv l x INSERT IMAGE h (ring_carrier complex_ring)),l) I`
  STRIP_ASSUME_TAC THENL
  [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `x:B`;
     `Cx(&0)`] TRANSCENDENTAL_OVER_INV_SUB_IMAGE) THEN
   MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `x:B`;
     `Cx(&0)`] SUBFIELD_GENERATED_INV_SUB_IMAGE) THEN
   ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
   DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN NO_TAC;
   ALL_TAC]) THEN
  (MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`;
    `rho:(B->bool)->real`; `gam:(B->bool)->complex->(B->bool)`;
    `tv:(B->bool)->B`] ane2_r8fib) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `fe:complex->real`
    (X_CHOOSE_THEN `ft:complex->(B->bool)->bool` (LABEL_TAC "fx")) o
    REWRITE_RULE[SKOLEM_THM])) THEN
  (MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `ring_inv l (x:B)`;
    `rho:(B->bool)->real`; `gam:(B->bool)->complex->(B->bool)`;
    `tv:(B->bool)->B`; `Cx(&0)`] ane2_r8fib) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ei:real` (X_CHOOSE_THEN `ti:(B->bool)->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fy"))))))) THEN
  (SUBGOAL_THEN
  `?cs. FINITE cs /\
        !z. norm z <= inv ei + &1
            ==> ?c. c IN cs /\ norm(z - c) < (fe:complex->real) c`
  (X_CHOOSE_THEN `cs:complex->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "hb"))) THENL
  [MP_TAC(ISPEC `cball(Cx(&0),inv ei + &1)` COMPACT_IMP_HEINE_BOREL) THEN
   REWRITE_TAC[COMPACT_CBALL] THEN
   DISCH_THEN(MP_TAC o SPEC
     `IMAGE (\c. ball(c,(fe:complex->real) c)) (:complex)`) THEN
   REWRITE_TAC[FORALL_IN_IMAGE; OPEN_BALL] THEN ANTS_TAC THENL
    [REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE; IN_UNIV] THEN
     X_GEN_TAC `z:complex` THEN DISCH_TAC THEN EXISTS_TAC `z:complex` THEN
     REWRITE_TAC[CENTRE_IN_BALL] THEN
     USE_THEN "fx" (MP_TAC o SPEC `z:complex`) THEN SIMP_TAC[];
     ALL_TAC] THEN
   DISCH_THEN(X_CHOOSE_THEN `fs:(complex->bool)->bool` STRIP_ASSUME_TAC) THEN
   MP_TAC(ISPECL [`\c. ball(c,(fe:complex->real) c)`; `(:complex)`;
     `fs:(complex->bool)->bool`] FINITE_SUBSET_IMAGE) THEN
   ASM_REWRITE_TAC[] THEN
   DISCH_THEN(X_CHOOSE_THEN `cs:complex->bool` STRIP_ASSUME_TAC) THEN
   EXISTS_TAC `cs:complex->bool` THEN ASM_REWRITE_TAC[] THEN
   X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
   UNDISCH_TAC `cball(Cx(&0),inv ei + &1) SUBSET UNIONS fs` THEN
   ASM_REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE; IN_CBALL; IN_BALL] THEN
   DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
   ASM_REWRITE_TAC[dist; COMPLEX_SUB_LZERO; NORM_NEG] THEN
   MESON_TAC[NORM_SUB] THEN NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN
  `!v. v IN ti UNION UNIONS (IMAGE (ft:complex->(B->bool)->bool) cs)
       ==> curve_place (complex_ring,l) h v`
  (LABEL_TAC "vsp") THENL
  [REWRITE_TAC[IN_UNION; IN_UNIONS; EXISTS_IN_IMAGE] THEN
   X_GEN_TAC `v:B->bool` THEN
   DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `c:complex` STRIP_ASSUME_TAC)) THENL
    [ASM_SIMP_TAC[];
     USE_THEN "fx" (MP_TAC o SPEC `c:complex`) THEN ASM_SIMP_TAC[]] THEN
   NO_TAC; ALL_TAC]) THEN
  (MAP_EVERY EXISTS_TAC
   [`ti UNION UNIONS (IMAGE (ft:complex->(B->bool)->bool) cs)`;
    `\w:B->bool. (rho:(B->bool)->real) w / &2`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC) THENL
  [(ASM_SIMP_TAC[FINITE_UNION; FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE]
  THEN NO_TAC);
   (USE_THEN "vsp" ACCEPT_TAC);
   (X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
  USE_THEN "vsp" (ASSUME_TAC o C MATCH_MP (ASSUME
    `(v:B->bool) IN ti UNION UNIONS (IMAGE (ft:complex->(B->bool)->bool) cs)`))
  THEN
  SUBGOAL_THEN `&0 < (rho:(B->bool)->real) v` MP_TAC THENL
   [ASM_SIMP_TAC[]; REAL_ARITH_TAC] THEN NO_TAC);
   (X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN ASM_CASES_TAC `(x:B) IN w`) THENL
   [(ASM_CASES_TAC
  `norm(curve_eval (complex_ring,l) h w (x:B)) <= inv ei + &1`) THENL
    [(USE_THEN "hb" (MP_TAC o SPEC `curve_eval (complex_ring,l) h w (x:B)`)
  THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:complex` STRIP_ASSUME_TAC) THEN
  USE_THEN "fx" (MP_TAC o SPEC `c:complex`) THEN
  DISCH_THEN(MP_TAC o SPECL [`curve_eval (complex_ring,l) h w (x:B)`;
    `w:B->bool`] o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:B->bool` (X_CHOOSE_THEN `u:complex`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`v:B->bool`; `u:complex`] THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  REWRITE_TAC[IN_UNION; IN_UNIONS; EXISTS_IN_IMAGE] THEN DISJ2_TAC THEN
  EXISTS_TAC `c:complex` THEN ASM_REWRITE_TAC[] THEN NO_TAC);
     (SUBGOAL_THEN `&0 <= curve_ord l w (x:B)` ASSUME_TAC THENL
  [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w:B->bool`;
     `x:B`] CURVE_PLACE_MEM_ORD) THEN ASM_SIMP_TAC[] THEN NO_TAC; ALL_TAC]) THEN
     (SUBGOAL_THEN `~(&1 <= curve_ord l w (x:B))` ASSUME_TAC THENL
  [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w:B->bool`;
     `x:B`] CURVE_EVAL_EQ_0) THEN
   ASM_SIMP_TAC[CURVE_PLACE_DEGREE_COMPLEX; COMPLEX_RING_CLAUSES] THEN
   DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
   UNDISCH_TAC `~(norm(curve_eval (complex_ring,l) h w (x:B)) <= inv ei + &1)`
   THEN ASM_REWRITE_TAC[COMPLEX_NORM_0] THEN
   MP_TAC(ISPEC `ei:real` REAL_LT_INV) THEN ASM_REWRITE_TAC[] THEN
   REAL_ARITH_TAC; ALL_TAC]) THEN
     (SUBGOAL_THEN `curve_ord l w (x:B) = &0` ASSUME_TAC THENL
  [UNDISCH_TAC `&0 <= curve_ord l w (x:B)` THEN
   UNDISCH_TAC `~(&1 <= curve_ord l w (x:B))` THEN INT_ARITH_TAC; ALL_TAC]) THEN
     (SUBGOAL_THEN
  `ring_inv l (x:B) IN w /\
   curve_eval (complex_ring,l) h w (ring_inv l x) =
   inv(curve_eval (complex_ring,l) h w x)` STRIP_ASSUME_TAC THENL
  [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w:B->bool`;
     `x:B`] CURVE_EVAL_INV) THEN
   MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w:B->bool`;
     `ring_inv l (x:B)`] CURVE_PLACE_MEM_ORD) THEN
   MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w:B->bool`;
     `x:B`] CURVE_ORD_INV) THEN
   ASM_SIMP_TAC[CURVE_PLACE_DEGREE_COMPLEX; RING_INV; FIELD_INV_EQ_0;
     COMPLEX_RING_INV;
                INT_NEG_0; INT_LE_REFL] THEN NO_TAC; ALL_TAC]) THEN
     (SUBGOAL_THEN
  `norm(inv(curve_eval (complex_ring,l) h w (x:B)) - Cx(&0)) < ei`
  ASSUME_TAC THENL
  [REWRITE_TAC[COMPLEX_SUB_RZERO; COMPLEX_NORM_INV] THEN
   GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_INV] THEN
   MATCH_MP_TAC REAL_LT_INV2 THEN ASM_SIMP_TAC[REAL_LT_INV] THEN
   UNDISCH_TAC `~(norm(curve_eval (complex_ring,l) h w (x:B)) <= inv ei + &1)`
   THEN REAL_ARITH_TAC; ALL_TAC]) THEN
     (USE_THEN "fy" (MP_TAC o SPECL
    [`inv(curve_eval (complex_ring,l) h w (x:B))`; `w:B->bool`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:B->bool` (X_CHOOSE_THEN `u:complex`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`v:B->bool`; `u:complex`] THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; IN_UNION] THEN NO_TAC)];
    (SUBGOAL_THEN `curve_ord l w (x:B) < &0` ASSUME_TAC THENL
  [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w:B->bool`;
     `x:B`] CURVE_PLACE_MEM_ORD) THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
   ALL_TAC]) THEN
    (SUBGOAL_THEN `&0 < curve_ord l w (ring_inv l (x:B))` ASSUME_TAC THENL
  [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w:B->bool`;
     `x:B`] CURVE_ORD_INV) THEN ASM_REWRITE_TAC[] THEN
   DISCH_THEN SUBST1_TAC THEN UNDISCH_TAC `curve_ord l w (x:B) < &0` THEN
   INT_ARITH_TAC; ALL_TAC]) THEN
    (SUBGOAL_THEN
  `ring_inv l (x:B) IN ring_carrier l /\ ~(ring_inv l x = ring_0 l)`
  STRIP_ASSUME_TAC THENL
  [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN NO_TAC; ALL_TAC]) THEN
    (SUBGOAL_THEN `ring_inv l (x:B) IN w` ASSUME_TAC THENL
  [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w:B->bool`;
     `ring_inv l (x:B)`] CURVE_PLACE_MEM_ORD) THEN
   ASM_SIMP_TAC[INT_LT_IMP_LE] THEN NO_TAC; ALL_TAC]) THEN
    (SUBGOAL_THEN
  `curve_eval (complex_ring,l) h w (ring_inv l (x:B)) = Cx(&0)` ASSUME_TAC
  THENL
  [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w:B->bool`;
     `ring_inv l (x:B)`] CURVE_EVAL_EQ_0) THEN
   ASM_SIMP_TAC[CURVE_PLACE_DEGREE_COMPLEX; COMPLEX_RING_CLAUSES] THEN
   DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
   UNDISCH_TAC `&0 < curve_ord l w (ring_inv l (x:B))` THEN INT_ARITH_TAC;
   ALL_TAC]) THEN
    (USE_THEN "fy" (MP_TAC o SPECL [`Cx(&0)`; `w:B->bool`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_NORM_0]; ALL_TAC]
  THEN
  DISCH_THEN(X_CHOOSE_THEN `v:B->bool` (X_CHOOSE_THEN `u:complex`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`v:B->bool`; `u:complex`] THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; IN_UNION] THEN NO_TAC)]]);;

let CURVE_COMPLEX_CHARTS_CONNECTED =
let ane2_cx_algclosed = prove
 (`algebraically_closed_field complex_ring`,
  REWRITE_TAC[algebraically_closed_field; FIELD_COMPLEX_RING] THEN
  X_GEN_TAC `p:(1->num)->complex` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[POLY_EVAL_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  MATCH_MP_TAC FTA THEN DISJ2_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `poly_deg complex_ring (p:(1->num)->complex)`) THEN
  ASM_SIMP_TAC[IN_NUMSEG; LE_REFL; LE_1] THEN
  MP_TAC(ISPECL [`complex_ring`; `p:(1->num)->complex`] POLY_TOP_EQ_0) THEN
  ASM_REWRITE_TAC[RING_POLYNOMIAL; COMPLEX_RING_CLAUSES] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[POLY_DEG_0]) in
let ane2_r18tp = prove
 (`!(l:B ring) (h:complex->B) tp src cmap cinv v.
      curve_complex_charts l h (tp,src,cmap,cinv)
      ==> (v IN topspace tp <=> curve_place (complex_ring,l) h v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_complex_charts] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]) in
let ane2_r6ra = prove
 (`!(l:B ring) (h:complex->B) tp src cmap cinv v f.
      field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
      curve_complex_charts l h (tp,src,cmap,cinv) /\
      curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
      curve_place (complex_ring,l) h v /\ f IN v
      ==> (\z. curve_eval (complex_ring,l) h (cinv v z) f) analytic_on
          {cmap v v}`,
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (SUBGOAL_THEN
   `!w. curve_place (complex_ring,l) (h:complex->B) w
        ==> curve_place_degree (complex_ring,l) h w = 1`
  ASSUME_TAC THENL [ASM_MESON_TAC[CURVE_PLACE_DEGREE_COMPLEX]; ALL_TAC]) THEN
  (FIRST_ASSUM(STRIP_ASSUME_TAC o
  GEN_REWRITE_RULE I [curve_complex_charts])) THEN
  (MP_TAC(ISPECL [`tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `v:B->bool`]
         COMPLEX_CHARTED_SPACE_CHART) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC) THEN
  (SUBGOAL_THEN
   `!z. z IN IMAGE ((cmap:(B->bool)->(B->bool)->complex) v) (src v)
        ==> curve_place (complex_ring,l) (h:complex->B) (cinv v z)`
  ASSUME_TAC THENL
  [REPEAT STRIP_TAC THEN
   SUBGOAL_THEN `(cinv:(B->bool)->complex->(B->bool)) v z IN topspace tp`
   MP_TAC THENL
   [ASM_SMT_TAC[OPEN_IN_SUBSET; SUBSET]; ASM_REWRITE_TAC[IN_ELIM_THM]];
   ALL_TAC]) THEN
  (SUBGOAL_THEN
   `?e. &0 < e /\
        ball((cmap:(B->bool)->(B->bool)->complex) v v,e) SUBSET
        IMAGE (cmap v) (src v)`
  STRIP_ASSUME_TAC THENL
  [ASM_SMT_TAC[OPEN_CONTAINS_BALL; FUN_IN_IMAGE]; ALL_TAC]) THEN
  (ABBREV_TAC `c0 = curve_eval (complex_ring,l) (h:complex->B) v f`) THEN
  (SUBGOAL_THEN `(cinv:(B->bool)->complex->(B->bool)) v (cmap v v) = v`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC]) THEN
  (MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v:B->bool`]
         CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
  (SUBGOAL_THEN `(h:complex->B) c0 IN v` ASSUME_TAC THENL
  [ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]; ALL_TAC]) THEN
  (SUBGOAL_THEN
   `(f:B) IN ring_carrier l /\ (h:complex->B) c0 IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
  [CONJ_TAC THEN
   MATCH_MP_TAC(SET_RULE `!s t (x:B). s SUBSET t /\ x IN s ==> x IN t`) THEN
   EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[];
   ALL_TAC]) THEN
  (ASM_CASES_TAC `f = (h:complex->B) c0`) THENL
  [(MATCH_MP_TAC ANALYTIC_AT_TRANSFORM THEN
  MAP_EVERY EXISTS_TAC [`\z:complex. (c0:complex)`; `e:real`] THEN
  ASM_REWRITE_TAC[ANALYTIC_ON_CONST] THEN
  X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `w IN IMAGE ((cmap:(B->bool)->(B->bool)->complex) v) (src v)`
  ASSUME_TAC THENL
  [MATCH_MP_TAC(SET_RULE
     `!s t (x:complex). s SUBSET t /\ x IN s ==> x IN t`) THEN
   EXISTS_TAC `ball((cmap:(B->bool)->(B->bool)->complex) v v,e)` THEN
   ASM_REWRITE_TAC[IN_BALL] THEN ASM_SMT_TAC[DIST_SYM];
   ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CURVE_EVAL_CONST THEN
  ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]);
   (SUBGOAL_THEN
   `ring_sub l f ((h:complex->B) c0) IN ring_carrier l /\
    ~(ring_sub l f (h c0) = ring_0 l) /\ ring_sub l f (h c0) IN v`
  STRIP_ASSUME_TAC THENL
  [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0; IN_SUBRING_SUB]; ALL_TAC]) THEN
   (SUBGOAL_THEN `&0 < curve_ord l v (ring_sub l f ((h:complex->B) c0))`
  ASSUME_TAC THENL
  [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v:B->bool`;
                  `f:B`; `c0:complex`] CURVE_EVAL_EQ_CONST) THEN
   ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
   ALL_TAC]) THEN
   (FIRST_ASSUM(MP_TAC o
  SPECL [`ring_sub l f ((h:complex->B) c0)`; `v:B->bool`] o
    GEN_REWRITE_RULE I [curve_charts_meromorphic]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_MEROMORPHIC_ORDER_POS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ga:complex->complex` STRIP_ASSUME_TAC)) THEN
   (FIRST_ASSUM(MP_TAC o
    SPECL [`ring_inv l (ring_sub l f ((h:complex->B) c0))`; `v:B->bool`] o
    GEN_REWRITE_RULE I [curve_charts_meromorphic]) THEN
  ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_MEROMORPHIC_ORDER_EVENTUALLY_NONZERO) THEN
  DISCH_TAC) THEN
   (SUBGOAL_THEN
   `!z. z IN IMAGE ((cmap:(B->bool)->(B->bool)->complex) v) (src v) /\
        ~(curve_eval (complex_ring,l) (h:complex->B) (cinv v z)
            (ring_inv l (ring_sub l f (h c0))) = Cx(&0))
        ==> curve_eval (complex_ring,l) h (cinv v z) f =
            curve_eval (complex_ring,l) h (cinv v z) (ring_sub l f (h c0)) +
            c0`
  ASSUME_TAC THENL
  [X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
   SUBGOAL_THEN
    `curve_place (complex_ring,l) (h:complex->B)
       ((cinv:(B->bool)->complex->(B->bool)) v z) /\
     curve_place_degree (complex_ring,l) h (cinv v z) = 1`
   STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
   SUBGOAL_THEN
    `ring_sub l f ((h:complex->B) c0) IN
     (cinv:(B->bool)->complex->(B->bool)) v z`
   ASSUME_TAC THENL
   [REFUTE_THEN ASSUME_TAC THEN
    SUBGOAL_THEN
     `&0 < curve_ord l ((cinv:(B->bool)->complex->(B->bool)) v z)
             (ring_inv l (ring_sub l f ((h:complex->B) c0)))`
    ASSUME_TAC THENL
    [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
                    `(cinv:(B->bool)->complex->(B->bool)) v z`;
                    `ring_sub l f ((h:complex->B) c0)`]
                   CURVE_PLACE_MEM_ORD) THEN
     MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
                    `(cinv:(B->bool)->complex->(B->bool)) v z`;
                    `ring_sub l f ((h:complex->B) c0)`] CURVE_ORD_INV) THEN
     ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
     ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv l (ring_sub l f ((h:complex->B) c0)) IN
      (cinv:(B->bool)->complex->(B->bool)) v z`
    ASSUME_TAC THENL
    [MATCH_MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`]
                    CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
     ASM_SIMP_TAC[RING_INV; INT_LT_IMP_LE];
     ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
                   `(cinv:(B->bool)->complex->(B->bool)) v z`;
                   `ring_inv l (ring_sub l f ((h:complex->B) c0))`]
           CURVE_EVAL_EQ_0) THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; COMPLEX_RING_CLAUSES;
                 INT_ARITH `!x:int. &1 <= x <=> &0 < x`];
    ALL_TAC] THEN
   SUBGOAL_THEN
    `(h:complex->B) c0 IN (cinv:(B->bool)->complex->(B->bool)) v z`
   ASSUME_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
                   `(cinv:(B->bool)->complex->(B->bool)) v z`]
           CURVE_PLACE_IMP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
   SUBGOAL_THEN
    `(f:B) = ring_add l (ring_sub l f (h c0)) ((h:complex->B) c0)`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
   [ASM_SIMP_TAC[RING_RULE `ring_add (r:B ring) (ring_sub r x y) y = x`];
    ALL_TAC] THEN
   MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
                  `(cinv:(B->bool)->complex->(B->bool)) v z`;
                  `ring_sub l f ((h:complex->B) c0)`; `(h:complex->B) c0`]
          CURVE_EVAL_ADD) THEN
   ASM_SIMP_TAC[COMPLEX_RING_CLAUSES] THEN
   DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
   AP_TERM_TAC THEN MATCH_MP_TAC CURVE_EVAL_CONST THEN
   ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
   ALL_TAC]) THEN
   (SUBGOAL_THEN
   `eventually
     (\z. z IN IMAGE ((cmap:(B->bool)->(B->bool)->complex) v) (src v))
     (at (cmap v v))`
  ASSUME_TAC THENL
  [MATCH_MP_TAC EVENTUALLY_AT_OF_BALL THEN EXISTS_TAC `e:real` THEN
   ASM_REWRITE_TAC[GSYM SUBSET];
   ALL_TAC]) THEN
   (SUBGOAL_THEN
   `eventually
     (\z. curve_eval (complex_ring,l) (h:complex->B)
            ((cinv:(B->bool)->complex->(B->bool)) v z) f = ga z + c0)
     (at ((cmap:(B->bool)->(B->bool)->complex) v v))`
  MP_TAC THENL
  [REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
     can (term_match [] `eventually (p:complex->bool) (net:complex net)`)
         (concl th)))) THEN
   REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
   MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
   REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
   ASM_SIMP_TAC[];
   ALL_TAC]) THEN
   (REWRITE_TAC[EVENTUALLY_AT] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC ANALYTIC_AT_TRANSFORM THEN
  MAP_EVERY EXISTS_TAC
   [`\z:complex. (ga:complex->complex) z + c0`; `d:real`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
  [MATCH_MP_TAC ANALYTIC_ON_ADD THEN
   ASM_REWRITE_TAC[ANALYTIC_ON_CONST; ETA_AX];
   ALL_TAC] THEN
  X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
  ASM_CASES_TAC `w = (cmap:(B->bool)->(B->bool)->complex) v v` THENL
  [ASM_REWRITE_TAC[COMPLEX_ADD_LID]; ASM_SMT_TAC[DIST_POS_LT]])]) in
let ane2_r6ev = prove
 (`!(l:B ring) (h:complex->B) tp src cmap cinv v u e.
      field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
      curve_complex_charts l h (tp,src,cmap,cinv) /\
      curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
      curve_place (complex_ring,l) h v /\ u IN v /\ &0 < e
      ==> ?ov. open_in tp ov /\ v IN ov /\
               !y. y IN ov
                   ==> curve_place (complex_ring,l) h y /\ u IN y /\
                       dist(curve_eval (complex_ring,l) h y u,
                            curve_eval (complex_ring,l) h v u) < e`,
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (SUBGOAL_THEN
   `!p. curve_place (complex_ring,l) (h:complex->B) p
        ==> curve_place_degree (complex_ring,l) h p = 1`
  ASSUME_TAC THENL
  [ASM_MESON_TAC[CURVE_PLACE_DEGREE_COMPLEX] THEN NO_TAC; ALL_TAC]) THEN
  (FIRST_ASSUM(STRIP_ASSUME_TAC o
         GEN_REWRITE_RULE I [curve_complex_charts]) THEN
  SUBGOAL_THEN `(v:B->bool) IN topspace tp` ASSUME_TAC THENL
  [ASM_REWRITE_TAC[IN_ELIM_THM] THEN NO_TAC; ALL_TAC]) THEN
  (MP_TAC(ISPECL [`tp:(B->bool)topology`;
                 `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `v:B->bool`]
         COMPLEX_CHARTED_SPACE_CHART) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
  (SUBGOAL_THEN
   `continuous_map (subtopology tp ((src:(B->bool)->(B->bool)->bool) v),
                    euclidean)
                   ((cmap:(B->bool)->(B->bool)->complex) v)`
  ASSUME_TAC THENL
  [FIRST_ASSUM(MP_TAC o SPEC `v:B->bool` o
     GEN_REWRITE_RULE I [complex_charted_space]) THEN
   ASM_REWRITE_TAC[IN_ELIM_THM] THEN
   REWRITE_TAC[partial_homeomorphism; homeomorphic_maps;
               CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
   MESON_TAC[] THEN NO_TAC; ALL_TAC]) THEN
  (MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
                 `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `v:B->bool`; `u:B`]
         ane2_r6ra) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\z. curve_eval (complex_ring,l) (h:complex->B)
           ((cinv:(B->bool)->complex->(B->bool)) v z) u) continuous
    at ((cmap:(B->bool)->(B->bool)->complex) v v)`
  MP_TAC THENL
  [MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
   MATCH_MP_TAC ANALYTIC_ON_IMP_DIFFERENTIABLE_AT THEN
   EXISTS_TAC `{(cmap:(B->bool)->(B->bool)->complex) v v}` THEN
   ASM_REWRITE_TAC[IN_SING] THEN NO_TAC; ALL_TAC]) THEN
  (REWRITE_TAC[continuous_at] THEN DISCH_THEN(MP_TAC o SPEC `e:real`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d1f")))) THEN
  (SUBGOAL_THEN `(u:B) IN ring_carrier l` ASSUME_TAC THENL
  [ASM_SMT_TAC[CURVE_PLACE_IMP; SUBSET] THEN NO_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
                 `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `v:B->bool`; `u:B`]
         CURVE_COMPLEX_CHARTS_EVENTUALLY_MEM) THEN
  ASM_REWRITE_TAC[EVENTUALLY_AT] THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d2f")))) THEN
  (EXISTS_TAC
   `{y | y IN topspace (subtopology tp ((src:(B->bool)->(B->bool)->bool) v)) /\
         (cmap:(B->bool)->(B->bool)->complex) v y IN
         ball(cmap v v,min d1 d2)}`) THEN
  (CONJ_TAC THENL
  [MATCH_MP_TAC OPEN_IN_TRANS_FULL THEN
   EXISTS_TAC `(src:(B->bool)->(B->bool)->bool) v` THEN
   ASM_REWRITE_TAC[] THEN
   MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
   EXISTS_TAC `euclidean:complex topology` THEN
   REWRITE_TAC[ETA_AX] THEN
   ASM_REWRITE_TAC[GSYM OPEN_IN; OPEN_BALL] THEN NO_TAC; ALL_TAC]) THEN
  (CONJ_TAC THENL
  [REWRITE_TAC[IN_ELIM_THM; TOPSPACE_SUBTOPOLOGY; IN_INTER; CENTRE_IN_BALL] THEN
   ASM_REWRITE_TAC[IN_ELIM_THM; REAL_LT_MIN] THEN NO_TAC; ALL_TAC]) THEN
  (X_GEN_TAC `y:B->bool` THEN
  REWRITE_TAC[IN_ELIM_THM; TOPSPACE_SUBTOPOLOGY; IN_INTER; IN_BALL;
              REAL_LT_MIN] THEN
  STRIP_TAC) THEN
  (SUBGOAL_THEN `curve_place (complex_ring,l) (h:complex->B) y`
  ASSUME_TAC THENL
  [UNDISCH_TAC `(y:B->bool) IN topspace tp` THEN
   ASM_REWRITE_TAC[IN_ELIM_THM] THEN NO_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(cinv:(B->bool)->complex->(B->bool)) v
      ((cmap:(B->bool)->(B->bool)->complex) v y) = y /\
    cinv v (cmap v v) = v`
  STRIP_ASSUME_TAC THENL
  [ASM_SMT_TAC[] THEN NO_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[]) THEN
  (ASM_CASES_TAC `y:B->bool = v` THENL
  [ASM_REWRITE_TAC[DIST_REFL] THEN NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN
   `~((cmap:(B->bool)->(B->bool)->complex) v y = cmap v v)`
  ASSUME_TAC THENL
  [ASM_SMT_TAC[] THEN NO_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < dist((cmap:(B->bool)->(B->bool)->complex) v y,cmap v v) /\
    dist(cmap v y,cmap v v) < d1 /\ dist(cmap v y,cmap v v) < d2`
  STRIP_ASSUME_TAC THENL
  [CONJ_TAC THENL
   [MATCH_MP_TAC DIST_POS_LT THEN ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
   ONCE_REWRITE_TAC[DIST_SYM] THEN ASM_REWRITE_TAC[] THEN NO_TAC;
   ALL_TAC]) THEN
  (USE_THEN "d2f"
   (MP_TAC o SPEC `(cmap:(B->bool)->(B->bool)->complex) v y`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `(u:B) IN y` ASSUME_TAC THENL
  [ASM_SMT_TAC[] THEN NO_TAC; ALL_TAC]) THEN
  (USE_THEN "d1f"
   (MP_TAC o SPEC `(cmap:(B->bool)->(B->bool)->complex) v y`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[])) in
prove
 (`!(l:B ring) (h:complex->B) x tp src cmap cinv.
      field_extension (complex_ring,l) h /\
      transcendental_over (complex_ring,l) h x /\
      finite_extension
       (subfield_generated l
         (x INSERT IMAGE h (ring_carrier complex_ring)),l) I /\
      curve_over (complex_ring,l) h /\
      curve_complex_charts l h (tp,src,cmap,cinv) /\ compact_space tp /\
      curve_charts_meromorphic l h (tp,src,cmap,cinv)
      ==> connected_space tp`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(LABEL_TAC "tpp" o MATCH_MP ane2_r18tp) THEN
  SUBGOAL_THEN `complex_charted_space (tp:(B->bool)topology,src,cmap,cinv)`
  ASSUME_TAC THENL
  [ASM_SMT_TAC[curve_complex_charts] THEN NO_TAC; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER)) THEN
  (REWRITE_TAC[connected_space; NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`e1:(B->bool)->bool`; `e2:(B->bool)->bool`] THEN
  STRIP_TAC) THEN
  (SUBGOAL_THEN `?v0:B->bool. v0 IN e1` STRIP_ASSUME_TAC THENL
  [ASM_REWRITE_TAC[MEMBER_NOT_EMPTY] THEN NO_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:B->bool. w IN e1 \/ w IN e2
                ==> curve_place (complex_ring,l) (h:complex->B) w`
  ASSUME_TAC THENL
  [USE_THEN "tpp" (fun th -> REWRITE_TAC[GSYM th]) THEN
   ASM_MESON_TAC[OPEN_IN_SUBSET; SUBSET] THEN NO_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!w:B->bool. w IN e2 ==> ~(w = v0)` ASSUME_TAC THENL
  [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
   UNDISCH_TAC `e1 INTER e2:(B->bool)->bool = {}` THEN
   GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [EXTENSION] THEN
   REWRITE_TAC[IN_INTER; NOT_IN_EMPTY] THEN ASM_MESON_TAC[] THEN NO_TAC;
   ALL_TAC]) THEN
  (SUBGOAL_THEN `compact_in tp (e2:(B->bool)->bool)` ASSUME_TAC THENL
  [MATCH_MP_TAC CLOSED_IN_COMPACT_SPACE THEN ASM_REWRITE_TAC[closed_in] THEN
   CONJ_TAC THENL [ASM_MESON_TAC[OPEN_IN_SUBSET] THEN NO_TAC; ALL_TAC] THEN
   SUBGOAL_THEN `topspace tp DIFF e2 = e1:(B->bool)->bool`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
   MP_TAC(ISPECL [`tp:(B->bool)topology`; `e1:(B->bool)->bool`]
     OPEN_IN_SUBSET) THEN
   ASM_REWRITE_TAC[] THEN
   UNDISCH_TAC `topspace tp SUBSET e1 UNION (e2:(B->bool)->bool)` THEN
   UNDISCH_TAC `e1 INTER e2:(B->bool)->bool = {}` THEN SET_TAC[] THEN NO_TAC;
   ALL_TAC]) THEN
  (MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
                      `v0:B->bool`] CURVE_NONCONSTANT_POLE_ONLY_AT) THEN
  ANTS_TAC THENL
  [ASM_REWRITE_TAC[ane2_cx_algclosed] THEN REPEAT CONJ_TAC THEN
   TRY(MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN
       EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
   ASM_MESON_TAC[] THEN NO_TAC;
   DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC)]) THEN
  (SUBGOAL_THEN `~(y:B = ring_0 l)` ASSUME_TAC THENL
  [DISCH_THEN SUBST_ALL_TAC THEN
   SUBGOAL_THEN `(h:complex->B)(ring_0 complex_ring) = ring_0 l`
   ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    MESON_TAC[ring_monomorphism] THEN NO_TAC; ALL_TAC] THEN
   ASM_SMT_TAC[IN_IMAGE; RING_0] THEN NO_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:B->bool. w IN e2
      ==> curve_place (complex_ring,l) (h:complex->B) w /\ (y:B) IN w`
  ASSUME_TAC THENL
  [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
   SUBGOAL_THEN `curve_place (complex_ring,l) (h:complex->B) w`
   ASSUME_TAC THENL [ASM_SMT_TAC[] THEN NO_TAC; ALL_TAC] THEN
   ASM_REWRITE_TAC[] THEN
   MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w:B->bool`;
                  `y:B`] CURVE_PLACE_MEM_ORD) THEN
   ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
   ASM_SMT_TAC[] THEN NO_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN
   `continuous_map (subtopology tp e2,euclidean)
      (\w:B->bool. curve_eval (complex_ring,l) (h:complex->B) w y)`
  ASSUME_TAC THENL
  [REWRITE_TAC[GSYM MTOPOLOGY_EUCLIDEAN_METRIC; CONTINUOUS_MAP_TO_METRIC] THEN
   REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER; IN_MBALL; EUCLIDEAN_METRIC;
               IN_UNIV] THEN
   X_GEN_TAC `v:B->bool` THEN STRIP_TAC THEN
   X_GEN_TAC `e:real` THEN DISCH_TAC THEN
   MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
                  `src:(B->bool)->(B->bool)->bool`;
                  `cmap:(B->bool)->(B->bool)->complex`;
                  `cinv:(B->bool)->complex->(B->bool)`; `v:B->bool`; `y:B`;
                  `e:real`] ane2_r6ev) THEN
   ANTS_TAC THENL [ASM_SMT_TAC[] THEN NO_TAC; ALL_TAC] THEN
   DISCH_THEN(X_CHOOSE_THEN `ov:(B->bool)->bool` STRIP_ASSUME_TAC) THEN
   EXISTS_TAC `ov INTER (e2:(B->bool)->bool)` THEN
   ASM_REWRITE_TAC[IN_INTER] THEN CONJ_TAC THENL
   [REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
    EXISTS_TAC `ov:(B->bool)->bool` THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    ONCE_REWRITE_TAC[DIST_SYM] THEN ASM_SMT_TAC[] THEN NO_TAC];
   ALL_TAC]) THEN
  (SUBGOAL_THEN
   `?w0:B->bool. w0 IN e2 /\
       !w. w IN e2
           ==> norm(curve_eval (complex_ring,l) (h:complex->B) w y) <=
               norm(curve_eval (complex_ring,l) h w0 y)`
  STRIP_ASSUME_TAC THENL
  [MP_TAC(ISPECL
    [`IMAGE (\w:B->bool. curve_eval (complex_ring,l) (h:complex->B) w y) e2`;
     `vec 0:complex`] DISTANCE_ATTAINS_SUP) THEN
   ANTS_TAC THENL
   [CONJ_TAC THENL
    [REWRITE_TAC[GSYM COMPACT_IN_EUCLIDEAN] THEN
     MATCH_MP_TAC IMAGE_COMPACT_IN THEN
     EXISTS_TAC `subtopology tp (e2:(B->bool)->bool)` THEN
     ASM_REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; SUBSET_REFL] THEN NO_TAC;
     ASM_REWRITE_TAC[IMAGE_EQ_EMPTY] THEN NO_TAC];
    REWRITE_TAC[EXISTS_IN_IMAGE; FORALL_IN_IMAGE; DIST_0] THEN
    MESON_TAC[] THEN NO_TAC];
   ALL_TAC]) THEN
  (SUBGOAL_THEN
   `curve_place (complex_ring,l) (h:complex->B) w0 /\ (y:B) IN w0 /\
    w0 IN topspace tp`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[] THEN NO_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `w0:B->bool`]
         COMPLEX_CHARTED_SPACE_CHART) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
                 `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `w0:B->bool`; `y:B`]
         ane2_r6ra) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[analytic_on; IN_SING; FORALL_UNWIND_THM2] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC)) THEN
  (MP_TAC(ISPECL [`tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `w0:B->bool`;
                 `(src:(B->bool)->(B->bool)->bool) w0 INTER e2`]
         COMPLEX_CHARTED_SPACE_OPEN_IMAGE) THEN
  ANTS_TAC THENL
  [ASM_SIMP_TAC[OPEN_IN_INTER; INTER_SUBSET] THEN NO_TAC; ALL_TAC] THEN
  REWRITE_TAC[OPEN_CONTAINS_BALL] THEN
  DISCH_THEN(MP_TAC o SPEC `(cmap:(B->bool)->(B->bool)->complex) w0 w0`) THEN
  ANTS_TAC THENL
  [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[IN_INTER] THEN NO_TAC;
   DISCH_THEN(X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `!z. z IN ball((cmap:(B->bool)->(B->bool)->complex) w0 w0,d2)
        ==> (cinv:(B->bool)->complex->(B->bool)) w0 z IN e2`
  ASSUME_TAC THENL
  [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
   SUBGOAL_THEN
    `z IN IMAGE ((cmap:(B->bool)->(B->bool)->complex) w0)
                ((src:(B->bool)->(B->bool)->bool) w0 INTER e2)`
   MP_TAC THENL [ASM_SMT_TAC[SUBSET] THEN NO_TAC; ALL_TAC] THEN
   REWRITE_TAC[IN_IMAGE; IN_INTER] THEN
   DISCH_THEN(X_CHOOSE_THEN `w:B->bool` STRIP_ASSUME_TAC) THEN
   ASM_SIMP_TAC[] THEN NO_TAC; ALL_TAC]) THEN
  (MP_TAC(ISPECL
   [`\z. curve_eval (complex_ring,l) (h:complex->B)
           ((cinv:(B->bool)->complex->(B->bool)) w0 z) y`;
    `ball((cmap:(B->bool)->(B->bool)->complex) w0 w0,min d1 d2)`;
    `ball((cmap:(B->bool)->(B->bool)->complex) w0 w0,min d1 d2)`;
    `(cmap:(B->bool)->(B->bool)->complex) w0 w0`]
   MAXIMUM_MODULUS_PRINCIPLE) THEN
  ANTS_TAC THENL
  [REWRITE_TAC[OPEN_BALL; CONNECTED_BALL; SUBSET_REFL; CENTRE_IN_BALL;
               REAL_LT_MIN] THEN
   ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
    EXISTS_TAC `ball((cmap:(B->bool)->(B->bool)->complex) w0 w0,d1)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_BALL THEN
    REAL_ARITH_TAC; ALL_TAC] THEN
   X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_BALL; REAL_LT_MIN] THEN
   STRIP_TAC THEN
   SUBGOAL_THEN `(cinv:(B->bool)->complex->(B->bool)) w0 z IN e2`
   ASSUME_TAC THENL [ASM_SMT_TAC[IN_BALL] THEN NO_TAC; ALL_TAC] THEN
   ASM_SMT_TAC[] THEN NO_TAC;
   DISCH_THEN(X_CHOOSE_THEN `c1:complex` (LABEL_TAC "cst" o BETA_RULE))]) THEN
  (SUBGOAL_THEN `(h:complex->B) c1 IN w0` ASSUME_TAC THENL
  [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w0:B->bool`]
     CURVE_PLACE_IMP) THEN
   ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN MESON_TAC[] THEN
   NO_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_sub l (y:B) ((h:complex->B) c1) = ring_0 l)`
  ASSUME_TAC THENL
  [SUBGOAL_THEN `(h:complex->B) c1 IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[CURVE_PLACE_IMP; SUBSET] THEN NO_TAC; ALL_TAC] THEN
   ASM_SIMP_TAC[RING_SUB_EQ_0] THEN DISCH_TAC THEN
   UNDISCH_TAC
    `~((y:B) IN IMAGE (h:complex->B) (ring_carrier complex_ring))` THEN
   REWRITE_TAC[IN_IMAGE; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
   ASM_SMT_TAC[] THEN NO_TAC; ALL_TAC]) THEN
  (FIRST_ASSUM(MP_TAC o
    SPECL [`ring_sub l (y:B) ((h:complex->B) c1)`; `w0:B->bool`] o
    GEN_REWRITE_RULE I [curve_charts_meromorphic]) THEN
  ANTS_TAC THENL
  [ASM_REWRITE_TAC[] THEN
   ASM_SMT_TAC[CURVE_EVAL_SUB_CONST; CURVE_PLACE_IMP; SUBSET] THEN NO_TAC;
   DISCH_THEN(MP_TAC o MATCH_MP HAS_MEROMORPHIC_ORDER_EVENTUALLY_NONZERO)]) THEN
  (SUBGOAL_THEN
   `eventually (\z. curve_eval (complex_ring,l) (h:complex->B)
        ((cinv:(B->bool)->complex->(B->bool)) w0 z)
        (ring_sub l (y:B) (h c1)) = Cx(&0))
     (at ((cmap:(B->bool)->(B->bool)->complex) w0 w0))`
  MP_TAC THENL
  [MATCH_MP_TAC EVENTUALLY_AT_OF_BALL THEN EXISTS_TAC `min (d1:real) d2` THEN
   ASM_REWRITE_TAC[REAL_LT_MIN] THEN X_GEN_TAC `z:complex` THEN
   REWRITE_TAC[IN_BALL; REAL_LT_MIN] THEN STRIP_TAC THEN
   SUBGOAL_THEN `(cinv:(B->bool)->complex->(B->bool)) w0 z IN e2`
   ASSUME_TAC THENL [ASM_SMT_TAC[IN_BALL] THEN NO_TAC; ALL_TAC] THEN
   MP_TAC(ISPECL [`l:B ring`; `h:complex->B`;
                  `(cinv:(B->bool)->complex->(B->bool)) w0 z`; `y:B`;
                  `c1:complex`] CURVE_EVAL_SUB_CONST) THEN
   ANTS_TAC THENL [ASM_SMT_TAC[] THEN NO_TAC; ALL_TAC] THEN
   DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
   USE_THEN "cst" (MP_TAC o SPEC `z:complex`) THEN
   REWRITE_TAC[IN_BALL; REAL_LT_MIN] THEN ASM_REWRITE_TAC[] THEN
   DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_SUB_REFL] THEN NO_TAC;
   ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  DISCH_THEN(MP_TAC o MATCH_MP EVENTUALLY_HAPPENS) THEN
  REWRITE_TAC[TRIVIAL_LIMIT_AT] THEN MESON_TAC[]));;

(* ------------------------------------------------------------------------- *)
(* e. Rows 7, 19 and 29: the Laurent embedding of a place of degree 1, local *)
(* parameters by meromorphic realization, and the existence of the complex   *)
(* charts.                                                                   *)
(* ------------------------------------------------------------------------- *)

let LAURENT_ORD_MONOMORPHISM_INV = prove
 (`!(k:A ring) (l:B ring) f x.
     field k /\ field l /\ ring_monomorphism (l,laurent_field k) f /\
     x IN ring_carrier l /\ ~(x = ring_0 l)
     ==> laurent_ord k (f x) = --(laurent_ord k (f (ring_inv l x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(CONJUNCT1(MATCH_MP LAURENT_FIELD (ASSUME `field (k:A ring)`))) THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [RING_MONOMORPHISM_ALT]) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier (l:B ring)
        ==> f y IN ring_carrier (laurent_field (k:A ring))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
     THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier (l:B ring) /\ ~(y = ring_0 l)
        ==> ~(f y = ring_0 (laurent_field (k:A ring)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN STRIP_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `~(y = ring_0 (l:B ring))` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv l x IN ring_carrier l /\ ~(ring_inv l x = ring_0 (l:B ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `laurent_ord k (ring_1(laurent_field (k:A ring))) = &0`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_1(laurent_field (k:A ring))`;
                   `ring_1(laurent_field (k:A ring))`] LAURENT_ORD_MUL) THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_LID; FIELD_NONTRIVIAL] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `(f:B->((1->num)->A)#((1->num)->A)->bool) x`;
                 `(f:B->((1->num)->A)#((1->num)->A)->bool) (ring_inv l x)`]
    LAURENT_ORD_MUL) THEN
  ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL
    (ASSUME `ring_homomorphism (l,laurent_field (k:A ring))
               (f:B->((1->num)->A)#((1->num)->A)->bool)`));
    FIELD_MUL_RINV;
    MATCH_MP RING_HOMOMORPHISM_1
    (ASSUME `ring_homomorphism (l,laurent_field (k:A ring))
               (f:B->((1->num)->A)#((1->num)->A)->bool)`)] THEN
  INT_ARITH_TAC);;

let CURVE_PLACE_LAURENT_EMBEDDING =
let d16l = prove
 (`!k l (h:A->B) w t R.
     field_extension (k,l) h /\ curve_place (k,l) h w /\
     curve_place_degree (k,l) h w = 1 /\
     t IN ring_carrier l /\ curve_ord l w t = &1 /\
     (!x. R x 0 = x /\
          !p. R x (SUC p) =
              ring_mul l (ring_sub l (R x p)
                            (h(curve_eval (k,l) h w (R x p))))
                         (ring_inv l t))
     ==> ring_monomorphism (subring_generated l w,laurent_field k)
           (laurent_embed k o
            (\x m:1->num. curve_eval (k,l) h w (R x (m one))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
  EXISTS_TAC `powser_ring (k:A ring) (:1)` THEN CONJ_TAC THENL
  [ALL_TAC;
   FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [field_extension]) THEN
   SIMP_TAC[LAURENT_FIELD]] THEN
  REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN CONJ_TAC THENL
  [MATCH_MP_TAC CURVE_TAYLOR_SERIES_HOMOMORPHISM THEN
   EXISTS_TAC `t:B` THEN ASM_REWRITE_TAC[];
   ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[SUBRING_GENERATED] THEN
  X_GEN_TAC `x:B` THEN STRIP_TAC THEN
  ASM_CASES_TAC `x = ring_0 (l:B ring)` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                 `x:B`; `(R:B->num->B) x`] CURVE_TAYLOR_COEFF_ORD_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM
    `(\i:1. num_of_int(curve_ord (l:B ring) w x))`) THEN
  REWRITE_TAC[POWSER_RING_CLAUSES; poly_0] THEN
  REWRITE_TAC[poly_const; COND_ID]) in
let d16m = prove
 (`!k l (h:A->B) w t R x.
     field_extension (k,l) h /\ curve_place (k,l) h w /\
     curve_place_degree (k,l) h w = 1 /\
     t IN ring_carrier l /\ curve_ord l w t = &1 /\
     (!x. R x 0 = x /\
          !p. R x (SUC p) =
              ring_mul l (ring_sub l (R x p)
                            (h(curve_eval (k,l) h w (R x p))))
                         (ring_inv l t)) /\
     x IN w /\ ~(x = ring_0 l)
     ==> laurent_ord k (laurent_embed k
           (\m:1->num. curve_eval (k,l) h w (R x (m one)))) =
         curve_ord l w x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_PLACE_EVAL_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= curve_ord (l:B ring) w x` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
      CURVE_PLACE_MEM_ORD) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC LRF_ORD_UNIQUE THEN
  ASM_SIMP_TAC[LAURENT_COEFF_EMBED; CURVE_TAYLOR_SERIES_IN_CARRIER] THEN
  REWRITE_TAC[coeff] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                   `x:B`; `(R:B->num->B) x`] CURVE_TAYLOR_COEFF_ORD_NONZERO)
                     THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `i:int` THEN DISCH_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                 `x:B`; `(R:B->num->B) x`;
                 `num_of_int(curve_ord (l:B ring) w x)`]
    CURVE_TAYLOR_COEFFS_ZERO_IFF_ORD) THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_LE_REFL] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT]) in
let d16n = prove
 (`!k l (h:A->B) w t R.
     field_extension (k,l) h /\ curve_place (k,l) h w /\
     curve_place_degree (k,l) h w = 1 /\
     t IN ring_carrier l /\ curve_ord l w t = &1 /\
     (!x. R x 0 = x /\
          !p. R x (SUC p) =
              ring_mul l (ring_sub l (R x p)
                            (h(curve_eval (k,l) h w (R x p))))
                         (ring_inv l t))
     ==> (\m:1->num. curve_eval (k,l) h w (R t (m one))) = poly_var k one`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_PLACE_EVAL_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(t = ring_0 (l:B ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `curve_ord (l:B ring) w t = &1` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:B) IN w` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`]
      CURVE_PLACE_MEM_ORD) THEN
    ASM_REWRITE_TAC[INT_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_eval (k,l) (h:A->B) w t = ring_0 k` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                   `t:B`; `(R:B->num->B) t`; `1:num`]
      CURVE_TAYLOR_COEFFS_ZERO_IFF_ORD) THEN
    ASM_REWRITE_TAC[INT_LE_REFL] THEN DISCH_THEN(MP_TAC o SPEC `0:num`) THEN
    ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                 `t:B`; `(R:B->num->B) t`] CURVE_TAYLOR_SERIES_COORDINATE) THEN
  ASM_SIMP_TAC[RING_SUB_RZERO; MATCH_MP RING_HOMOMORPHISM_0
    (ASSUME `ring_homomorphism (k,l) (h:A->B)`)] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[POWSER_RING_CLAUSES; poly_add; poly_const; poly_var] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:1->num` THEN
  REWRITE_TAC[COND_ID] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[RING_ADD_LZERO; RING_1; RING_0]) in
prove
 (`!(k:A ring) (l:B ring) (h:A->B) w t.
      field_extension (k,l) h /\ curve_place (k,l) h w /\
      curve_place_degree (k,l) h w = 1 /\
      t IN ring_carrier l /\ curve_ord l w t = &1
      ==> ?psi. ring_homomorphism (l,laurent_field k) psi /\
                (!c. c IN ring_carrier k
                     ==> psi (h c) = laurent_embed k (poly_const k c)) /\
                psi t = laurent_t k /\
                !x. x IN ring_carrier l /\ ~(x = ring_0 l)
                    ==> laurent_ord k (psi x) = curve_ord l w x`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_TAC `R:B->num->B`
   (ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`]
     CURVE_TAYLOR_REM_EXISTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_PLACE_EVAL_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL
   [`subring_generated (l:B ring) w`; `l:B ring`; `I:B->B`;
    `laurent_field (k:A ring)`;
    `laurent_embed (k:A ring) o
     (\x m:1->num. curve_eval (k,l) (h:A->B) w
                    ((R:B->num->B) x (m one)))`]
   FRACTION_FIELD_MAP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[VALUATION_SUBRING_FIELD_OF_FRACTIONS; LAURENT_FIELD] THEN
    MATCH_MP_TAC d16l THEN EXISTS_TAC `t:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `psf = fraction_field_map (subring_generated (l:B ring) w,l) (I:B->B)
            (laurent_field (k:A ring))
            (laurent_embed k o
             (\x m:1->num. curve_eval (k,l) (h:A->B) w
                            ((R:B->num->B) x (m one))))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o REWRITE_RULE[I_THM; o_THM])) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN DISCH_TAC THEN
  EXISTS_TAC `psf:B->((1->num)->A)#((1->num)->A)->bool` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC CURVE_TAYLOR_SERIES_CONST THEN EXISTS_TAC `t:B` THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN `(t:B) IN w` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`]
        CURVE_PLACE_MEM_ORD) THEN
      ASM_REWRITE_TAC[INT_POS] THEN DISCH_THEN MATCH_MP_TAC THEN
      DISCH_TAC THEN UNDISCH_TAC `curve_ord (l:B ring) w t = &1` THEN
      ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[laurent_t] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC d16n THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN STRIP_TAC THEN
  ASM_CASES_TAC `(x:B) IN w` THENL
   [ASM_SIMP_TAC[] THEN MATCH_MP_TAC d16m THEN EXISTS_TAC `t:B` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`;
                 `psf:B->((1->num)->A)#((1->num)->A)->bool`; `x:B`]
                   LAURENT_ORD_MONOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `~(&0 <= curve_ord (l:B ring) w x)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
      CURVE_PLACE_MEM_ORD) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
    CURVE_ORD_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_inv l x IN (w:B->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `ring_inv (l:B ring) x`] CURVE_PLACE_MEM_ORD) THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; CURVE_ORD_INV] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    UNDISCH_TAC `~(&0 <= curve_ord (l:B ring) w x)` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                 `R:B->num->B`; `ring_inv (l:B ring) x`] d16m) THEN
  ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; CURVE_ORD_INV] THEN INT_ARITH_TAC);;

let COMPLEX_POWSER_BOUNDED_HOLOMORPHIC_ON_BALL =
let cce_l1a = prove
 (`!(a:num->complex) (c:real) (r:real) (u:complex).
        (!n. norm(a n) <= c * r pow n) /\ &0 < r /\ norm u < inv r
        ==> summable (from 0) (\n. a n * u pow n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= (c:real)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
    MP_TAC(ISPEC `(a:num->complex) 0` NORM_POS_LE) THEN
    REWRITE_TAC[real_pow; REAL_MUL_RID] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (r:real)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(r:real) * norm(u:complex) < &1` ASSUME_TAC THENL
   [SUBGOAL_THEN `(r:real) * inv r = &1` (SUBST1_TAC o SYM) THENL
     [MATCH_MP_TAC REAL_MUL_RINV THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC SERIES_COMPARISON_COMPLEX THEN
  EXISTS_TAC `\n:num. Cx c * Cx((r:real) * norm(u:complex)) pow n` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUMMABLE_COMPLEX_LMUL THEN MATCH_MP_TAC SUMMABLE_GP THEN
    REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_MUL; REAL_ABS_NORM] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < (r:real) ==> abs r = r`];
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM CX_POW; GSYM CX_MUL; REAL_CX; RE_CX] THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_POW_LE; NORM_POS_LE];
    EXISTS_TAC `0` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; COMPLEX_NORM_CX] THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW; REAL_ABS_NORM] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= (c:real) ==> abs c = c`;
                 REAL_ARITH `&0 < (r:real) ==> abs r = r`] THEN
    REWRITE_TAC[REAL_POW_MUL; REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_POW_LE; NORM_POS_LE]]) in
prove
 (`!(a:num->complex) (c:real) (r:real).
        (!n. norm(a n) <= c * r pow n) /\ &0 < r
        ==> (!u. u IN ball(Cx(&0),inv r)
                 ==> ((\n. a n * u pow n) sums
                      infsum (from 0) (\n. a n * u pow n)) (from 0)) /\
            (\u. infsum (from 0) (\n. a n * u pow n)) holomorphic_on
            ball(Cx(&0),inv r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [X_GEN_TAC `u:complex` THEN
    REWRITE_TAC[IN_BALL; dist; COMPLEX_SUB_LZERO; NORM_NEG] THEN
    DISCH_TAC THEN REWRITE_TAC[SUMS_INFSUM] THEN
    MATCH_MP_TAC cce_l1a THEN
    MAP_EVERY EXISTS_TAC [`c:real`; `r:real`] THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN MATCH_MP_TAC POWER_SERIES_HOLOMORPHIC THEN
    MAP_EVERY EXISTS_TAC [`a:num->complex`; `from 0`] THEN
    REWRITE_TAC[COMPLEX_SUB_RZERO] THEN FIRST_ASSUM MATCH_ACCEPT_TAC]);;

let COMPLEX_POWSER_BOUNDED_COEFF_DERIVATIVE = prove
 (`!(a:num->complex) (c:real) (r:real) (m:num).
        (!n. norm(a n) <= c * r pow n) /\ &0 < r
        ==> a m = higher_complex_derivative m
                   (\u. infsum (from 0) (\n. a n * u pow n)) (Cx(&0)) /
                  Cx(&(FACT m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:num->complex`; `c:real`; `r:real`]
    COMPLEX_POWSER_BOUNDED_HOLOMORPHIC_ON_BALL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\u. infsum (from 0) (\n. (a:num->complex) n * u pow n)`;
    `\u. infsum (from 0) (\n. (a:num->complex) n * u pow n)`;
    `a:num->complex`;
    `\n. higher_complex_derivative n
           (\u. infsum (from 0) (\n. (a:num->complex) n * u pow n))
           (Cx(&0)) / Cx(&(FACT n))`;
    `from 0`; `inv r:real`; `inv r:real`; `ball(Cx(&0),inv r)`;
    `Cx(&0)`] POWER_SERIES_UNIQUE) THEN
  ASM_SIMP_TAC[REAL_LT_INV; LIMPT_BALL; CENTRE_IN_CBALL; REAL_LT_IMP_LE;
               COMPLEX_SUB_RZERO] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\u. infsum (from 0) (\n. (a:num->complex) n * u pow n)`;
      `Cx(&0)`; `w:complex`; `inv r:real`] HOLOMORPHIC_POWER_SERIES) THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_RZERO];
    DISCH_THEN(MP_TAC o SPEC `m:num`) THEN REWRITE_TAC[IN_FROM; LE_0]]);;

let COMPLEX_POWSER_INFSUM_MUL_VAR_POW =
let cce_atm =
 `\n. (if n < (m:num) then Cx(&0) else coeff (n - m) (p:(1->num)->complex)) *
      (u:complex) pow n` in
prove
 (`!(p:(1->num)->complex) (c:real) (r:real) (m:num) (u:complex).
        ring_powerseries complex_ring p /\
        (!n. norm(coeff n p) <= c * r pow n) /\
        &0 < r /\ u IN ball(Cx(&0),inv r)
        ==> infsum (from 0)
             (\n. coeff n (poly_mul complex_ring p
                    (poly_pow complex_ring (poly_var complex_ring one) m)) *
                  u pow n) =
            u pow m * infsum (from 0) (\n. coeff n p * u pow n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INFSUM_UNIQUE THEN
  MATCH_MP_TAC SUMS_EQ THEN EXISTS_TAC cce_atm THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[COEFF_POLY_MUL_VARPOW; COMPLEX_RING_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((\n. coeff n (p:(1->num)->complex) * u pow n) sums
     infsum (from 0) (\n. coeff n p * u pow n)) (from 0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\n. coeff n (p:(1->num)->complex)`; `c:real`; `r:real`]
      COMPLEX_POWSER_BOUNDED_HOLOMORPHIC_ON_BALL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `u:complex` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `(m:num) = 0` THENL
   [ASM_REWRITE_TAC[LT; SUB_0; complex_pow; COMPLEX_MUL_LID] THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `0 < (m:num)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum(0..(m:num)-1)
     (\n. (if n < (m:num) then Cx(&0) else coeff (n - m) (p:(1->num)->complex))
          * (u:complex) pow n) = Cx(&0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    REWRITE_TAC[IN_NUMSEG; COMPLEX_VEC_0] THEN X_GEN_TAC `j:num` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(j:num) < m`
     (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LZERO]) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\n. (if n < (m:num) then Cx(&0) else coeff (n - m) (p:(1->num)->complex))
          * (u:complex) pow n) sums
     (u pow m * infsum (from 0) (\n. coeff n p * u pow n))) (from (0 + m))`
  MP_TAC THENL
   [ONCE_REWRITE_TAC[GSYM SUMS_REINDEX] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(u:complex) pow m` o
      MATCH_MP SERIES_COMPLEX_LMUL) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[ARITH_RULE `~(j + m < m:num)`; ARITH_RULE `(j + m) - m:num = j`;
                COMPLEX_POW_ADD] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[ADD_CLAUSES] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [cce_atm;
                 `(u:complex) pow m * infsum (from 0)
                    (\n. coeff n (p:(1->num)->complex) * u pow n)`;
                 `m:num`; `0:num`] SUMS_OFFSET_REV) THEN
  ASM_REWRITE_TAC[LE_0; COMPLEX_ADD_RID]);;

let COMPLEX_POWSER_ADD_MUL_BOUNDS =
let cce_l1e = prove
 (`!(a:num->complex) (b:num->complex) (c:real) (d:real) (r:real).
        (!n. norm(a n) <= c * r pow n) /\ (!n. norm(b n) <= d * r pow n) /\
        &0 < r
        ==> (!n. norm(a n + b n) <= (c + d) * r pow n) /\
            (!n. norm(vsum(0..n) (\i. a i * b(n - i))) <=
                 (c * d) * (&2 * r) pow n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= (c:real) /\ &0 <= (d:real) /\ &0 <= (r:real)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
    MP_TAC(ISPEC `(a:num->complex) 0` NORM_POS_LE) THEN
    MP_TAC(ISPEC `(b:num->complex) 0` NORM_POS_LE) THEN
    REWRITE_TAC[real_pow; REAL_MUL_RID] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `n:num` THENL
   [MATCH_MP_TAC(REAL_ARITH
     `!x y:complex c d p:real. norm(x + y) <= norm x + norm y /\
         norm x <= c * p /\ norm y <= d * p
         ==> norm(x + y) <= (c + d) * p`) THEN
    ASM_REWRITE_TAC[NORM_TRIANGLE];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum(0..n) (\i. ((c:real) * d) * r pow n)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_NORM_LE THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    SUBGOAL_THEN `(r:real) pow n = r pow i * r pow (n - i)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `!x y c d p q:real. x * y <= (c * p) * (d * q)
                         ==> x * y <= (c * d) * (p * q)`) THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[NORM_POS_LE];
    REWRITE_TAC[SUM_CONST_NUMSEG; SUB_0; REAL_POW_MUL] THEN
    MATCH_MP_TAC(REAL_ARITH
     `!a b x p:real. a * (x * p) <= b * (x * p)
                     ==> a * (x * p) <= x * (b * p)`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_POW_LE] THEN
    REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE] THEN
    MP_TAC(SPEC `n:num` LT_POW2_REFL) THEN ARITH_TAC]) in
let cce_l1d = prove
 (`!(a:num->complex) (b:num->complex) (c:real) (d:real) (r:real) u.
        (!n. norm(a n) <= c * r pow n) /\ (!n. norm(b n) <= d * r pow n) /\
        &0 < r /\ u IN ball(Cx(&0),inv r)
        ==> ((\n. vsum(0..n) (\i. a i * b(n - i)) * u pow n) sums
             (infsum (from 0) (\n. a n * u pow n) *
              infsum (from 0) (\n. b n * u pow n))) (from 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:num->complex`; `c:real`; `r:real`]
    COMPLEX_POWSER_BOUNDED_HOLOMORPHIC_ON_BALL) THEN
  MP_TAC(ISPECL [`b:num->complex`; `d:real`; `r:real`]
    COMPLEX_POWSER_BOUNDED_HOLOMORPHIC_ON_BALL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. higher_complex_derivative i
         (\w. infsum (from 0) (\n. (a:num->complex) n * w pow n)) (Cx(&0)) =
        a i * Cx(&(FACT i))` ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`a:num->complex`; `c:real`; `r:real`; `i:num`]
      COMPLEX_POWSER_BOUNDED_COEFF_DERIVATIVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[COMPLEX_DIV_RMUL; CX_INJ; REAL_OF_NUM_EQ; FACT_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. higher_complex_derivative i
         (\w. infsum (from 0) (\n. (b:num->complex) n * w pow n)) (Cx(&0)) =
        b i * Cx(&(FACT i))` ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`b:num->complex`; `d:real`; `r:real`; `i:num`]
      COMPLEX_POWSER_BOUNDED_COEFF_DERIVATIVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[COMPLEX_DIV_RMUL; CX_INJ; REAL_OF_NUM_EQ; FACT_NZ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\w. infsum (from 0) (\n. (a:num->complex) n * w pow n) *
         infsum (from 0) (\n. (b:num->complex) n * w pow n)`;
    `Cx(&0)`; `u:complex`; `inv r:real`] HOLOMORPHIC_POWER_SERIES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_SUB_RZERO] THEN BETA_TAC THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN BETA_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`\w. infsum (from 0) (\n. (a:num->complex) n * w pow n)`;
    `\w. infsum (from 0) (\n. (b:num->complex) n * w pow n)`;
    `ball(Cx(&0),inv r)`; `n:num`; `Cx(&0)`]
   HIGHER_COMPLEX_DERIVATIVE_MUL) THEN
  ASM_SIMP_TAC[OPEN_BALL; CENTRE_IN_BALL; REAL_LT_INV] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `!x y z:complex. ~(z = Cx(&0)) /\ x = z * y ==> x / z = y`) THEN
  SIMP_TAC[CX_INJ; REAL_OF_NUM_EQ; FACT_NZ; GSYM VSUM_COMPLEX_LMUL;
           FINITE_NUMSEG] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  BETA_TAC THEN
  SUBGOAL_THEN `FACT n = binom(n,i) * FACT i * FACT(n - i)` SUBST1_TAC THENL
   [MP_TAC(SPECL [`n - i:num`; `i:num`] BINOM_FACT) THEN
    ASM_SIMP_TAC[SUB_ADD] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[MULT_AC];
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL] THEN CONV_TAC COMPLEX_RING]) in
let cce_l1f = prove
 (`!(p:(1->num)->complex) (q:(1->num)->complex) (c:real) (d:real) (r:real)
    (u:complex).
        (!n. norm(coeff n p) <= c * r pow n) /\
        (!n. norm(coeff n q) <= d * r pow n) /\
        &0 < r /\ u IN ball(Cx(&0),inv(&2 * r))
        ==> infsum (from 0)
             (\n. coeff n (poly_add complex_ring p q) * u pow n) =
            infsum (from 0) (\n. coeff n p * u pow n) +
            infsum (from 0) (\n. coeff n q * u pow n) /\
            infsum (from 0)
             (\n. coeff n (poly_mul complex_ring p q) * u pow n) =
            infsum (from 0) (\n. coeff n p * u pow n) *
            infsum (from 0) (\n. coeff n q * u pow n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(u:complex) IN ball(Cx(&0),inv r)` ASSUME_TAC THENL
   [UNDISCH_TAC `(u:complex) IN ball(Cx(&0),inv(&2 * r))` THEN
    REWRITE_TAC[IN_BALL] THEN
    MATCH_MP_TAC(REAL_ARITH `!x y z:real. y <= z ==> x < y ==> x < z`) THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[COEFF_POLY_ADD; COEFF_POLY_MUL] THEN
  SIMP_TAC[COMPLEX_RING_SUM; FINITE_NUMSEG] THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
  MP_TAC(ISPECL [`\n. coeff n (p:(1->num)->complex)`; `c:real`; `r:real`]
    COMPLEX_POWSER_BOUNDED_HOLOMORPHIC_ON_BALL) THEN
  MP_TAC(ISPECL [`\n. coeff n (q:(1->num)->complex)`; `d:real`; `r:real`]
    COMPLEX_POWSER_BOUNDED_HOLOMORPHIC_ON_BALL) THEN
  MP_TAC(ISPECL [`\n. coeff n (p:(1->num)->complex)`;
                 `\n. coeff n (q:(1->num)->complex)`;
                 `c:real`; `d:real`; `r:real`; `u:complex`] cce_l1d) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC INFSUM_UNIQUE THENL
   [REWRITE_TAC[COMPLEX_ADD_RDISTRIB] THEN MATCH_MP_TAC SERIES_ADD THEN
    CONJ_TAC THEN ASM_SIMP_TAC[];
    FIRST_ASSUM MATCH_ACCEPT_TAC]) in
prove
 (`!(s:(1->num)->complex) (s':(1->num)->complex) (m:num) (m':num)
    (c:real) (c':real) (r:real) (r':real).
        (!n. norm(coeff n s) <= c * r pow n) /\
        (!n. norm(coeff n s') <= c' * r' pow n) /\
        &0 < r /\ &0 < r'
        ==> (!n. norm(coeff n s) <= c * max r r' pow n) /\
            (!n. norm(coeff n s') <= c' * max r r' pow n) /\
            (!n. norm(coeff n (poly_add complex_ring s s')) <=
                 (c + c') * max r r' pow n) /\
            (!n. norm(coeff n (poly_mul complex_ring s s')) <=
                 (c * c') * (&2 * max r r') pow n) /\
            !u. u IN ball(Cx(&0),inv(&2 * max r r'))
                ==> infsum (from 0)
                      (\n. coeff n (poly_add complex_ring s s') * u pow n) /
                    u pow m =
                    infsum (from 0) (\n. coeff n s * u pow n) / u pow m +
                    infsum (from 0) (\n. coeff n s' * u pow n) / u pow m /\
                    infsum (from 0)
                      (\n. coeff n (poly_mul complex_ring s s') * u pow n) /
                    u pow (m + m') =
                    (infsum (from 0) (\n. coeff n s * u pow n) / u pow m) *
                    (infsum (from 0) (\n. coeff n s' * u pow n) / u pow m')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= (c:real) /\ &0 <= (c':real)` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `0:num` (ASSUME
      `!n. norm(coeff n (s:(1->num)->complex)) <= c * r pow n`)) THEN
    MP_TAC(SPEC `0:num` (ASSUME
      `!n. norm(coeff n (s':(1->num)->complex)) <= c' * r' pow n`)) THEN
    MP_TAC(ISPEC `coeff 0 (s:(1->num)->complex)` NORM_POS_LE) THEN
    MP_TAC(ISPEC `coeff 0 (s':(1->num)->complex)` NORM_POS_LE) THEN
    REWRITE_TAC[real_pow; REAL_MUL_RID] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < max (r:real) r'` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (r:real) pow n <= max r r' pow n /\ (r':real) pow n <= max r r' pow n`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!n. norm(coeff n (s:(1->num)->complex)) <= c * max r r' pow n) /\
    (!n. norm(coeff n (s':(1->num)->complex)) <= c' * max r r' pow n)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `n:num` THEN MATCH_MP_TAC REAL_LE_TRANS THENL
     [EXISTS_TAC `c * (r:real) pow n`; EXISTS_TAC `c' * (r':real) pow n`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\n. coeff n (s:(1->num)->complex)`;
                 `\n. coeff n (s':(1->num)->complex)`;
                 `c:real`; `c':real`; `max (r:real) r'`] cce_l1e) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE)] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[COEFF_POLY_ADD; COMPLEX_RING_CLAUSES];
    REWRITE_TAC[COEFF_POLY_MUL] THEN
    SIMP_TAC[COMPLEX_RING_SUM; FINITE_NUMSEG] THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES];
    X_GEN_TAC `u:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`s:(1->num)->complex`; `s':(1->num)->complex`;
                   `c:real`; `c':real`; `max (r:real) r'`; `u:complex`]
                     cce_l1f) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[complex_div; COMPLEX_POW_ADD; COMPLEX_INV_MUL] THEN
    CONJ_TAC THEN CONV_TAC COMPLEX_RING]);;

let COMPLEX_POWSER_MUL_VAR_POW_BOUND = prove
 (`!(s:(1->num)->complex) (c:real) (r:real) (m:num) (p:num).
        s IN ring_carrier(powser_ring complex_ring (:1)) /\
        (!n. norm(coeff n s) <= c * r pow n) /\ &0 < r
        ==> poly_mul complex_ring s
              (poly_pow complex_ring (poly_var complex_ring one) p) IN
            ring_carrier(powser_ring complex_ring (:1)) /\
            (!n. norm(coeff n (poly_mul complex_ring s
                   (poly_pow complex_ring (poly_var complex_ring one) p))) <=
                 (c / r pow p) * r pow n) /\
            (!u. u IN ball(Cx(&0),inv r) /\ ~(u = Cx(&0))
                 ==> infsum (from 0)
                      (\n. coeff n (poly_mul complex_ring s
                        (poly_pow complex_ring (poly_var complex_ring one) p))
                       * u pow n) / u pow (m + p) =
                     infsum (from 0) (\n. coeff n s * u pow n) / u pow m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_powerseries complex_ring (s:(1->num)->complex)`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[POWSER_RING; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (c:real)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN REWRITE_TAC[real_pow] THEN
    MESON_TAC[NORM_POS_LE; REAL_LE_TRANS; REAL_MUL_RID]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (r:real)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV] THEN
    ASM_SIMP_TAC[RING_POWERSERIES_MUL; RING_POWERSERIES_POW;
                 RING_POWERSERIES_VAR];
    X_GEN_TAC `n:num` THEN ASM_SIMP_TAC[COEFF_POLY_MUL_VARPOW] THEN
    COND_CASES_TAC THENL
     [REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_NORM_0] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LE_DIV; REAL_POW_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `(r:real) pow (n:num) = r pow (n - (p:num)) * r pow p`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(c:real) / r pow (p:num) * (r pow ((n:num) - p) * r pow p) =
                  c * r pow (n - p)` SUBST1_TAC THENL
     [MATCH_MP_TAC(REAL_FIELD
       `~((b:real) = &0) ==> (c:real) / b * ((a:real) * b) = c * a`) THEN
      ASM_SIMP_TAC[REAL_POW_NZ; REAL_LT_IMP_NZ];
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `u:complex` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`s:(1->num)->complex`; `c:real`; `r:real`; `p:num`;
                   `u:complex`] COMPLEX_POWSER_INFSUM_MUL_VAR_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_POW_ADD] THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `~((a:complex) = Cx(&0)) /\ ~((b:complex) = Cx(&0))
      ==> (b * (x:complex)) / (a * b) = x / a`) THEN
    ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]]);;

let COMPLEX_LAURENT_DIV_POW_EQ_INFSUM = prove
 (`!(s:(1->num)->complex) (s':(1->num)->complex) (m:num) (m':num)
    (c:real) (c':real) (r:real) (r':real) (u:complex).
        s IN ring_carrier(powser_ring complex_ring (:1)) /\
        s' IN ring_carrier(powser_ring complex_ring (:1)) /\
        ring_div (laurent_field complex_ring) (laurent_embed complex_ring s)
          (ring_pow (laurent_field complex_ring) (laurent_t complex_ring) m) =
        ring_div (laurent_field complex_ring) (laurent_embed complex_ring s')
          (ring_pow (laurent_field complex_ring) (laurent_t complex_ring) m') /\
        (!n. norm(coeff n s) <= c * r pow n) /\
        (!n. norm(coeff n s') <= c' * r' pow n) /\
        &0 < r /\ &0 < r' /\
        u IN ball(Cx(&0),inv r) /\ u IN ball(Cx(&0),inv r') /\
        ~(u = Cx(&0))
        ==> infsum (from 0) (\n. coeff n s * u pow n) / u pow m =
            infsum (from 0) (\n. coeff n s' * u pow n) / u pow m'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_powerseries complex_ring (s:(1->num)->complex) /\
    ring_powerseries complex_ring (s':(1->num)->complex)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[POWSER_RING; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `s:(1->num)->complex`;
                 `s':(1->num)->complex`; `m:num`; `m':num`] LRF_DIV_EQ) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:(1->num)->complex`; `c:real`; `r:real`; `m':num`;
                 `u:complex`] COMPLEX_POWSER_INFSUM_MUL_VAR_POW) THEN
  MP_TAC(ISPECL [`s':(1->num)->complex`; `c':real`; `r':real`; `m:num`;
                 `u:complex`] COMPLEX_POWSER_INFSUM_MUL_VAR_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `~((u:complex) pow m = Cx(&0)) /\ ~((u:complex) pow m' = Cx(&0))`
  MP_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]; ALL_TAC] THEN
  MATCH_ACCEPT_TAC(COMPLEX_FIELD
   `!(a:complex) (b:complex) (x:complex) (y:complex).
        ~(a = Cx(&0)) /\ ~(b = Cx(&0))
        ==> a * y = b * x ==> x / a = y / b`));;

let HAS_MEROMORPHIC_ORDER_COMPLEX_POWSER_VAR_POW_MUL = prove
 (`!(s:(1->num)->complex) (u0:(1->num)->complex) (k:num) (m:num)
    (c:real) (r:real).
        (!n. norm(coeff n s) <= c * r pow n) /\ &0 < r /\
        ring_powerseries complex_ring u0 /\ ~(coeff 0 u0 = Cx(&0)) /\
        s = poly_mul complex_ring
              (poly_pow complex_ring (poly_var complex_ring one) k) u0
        ==> has_meromorphic_order
              (\u. infsum (from 0) (\n. coeff n s * u pow n) / u pow m)
              (Cx(&0)) (&k - &m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `!n. norm(coeff n (u0:(1->num)->complex)) <= (c * r pow k) * r pow n`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN FIRST_ASSUM(MP_TAC o SPEC `n + k:num`) THEN
    SIMP_TAC[COEFF_POLY_VARPOW_MUL;
             ASSUME `ring_powerseries complex_ring (u0:(1->num)->complex)`;
             ARITH_RULE `~(n + k < k:num)`;
             ARITH_RULE `(n + k) - k:num = n`] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN REWRITE_TAC[REAL_POW_ADD] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN ball(Cx(&0),inv r)
        ==> infsum (from 0)
             (\n. coeff n (poly_mul complex_ring
                    (poly_pow complex_ring (poly_var complex_ring one) k)
                    (u0:(1->num)->complex)) * u pow n) =
            u pow k * infsum (from 0) (\n. coeff n u0 * u pow n)`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `poly_mul complex_ring
        (poly_pow complex_ring (poly_var complex_ring one) k)
        (u0:(1->num)->complex) =
      poly_mul complex_ring u0
        (poly_pow complex_ring (poly_var complex_ring one) k)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC POLY_MUL_SYM THEN
      ASM_MESON_TAC[RING_POWERSERIES_POW; RING_POWERSERIES_VAR];
      ALL_TAC] THEN
    MATCH_MP_TAC COMPLEX_POWSER_INFSUM_MUL_VAR_POW THEN
    MAP_EVERY EXISTS_TAC [`c * (r:real) pow k`; `r:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_EVENTUALLY_EQ THEN
  EXISTS_TAC
   `\w. ((w - Cx(&0)) pow k *
         infsum (from 0) (\n. coeff n (u0:(1->num)->complex) * w pow n)) *
        inv((w - Cx(&0)) pow m)` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `(&k - &m):int = (&k + &0) + --(&m)` SUBST1_TAC THENL
     [INT_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_MUL THEN
      REWRITE_TAC[HAS_MEROMORPHIC_ORDER_SUB_POW] THEN
      REWRITE_TAC[has_meromorphic_order] THEN
      EXISTS_TAC
       `\w. infsum (from 0) (\n. coeff n (u0:(1->num)->complex) * w pow n)` THEN
      REWRITE_TAC[INT_LE_REFL; NUM_OF_INT_OF_NUM; complex_pow;
                  COMPLEX_MUL_LID; EVENTUALLY_TRUE] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN
        EXISTS_TAC `ball(Cx(&0),inv(r:real))` THEN
        SIMP_TAC[ANALYTIC_ON_OPEN; OPEN_BALL; SING_SUBSET; CENTRE_IN_BALL;
                 REAL_LT_INV_EQ] THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`\n. coeff n (u0:(1->num)->complex)`;
                       `c * (r:real) pow k`; `r:real`]
                         COMPLEX_POWSER_BOUNDED_HOLOMORPHIC_ON_BALL) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o BETA_RULE o CONJUNCT2)];
        MP_TAC(ISPECL [`\n. coeff n (u0:(1->num)->complex)`;
                       `c * (r:real) pow k`; `r:real`; `0:num`]
                         COMPLEX_POWSER_BOUNDED_COEFF_DERIVATIVE) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[higher_complex_derivative; FACT; COMPLEX_DIV_1] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_INV THEN
      REWRITE_TAC[HAS_MEROMORPHIC_ORDER_SUB_POW]];
    REWRITE_TAC[EVENTUALLY_AT] THEN EXISTS_TAC `inv(r:real)` THEN
    ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN
    X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(w:complex) IN ball(Cx(&0),inv r)`
     (fun th -> FIRST_X_ASSUM(SUBST1_TAC o C MATCH_MP th)) THENL
     [REWRITE_TAC[IN_BALL] THEN ASM_MESON_TAC[DIST_SYM]; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_SUB_RZERO; complex_div] THEN CONV_TAC COMPLEX_RING]);;

let HAS_MEROMORPHIC_ORDER_COMPLEX_LAURENT_DIV_POW =
let cce_l2d1 = prove
 (`!(s:(1->num)->complex) (k:num) (m:num).
        s IN ring_carrier(powser_ring complex_ring (:1)) /\
        ~(coeff k s = Cx(&0)) /\
        (!j. j < k ==> coeff j s = Cx(&0))
        ==> laurent_ord complex_ring
              (ring_div (laurent_field complex_ring)
                 (laurent_embed complex_ring s)
                 (ring_pow (laurent_field complex_ring)
                    (laurent_t complex_ring) m)) = &k - &m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LRF_ORD_UNIQUE THEN
  ASM_SIMP_TAC[LAURENT_COEFF_REP; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES] THEN
  REWRITE_TAC[INT_ARITH `(&k - &m) + &m:int = &k`; INT_POS;
              NUM_OF_INT_OF_NUM] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:int` THEN DISCH_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN ASM_SIMP_TAC[INT_OF_NUM_OF_INT] THEN
  ASM_INT_ARITH_TAC) in
prove
 (`!(s:(1->num)->complex) (m:num) (c:real) (r:real).
        s IN ring_carrier(powser_ring complex_ring (:1)) /\
        ~(s = poly_0 complex_ring) /\
        (!n. norm(coeff n s) <= c * r pow n) /\ &0 < r
        ==> has_meromorphic_order
              (\u. infsum (from 0) (\n. coeff n s * u pow n) / u pow m)
              (Cx(&0))
              (laurent_ord complex_ring
                (ring_div (laurent_field complex_ring)
                   (laurent_embed complex_ring s)
                   (ring_pow (laurent_field complex_ring)
                      (laurent_t complex_ring) m)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `s:(1->num)->complex`] LRF_POWSER_FACTOR) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num`
   (X_CHOOSE_THEN `u0:(1->num)->complex` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ring_powerseries complex_ring (u0:(1->num)->complex)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(u0:(1->num)->complex) IN
      ring_carrier(powser_ring complex_ring (:1))` THEN
    SIMP_TAC[POWSER_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(coeff 0 (u0:(1->num)->complex) = Cx(&0))` ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_unit (powser_ring complex_ring (:1)) (u0:(1->num)->complex)` THEN
    SIMP_TAC[RING_UNIT_POWSER_RING; FIELD_UNIT; FIELD_COMPLEX_RING;
             COMPLEX_RING_CLAUSES; coeff; monomial_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. coeff j (s:(1->num)->complex) =
        if j < (k:num) then Cx(&0) else coeff (j - k) u0`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[COEFF_POLY_VARPOW_MUL; COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:(1->num)->complex`; `k:num`; `m:num`] cce_l2d1) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[LT_REFL; SUB_REFL];
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`s:(1->num)->complex`; `u0:(1->num)->complex`; `k:num`;
                 `m:num`; `c:real`; `r:real`]
                   HAS_MEROMORPHIC_ORDER_COMPLEX_POWSER_VAR_POW_MUL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]);;

let COMPLEX_LAURENT_CONVERGENT_ADD =
let cce_evb = prove
 (`!(P:complex->bool) (d:real).
        &0 < d /\ (!u. u IN ball(Cx(&0),d) /\ ~(u = Cx(&0)) ==> P u)
        ==> eventually P (at (Cx(&0)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EVENTUALLY_AT] THEN
  EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[IN_BALL] THEN
  ASM_MESON_TAC[DIST_SYM; DIST_NZ; DIST_REFL; REAL_LT_REFL]) in
prove
 (`!(s:(1->num)->complex) (s':(1->num)->complex) (m:num) (m':num)
    (c:real) (c':real) (r:real) (r':real).
        s IN ring_carrier(powser_ring complex_ring (:1)) /\
        s' IN ring_carrier(powser_ring complex_ring (:1)) /\
        (!n. norm(coeff n s) <= c * r pow n) /\
        (!n. norm(coeff n s') <= c' * r' pow n) /\ &0 < r /\ &0 < r'
        ==> ?s2 c2 r2.
             s2 IN ring_carrier(powser_ring complex_ring (:1)) /\
             ring_add (laurent_field complex_ring)
              (ring_div (laurent_field complex_ring)
                (laurent_embed complex_ring s)
                (ring_pow (laurent_field complex_ring)
                  (laurent_t complex_ring) m))
              (ring_div (laurent_field complex_ring)
                (laurent_embed complex_ring s')
                (ring_pow (laurent_field complex_ring)
                  (laurent_t complex_ring) m')) =
             ring_div (laurent_field complex_ring)
              (laurent_embed complex_ring s2)
              (ring_pow (laurent_field complex_ring)
                (laurent_t complex_ring) (m + m')) /\
             &0 < r2 /\ (!n. norm(coeff n s2) <= c2 * r2 pow n) /\
             eventually
              (\u. (infsum (from 0) (\n. coeff n s * u pow n) / u pow m) +
                   (infsum (from 0) (\n. coeff n s' * u pow n) / u pow m') =
                   infsum (from 0) (\n. coeff n s2 * u pow n) /
                   u pow (m + m')) (at (Cx(&0)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:(1->num)->complex`; `c:real`; `r:real`; `m:num`;
                 `m':num`] COMPLEX_POWSER_MUL_VAR_POW_BOUND) THEN
  MP_TAC(ISPECL [`s':(1->num)->complex`; `c':real`; `r':real`; `m':num`;
                 `m:num`] COMPLEX_POWSER_MUL_VAR_POW_BOUND) THEN
  ASM_REWRITE_TAC[ISPECL [`m':num`; `m:num`] ADD_SYM] THEN
  ABBREV_TAC `q1 = poly_mul complex_ring (s:(1->num)->complex)
           (poly_pow complex_ring (poly_var complex_ring one) (m':num))` THEN
  ABBREV_TAC `q2 = poly_mul complex_ring (s':(1->num)->complex)
           (poly_pow complex_ring (poly_var complex_ring one) (m:num))` THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`q1:(1->num)->complex`; `q2:(1->num)->complex`;
                 `(m:num) + (m':num)`; `(m:num) + (m':num)`;
                 `(c:real) / r pow (m':num)`; `(c':real) / r' pow (m:num)`;
                 `r:real`; `r':real`] COMPLEX_POWSER_ADD_MUL_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`poly_add complex_ring (q1:(1->num)->complex) q2`;
    `(c:real) / r pow (m':num) + (c':real) / r' pow (m:num)`;
    `max (r:real) (r':real)`] THEN
  REPEAT CONJ_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV]) THEN
    ASM_SIMP_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV; RING_POWERSERIES_ADD];
    MP_TAC(ISPECL [`complex_ring`; `s:(1->num)->complex`; `m:num`; `m':num`]
                  LRF_REP_SHIFT) THEN
    MP_TAC(ISPECL [`complex_ring`; `s':(1->num)->complex`; `m':num`; `m:num`]
                  LRF_REP_SHIFT) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING; ISPECL [`m':num`; `m:num`] ADD_SYM] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN MATCH_MP_TAC LRF_REP_ADD THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING];
    ASM_REWRITE_TAC[REAL_LT_MAX];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC cce_evb THEN
    EXISTS_TAC
     `min (inv(&2 * max (r:real) (r':real))) (min (inv r) (inv r'))` THEN
    ASM_SIMP_TAC[REAL_LT_MIN; REAL_LT_INV_EQ; REAL_LT_MAX;
                 REAL_ARITH `&0 < &2 * (x:real) <=> &0 < x`] THEN
    REWRITE_TAC[IN_BALL; REAL_LT_MIN] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_BALL]) THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]]);;

let COMPLEX_LAURENT_CONVERGENT_MUL =
let cce_evb = prove
 (`!(P:complex->bool) (d:real).
        &0 < d /\ (!u. u IN ball(Cx(&0),d) /\ ~(u = Cx(&0)) ==> P u)
        ==> eventually P (at (Cx(&0)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EVENTUALLY_AT] THEN
  EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[IN_BALL] THEN
  ASM_MESON_TAC[DIST_SYM; DIST_NZ; DIST_REFL; REAL_LT_REFL]) in
prove
 (`!(s:(1->num)->complex) (s':(1->num)->complex) (m:num) (m':num)
    (c:real) (c':real) (r:real) (r':real).
        s IN ring_carrier(powser_ring complex_ring (:1)) /\
        s' IN ring_carrier(powser_ring complex_ring (:1)) /\
        (!n. norm(coeff n s) <= c * r pow n) /\
        (!n. norm(coeff n s') <= c' * r' pow n) /\ &0 < r /\ &0 < r'
        ==> ?s2 c2 r2.
             s2 IN ring_carrier(powser_ring complex_ring (:1)) /\
             ring_mul (laurent_field complex_ring)
              (ring_div (laurent_field complex_ring)
                (laurent_embed complex_ring s)
                (ring_pow (laurent_field complex_ring)
                  (laurent_t complex_ring) m))
              (ring_div (laurent_field complex_ring)
                (laurent_embed complex_ring s')
                (ring_pow (laurent_field complex_ring)
                  (laurent_t complex_ring) m')) =
             ring_div (laurent_field complex_ring)
              (laurent_embed complex_ring s2)
              (ring_pow (laurent_field complex_ring)
                (laurent_t complex_ring) (m + m')) /\
             &0 < r2 /\ (!n. norm(coeff n s2) <= c2 * r2 pow n) /\
             eventually
              (\u. (infsum (from 0) (\n. coeff n s * u pow n) / u pow m) *
                   (infsum (from 0) (\n. coeff n s' * u pow n) / u pow m') =
                   infsum (from 0) (\n. coeff n s2 * u pow n) /
                   u pow (m + m')) (at (Cx(&0)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:(1->num)->complex`; `s':(1->num)->complex`; `m:num`;
                 `m':num`; `c:real`; `c':real`; `r:real`; `r':real`]
                COMPLEX_POWSER_ADD_MUL_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`poly_mul complex_ring (s:(1->num)->complex) s'`; `(c:real) * c'`;
    `&2 * max (r:real) (r':real)`] THEN
  REPEAT CONJ_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV]) THEN
    ASM_SIMP_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV;
                 RING_POWERSERIES_MUL];
    MATCH_MP_TAC LRF_REP_MUL THEN ASM_REWRITE_TAC[FIELD_COMPLEX_RING];
    ASM_REWRITE_TAC[REAL_LT_MAX; REAL_ARITH `&0 < &2 * (x:real) <=> &0 < x`];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC cce_evb THEN
    EXISTS_TAC `inv(&2 * max (r:real) (r':real))` THEN
    ASM_SIMP_TAC[REAL_LT_INV_EQ; REAL_LT_MAX;
                 REAL_ARITH `&0 < &2 * (x:real) <=> &0 < x`]]);;

let MEROMORPHIC_EVENTUALLY_ZERO_ON_CONNECTED =
let cce_bev = prove
 (`!(Q:complex->bool) (c:complex) (d:real).
        (!w. &0 < dist(w,c) /\ dist(w,c) < d ==> Q w)
        ==> !x. x IN ball(c,d) ==> eventually Q (at x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `x:complex` THEN
  REWRITE_TAC[IN_BALL; EVENTUALLY_AT] THEN DISCH_TAC THEN
  ASM_CASES_TAC `x:complex = c` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN EXISTS_TAC `d:real` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[DIST_REFL]) THEN ASM_MESON_TAC[];
    EXISTS_TAC `min (dist(x:complex,c)) ((d:real) - dist(x,c))` THEN
    REWRITE_TAC[REAL_LT_MIN; REAL_SUB_LT] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[DIST_POS_LT; DIST_SYM];
      X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY UNDISCH_TAC
       [`dist(w:complex,x) < dist(x,c)`;
        `dist(w:complex,x) < (d:real) - dist(x,c)`] THEN
      NORM_ARITH_TAC]]) in
prove
 (`!(h:complex->complex) s a b.
        connected s /\ (!z. z IN s ==> meromorphic_at h z) /\
        a IN s /\ b IN s /\ eventually (\u. h u = Cx(&0)) (at a)
        ==> eventually (\u. h u = Cx(&0)) (at b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\z:complex. eventually (\u. (h:complex->complex) u = Cx(&0)) (at z)`;
    `s:complex->bool`] CONNECTED_INDUCTION_SIMPLE) THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPECL [`a:complex`; `b:complex`]) THEN
    ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `c:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?Q:complex->bool. (Q = (\u. (h:complex->complex) u = Cx(&0)) \/
                       Q = (\u. ~(h u = Cx(&0)))) /\ eventually Q (at c)`
  MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `c:complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(DISJ_CASES_THEN MP_TAC o MATCH_MP MEROMORPHIC_AT_CASES) THENL
     [DISCH_TAC THEN EXISTS_TAC `\u. (h:complex->complex) u = Cx(&0)` THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `n:int` (MP_TAC o
        MATCH_MP HAS_MEROMORPHIC_ORDER_EVENTUALLY_NONZERO)) THEN
      DISCH_TAC THEN EXISTS_TAC `\u. ~((h:complex->complex) u = Cx(&0))` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:complex->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [EVENTUALLY_AT]) THEN
  EXISTS_TAC `s INTER ball(c:complex,d)` THEN
  ASM_SIMP_TAC[OPEN_IN_OPEN_INTER; OPEN_BALL; IN_INTER; CENTRE_IN_BALL] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP cce_bev) THEN
  MAP_EVERY X_GEN_TAC [`x:complex`; `y:complex`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[];
    MP_TAC(ISPECL [`at (x:complex)`; `\u. (h:complex->complex) u = Cx(&0)`;
                   `\u. ~((h:complex->complex) u = Cx(&0))`]
      EVENTUALLY_AND) THEN
    ASM_SIMP_TAC[TAUT `!p. (p /\ ~p) <=> F`; EVENTUALLY_FALSE;
                 TRIVIAL_LIMIT_AT]]);;

let MEROMORPHIC_EVENTUALLY_EQ_ON_CONNECTED = prove
 (`!(f:complex->complex) (g:complex->complex) s a b.
        connected s /\
        (!z. z IN s ==> meromorphic_at f z /\ meromorphic_at g z) /\
        a IN s /\ b IN s /\ eventually (\u. f u = g u) (at a)
        ==> eventually (\u. f u = g u) (at b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\u. (f:complex->complex) u + --Cx(&1) * g u`;
                 `s:complex->bool`; `a:complex`; `b:complex`]
                   MEROMORPHIC_EVENTUALLY_ZERO_ON_CONNECTED) THEN
  BETA_TAC THEN
  REWRITE_TAC[COMPLEX_RING `x + --Cx(&1) * y = Cx(&0) <=> x = y`] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC MEROMORPHIC_AT_ADD THEN ASM_SIMP_TAC[ETA_AX] THEN
  MP_TAC(ISPECL [`\w:complex. --Cx(&1)`; `g:complex->complex`; `z:complex`]
    MEROMORPHIC_AT_MUL) THEN
  ASM_SIMP_TAC[MEROMORPHIC_AT_ANALYTIC; ANALYTIC_ON_CONST]);;

let CURVE_PLACE_OF_MEROMORPHIC_ORDER =
let cce_l5a = prove
 (`!(l:B ring) (h:complex->B) (G:B->complex->complex) (z:complex).
    field_extension (complex_ring,l) h /\
    (!f. f IN ring_carrier l ==> meromorphic_at (G f) z) /\
    (!f f'. f IN ring_carrier l /\ f' IN ring_carrier l
          ==> eventually (\u. G (ring_mul l f f') u = G f u * G f' u) (at z)) /\
    (!c. eventually (\u. G (h c) u = c) (at z))
    ==> !f. f IN ring_carrier l /\ ~(f = ring_0 l)
            ==> ?k. has_meromorphic_order (G f) z k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[field_extension; ring_monomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "mer")
     (CONJUNCTS_THEN2 (LABEL_TAC "mul") (LABEL_TAC "con")))) THEN
  X_GEN_TAC `f:B` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_mul l (f:B) (ring_inv l f) = (h:complex->B) (Cx(&1))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_MUL_RINV] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv l (f:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  USE_THEN "mul" (MP_TAC o C MATCH_MP
    (CONJ (ASSUME `(f:B) IN ring_carrier l`)
          (ASSUME `ring_inv l (f:B) IN ring_carrier l`))) THEN
  USE_THEN "con" (MP_TAC o SPEC `Cx(&1)`) THEN
  USE_THEN "mer" (MP_TAC o C MATCH_MP (ASSUME `(f:B) IN ring_carrier l`)) THEN
  REWRITE_TAC[ASSUME
   `ring_mul l (f:B) (ring_inv l f) = (h:complex->B) (Cx(&1))`] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC (fun th -> REWRITE_TAC[th]) o
             MATCH_MP MEROMORPHIC_AT_CASES) THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `eventually (\u:complex. F) (at z)` MP_TAC THENL
   [POP_ASSUM MP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    REWRITE_TAC[] THEN X_GEN_TAC `x:complex` THEN STRIP_TAC THEN
    SUBGOAL_THEN `Cx(&1) = Cx(&0)` MP_TAC THENL
     [ASM_SMT_TAC[COMPLEX_MUL_LZERO];
      REWRITE_TAC[CX_INJ] THEN REAL_ARITH_TAC];
    REWRITE_TAC[EVENTUALLY_FALSE; TRIVIAL_LIMIT_AT]]) in
prove
 (`!(l:B ring) (h:complex->B) (t:B) (G:B->complex->complex) (z:complex).
    field_extension (complex_ring,l) h /\ t IN ring_carrier l /\
    (!f. f IN ring_carrier l ==> meromorphic_at (G f) z) /\
    (!f f'. f IN ring_carrier l /\ f' IN ring_carrier l
          ==> eventually (\u. G (ring_add l f f') u = G f u + G f' u) (at z)) /\
    (!f f'. f IN ring_carrier l /\ f' IN ring_carrier l
          ==> eventually (\u. G (ring_mul l f f') u = G f u * G f' u) (at z)) /\
    (!c. eventually (\u. G (h c) u = c) (at z)) /\
    eventually (\u. G t u = u) (at z)
    ==> ?w. curve_place (complex_ring,l) h w /\
            curve_ord l w (ring_sub l t (h z)) = &1 /\
            !f. f IN ring_carrier l /\ ~(f = ring_0 l)
                ==> has_meromorphic_order (G f) z (curve_ord l w f)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fe")
   (CONJUNCTS_THEN2 (LABEL_TAC "tin")
   (CONJUNCTS_THEN2 (LABEL_TAC "mer")
   (CONJUNCTS_THEN2 (LABEL_TAC "add")
   (CONJUNCTS_THEN2 (LABEL_TAC "mul")
   (CONJUNCTS_THEN2 (LABEL_TAC "con") (LABEL_TAC "tl"))))))) THEN
  MP_TAC(SPECL [`l:B ring`; `h:complex->B`; `G:B->complex->complex`;
                `z:complex`] cce_l5a) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_THEN `nu:B->int` (LABEL_TAC "nuo") o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
  USE_THEN "fe" (fun th ->
    let th' = REWRITE_RULE[field_extension] th in
    let mth = CONJUNCT2(CONJUNCT2 th') in
    LABEL_TAC "fl" (CONJUNCT1(CONJUNCT2 th')) THEN LABEL_TAC "mono" mth THEN
    LABEL_TAC "hom" (CONJUNCT1(REWRITE_RULE[ring_monomorphism] mth))) THEN
  SUBGOAL_THEN `!c. (h:complex->B) c IN ring_carrier l` (LABEL_TAC "hin")
  THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `complex_ring` THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub l t ((h:complex->B) z) IN ring_carrier l`
  (LABEL_TAC "sin") THENL
   [MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `eventually (\u. (G:B->complex->complex) (ring_sub l t ((h:complex->B) z))
                    u = u - z) (at (z:complex))`
  (LABEL_TAC "sev") THENL
   [SUBGOAL_THEN `ring_sub l t ((h:complex->B) z) = ring_add l t (h(--z))`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_sub] THEN AP_TERM_TAC THEN
      USE_THEN "hom" (fun th ->
        MP_TAC(SPEC `z:complex` (MATCH_MP RING_HOMOMORPHISM_NEG th))) THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    USE_THEN "hin" (fun th1 -> USE_THEN "tin" (fun th2 ->
      USE_THEN "add" (MP_TAC o C MATCH_MP
        (CONJ th2 (SPEC `--(z:complex)` th1))))) THEN
    USE_THEN "tl" MP_TAC THEN
    USE_THEN "con" (MP_TAC o SPEC `--(z:complex)`) THEN
    REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    REWRITE_TAC[] THEN X_GEN_TAC `u:complex` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `has_meromorphic_order
     ((G:B->complex->complex) (ring_sub l t ((h:complex->B) z))) z (&1)`
  (LABEL_TAC "sord") THENL
   [MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_EVENTUALLY_EQ THEN
    EXISTS_TAC `\w:complex. (w - z) pow 1` THEN
    REWRITE_TAC[HAS_MEROMORPHIC_ORDER_SUB_POW] THEN
    USE_THEN "sev" MP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    REWRITE_TAC[COMPLEX_POW_1] THEN
    X_GEN_TAC `u:complex` THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_sub l t ((h:complex->B) z) = ring_0 l)`
  (LABEL_TAC "snz") THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `eventually (\u:complex. F) (at z)` MP_TAC THENL
     [USE_THEN "sord"
       (MP_TAC o MATCH_MP HAS_MEROMORPHIC_ORDER_EVENTUALLY_NONZERO) THEN
      POP_ASSUM SUBST1_TAC THEN
      USE_THEN "hom" (fun th -> REWRITE_TAC[SYM(REWRITE_RULE
        [COMPLEX_RING_CLAUSES] (MATCH_MP RING_HOMOMORPHISM_0 th))]) THEN
      USE_THEN "con" (MP_TAC o SPEC `Cx(&0)`) THEN
      REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
      REWRITE_TAC[] THEN
      X_GEN_TAC `u:complex` THEN CONV_TAC TAUT;
      REWRITE_TAC[EVENTUALLY_FALSE; TRIVIAL_LIMIT_AT]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(nu:B->int) (ring_sub l t ((h:complex->B) z)) = &1`
  (LABEL_TAC "nus") THENL
   [MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`(G:B->complex->complex) (ring_sub l t ((h:complex->B) z))`;
      `z:complex`] THEN
    USE_THEN "sord" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "nuo" MATCH_MP_TAC THEN
    USE_THEN "sin" (fun th -> REWRITE_TAC[th]) THEN USE_THEN "snz" ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `nu:B->int`]
         CURVE_PLACE_ORDER_MAP) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "fe" ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `ring_mul l (x:B) y IN ring_carrier l /\
                    ~(ring_mul l x y = ring_0 l)` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0]; ALL_TAC] THEN
      MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_UNIQUE THEN
      MAP_EVERY EXISTS_TAC
       [`\w. (G:B->complex->complex) x w * G y w`; `z:complex`] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_EVENTUALLY_EQ THEN
        EXISTS_TAC `(G:B->complex->complex) (ring_mul l x y)` THEN
        CONJ_TAC THENL
         [USE_THEN "nuo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[] THEN USE_THEN "mul" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[]];
        MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_MUL THEN REWRITE_TAC[ETA_AX] THEN
        CONJ_TAC THEN
        USE_THEN "nuo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `ring_add l (x:B) y IN ring_carrier l` ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
      MP_TAC(ISPECL [`(G:B->complex->complex) x`; `(G:B->complex->complex) y`;
                     `z:complex`; `(nu:B->int) x`; `(nu:B->int) y`]
             HAS_MEROMORPHIC_ORDER_ADD_GE) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN USE_THEN "nuo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(DISJ_CASES_THEN2 MP_TAC
        (X_CHOOSE_THEN `p:int` STRIP_ASSUME_TAC)) THENL
       [MP_TAC(ISPECL [`(G:B->complex->complex) (ring_add l x y)`;
                       `z:complex`; `(nu:B->int) (ring_add l x y)`]
               HAS_MEROMORPHIC_ORDER_EVENTUALLY_NONZERO) THEN
        ANTS_TAC THENL
         [USE_THEN "nuo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        USE_THEN "add" (MP_TAC o C MATCH_MP
          (CONJ (ASSUME `(x:B) IN ring_carrier l`)
                (ASSUME `(y:B) IN ring_carrier l`))) THEN
        REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN DISCH_TAC THEN
        SUBGOAL_THEN `eventually (\u:complex. F) (at z)` MP_TAC THENL
         [POP_ASSUM MP_TAC THEN
          MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
          REWRITE_TAC[] THEN X_GEN_TAC `u:complex` THEN STRIP_TAC THEN
          UNDISCH_TAC
           `~((G:B->complex->complex) (ring_add l x y) u = Cx(&0))` THEN
          ASM_REWRITE_TAC[];
          REWRITE_TAC[EVENTUALLY_FALSE; TRIVIAL_LIMIT_AT]];
        SUBGOAL_THEN `(nu:B->int) (ring_add l x y) = p` SUBST1_TAC THENL
         [MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_UNIQUE THEN
          MAP_EVERY EXISTS_TAC
           [`\w. (G:B->complex->complex) x w + G y w`; `z:complex`] THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_EVENTUALLY_EQ THEN
            EXISTS_TAC `(G:B->complex->complex) (ring_add l x y)` THEN
            CONJ_TAC THENL
             [USE_THEN "nuo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
              REWRITE_TAC[] THEN USE_THEN "add" MATCH_MP_TAC THEN
              ASM_REWRITE_TAC[]];
            FIRST_ASSUM ACCEPT_TAC];
          FIRST_ASSUM ACCEPT_TAC]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `c:complex` THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN DISCH_TAC THEN
      SUBGOAL_THEN `~((h:complex->B) c = ring_0 l)` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
                       `c:complex`] RING_MONOMORPHISM_EQ_0) THEN
        ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
        ALL_TAC] THEN
      MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_UNIQUE THEN
      MAP_EVERY EXISTS_TAC [`\w:complex. (c:complex)`; `z:complex`] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_EVENTUALLY_EQ THEN
        EXISTS_TAC `(G:B->complex->complex) ((h:complex->B) c)` THEN
        CONJ_TAC THENL
         [USE_THEN "nuo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[] THEN USE_THEN "con" MATCH_ACCEPT_TAC];
        MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_CONST THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    EXISTS_TAC `ring_sub l t ((h:complex->B) z)` THEN
    USE_THEN "sin" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "snz" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "nus" (fun th -> REWRITE_TAC[th]) THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B->bool` (X_CHOOSE_THEN `e:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "nuw")))))) THEN
  SUBGOAL_THEN `~(&e:int = --(&1))` ASSUME_TAC THENL
   [MP_TAC(SPEC `e:num` INT_POS) THEN INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `e = 1 /\ curve_ord l (w:B->bool) (ring_sub l t ((h:complex->B) z)) = &1`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "sin" (fun th1 -> USE_THEN "snz" (fun th2 ->
      USE_THEN "nuw" (MP_TAC o C MATCH_MP (CONJ th1 th2)))) THEN
    USE_THEN "nus" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    ASM_REWRITE_TAC[INT_MUL_EQ_1; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  EXISTS_TAC `w:B->bool` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `f:B` THEN STRIP_TAC THEN
  SUBGOAL_THEN `curve_ord l (w:B->bool) f = (nu:B->int) f` SUBST1_TAC THENL
   [USE_THEN "nuw" (MP_TAC o C MATCH_MP
      (CONJ (ASSUME `(f:B) IN ring_carrier l`)
            (ASSUME `~((f:B) = ring_0 l)`))) THEN
    ASM_REWRITE_TAC[INT_MUL_LID] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
    USE_THEN "nuo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let CURVE_LAURENT_EMBEDDING_POWSER_ALGEBRAIC =
let cce_alga = prove
 (`!(l:B ring) (h:complex->B) x v t y.
      field_extension (complex_ring,l) h /\
      transcendental_over (complex_ring,l) h x /\
      finite_extension
       (subfield_generated l
         (x INSERT IMAGE h (ring_carrier complex_ring)),l) I /\
      curve_place (complex_ring,l) h v /\
      t IN ring_carrier l /\ curve_ord l v t = &1 /\ y IN ring_carrier l
      ==> transcendental_over (complex_ring,l) h t /\
          algebraic_over (poly_ring complex_ring (:1),l)
                         (poly_extend (complex_ring,l) h (\w:1. t)) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[TRANSCENDENTAL_OVER_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `transcendental_over (complex_ring,l) (h:complex->B) t`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_ORD_TRANSCENDENTAL THEN EXISTS_TAC `v:B->bool` THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebraic_over (subring_generated l ((t:B) INSERT
      IMAGE (h:complex->B) (ring_carrier complex_ring)),l) I (y:B)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:B->B`; `l:B ring`; `l:B ring`;
     `(t:B) INSERT IMAGE (h:complex->B) (ring_carrier complex_ring)`;
     `y:B`] ALGEBRAIC_OVER_SUBFIELD_SUBRING_GENERATED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[field_extension; RING_MONOMORPHISM_I];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `x:B`; `t:B`]
      FUNCTION_FIELD_FINITE_TRANSCENDENTAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
    REWRITE_TAC[ALGEBRAIC_EXTENSION] THEN
    DISCH_THEN(MP_TAC o SPEC `y:B` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[algebraic_over];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring complex_ring (:1)) /\
        poly_extend (complex_ring,l) (h:complex->B) (\w:1. t) p = ring_0 l
        ==> p = ring_0(poly_ring complex_ring (:1))` ASSUME_TAC THENL
   [UNDISCH_TAC `transcendental_over (complex_ring,l) (h:complex->B) t` THEN
    REWRITE_TAC[transcendental_over; algebraic_over] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring complex_ring (:1),l)
      (poly_extend (complex_ring,l) (h:complex->B) (\w:1. t))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_isomorphism (poly_ring complex_ring (:1),
      subring_generated l ((t:B) INSERT
        IMAGE (h:complex->B) (ring_carrier complex_ring)))
      (poly_extend (complex_ring,l) h (\w:1. t))` ASSUME_TAC THENL
   [REWRITE_TAC[RING_ISOMORPHISM_ALT; CONJUNCT2 SUBRING_GENERATED] THEN
    ASM_SIMP_TAC[IMAGE_POLY_EXTEND_1] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN FIRST_ASSUM MATCH_ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebraic_over (poly_ring complex_ring (:1),l)
      (poly_extend (complex_ring,l) (h:complex->B) (\w:1. t)) (y:B)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`poly_extend (complex_ring,l) (h:complex->B) (\w:1. t)`;
     `I:B->B`; `poly_ring complex_ring (:1)`;
     `subring_generated l ((t:B) INSERT
        IMAGE (h:complex->B) (ring_carrier complex_ring))`;
     `l:B ring`; `y:B`] ALGEBRAIC_OVER_ISOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[I_O_ID] THEN ANTS_TAC THENL
     [REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION]; REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]) in
prove
 (`!(l:B ring) (h:complex->B) x v t psi y s.
      field_extension (complex_ring,l) h /\
      transcendental_over (complex_ring,l) h x /\
      finite_extension
       (subfield_generated l
         (x INSERT IMAGE h (ring_carrier complex_ring)),l) I /\
      curve_place (complex_ring,l) h v /\
      t IN ring_carrier l /\ curve_ord l v t = &1 /\
      ring_homomorphism (l,laurent_field complex_ring) psi /\
      (!c. c IN ring_carrier complex_ring
           ==> psi (h c) =
               laurent_embed complex_ring (poly_const complex_ring c)) /\
      psi t = laurent_t complex_ring /\
      y IN ring_carrier l /\
      s IN ring_carrier (powser_ring complex_ring (:1)) /\
      psi y = laurent_embed complex_ring s
      ==> algebraic_over (poly_ring complex_ring (:1),
                          powser_ring complex_ring (:1)) I s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`l:B ring`; `h:complex->B`; `x:B`; `v:B->bool`; `t:B`;
                `y:B`] cce_alga) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `field(laurent_field complex_ring) /\
    ring_monomorphism(powser_ring complex_ring (:1),laurent_field complex_ring)
                     (laurent_embed complex_ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[LRF_BASICS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring complex_ring (:1),l)
      (poly_extend (complex_ring,l) (h:complex->B) (\w:1. t))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism ((l:B ring),laurent_field complex_ring) psi`
  ASSUME_TAC THENL
   [MP_TAC(MATCH_MP FIELD_HOMOMORPHISM_IMP_MONOMORPHISM (CONJ
     (ASSUME `ring_homomorphism ((l:B ring),laurent_field complex_ring) psi`)
     (ASSUME `field (l:B ring)`))) THEN
    MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 l:B`) THEN
    REWRITE_TAC[RING_1; MATCH_MP RING_HOMOMORPHISM_1
     (ASSUME `ring_homomorphism ((l:B ring),laurent_field complex_ring) psi`)]
    THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebraic_over (poly_ring complex_ring (:1),laurent_field complex_ring)
      (psi o poly_extend (complex_ring,l) (h:complex->B) (\w:1. t))
      (psi (y:B))` ASSUME_TAC THENL
   [MP_TAC(MATCH_MP ALGEBRAIC_OVER_MONOMORPHIC_IMAGE (CONJ
     (ASSUME `(y:B) IN ring_carrier l`) (CONJ (ASSUME
     `ring_homomorphism (poly_ring complex_ring (:1),l)
       (poly_extend (complex_ring,l) (h:complex->B) (\w:1. t))`) (ASSUME
     `ring_monomorphism ((l:B ring),laurent_field complex_ring) psi`)))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring complex_ring (:1),
                       powser_ring complex_ring (:1)) I` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[POLY_RING_AS_SUBRING] THEN
    REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION];
    ALL_TAC] THEN
  MP_TAC(MATCH_MP ALGEBRAIC_OVER_MONOMORPHIC_IMAGE (CONJ
   (ASSUME `s IN ring_carrier (powser_ring complex_ring (:1))`) (CONJ (ASSUME
   `ring_homomorphism (poly_ring complex_ring (:1),
                       powser_ring complex_ring (:1)) I`) (ASSUME
   `ring_monomorphism(powser_ring complex_ring (:1),laurent_field complex_ring)
                     (laurent_embed complex_ring)`)))) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  UNDISCH_TAC `psi (y:B) = laurent_embed complex_ring s` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC ALGEBRAIC_OVER_EQ THEN
  EXISTS_TAC `(psi:B->((1->num)->complex)#((1->num)->complex)->bool) o
              poly_extend (complex_ring,l) (h:complex->B) (\w:1. t)` THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring complex_ring (:1),laurent_field complex_ring)
      ((psi:B->((1->num)->complex)#((1->num)->complex)->bool) o
       poly_extend (complex_ring,l) (h:complex->B) (\w:1. t)) /\
    ring_homomorphism (complex_ring,laurent_field complex_ring)
      ((psi:B->((1->num)->complex)#((1->num)->complex)->bool) o
       (h:complex->B)) /\
    ring_homomorphism (poly_ring complex_ring (:1),laurent_field complex_ring)
      (laurent_embed complex_ring)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`poly_ring complex_ring (:1)`;
                     `powser_ring complex_ring (:1)`;
                     `laurent_field complex_ring`;
                     `I:((1->num)->complex)->((1->num)->complex)`;
                     `laurent_embed complex_ring`]
             RING_HOMOMORPHISM_COMPOSE) THEN
      ASM_SIMP_TAC[I_O_ID; RING_MONOMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `p:(1->num)->complex` THEN DISCH_TAC THEN
  REWRITE_TAC[I_O_ID] THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `poly_extend (complex_ring,laurent_field complex_ring)
    ((psi:B->((1->num)->complex)#((1->num)->complex)->bool) o
     (h:complex->B)) (\w:1. laurent_t complex_ring) p` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(ISPECL
     [`complex_ring`; `laurent_field complex_ring`; `(:1)`;
      `(psi:B->((1->num)->complex)#((1->num)->complex)->bool) o (h:complex->B)`;
      `\w:1. laurent_t complex_ring`; `laurent_embed complex_ring`]
     POLY_EXTEND_UNIQUE);
    MATCH_MP_TAC(ISPECL
     [`complex_ring`; `laurent_field complex_ring`; `(:1)`;
      `(psi:B->((1->num)->complex)#((1->num)->complex)->bool) o (h:complex->B)`;
      `\w:1. laurent_t complex_ring`;
      `(psi:B->((1->num)->complex)#((1->num)->complex)->bool) o
       poly_extend (complex_ring,l) (h:complex->B) (\w:1. t)`]
     POLY_EXTEND_UNIQUE)] THEN
  ASM_SIMP_TAC[o_THM; POLY_EXTEND_CONST; POLY_EXTEND_VAR; IN_UNIV] THEN
  REWRITE_TAC[laurent_t] THEN MESON_TAC[one]);;

let CURVE_LAURENT_EMBEDDING_POWSER_BOUNDED =
let cce_l3 = prove
 (`!(q:(1->num)->complex).
    algebraic_over (poly_ring complex_ring (:1),powser_ring complex_ring (:1))
                   I q
    ==> ?(c:real) (r:real). &0 < r /\ !n. norm(coeff n q) <= c * r pow n`,
  GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPLEX_POWSER_ALGEBRAIC_COEFF_BOUND) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` (X_CHOOSE_TAC `d:real`)) THEN
  EXISTS_TAC `abs(c:real)` THEN EXISTS_TAC `abs(d:real) + &1` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `abs((c:real) * (d:real) pow n)` THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN REAL_ARITH_TAC;
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN REAL_ARITH_TAC]) in
let cce_divmul = prove
 (`!(fl:A ring) a b.
     field fl /\ a IN ring_carrier fl /\ b IN ring_carrier fl /\
     ~(b = ring_0 fl)
     ==> ring_mul fl (ring_div fl a b) b = a`,
  REPEAT STRIP_TAC THEN FIELD_TAC) in
prove
 (`!(l:B ring) (h:complex->B) x v t psi f.
      field_extension (complex_ring,l) h /\
      transcendental_over (complex_ring,l) h x /\
      finite_extension
       (subfield_generated l
         (x INSERT IMAGE h (ring_carrier complex_ring)),l) I /\
      curve_place (complex_ring,l) h v /\
      t IN ring_carrier l /\ curve_ord l v t = &1 /\
      ring_homomorphism (l,laurent_field complex_ring) psi /\
      (!c. c IN ring_carrier complex_ring
           ==> psi (h c) =
               laurent_embed complex_ring (poly_const complex_ring c)) /\
      psi t = laurent_t complex_ring /\
      f IN ring_carrier l
      ==> ?s m c r. s IN ring_carrier (powser_ring complex_ring (:1)) /\
                    psi f = ring_div (laurent_field complex_ring)
                              (laurent_embed complex_ring s)
                              (ring_pow (laurent_field complex_ring)
                                        (laurent_t complex_ring) m) /\
                    &0 < r /\ !n. norm(coeff n s) <= c * r pow n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN
   `field(laurent_field complex_ring) /\
    ring_monomorphism(powser_ring complex_ring (:1),laurent_field complex_ring)
                     (laurent_embed complex_ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[LRF_BASICS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(psi:B->((1->num)->complex)#((1->num)->complex)->bool) f IN
    ring_carrier(laurent_field complex_ring)`
  ASSUME_TAC THENL
   [MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [ring_homomorphism] (ASSUME
     `ring_homomorphism ((l:B ring),laurent_field complex_ring) psi`))) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`;
                 `(psi:B->((1->num)->complex)#((1->num)->complex)->bool) f`]
          LAURENT_REP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(1->num)->complex`
   (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`s:(1->num)->complex`; `m:num`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC cce_l3 THEN
  MP_TAC(SPECL [`l:B ring`; `h:complex->B`; `x:B`; `v:B->bool`; `t:B`;
                `psi:B->((1->num)->complex)#((1->num)->complex)->bool`;
                `ring_mul l (f:B) (ring_pow l (t:B) m)`;
                `s:(1->num)->complex`] CURVE_LAURENT_EMBEDDING_POWSER_ALGEBRAIC)
                  THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_POW; MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
    `ring_homomorphism ((l:B ring),laurent_field complex_ring) psi`);
    MATCH_MP RING_HOMOMORPHISM_POW (ASSUME
    `ring_homomorphism ((l:B ring),laurent_field complex_ring) psi`)] THEN
  MP_TAC(ISPECL [`complex_ring`; `m:num`] LRF_T_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC cce_divmul THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [ring_homomorphism]
   (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM (ASSUME
    `ring_monomorphism(powser_ring complex_ring (:1),
                       laurent_field complex_ring)
                      (laurent_embed complex_ring)`)))) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

let CURVE_MEROMORPHIC_REALIZATION =
let cce_l4law = prove
 (`!(l:B ring) (h:complex->B) (t:B) (G:B->complex->complex) (rho:real).
        &0 < rho /\ (!c. h c IN ring_carrier l) /\ t IN ring_carrier l /\
        (!f z. f IN ring_carrier l /\ z IN ball(Cx(&0),rho)
               ==> meromorphic_at (G f) z) /\
        (!f f'. f IN ring_carrier l /\ f' IN ring_carrier l
                ==> eventually (\u. G (ring_add l f f') u = G f u + G f' u)
                               (at (Cx(&0)))) /\
        (!f f'. f IN ring_carrier l /\ f' IN ring_carrier l
                ==> eventually (\u. G (ring_mul l f f') u = G f u * G f' u)
                               (at (Cx(&0)))) /\
        (!c. eventually (\u. G (h c) u = c) (at (Cx(&0)))) /\
        eventually (\u. G t u = u) (at (Cx(&0)))
        ==> !z. z IN ball(Cx(&0),rho)
                ==> (!f f'. f IN ring_carrier l /\ f' IN ring_carrier l
                            ==> eventually
                                 (\u. G (ring_add l f f') u = G f u + G f' u)
                                 (at z)) /\
                    (!f f'. f IN ring_carrier l /\ f' IN ring_carrier l
                            ==> eventually
                                 (\u. G (ring_mul l f f') u = G f u * G f' u)
                                 (at z)) /\
                    (!c. eventually (\u. G (h c) u = c) (at z)) /\
                    eventually (\u. G t u = u) (at z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!(p:complex->complex) (q:complex->complex).
      (!w. w IN ball(Cx(&0),rho) ==> meromorphic_at p w /\ meromorphic_at q w)
      /\ eventually (\u. p u = q u) (at (Cx(&0)))
      ==> eventually (\u. p u = q u) (at z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MEROMORPHIC_EVENTUALLY_EQ_ON_CONNECTED
     THEN
    MAP_EVERY EXISTS_TAC [`ball(Cx(&0),rho)`; `Cx(&0)`] THEN
    ASM_REWRITE_TAC[CONNECTED_BALL; CENTRE_IN_BALL];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL; MEROMORPHIC_AT_ADD; MEROMORPHIC_AT_MUL;
               MEROMORPHIC_AT_ANALYTIC; ANALYTIC_ON_CONST; ANALYTIC_ON_ID;
               ETA_AX]) in
let cce_evb = prove
 (`!(P:complex->bool) (d:real).
        &0 < d /\ (!u. u IN ball(Cx(&0),d) /\ ~(u = Cx(&0)) ==> P u)
        ==> eventually P (at (Cx(&0)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EVENTUALLY_AT] THEN
  EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[IN_BALL] THEN
  ASM_MESON_TAC[DIST_SYM; DIST_NZ; DIST_REFL; REAL_LT_REFL]) in
let cce_e1 = prove
 (`!(s:(1->num)->complex) (s':(1->num)->complex) (m:num) (m':num)
    (c:real) (c':real) (r:real) (r':real).
        s IN ring_carrier(powser_ring complex_ring (:1)) /\
        s' IN ring_carrier(powser_ring complex_ring (:1)) /\
        ring_div (laurent_field complex_ring) (laurent_embed complex_ring s)
          (ring_pow (laurent_field complex_ring) (laurent_t complex_ring) m) =
        ring_div (laurent_field complex_ring) (laurent_embed complex_ring s')
          (ring_pow (laurent_field complex_ring) (laurent_t complex_ring) m') /\
        (!n. norm(coeff n s) <= c * r pow n) /\
        (!n. norm(coeff n s') <= c' * r' pow n) /\ &0 < r /\ &0 < r'
        ==> eventually
             (\u. infsum (from 0) (\n. coeff n s * u pow n) / u pow m =
                  infsum (from 0) (\n. coeff n s' * u pow n) / u pow m')
             (at (Cx(&0)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC cce_evb THEN
  EXISTS_TAC `min (inv(r:real)) (inv(r':real))` THEN
  ASM_SIMP_TAC[REAL_LT_MIN; REAL_LT_INV_EQ] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC COMPLEX_LAURENT_DIV_POW_EQ_INFSUM THEN
  MAP_EVERY EXISTS_TAC [`c:real`; `c':real`; `r:real`; `r':real`] THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_BALL; REAL_LT_MIN]) THEN
  ASM_REWRITE_TAC[IN_BALL]) in
let cce_evtac =
  REPEAT(FIRST_X_ASSUM(MP_TAC o check
    (can (term_match [] `eventually (p:complex->bool) (at (Cx(&0)))`) o
     concl))) THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  SIMP_TAC[] THEN MESON_TAC[] in
let cce_eE = prove
 (`!(l:B ring) psi (E:B->(complex->complex)->bool).
      ring_homomorphism (l,laurent_field complex_ring) psi /\
      (!f g. E f g <=>
             ?s m c r. s IN ring_carrier(powser_ring complex_ring (:1)) /\
                       psi f = ring_div (laurent_field complex_ring)
                                 (laurent_embed complex_ring s)
                                 (ring_pow (laurent_field complex_ring)
                                           (laurent_t complex_ring) m) /\
                       &0 < r /\ (!n. norm(coeff n s) <= c * r pow n) /\
                       eventually
                        (\u. g u = infsum (from 0) (\n. coeff n s * u pow n) /
                                   u pow m) (at (Cx(&0))))
      ==> (!f g g'. E f g /\ E f g'
                    ==> eventually (\u. g u = g' u) (at (Cx(&0)))) /\
          (!f g g'. E f g /\ eventually (\u. g u = g' u) (at (Cx(&0)))
                    ==> E f g') /\
          (!f f' g g'. f IN ring_carrier l /\ f' IN ring_carrier l /\
                       E f g /\ E f' g'
                       ==> E (ring_add l f f') (\u. g u + g' u) /\
                           E (ring_mul l f f') (\u. g u * g' u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_ADD th) THEN
                        ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th)) THEN
  REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `s:(1->num)->complex` (X_CHOOSE_THEN `m:num`
       (X_CHOOSE_THEN `c:real` (X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC))))
     (X_CHOOSE_THEN `s':(1->num)->complex` (X_CHOOSE_THEN `m':num`
      (X_CHOOSE_THEN `c':real` (X_CHOOSE_THEN `r':real` STRIP_ASSUME_TAC)))))
    THEN
    MP_TAC(ISPECL [`s:(1->num)->complex`; `s':(1->num)->complex`; `m:num`;
                   `m':num`; `c:real`; `c':real`; `r:real`; `r':real`]
                  cce_e1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN cce_evtac;
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `s:(1->num)->complex` (X_CHOOSE_THEN `m:num`
       (X_CHOOSE_THEN `c:real` (X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC))))
     ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`s:(1->num)->complex`; `m:num`; `c:real`;
                          `r:real`] THEN
    ASM_REWRITE_TAC[] THEN cce_evtac;
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `s:(1->num)->complex` (X_CHOOSE_THEN `m:num`
       (X_CHOOSE_THEN `c:real` (X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC))))
     (X_CHOOSE_THEN `s':(1->num)->complex` (X_CHOOSE_THEN `m':num`
      (X_CHOOSE_THEN `c':real` (X_CHOOSE_THEN `r':real`
       STRIP_ASSUME_TAC))))))) THEN
    MP_TAC(ISPECL [`s:(1->num)->complex`; `s':(1->num)->complex`; `m:num`;
                   `m':num`; `c:real`; `c':real`; `r:real`; `r':real`]
                  COMPLEX_LAURENT_CONVERGENT_ADD) THEN
    MP_TAC(ISPECL [`s:(1->num)->complex`; `s':(1->num)->complex`; `m:num`;
                   `m':num`; `c:real`; `c':real`; `r:real`; `r':real`]
                  COMPLEX_LAURENT_CONVERGENT_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s3:(1->num)->complex` (X_CHOOSE_THEN `c3:real`
     (X_CHOOSE_THEN `r3:real` STRIP_ASSUME_TAC))) THEN
    DISCH_THEN(X_CHOOSE_THEN `s2:(1->num)->complex` (X_CHOOSE_THEN `c2:real`
     (X_CHOOSE_THEN `r2:real` STRIP_ASSUME_TAC))) THEN
    CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`s2:(1->num)->complex`; `(m:num) + m'`;
                            `c2:real`; `r2:real`];
      MAP_EVERY EXISTS_TAC [`s3:(1->num)->complex`; `(m:num) + m'`;
                            `c3:real`; `r3:real`]] THEN
    ASM_SIMP_TAC[] THEN cce_evtac]) in
let cce_b1 = prove
 (`!(a:complex) k n. norm(if n = k then a else Cx(&0)) <= norm a * &1 pow n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REAL_POW_ONE; REAL_MUL_RID] THEN
  COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL; COMPLEX_NORM_0; NORM_POS_LE]) in
let cce_s1 = prove
 (`!(a:complex) k (u:complex).
     infsum (from 0) (\n. (if n = k then a else Cx(&0)) * u pow n) =
     a * u pow k`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC INFSUM_UNIQUE THEN
  SUBGOAL_THEN `{k:num} INTER from 0 = {k}` ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_SING; IN_FROM; LE_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\n:num. (if n = k then a else Cx(&0)) * (u:complex) pow n`;
                 `{k:num}`; `from 0`] SERIES_FINITE_SUPPORT) THEN
  ASM_REWRITE_TAC[FINITE_SING; VSUM_SING; IN_SING] THEN
  ANTS_TAC THENL [SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0]; SIMP_TAC[]]) in
let cce_cst = prove
 (`!(l:B ring) (h:complex->B) t psi (E:B->(complex->complex)->bool).
      field_extension (complex_ring,l) h /\
      ring_homomorphism (l,laurent_field complex_ring) psi /\
      (!c. c IN ring_carrier complex_ring
           ==> psi (h c) =
               laurent_embed complex_ring (poly_const complex_ring c)) /\
      psi t = laurent_t complex_ring /\
      (!f g. E f g <=>
             ?s m c r. s IN ring_carrier(powser_ring complex_ring (:1)) /\
                       psi f = ring_div (laurent_field complex_ring)
                                 (laurent_embed complex_ring s)
                                 (ring_pow (laurent_field complex_ring)
                                           (laurent_t complex_ring) m) /\
                       &0 < r /\ (!n. norm(coeff n s) <= c * r pow n) /\
                       eventually
                        (\u. g u = infsum (from 0) (\n. coeff n s * u pow n) /
                                   u pow m) (at (Cx(&0))))
      ==> (!c. E (h c) (\u. c)) /\ E (ring_1 l) (\u. Cx(&1)) /\
          E t (\u. u)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  STRIP_ASSUME_TAC(MATCH_MP LRF_EMBED (ASSUME `field complex_ring`)) THEN
  STRIP_ASSUME_TAC(MATCH_MP LRF_BASICS (ASSUME `field complex_ring`)) THEN
  SUBGOAL_THEN
   `!(f:B) a. psi f = laurent_embed complex_ring
                        (poly_const complex_ring a:(1->num)->complex)
              ==> E f (\u:complex. a)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `poly_const complex_ring (a:complex):(1->num)->complex IN
                  ring_carrier(powser_ring complex_ring (:1))` ASSUME_TAC
    THENL
     [REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV;
                  RING_POWERSERIES_CONST; COMPLEX_RING_CLAUSES; IN_UNIV];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`poly_const complex_ring (a:complex):(1->num)->complex`;
      `0`; `norm(a:complex)`; `&1:real`] THEN
    ASM_SIMP_TAC[ring_pow; RING_DIV_1; REAL_LT_01; COEFF_POLY_CONST;
                 COMPLEX_RING_CLAUSES; cce_b1; cce_s1; complex_pow;
                 COMPLEX_DIV_1; COMPLEX_MUL_RID; EVENTUALLY_TRUE];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM MATCH_MP_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    SUBGOAL_THEN `poly_const complex_ring (Cx(&1)):(1->num)->complex =
                  poly_1 complex_ring` SUBST1_TAC THENL
     [REWRITE_TAC[poly_1; COMPLEX_RING_CLAUSES]; ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `poly_pow complex_ring (poly_var complex_ring one) 1:(1->num)->complex IN
      ring_carrier(powser_ring complex_ring (:1))` ASSUME_TAC
    THENL
     [REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV] THEN
      SIMP_TAC[RING_POWERSERIES_POW; RING_POWERSERIES_VAR];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`poly_pow complex_ring (poly_var complex_ring one) 1:(1->num)->complex`;
      `0`; `norm(Cx(&1))`; `&1:real`] THEN
    ASM_SIMP_TAC[ring_pow; RING_DIV_1; RING_POW_1; REAL_LT_01;
                 COEFF_POLY_VARPOW; COMPLEX_RING_CLAUSES; cce_b1; cce_s1;
                 complex_pow; COMPLEX_POW_1; COMPLEX_DIV_1; COMPLEX_MUL_LID;
                 EVENTUALLY_TRUE]]) in
let cce_inv =
  let g0tm = `\u:complex. infsum (from 0)
                (\n. coeff n (s0:(1->num)->complex) * u pow n) /
              u pow (m0:num)` in
  let psitm = `psi:B->((1->num)->complex)#((1->num)->complex)->bool` in
  prove
 (`!(l:B ring) (h:complex->B) x (v:B->bool) t psi
    (E:B->(complex->complex)->bool).
      field_extension (complex_ring,l) h /\
      transcendental_over (complex_ring,l) h x /\
      finite_extension
       (subfield_generated l
         (x INSERT IMAGE h (ring_carrier complex_ring)),l) I /\
      curve_place (complex_ring,l) h v /\
      t IN ring_carrier l /\ curve_ord l v t = &1 /\
      ring_homomorphism (l,laurent_field complex_ring) psi /\
      (!c. c IN ring_carrier complex_ring
           ==> psi (h c) =
               laurent_embed complex_ring (poly_const complex_ring c)) /\
      psi t = laurent_t complex_ring /\
      (!f g. E f g <=>
             ?s m c r. s IN ring_carrier(powser_ring complex_ring (:1)) /\
                       psi f = ring_div (laurent_field complex_ring)
                                 (laurent_embed complex_ring s)
                                 (ring_pow (laurent_field complex_ring)
                                           (laurent_t complex_ring) m) /\
                       &0 < r /\ (!n. norm(coeff n s) <= c * r pow n) /\
                       eventually
                        (\u. g u = infsum (from 0) (\n. coeff n s * u pow n) /
                                   u pow m) (at (Cx(&0))))
      ==> !f g. f IN ring_carrier l /\ ~(f = ring_0 l) /\ E f g
                ==> E (ring_inv l f) (\u. inv(g u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `t:B`; psitm;
                 `E:B->(complex->complex)->bool`] cce_cst) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "one") (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`l:B ring`; psitm; `E:B->(complex->complex)->bool`]
                cce_eE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "uq")
    (CONJUNCTS_THEN2 (LABEL_TAC "cl") (LABEL_TAC "lw"))) THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `ring_inv l (f:B) IN ring_carrier l /\
                ring_mul l f (ring_inv l f) = ring_1 l` STRIP_ASSUME_TAC
  THENL [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `v:B->bool`; `t:B`;
                 psitm; `ring_inv l (f:B)`]
                   CURVE_LAURENT_EMBEDDING_POWSER_BOUNDED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:(1->num)->complex` (X_CHOOSE_THEN `m0:num`
    (X_CHOOSE_THEN `c0:real` (X_CHOOSE_THEN `r0:real` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN (mk_comb(mk_comb(`E:B->(complex->complex)->bool`,
                                `ring_inv l (f:B)`), g0tm)) ASSUME_TAC
  THENL
   [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC I [th]) THEN
    MAP_EVERY EXISTS_TAC [`s0:(1->num)->complex`; `m0:num`; `c0:real`;
                          `r0:real`] THEN
    ASM_REWRITE_TAC[EVENTUALLY_TRUE];
    ALL_TAC] THEN
  USE_THEN "lw" (MP_TAC o SPECL [`f:B`; `ring_inv l (f:B)`;
                                 `g:complex->complex`; g0tm]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[ASSUME `ring_mul l (f:B) (ring_inv l f) = ring_1 l`] THEN
  DISCH_THEN(fun th -> USE_THEN "one" (fun one -> USE_THEN "uq"
    (fun uq -> MP_TAC(MATCH_MP uq (CONJ th one))))) THEN
  DISCH_TAC THEN USE_THEN "cl" MATCH_MP_TAC THEN EXISTS_TAC g0tm THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check
    (can (term_match [] `eventually (p:complex->bool) (at (Cx(&0)))`) o
     concl)) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  REWRITE_TAC[] THEN X_GEN_TAC `u:complex` THEN
  MATCH_ACCEPT_TAC(COMPLEX_FIELD
   `!a b:complex. a * b = Cx(&1) ==> b = inv a`)) in
let cce_ord =
  let psitm = `psi:B->((1->num)->complex)#((1->num)->complex)->bool` in
  let g0tm = `\u:complex. infsum (from 0)
                (\n. coeff n (s0:(1->num)->complex) * u pow n) /
              u pow (m0:num)` in
  prove
 (`!(l:B ring) (h:complex->B) x (v:B->bool) t psi
    (E:B->(complex->complex)->bool).
      field_extension (complex_ring,l) h /\
      transcendental_over (complex_ring,l) h x /\
      finite_extension
       (subfield_generated l
         (x INSERT IMAGE h (ring_carrier complex_ring)),l) I /\
      curve_place (complex_ring,l) h v /\
      t IN ring_carrier l /\ curve_ord l v t = &1 /\
      ring_homomorphism (l,laurent_field complex_ring) psi /\
      (!c. c IN ring_carrier complex_ring
           ==> psi (h c) =
               laurent_embed complex_ring (poly_const complex_ring c)) /\
      psi t = laurent_t complex_ring /\
      (!f g. E f g <=>
             ?s m c r. s IN ring_carrier(powser_ring complex_ring (:1)) /\
                       psi f = ring_div (laurent_field complex_ring)
                                 (laurent_embed complex_ring s)
                                 (ring_pow (laurent_field complex_ring)
                                           (laurent_t complex_ring) m) /\
                       &0 < r /\ (!n. norm(coeff n s) <= c * r pow n) /\
                       eventually
                        (\u. g u = infsum (from 0) (\n. coeff n s * u pow n) /
                                   u pow m) (at (Cx(&0)))) /\
      (!y. y IN ring_carrier l /\ ~(y = ring_0 l)
           ==> laurent_ord complex_ring (psi y) = curve_ord l v y)
      ==> !f g. f IN ring_carrier l /\ ~(f = ring_0 l) /\ E f g
                ==> has_meromorphic_order g (Cx(&0)) (curve_ord l v f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; psitm; `E:B->(complex->complex)->bool`]
                cce_eE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "uq" o CONJUNCT1) THEN
  MAP_EVERY X_GEN_TAC [`f:B`; `g:complex->complex`] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `~((psi:B->((1->num)->complex)#((1->num)->complex)->bool) f =
                  ring_0 (laurent_field complex_ring))` (LABEL_TAC "nz") THENL
   [DISCH_TAC THEN
    FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP RING_HOMOMORPHISM_1 th) THEN
      MP_TAC(SPECL [`f:B`; `ring_inv l (f:B)`]
               (MATCH_MP RING_HOMOMORPHISM_MUL th)) THEN
      MP_TAC(SPEC `ring_inv l (f:B)` (MATCH_MP
        (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) th))) THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; RING_MUL_LZERO] THEN
    MESON_TAC[LRF_BASICS; FIELD_NONTRIVIAL; ASSUME `field complex_ring`];
    ALL_TAC] THEN
  SUBGOAL_THEN `laurent_ord complex_ring (psi (f:B)) = curve_ord l v f`
    (SUBST1_TAC o SYM) THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `v:B->bool`; `t:B`;
                 psitm; `f:B`] CURVE_LAURENT_EMBEDDING_POWSER_BOUNDED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:(1->num)->complex` (X_CHOOSE_THEN `m0:num`
    (X_CHOOSE_THEN `c0:real` (X_CHOOSE_THEN `r0:real` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN (mk_comb(mk_comb(`E:B->(complex->complex)->bool`, `f:B`), g0tm))
    ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC I [th]) THEN
    MAP_EVERY EXISTS_TAC [`s0:(1->num)->complex`; `m0:num`; `c0:real`;
                          `r0:real`] THEN
    ASM_REWRITE_TAC[EVENTUALLY_TRUE];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_EVENTUALLY_EQ THEN EXISTS_TAC g0tm THEN
  BETA_TAC THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC
     HAS_MEROMORPHIC_ORDER_COMPLEX_LAURENT_DIV_POW THEN
    MAP_EVERY EXISTS_TAC [`c0:real`; `r0:real`] THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN REMOVE_THEN "nz" MP_TAC THEN
    SUBGOAL_THEN `ring_pow (laurent_field complex_ring)
                    (laurent_t complex_ring) m0
                  IN ring_carrier (laurent_field complex_ring)` ASSUME_TAC
    THENL [ASM_SIMP_TAC[RING_POW; LRF_BASICS]; ALL_TAC] THEN
    ASM_SIMP_TAC[LRF_EMBED; ring_div; RING_MUL_LZERO; RING_INV];
    USE_THEN "uq" (MP_TAC o SPECL [`f:B`; g0tm; `g:complex->complex`]) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o BETA_RULE)]) in
let cce_rad =
  let psitm = `psi:B->((1->num)->complex)#((1->num)->complex)->bool` in
  let g0tm = `\u:complex. infsum (from 0)
                (\n. coeff n (s0:(1->num)->complex) * u pow n) /
              u pow (m0:num)` in
  prove
 (`!(l:B ring) (h:complex->B) x (v:B->bool) t psi
    (E:B->(complex->complex)->bool).
      field_extension (complex_ring,l) h /\
      transcendental_over (complex_ring,l) h x /\
      finite_extension
       (subfield_generated l
         (x INSERT IMAGE h (ring_carrier complex_ring)),l) I /\
      curve_place (complex_ring,l) h v /\
      t IN ring_carrier l /\ curve_ord l v t = &1 /\
      ring_homomorphism (l,laurent_field complex_ring) psi /\
      (!c. c IN ring_carrier complex_ring
           ==> psi (h c) =
               laurent_embed complex_ring (poly_const complex_ring c)) /\
      psi t = laurent_t complex_ring /\
      (!f g. E f g <=>
             ?s m c r. s IN ring_carrier(powser_ring complex_ring (:1)) /\
                       psi f = ring_div (laurent_field complex_ring)
                                 (laurent_embed complex_ring s)
                                 (ring_pow (laurent_field complex_ring)
                                           (laurent_t complex_ring) m) /\
                       &0 < r /\ (!n. norm(coeff n s) <= c * r pow n) /\
                       eventually
                        (\u. g u = infsum (from 0) (\n. coeff n s * u pow n) /
                                   u pow m) (at (Cx(&0))))
      ==> !y. y IN ring_carrier l
              ==> ?rr. &0 < rr /\
                       !rho. rho <= rr
                             ==> ?g. (!z. z IN ball(Cx(&0),rho)
                                          ==> meromorphic_at g z) /\
                                     E y g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `v:B->bool`; `t:B`;
                 psitm; `y:B`] CURVE_LAURENT_EMBEDDING_POWSER_BOUNDED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:(1->num)->complex` (X_CHOOSE_THEN `m0:num`
    (X_CHOOSE_THEN `c0:real` (X_CHOOSE_THEN `r0:real` STRIP_ASSUME_TAC)))) THEN
  EXISTS_TAC `inv(r0:real)` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LT_INV]; ALL_TAC] THEN
  X_GEN_TAC `rho:real` THEN DISCH_TAC THEN EXISTS_TAC g0tm THEN CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `z IN ball(Cx(&0),inv(r0:real))` ASSUME_TAC THENL
     [UNDISCH_TAC `z IN ball(Cx(&0),rho)` THEN REWRITE_TAC[IN_BALL] THEN
      UNDISCH_TAC `(rho:real) <= inv(r0:real)` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL [`\n. coeff n (s0:(1->num)->complex)`;
                             `c0:real`; `r0:real`]
                               COMPLEX_POWSER_BOUNDED_HOLOMORPHIC_ON_BALL)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
    REWRITE_TAC[complex_div] THEN MATCH_MP_TAC MEROMORPHIC_AT_MUL THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MEROMORPHIC_AT_ANALYTIC THEN
      MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN
      EXISTS_TAC `ball(Cx(&0),inv(r0:real))` THEN
      ASM_SIMP_TAC[ANALYTIC_ON_OPEN; OPEN_BALL; SING_SUBSET];
      MATCH_MP_TAC MEROMORPHIC_AT_INV THEN
      MATCH_MP_TAC MEROMORPHIC_AT_ANALYTIC THEN
      MATCH_MP_TAC ANALYTIC_ON_POW THEN REWRITE_TAC[ANALYTIC_ON_ID]];
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC I [th]) THEN
    MAP_EVERY EXISTS_TAC [`s0:(1->num)->complex`; `m0:num`; `c0:real`;
                          `r0:real`] THEN
    ASM_REWRITE_TAC[EVENTUALLY_TRUE]]) in
let cce_rcl =
  let psitm = `psi:B->((1->num)->complex)#((1->num)->complex)->bool` in
  let mt lem = X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
               MATCH_MP_TAC lem THEN ASM_SIMP_TAC[ETA_AX] in
  let bt sel lem =
    MAP_EVERY X_GEN_TAC [`y1:B`; `y2:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `g1:complex->complex` STRIP_ASSUME_TAC)
       (X_CHOOSE_THEN `g2:complex->complex` STRIP_ASSUME_TAC)))) THEN
    USE_THEN "lw" (MP_TAC o SPECL [`y1:B`; `y2:B`; `g1:complex->complex`;
                                   `g2:complex->complex`]) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> let th' = sel th in
      EXISTS_TAC (rand(concl th')) THEN CONJ_TAC THENL
       [mt lem; ACCEPT_TAC th']) in
  prove
 (`!(l:B ring) (h:complex->B) x (v:B->bool) t psi
    (E:B->(complex->complex)->bool).
      field_extension (complex_ring,l) h /\
      transcendental_over (complex_ring,l) h x /\
      finite_extension
       (subfield_generated l
         (x INSERT IMAGE h (ring_carrier complex_ring)),l) I /\
      curve_place (complex_ring,l) h v /\
      t IN ring_carrier l /\ curve_ord l v t = &1 /\
      ring_homomorphism (l,laurent_field complex_ring) psi /\
      (!c. c IN ring_carrier complex_ring
           ==> psi (h c) =
               laurent_embed complex_ring (poly_const complex_ring c)) /\
      psi t = laurent_t complex_ring /\
      (!f g. E f g <=>
             ?s m c r. s IN ring_carrier(powser_ring complex_ring (:1)) /\
                       psi f = ring_div (laurent_field complex_ring)
                                 (laurent_embed complex_ring s)
                                 (ring_pow (laurent_field complex_ring)
                                           (laurent_t complex_ring) m) /\
                       &0 < r /\ (!n. norm(coeff n s) <= c * r pow n) /\
                       eventually
                        (\u. g u = infsum (from 0) (\n. coeff n s * u pow n) /
                                   u pow m) (at (Cx(&0))))
      ==> !rho s.
            (!y. y IN ring_carrier l /\ y IN s
                 ==> ?g. (!z. z IN ball(Cx(&0),rho) ==> meromorphic_at g z) /\
                         E y g)
            ==> !y. y IN ring_carrier(subfield_generated l s)
                    ==> ?g. (!z. z IN ball(Cx(&0),rho)
                                 ==> meromorphic_at g z) /\ E y g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `t:B`; psitm;
                 `E:B->(complex->complex)->bool`] cce_cst) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cst")
    (CONJUNCTS_THEN2 (LABEL_TAC "one") (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`l:B ring`; psitm; `E:B->(complex->complex)->bool`]
                cce_eE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "lw" o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `v:B->bool`; `t:B`;
                 psitm; `E:B->(complex->complex)->bool`] cce_inv) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "inv")] THEN
  SUBGOAL_THEN `!c:complex z:complex. meromorphic_at (\u. c) z`
    (LABEL_TAC "mc") THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC MEROMORPHIC_AT_ANALYTIC THEN
    REWRITE_TAC[ANALYTIC_ON_CONST]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `(h:complex->B)(Cx(&0)) = ring_0 l /\
                (!y:B. y IN ring_carrier l
                       ==> ring_neg l y = ring_mul l (h(--Cx(&1))) y) /\
                h(--Cx(&1)) IN ring_carrier l`
   (CONJUNCTS_THEN2 (LABEL_TAC "h0")
     (CONJUNCTS_THEN2 (LABEL_TAC "ng") ASSUME_TAC)) THENL
   [MP_TAC(MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
     (ASSUME `ring_monomorphism(complex_ring,l) (h:complex->B)`)) THEN
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 th) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_1 th) THEN
      MP_TAC(SPEC `Cx(&1)` (MATCH_MP RING_HOMOMORPHISM_NEG th))) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LNEG; RING_MUL_LID; RING_1; RING_NEG];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`rho:real`; `s:B->bool`] THEN DISCH_TAC THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_INDUCT THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    EXISTS_TAC `\u:complex. Cx(&0)` THEN
    USE_THEN "mc" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "h0" (SUBST1_TAC o SYM) THEN USE_THEN "cst" MATCH_ACCEPT_TAC;
    EXISTS_TAC `\u:complex. Cx(&1)` THEN
    USE_THEN "mc" (fun th -> REWRITE_TAC[th]) THEN USE_THEN "one" ACCEPT_TAC;
    X_GEN_TAC `y:B` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC)) THEN
    USE_THEN "ng" (fun th ->
      SUBST1_TAC(MATCH_MP th (ASSUME `(y:B) IN ring_carrier l`))) THEN
    EXISTS_TAC `\u. --Cx(&1) * (g:complex->complex) u` THEN
    CONJ_TAC THENL [mt MEROMORPHIC_AT_MUL; ALL_TAC] THEN
    USE_THEN "lw" (MP_TAC o SPECL [`(h:complex->B)(--Cx(&1))`; `y:B`;
                    `\u:complex. --Cx(&1)`; `g:complex->complex`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o BETA_RULE o CONJUNCT2);
    X_GEN_TAC `y:B` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC))) THEN
    EXISTS_TAC `\u. inv((g:complex->complex) u)` THEN
    CONJ_TAC THENL [mt MEROMORPHIC_AT_INV; ALL_TAC] THEN
    USE_THEN "inv" (MP_TAC o SPECL [`y:B`; `g:complex->complex`]) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN ACCEPT_TAC;
    bt CONJUNCT1 MEROMORPHIC_AT_ADD;
    bt CONJUNCT2 MEROMORPHIC_AT_MUL]) in
let cce_rho =
  let psitm = `psi:B->((1->num)->complex)#((1->num)->complex)->bool` in
  let ktm = `subfield_generated l
               (x INSERT IMAGE (h:complex->B) (ring_carrier complex_ring))` in
  prove
 (`!(l:B ring) (h:complex->B) x (v:B->bool) t psi
    (E:B->(complex->complex)->bool).
      field_extension (complex_ring,l) h /\
      transcendental_over (complex_ring,l) h x /\
      finite_extension
       (subfield_generated l
         (x INSERT IMAGE h (ring_carrier complex_ring)),l) I /\
      curve_place (complex_ring,l) h v /\
      t IN ring_carrier l /\ curve_ord l v t = &1 /\
      ring_homomorphism (l,laurent_field complex_ring) psi /\
      (!c. c IN ring_carrier complex_ring
           ==> psi (h c) =
               laurent_embed complex_ring (poly_const complex_ring c)) /\
      psi t = laurent_t complex_ring /\
      (!f g. E f g <=>
             ?s m c r. s IN ring_carrier(powser_ring complex_ring (:1)) /\
                       psi f = ring_div (laurent_field complex_ring)
                                 (laurent_embed complex_ring s)
                                 (ring_pow (laurent_field complex_ring)
                                           (laurent_t complex_ring) m) /\
                       &0 < r /\ (!n. norm(coeff n s) <= c * r pow n) /\
                       eventually
                        (\u. g u = infsum (from 0) (\n. coeff n s * u pow n) /
                                   u pow m) (at (Cx(&0))))
      ==> ?rho. &0 < rho /\
                !y. y IN ring_carrier l
                    ==> ?g. (!z. z IN ball(Cx(&0),rho)
                                 ==> meromorphic_at g z) /\ E y g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `v:B->bool`; `t:B`;
                 psitm; `E:B->(complex->complex)->bool`] cce_rcl) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "ind")] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `v:B->bool`; `t:B`;
                 psitm; `E:B->(complex->complex)->bool`] cce_rad) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rf:B->real` (LABEL_TAC "rf") o
    GEN_REWRITE_RULE I [SKOLEM_THM] o
    GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM]) THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `t:B`; psitm;
                 `E:B->(complex->complex)->bool`] cce_cst) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "cst" o CONJUNCT1)] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  MP_TAC(ISPECL [`I:B->B`; ktm; `l:B ring`; `ring_carrier(l:B ring)`]
                FINITE_EXTENSION_SUBFIELD_GENERATORS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_SUBFIELD_OF; IMAGE_I;
                    SUBFIELD_GENERATED_RING_CARRIER;
                    RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    DISCH_THEN(X_CHOOSE_THEN `b:B->bool` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gen"))))] THEN
  SUBGOAL_THEN `!y:B. y IN x INSERT b ==> y IN ring_carrier l` ASSUME_TAC
  THENL
   [REWRITE_TAC[FORALL_IN_INSERT] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [transcendental_over]) THEN
      SIMP_TAC[];
      ASM_REWRITE_TAC[GSYM SUBSET]];
    ALL_TAC] THEN
  ABBREV_TAC `rh = inf (IMAGE (rf:B->real) (x INSERT b))` THEN
  SUBGOAL_THEN `&0 < (rh:real) /\ !y:B. y IN x INSERT b ==> rh <= rf y`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "rh" THEN
    ASM_SIMP_TAC[REAL_LT_INF_FINITE; INF_FINITE; FINITE_IMAGE; FINITE_INSERT;
                 IMAGE_EQ_EMPTY; NOT_INSERT_EMPTY; FORALL_IN_IMAGE;
                 FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B. y IN x INSERT b
          ==> ?g. (!z. z IN ball(Cx(&0),rh) ==> meromorphic_at g z) /\
                  E y g` (LABEL_TAC "xb") THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    USE_THEN "rf" (MP_TAC o SPEC `y:B`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(MATCH_MP_TAC o CONJUNCT2)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `rh:real` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "ind" (MP_TAC o SPECL [`rh:real`;
    `x INSERT IMAGE (h:complex->B) (ring_carrier complex_ring)`]) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `y:B` THEN REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN2 SUBST1_TAC
      (X_CHOOSE_THEN `c:complex` (SUBST1_TAC o CONJUNCT1)))) THENL
     [USE_THEN "xb" MATCH_MP_TAC THEN REWRITE_TAC[IN_INSERT];
      EXISTS_TAC `\u:complex. (c:complex)` THEN CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC MEROMORPHIC_AT_ANALYTIC THEN
        REWRITE_TAC[ANALYTIC_ON_CONST];
        USE_THEN "cst" MATCH_ACCEPT_TAC]];
    DISCH_THEN(LABEL_TAC "K")] THEN
  USE_THEN "ind" (MP_TAC o SPECL [`rh:real`;
    `IMAGE (I:B->B) (ring_carrier(subfield_generated l
       (x INSERT IMAGE (h:complex->B) (ring_carrier complex_ring)))) UNION b`])
  THEN ANTS_TAC THENL
   [X_GEN_TAC `y:B` THEN REWRITE_TAC[IN_UNION; IMAGE_I] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC) THENL
     [USE_THEN "K" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "xb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_INSERT]];
    USE_THEN "gen" (fun th -> REWRITE_TAC[th])]) in
let cce_l4g =
  let psitm = `psi:B->((1->num)->complex)#((1->num)->complex)->bool` in
  let lawtac op sel mk =
    MAP_EVERY X_GEN_TAC [`f:B`; `f':B`] THEN STRIP_TAC THEN
    USE_THEN "uq" (MP_TAC o SPECL [mk_binop op `f:B` `f':B`;
      mk_comb(`G:B->complex->complex`, mk_binop op `f:B` `f':B`); mk]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "GE" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_ADD; RING_MUL];
        USE_THEN "lw" (MP_TAC o SPECL [`f:B`; `f':B`;
          `(G:B->complex->complex) f`; `(G:B->complex->complex) f'`]) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
          USE_THEN "GE" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          DISCH_THEN(ACCEPT_TAC o sel)]];
      DISCH_THEN(ACCEPT_TAC o BETA_RULE)] in
  prove
 (`!(l:B ring) (h:complex->B) x (v:B->bool) t psi
    (E:B->(complex->complex)->bool).
      field_extension (complex_ring,l) h /\
      transcendental_over (complex_ring,l) h x /\
      finite_extension
       (subfield_generated l
         (x INSERT IMAGE h (ring_carrier complex_ring)),l) I /\
      curve_place (complex_ring,l) h v /\
      t IN ring_carrier l /\ curve_ord l v t = &1 /\
      ring_homomorphism (l,laurent_field complex_ring) psi /\
      (!c. c IN ring_carrier complex_ring
           ==> psi (h c) =
               laurent_embed complex_ring (poly_const complex_ring c)) /\
      psi t = laurent_t complex_ring /\
      (!f g. E f g <=>
             ?s m c r. s IN ring_carrier(powser_ring complex_ring (:1)) /\
                       psi f = ring_div (laurent_field complex_ring)
                                 (laurent_embed complex_ring s)
                                 (ring_pow (laurent_field complex_ring)
                                           (laurent_t complex_ring) m) /\
                       &0 < r /\ (!n. norm(coeff n s) <= c * r pow n) /\
                       eventually
                        (\u. g u = infsum (from 0) (\n. coeff n s * u pow n) /
                                   u pow m) (at (Cx(&0)))) /\
      (!y. y IN ring_carrier l /\ ~(y = ring_0 l)
           ==> laurent_ord complex_ring (psi y) = curve_ord l v y)
      ==> ?(rho:real) (G:B->complex->complex).
            &0 < rho /\
            (!f z. f IN ring_carrier l /\ z IN ball(Cx(&0),rho)
                   ==> meromorphic_at (G f) z) /\
            (!z. z IN ball(Cx(&0),rho)
                 ==> (!f f'. f IN ring_carrier l /\ f' IN ring_carrier l
                             ==> eventually
                                  (\u. G (ring_add l f f') u = G f u + G f' u)
                                  (at z)) /\
                     (!f f'. f IN ring_carrier l /\ f' IN ring_carrier l
                             ==> eventually
                                  (\u. G (ring_mul l f f') u = G f u * G f' u)
                                  (at z)) /\
                     (!c. eventually (\u. G (h c) u = c) (at z)) /\
                     eventually (\u. G t u = u) (at z)) /\
            (!f. f IN ring_carrier l /\ ~(f = ring_0 l)
                 ==> has_meromorphic_order (G f) (Cx(&0)) (curve_ord l v f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `v:B->bool`; `t:B`;
                 psitm; `E:B->(complex->complex)->bool`] cce_ord) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "ord")] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `v:B->bool`; `t:B`;
                 psitm; `E:B->(complex->complex)->bool`] cce_rho) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rho:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `G:B->complex->complex` (LABEL_TAC "G") o
     GEN_REWRITE_RULE I [SKOLEM_THM] o
     GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM]))) THEN
  USE_THEN "G" (fun th -> LABEL_TAC "GE" (GEN `y:B`
    (DISCH `(y:B) IN ring_carrier l`
      (CONJUNCT2 (MP (SPEC `y:B` th)
                     (ASSUME `(y:B) IN ring_carrier l`)))))) THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `t:B`; psitm;
                 `E:B->(complex->complex)->bool`] cce_cst) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cst")
    (LABEL_TAC "tt" o CONJUNCT2)) THEN
  MP_TAC(ISPECL [`l:B ring`; psitm; `E:B->(complex->complex)->bool`]
                cce_eE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "uq") (LABEL_TAC "lw" o CONJUNCT2)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `!c. (h:complex->B) c IN ring_carrier l` (LABEL_TAC "hc") THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `complex_ring` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; COMPLEX_RING_CLAUSES;
                 IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `!f z. f IN ring_carrier l /\ z IN ball(Cx(&0),rho)
                      ==> meromorphic_at ((G:B->complex->complex) f) z`
    (LABEL_TAC "GM") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "G" (MP_TAC o SPEC `f:B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`rho:real`; `G:B->complex->complex`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "GM" ACCEPT_TAC;
    MATCH_MP_TAC cce_l4law THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "hc" ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "GM" ACCEPT_TAC;
      lawtac `ring_add (l:B ring)` CONJUNCT1
        `\u. (G:B->complex->complex) f u + G f' u`;
      lawtac `ring_mul (l:B ring)` CONJUNCT2
        `\u. (G:B->complex->complex) f u * G f' u`;
      X_GEN_TAC `c:complex` THEN
      USE_THEN "uq" (MP_TAC o SPECL [`(h:complex->B) c`;
        `(G:B->complex->complex) ((h:complex->B) c)`;
        `\u:complex. (c:complex)`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [USE_THEN "GE" MATCH_MP_TAC THEN USE_THEN "hc" MATCH_ACCEPT_TAC;
          USE_THEN "cst" MATCH_ACCEPT_TAC];
        DISCH_THEN(ACCEPT_TAC o BETA_RULE)];
      USE_THEN "uq" (MP_TAC o SPECL [`t:B`; `(G:B->complex->complex) t`;
                                     `\u:complex. u`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [USE_THEN "GE" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "tt" ACCEPT_TAC];
        DISCH_THEN(ACCEPT_TAC o BETA_RULE)]];
    X_GEN_TAC `f:B` THEN STRIP_TAC THEN USE_THEN "ord" MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "GE" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]) in
  let psitm = `psi:B->((1->num)->complex)#((1->num)->complex)->bool` in
  let etm = `\(f:B) (g:complex->complex).
     ?s m c r. s IN ring_carrier(powser_ring complex_ring (:1)) /\
               (psi:B->((1->num)->complex)#((1->num)->complex)->bool) f =
                 ring_div (laurent_field complex_ring)
                   (laurent_embed complex_ring s)
                   (ring_pow (laurent_field complex_ring)
                             (laurent_t complex_ring) m) /\
               &0 < r /\ (!n. norm(coeff n s) <= c * r pow n) /\
               eventually
                (\u. g u = infsum (from 0) (\n. coeff n s * u pow n) /
                           u pow m) (at (Cx(&0)))` in
  prove
 (`!(l:B ring) (h:complex->B) x v t.
      field_extension (complex_ring,l) h /\
      transcendental_over (complex_ring,l) h x /\
      finite_extension
       (subfield_generated l
         (x INSERT IMAGE h (ring_carrier complex_ring)),l) I /\
      curve_over (complex_ring,l) h /\
      curve_place (complex_ring,l) h v /\
      t IN ring_carrier l /\ curve_ord l v t = &1
      ==> ?(rho:real) (G:B->complex->complex).
            &0 < rho /\
            (!f z. f IN ring_carrier l /\ z IN ball(Cx(&0),rho)
                   ==> meromorphic_at (G f) z) /\
            (!z. z IN ball(Cx(&0),rho)
                 ==> (!f f'. f IN ring_carrier l /\ f' IN ring_carrier l
                             ==> eventually
                                  (\u. G (ring_add l f f') u = G f u + G f' u)
                                  (at z)) /\
                     (!f f'. f IN ring_carrier l /\ f' IN ring_carrier l
                             ==> eventually
                                  (\u. G (ring_mul l f f') u = G f u * G f' u)
                                  (at z)) /\
                     (!c. eventually (\u. G (h c) u = c) (at z)) /\
                     eventually (\u. G t u = u) (at z)) /\
            (!f. f IN ring_carrier l /\ ~(f = ring_0 l)
                 ==> has_meromorphic_order (G f) (Cx(&0)) (curve_ord l v f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v:B->bool`;
                 `t:B`] CURVE_PLACE_LAURENT_EMBEDDING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CURVE_PLACE_DEGREE_COMPLEX THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN psitm STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `v:B->bool`; `t:B`;
                 psitm; etm] cce_l4g) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

let CURVE_LOCAL_PARAM_EXISTS =
let cce_val = prove
 (`!(l:B ring) (h:complex->B) (G:B->complex->complex) (w:B->bool)
    (z:complex) (f:B) (g:complex->complex).
     field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
     curve_place (complex_ring,l) h w /\
     (!f f'. f IN ring_carrier l /\ f' IN ring_carrier l
           ==> eventually (\u. G (ring_add l f f') u = G f u + G f' u)
                          (at z)) /\
     (!c. eventually (\u. G (h c) u = c) (at z)) /\
     (!f. f IN ring_carrier l /\ ~(f = ring_0 l)
          ==> has_meromorphic_order (G f) z (curve_ord l w f)) /\
     f IN ring_carrier l /\ f IN w /\ g analytic_on {z} /\
     eventually (\u. G f u = g u) (at z)
     ==> curve_eval (complex_ring,l) h w f = g z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fe")
   (CONJUNCTS_THEN2 (LABEL_TAC "co")
   (CONJUNCTS_THEN2 (LABEL_TAC "pl")
   (CONJUNCTS_THEN2 (LABEL_TAC "add")
   (CONJUNCTS_THEN2 (LABEL_TAC "con")
   (CONJUNCTS_THEN2 (LABEL_TAC "ord")
   (CONJUNCTS_THEN2 (LABEL_TAC "fin")
   (CONJUNCTS_THEN2 (LABEL_TAC "fw")
   (CONJUNCTS_THEN2 (LABEL_TAC "gan") (LABEL_TAC "gev")))))))))) THEN
  USE_THEN "fe" (fun th ->
    let th' = REWRITE_RULE[field_extension] th in
    let mth = CONJUNCT2(CONJUNCT2 th') in
    LABEL_TAC "hom" (CONJUNCT1(REWRITE_RULE[ring_monomorphism] mth))) THEN
  SUBGOAL_THEN `!c. (h:complex->B) c IN ring_carrier l` (LABEL_TAC "hin")
  THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `complex_ring` THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
  ASM_CASES_TAC `f = (h:complex->B) ((g:complex->complex) z)` THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CURVE_EVAL_CONST THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_place_degree (complex_ring,l) (h:complex->B) w = 1`
  (LABEL_TAC "deg") THENL
   [MATCH_MP_TAC CURVE_PLACE_DEGREE_COMPLEX THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w:B->bool`;
                 `f:B`; `(g:complex->complex) z`] CURVE_EVAL_EQ_CONST) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `ring_sub l f ((h:complex->B)((g:complex->complex) z)) IN ring_carrier l`
  (LABEL_TAC "din") THENL
   [MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_sub l f ((h:complex->B)((g:complex->complex) z)) = ring_0 l)`
  (LABEL_TAC "dnz") THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `eventually (\u. (G:B->complex->complex)
                     (ring_sub l f ((h:complex->B)((g:complex->complex) z))) u =
                    g u - g z) (at (z:complex))`
  (LABEL_TAC "dev") THENL
   [SUBGOAL_THEN `ring_sub l f ((h:complex->B)((g:complex->complex) z)) =
                  ring_add l f (h(--(g z)))` SUBST1_TAC THENL
     [REWRITE_TAC[ring_sub] THEN AP_TERM_TAC THEN
      USE_THEN "hom" (fun th ->
        MP_TAC(SPEC `(g:complex->complex) z`
          (MATCH_MP RING_HOMOMORPHISM_NEG th))) THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    USE_THEN "hin" (fun th1 -> USE_THEN "fin" (fun th2 ->
      USE_THEN "add" (MP_TAC o C MATCH_MP
        (CONJ th2 (SPEC `--((g:complex->complex) z)` th1))))) THEN
    USE_THEN "gev" MP_TAC THEN
    USE_THEN "con" (MP_TAC o SPEC `--((g:complex->complex) z)`) THEN
    REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    REWRITE_TAC[] THEN X_GEN_TAC `u:complex` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\u:complex. (g:complex->complex) u - g z`; `z:complex`;
    `curve_ord l (w:B->bool)
       (ring_sub l f ((h:complex->B)((g:complex->complex) z)))`]
   HAS_MEROMORPHIC_ORDER_POS) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_EVENTUALLY_EQ THEN
    EXISTS_TAC `(G:B->complex->complex)
                 (ring_sub l f ((h:complex->B)((g:complex->complex) z)))` THEN
    CONJ_TAC THENL
     [USE_THEN "ord" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "dev" MP_TAC THEN REWRITE_TAC[]];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  EXISTS_TAC `\u:complex. (g:complex->complex) u - g z` THEN
  REWRITE_TAC[COMPLEX_SUB_REFL; EVENTUALLY_TRUE] THEN
  MP_TAC(ISPECL [`g:complex->complex`; `\u:complex. (g:complex->complex) z`;
                 `{z:complex}`] ANALYTIC_ON_SUB) THEN
  ASM_REWRITE_TAC[ANALYTIC_ON_CONST]) in
let cce_ev = prove
 (`!(l:B ring) (h:complex->B) (G:B->complex->complex)
    (gam:complex->B->bool) (rho:real) (z:complex) (f:B).
     field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
     (!z. z IN ball(Cx(&0),rho)
          ==> curve_place (complex_ring,l) h (gam z) /\
              (!f f'. f IN ring_carrier l /\ f' IN ring_carrier l
                      ==> eventually
                           (\u. G (ring_add l f f') u = G f u + G f' u)
                           (at z)) /\
              (!c. eventually (\u. G (h c) u = c) (at z)) /\
              (!f. f IN ring_carrier l /\ ~(f = ring_0 l)
                   ==> has_meromorphic_order (G f) z
                        (curve_ord l (gam z) f))) /\
     z IN ball(Cx(&0),rho) /\ f IN ring_carrier l /\ ~(f = ring_0 l)
     ==> eventually (\u. G f u = curve_eval (complex_ring,l) h (gam u) f)
                    (at z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fe")
   (CONJUNCTS_THEN2 (LABEL_TAC "co")
   (CONJUNCTS_THEN2 (LABEL_TAC "bl")
   (CONJUNCTS_THEN2 (LABEL_TAC "zb")
   (CONJUNCTS_THEN2 (LABEL_TAC "fin") (LABEL_TAC "fnz")))))) THEN
  SUBGOAL_THEN `has_meromorphic_order ((G:B->complex->complex) f) z
                 (curve_ord l ((gam:complex->B->bool) z) f)` MP_TAC THENL
   [USE_THEN "zb" (fun th -> USE_THEN "bl" (MP_TAC o C MATCH_MP th)) THEN
    DISCH_THEN(fun th ->
      MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o MATCH_MP HAS_MEROMORPHIC_ORDER_EVENTUALLY_ANALYTIC)]
  THEN
  MP_TAC(ISPECL [`ball(Cx(&0),rho)`; `z:complex`] EVENTUALLY_IN_OPEN) THEN
  ASM_REWRITE_TAC[OPEN_BALL] THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  REWRITE_TAC[] THEN X_GEN_TAC `u:complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ub") (LABEL_TAC "uan")) THEN
  USE_THEN "ub" (fun th -> USE_THEN "bl" (MP_TAC o C MATCH_MP th)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "upl")
   (CONJUNCTS_THEN2 (LABEL_TAC "uadd")
   (CONJUNCTS_THEN2 (LABEL_TAC "ucon") (LABEL_TAC "uord")))) THEN
  SUBGOAL_THEN `(f:B) IN (gam:complex->B->bool) u` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
                   `(gam:complex->B->bool) u`; `f:B`] CURVE_PLACE_MEM_ORD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`(G:B->complex->complex) f`; `u:complex`;
                   `curve_ord l ((gam:complex->B->bool) u) f`]
                  HAS_MEROMORPHIC_ORDER_NONNEG) THEN
    ANTS_TAC THENL
     [USE_THEN "uord" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    EXISTS_TAC `(G:B->complex->complex) f` THEN
    ASM_REWRITE_TAC[EVENTUALLY_TRUE];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC cce_val THEN
  EXISTS_TAC `G:B->complex->complex` THEN
  ASM_REWRITE_TAC[EVENTUALLY_TRUE]) in
prove
 (`!(l:B ring) (h:complex->B) x v t.
      field_extension (complex_ring,l) h /\
      transcendental_over (complex_ring,l) h x /\
      finite_extension
       (subfield_generated l
         (x INSERT IMAGE h (ring_carrier complex_ring)),l) I /\
      curve_over (complex_ring,l) h /\
      curve_place (complex_ring,l) h v /\
      t IN ring_carrier l /\ curve_ord l v t = &1
      ==> ?(rho:real) (gam:complex->(B->bool)).
            &0 < rho /\ (!z. curve_place (complex_ring,l) h (gam z)) /\
            gam (Cx(&0)) = v /\
            (!z. z IN ball(Cx(&0),rho)
                 ==> curve_ord l (gam z) (ring_sub l t (h z)) = &1) /\
            !f z. f IN ring_carrier l /\ ~(f = ring_0 l) /\
                  z IN ball(Cx(&0),rho)
                  ==> has_meromorphic_order
                       (\u. curve_eval (complex_ring,l) h (gam u) f) z
                       (curve_ord l (gam z) f) /\
                      (&0 <= curve_ord l (gam z) f
                       ==> (\u. curve_eval (complex_ring,l) h (gam u) f)
                           analytic_on {z})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP CURVE_MEROMORPHIC_REALIZATION th) THEN
                       STRIP_ASSUME_TAC th) THEN
  DISCH_THEN(X_CHOOSE_THEN `rho:real` (X_CHOOSE_THEN `G:B->complex->complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "rp")
   (CONJUNCTS_THEN2 (LABEL_TAC "mer")
   (CONJUNCTS_THEN2 (LABEL_TAC "laws") (LABEL_TAC "ord0")))))) THEN
  SUBGOAL_THEN `(h:complex->B) (Cx(&0)) = ring_0 l` (LABEL_TAC "h0") THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0 o CONJUNCT1 o
      REWRITE_RULE[ring_monomorphism] o CONJUNCT2 o CONJUNCT2 o
      REWRITE_RULE[field_extension]) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. ?w. curve_place (complex_ring,l) (h:complex->B) w /\
            (z = Cx(&0) ==> w = v) /\
            (z IN ball(Cx(&0),rho)
             ==> curve_ord l w (ring_sub l t (h z)) = &1 /\
                 (!f. f IN ring_carrier l /\ ~(f = ring_0 l)
                      ==> has_meromorphic_order ((G:B->complex->complex) f) z
                           (curve_ord l w f)))`
  MP_TAC THENL
   [X_GEN_TAC `z:complex` THEN ASM_CASES_TAC `z = Cx(&0)` THENL
     [EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RING_SUB_RZERO];
      ALL_TAC] THEN
    ASM_CASES_TAC `z IN ball(Cx(&0),rho)` THENL
     [ALL_TAC; EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `t:B`;
                   `G:B->complex->complex`; `z:complex`]
                     CURVE_PLACE_OF_MEROMORPHIC_ORDER) THEN
    ANTS_TAC THENL
     [REMOVE_THEN "laws" (MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      USE_THEN "mer" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `w:B->bool` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `w:B->bool` THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `gam:complex->B->bool` (LABEL_TAC "gam"))] THEN
  EXISTS_TAC `rho:real` THEN EXISTS_TAC `gam:complex->B->bool` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    USE_THEN "gam" (MP_TAC o SPEC `Cx(&0)`) THEN MESON_TAC[];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REMOVE_THEN "gam" (MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`f:B`; `z:complex`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `has_meromorphic_order ((G:B->complex->complex) f) z
                 (curve_ord l ((gam:complex->B->bool) z) f)` (LABEL_TAC "hm")
  THENL
   [USE_THEN "gam" (MP_TAC o SPEC `z:complex`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `G:B->complex->complex`;
                 `gam:complex->B->bool`; `rho:real`; `z:complex`; `f:B`]
                cce_ev) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:complex` THEN DISCH_TAC THEN
    REMOVE_THEN "gam" (MP_TAC o SPEC `y:complex`) THEN
    REMOVE_THEN "laws" (MP_TAC o SPEC `y:complex`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    DISCH_THEN(LABEL_TAC "ev")] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_EVENTUALLY_EQ THEN
    EXISTS_TAC `(G:B->complex->complex) f` THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`(G:B->complex->complex) f`; `z:complex`;
                 `curve_ord l ((gam:complex->B->bool) z) f`]
                HAS_MEROMORPHIC_ORDER_NONNEG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "gan") (LABEL_TAC "gev"))) THEN
  SUBGOAL_THEN `(f:B) IN (gam:complex->B->bool) z` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
                   `(gam:complex->B->bool) z`; `f:B`] CURVE_PLACE_MEM_ORD) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_eval (complex_ring,l) (h:complex->B)
                 ((gam:complex->B->bool) z) f = (g:complex->complex) z`
  (LABEL_TAC "gz") THENL
   [MATCH_MP_TAC cce_val THEN EXISTS_TAC `G:B->complex->complex` THEN
    REMOVE_THEN "gam" (MP_TAC o SPEC `z:complex`) THEN
    REMOVE_THEN "laws" (MP_TAC o SPEC `z:complex`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `eventually (\u. (g:complex->complex) u =
                    curve_eval (complex_ring,l) (h:complex->B)
                     ((gam:complex->B->bool) u) f) (at z)`
  MP_TAC THENL
   [USE_THEN "ev" MP_TAC THEN USE_THEN "gev" MP_TAC THEN
    REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    REWRITE_TAC[] THEN MESON_TAC[];
    REWRITE_TAC[EVENTUALLY_AT] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC)] THEN
  MATCH_MP_TAC ANALYTIC_AT_TRANSFORM THEN
  MAP_EVERY EXISTS_TAC [`g:complex->complex`; `d:real`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:complex` THEN DISCH_TAC THEN
  ASM_CASES_TAC `y:complex = z` THENL
   [ASM_REWRITE_TAC[];
    REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[GSYM DIST_NZ]]);;

let CURVE_CHART_IMAGES_SEPARATE_PLACES =
let cce_disc = prove
 (`!(l:B ring) (h:complex->B) (rho:(B->bool)->real)
    (gam:(B->bool)->complex->(B->bool)) (v:B->bool) (s:B) (e:real).
      (!v. curve_place (complex_ring,l) h v
           ==> &0 < rho v /\ gam v (Cx(&0)) = v) /\
      (!v z. curve_place (complex_ring,l) h v
             ==> curve_place (complex_ring,l) h (gam v z)) /\
      (!v f z. curve_place (complex_ring,l) h v /\
               f IN ring_carrier l /\ ~(f = ring_0 l) /\
               z IN ball(Cx(&0),rho v)
               ==> has_meromorphic_order
                    (\u. curve_eval (complex_ring,l) h (gam v u) f)
                    z (curve_ord l (gam v z) f) /\
                   (&0 <= curve_ord l (gam v z) f
                    ==> (\u. curve_eval (complex_ring,l) h (gam v u) f)
                        analytic_on {z})) /\
      curve_place (complex_ring,l) h v /\ s IN v /\ ~(s = ring_0 l) /\
      &0 < e
      ==> ?d. &0 < d /\ d <= rho v /\
              !z. z IN ball(Cx(&0),d)
                  ==> s IN gam v z /\
                      norm(curve_eval (complex_ring,l) h (gam v z) s -
                           curve_eval (complex_ring,l) h v s) < e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(s:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[CURVE_PLACE_IMP; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < (rho:(B->bool)->real) v /\
    (gam:(B->bool)->complex->(B->bool)) v (Cx(&0)) = v`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`v:B->bool`; `s:B`; `Cx(&0)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[CENTRE_IN_BALL]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[CURVE_PLACE_ORD_NONNEG]; ALL_TAC] THEN
  REWRITE_TAC[analytic_on; IN_SING; FORALL_UNWIND_THM2] THEN
  DISCH_THEN(X_CHOOSE_THEN `e0:real` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HOLOMORPHIC_ON_IMP_CONTINUOUS_ON) THEN
  REWRITE_TAC[continuous_on] THEN
  DISCH_THEN(MP_TAC o SPEC `Cx(&0)`) THEN ASM_REWRITE_TAC[CENTRE_IN_BALL] THEN
  DISCH_THEN(MP_TAC o SPEC `e:real`) THEN
  ASM_REWRITE_TAC[dist; COMPLEX_SUB_RZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min d1 (min e0 ((rho:(B->bool)->real) v))` THEN
  REPEAT CONJ_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN
  REWRITE_TAC[IN_BALL; dist; COMPLEX_SUB_LZERO; NORM_NEG] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\u. curve_eval (complex_ring,l) (h:complex->B)
           ((gam:(B->bool)->complex->(B->bool)) v u) (s:B))
    analytic_on {z}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN EXISTS_TAC `ball(Cx(&0),e0)` THEN
    ASM_SIMP_TAC[ANALYTIC_ON_OPEN; OPEN_BALL; SING_SUBSET; IN_BALL; dist;
                 COMPLEX_SUB_LZERO; NORM_NEG] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= curve_ord l ((gam:(B->bool)->complex->(B->bool)) v z) (s:B)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`v:B->bool`; `s:B`; `z:complex`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_BALL; dist; COMPLEX_SUB_LZERO; NORM_NEG] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[MATCH_MP HAS_MEROMORPHIC_ORDER_NONNEG (CONJUNCT1 th)]) THEN
    EXISTS_TAC
     `\u. curve_eval (complex_ring,l) (h:complex->B)
            ((gam:(B->bool)->complex->(B->bool)) v u) (s:B)` THEN
    ASM_REWRITE_TAC[EVENTUALLY_TRUE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
                   `(gam:(B->bool)->complex->(B->bool)) v z`; `s:B`]
     CURVE_PLACE_MEM_ORD) THEN
    ASM_SIMP_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[IN_BALL; dist; COMPLEX_SUB_LZERO; NORM_NEG] THEN
    ASM_REAL_ARITH_TAC]) in
  let prod = prove
   (`!(a:complex) (b:complex) (c:complex).
       norm(a - c) < &1 /\ norm b < inv(norm c + &1)
       ==> norm a * norm b < &1`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (MP_TAC o MATCH_MP (NORM_ARITH
       `norm((a:complex) - c) < &1 ==> norm a < norm c + &1`)) ASSUME_TAC) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `&0 < norm(c:complex) + &1` ASSUME_TAC THENL
     [MP_TAC(ISPEC `c:complex` NORM_POS_LE) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LTE_TRANS THEN
    EXISTS_TAC `(norm(c:complex) + &1) * inv(norm c + &1)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL2 THEN ASM_REWRITE_TAC[NORM_POS_LE];
      ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ; REAL_LE_REFL]]) in
  prove
 (`!(l:B ring) (h:complex->B) (rho:(B->bool)->real)
    (gam:(B->bool)->complex->(B->bool)) (TP:(B->bool)topology)
    (v:B->bool) (w:B->bool) (f:B).
      field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
      (!v. curve_place (complex_ring,l) h v
           ==> &0 < rho v /\ gam v (Cx(&0)) = v) /\
      (!v z. curve_place (complex_ring,l) h v
             ==> curve_place (complex_ring,l) h (gam v z)) /\
      (!v z. curve_place (complex_ring,l) h v /\ z IN ball(Cx(&0),rho v)
             ==> curve_ord l (gam v z)
                  (ring_sub l (curve_uniformizer l v) (h z)) = &1) /\
      (!v f z. curve_place (complex_ring,l) h v /\
               f IN ring_carrier l /\ ~(f = ring_0 l) /\
               z IN ball(Cx(&0),rho v)
               ==> has_meromorphic_order
                    (\u. curve_eval (complex_ring,l) h (gam v u) f)
                    z (curve_ord l (gam v z) f) /\
                   (&0 <= curve_ord l (gam v z) f
                    ==> (\u. curve_eval (complex_ring,l) h (gam v u) f)
                        analytic_on {z})) /\
      (!v U. curve_place (complex_ring,l) h v /\ open U /\
             U SUBSET ball(Cx(&0),rho v)
             ==> open_in TP (IMAGE (gam v) U)) /\
      curve_place (complex_ring,l) h v /\ curve_place (complex_ring,l) h w /\
      f IN v /\ ~(f IN w)
      ==> ?u u'. open_in TP u /\ open_in TP u' /\ v IN u /\ w IN u' /\
                 DISJOINT u u'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w:B->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f:B) IN ring_carrier l /\ ~(f = ring_0 l)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[CURVE_PLACE_IMP; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv l (f:B) IN ring_carrier l /\ ~(ring_inv l f = ring_0 l)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < curve_ord l (w:B->bool) (ring_inv l (f:B))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w:B->bool`;
                   `f:B`] CURVE_ORD_INV) THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w:B->bool`;
                   `f:B`] CURVE_PLACE_MEM_ORD) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv l (f:B) IN w` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w:B->bool`;
                   `ring_inv l (f:B)`] CURVE_PLACE_MEM_ORD) THEN
    ASM_SIMP_TAC[INT_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_eval (complex_ring,l) (h:complex->B) w (ring_inv l (f:B)) = Cx(&0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w:B->bool`;
                   `ring_inv l (f:B)`] CURVE_EVAL_EQ_0) THEN
    ASM_SIMP_TAC[CURVE_PLACE_DEGREE_COMPLEX; COMPLEX_RING_CLAUSES;
                 INT_ARITH `!x:int. &0 < x ==> &1 <= x`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `rho:(B->bool)->real`;
    `gam:(B->bool)->complex->(B->bool)`; `v:B->bool`; `f:B`; `&1:real`]
    cce_disc) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_LT_01]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "D1")))) THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `rho:(B->bool)->real`;
    `gam:(B->bool)->complex->(B->bool)`; `w:B->bool`; `ring_inv l (f:B)`;
    `inv(norm(curve_eval (complex_ring,l) (h:complex->B) v f) + &1)`]
    cce_disc) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_INV_EQ; NORM_ARITH `&0 < norm(x:complex) + &1`];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "D2")))) THEN
  EXISTS_TAC
   `IMAGE ((gam:(B->bool)->complex->(B->bool)) v) (ball(Cx(&0),d1))` THEN
  EXISTS_TAC
   `IMAGE ((gam:(B->bool)->complex->(B->bool)) w) (ball(Cx(&0),d2))` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[OPEN_BALL; SUBSET_BALL];
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[OPEN_BALL; SUBSET_BALL];
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `Cx(&0)` THEN
    ASM_SIMP_TAC[CENTRE_IN_BALL];
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `Cx(&0)` THEN
    ASM_SIMP_TAC[CENTRE_IN_BALL];
    ALL_TAC] THEN
  REWRITE_TAC[IN_DISJOINT; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:B->bool` (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `z1:complex` (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC))
   (X_CHOOSE_THEN `z2:complex`
     (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)))) THEN
  REMOVE_THEN "D1" (MP_TAC o SPEC `z1:complex`) THEN
  REMOVE_THEN "D2" (MP_TAC o SPEC `z2:complex`) THEN
  ASM_REWRITE_TAC[COMPLEX_SUB_RZERO] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `curve_place (complex_ring,l) (h:complex->B) p` ASSUME_TAC THENL
   [UNDISCH_TAC `(gam:(B->bool)->complex->(B->bool)) v z1 = p` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `p:B->bool`;
                 `f:B`; `ring_inv l (f:B)`] CURVE_EVAL_MUL) THEN
  ASM_SIMP_TAC[CURVE_PLACE_DEGREE_COMPLEX; FIELD_MUL_RINV; CURVE_EVAL_1;
               COMPLEX_RING_CLAUSES] THEN
  DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real` o SYM) THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  MATCH_MP_TAC(REAL_ARITH `(x:real) < &1 ==> ~(x = &1)`) THEN
  MATCH_MP_TAC prod THEN
  EXISTS_TAC `curve_eval (complex_ring,l) (h:complex->B) v f` THEN
  ASM_REWRITE_TAC[]);;

let CURVE_COMPLEX_CHARTS_EXIST =
let cce_evt = prove
 (`!(l:B ring) (h:complex->B) (w:B->bool) (t:B) (c:complex).
      field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
      curve_place (complex_ring,l) h w /\ t IN ring_carrier l /\
      curve_ord l w (ring_sub l t (h c)) = &1
      ==> t IN w /\ curve_eval (complex_ring,l) h w t = c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `(h:complex->B) c IN w` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:complex->B) c IN ring_carrier l` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub l (t:B) (h(c:complex)) IN ring_carrier l`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_sub l (t:B) (h(c:complex)) = ring_0 l)` ASSUME_TAC
  THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `curve_ord l (w:B->bool) (ring_sub l (t:B) (h(c:complex))) = &1` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub l (t:B) (h(c:complex)) IN w` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w:B->bool`;
      `ring_sub l (t:B) (h(c:complex))`] CURVE_PLACE_MEM_ORD) THEN
    ASM_REWRITE_TAC[INT_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:B) IN w` ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_add l (ring_sub l (t:B) (h(c:complex))) (h c) IN w`
    MP_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_RULE `ring_add (r:B ring) (ring_sub r x y) y = x`]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_eval (complex_ring,l) h w (ring_sub l (t:B) (h(c:complex))) =
    Cx(&0)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w:B->bool`;
      `ring_sub l (t:B) (h(c:complex))`] CURVE_EVAL_EQ_0) THEN
    ASM_SIMP_TAC[CURVE_PLACE_DEGREE_COMPLEX; INT_LE_REFL;
                 COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `w:B->bool`; `t:B`;
    `c:complex`] CURVE_EVAL_SUB_CONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
  REWRITE_TAC[COMPLEX_SUB_0]) in
let cce_r29a = prove
 (`!(l:B ring) (h:complex->B) x.
      field_extension (complex_ring,l) h /\
      transcendental_over (complex_ring,l) h x /\
      finite_extension
       (subfield_generated l
         (x INSERT IMAGE h (ring_carrier complex_ring)),l) I /\
      curve_over (complex_ring,l) h
      ==> ?(rho:(B->bool)->real) (gam:(B->bool)->complex->(B->bool)).
            !v. curve_place (complex_ring,l) h v
                ==> &0 < rho v /\
                    (!z. curve_place (complex_ring,l) h (gam v z)) /\
                    gam v (Cx(&0)) = v /\
                    (!z. z IN ball(Cx(&0),rho v)
                         ==> curve_ord l (gam v z)
                              (ring_sub l (curve_uniformizer l v) (h z)) =
                             &1) /\
                    !f z. f IN ring_carrier l /\ ~(f = ring_0 l) /\
                          z IN ball(Cx(&0),rho v)
                          ==> has_meromorphic_order
                               (\u. curve_eval (complex_ring,l) h (gam v u) f)
                               z (curve_ord l (gam v z) f) /\
                              (&0 <= curve_ord l (gam v z) f
                               ==> (\u. curve_eval (complex_ring,l) h
                                          (gam v u) f)
                                   analytic_on {z})`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!v:B->bool. ?(rho:real) (gam:complex->(B->bool)).
      curve_place (complex_ring,l:B ring) (h:complex->B) v
      ==> &0 < rho /\ (!z. curve_place (complex_ring,l) h (gam z)) /\
          gam (Cx(&0)) = v /\
          (!z. z IN ball(Cx(&0),rho)
               ==> curve_ord l (gam z)
                    (ring_sub l (curve_uniformizer l v) (h z)) = &1) /\
          !f z. f IN ring_carrier l /\ ~(f = ring_0 l) /\
                z IN ball(Cx(&0),rho)
                ==> has_meromorphic_order
                     (\u. curve_eval (complex_ring,l) h (gam u) f) z
                     (curve_ord l (gam z) f) /\
                    (&0 <= curve_ord l (gam z) f
                     ==> (\u. curve_eval (complex_ring,l) h (gam u) f)
                         analytic_on {z})`
  MP_TAC THENL
   [X_GEN_TAC `v:B->bool` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
    DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_UNIFORMIZER) THEN
    MATCH_MP_TAC CURVE_LOCAL_PARAM_EXISTS THEN EXISTS_TAC `x:B` THEN
      ASM_REWRITE_TAC[];
    REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN ACCEPT_TAC]) in
let cce_r29b = prove
 (`!(l:B ring) (h:complex->B) (v:B->bool) (rho:real)
    (gam:complex->(B->bool)).
      field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
      curve_place (complex_ring,l) h v /\ &0 < rho /\
      (!z. curve_place (complex_ring,l) h (gam z)) /\ gam (Cx(&0)) = v /\
      (!z. z IN ball(Cx(&0),rho)
           ==> curve_ord l (gam z)
                (ring_sub l (curve_uniformizer l v) (h z)) = &1)
      ==> (!z. z IN ball(Cx(&0),rho)
               ==> curve_uniformizer l v IN gam z /\
                   curve_eval (complex_ring,l) h (gam z)
                    (curve_uniformizer l v) = z) /\
          v IN IMAGE gam (ball(Cx(&0),rho)) /\
          curve_eval (complex_ring,l) h v (curve_uniformizer l v) = Cx(&0) /\
          IMAGE (\w. curve_eval (complex_ring,l) h w (curve_uniformizer l v))
                (IMAGE gam (ball(Cx(&0),rho))) = ball(Cx(&0),rho) /\
          (!w. w IN IMAGE gam (ball(Cx(&0),rho))
               ==> gam (curve_eval (complex_ring,l) h w
                         (curve_uniformizer l v)) = w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_UNIFORMIZER) THEN
  SUBGOAL_THEN
   `!z:complex. z IN ball(Cx(&0),rho)
      ==> curve_uniformizer (l:B ring) (v:B->bool) IN
            (gam:complex->(B->bool)) z /\
          curve_eval (complex_ring,l) (h:complex->B) (gam z)
            (curve_uniformizer l v) = z`
  (LABEL_TAC "ev") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC cce_evt THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `Cx(&0) IN ball(Cx(&0),rho)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CENTRE_IN_BALL]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `Cx(&0)` THEN ASM_REWRITE_TAC[];
    REMOVE_THEN "ev" (MP_TAC o SPEC `Cx(&0)`) THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN
    MATCH_MP_TAC(SET_RULE
     `(!z:complex. z IN s ==> (f:complex->complex) z = z)
      ==> IMAGE f s = s`) THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REMOVE_THEN "ev" (MP_TAC o SPEC `z:complex`) THEN ASM_SIMP_TAC[];
    REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `z:complex` THEN
    DISCH_TAC THEN REMOVE_THEN "ev" (MP_TAC o SPEC `z:complex`) THEN
    ASM_SIMP_TAC[]]) in
let cce_r29c2 = prove
 (`!(l:B ring) (h:complex->B) (rho:(B->bool)->real)
    (gam:(B->bool)->complex->(B->bool)) (v:B->bool) (w:B->bool)
    (U:complex->bool).
      field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
      (!v. curve_place (complex_ring,l) h v
           ==> &0 < rho v /\ gam v (Cx(&0)) = v) /\
      (!v z. curve_place (complex_ring,l) h v
             ==> curve_place (complex_ring,l) h (gam v z)) /\
      (!v z. curve_place (complex_ring,l) h v /\ z IN ball(Cx(&0),rho v)
             ==> curve_ord l (gam v z)
                  (ring_sub l (curve_uniformizer l v) (h z)) = &1) /\
      (!v f z. curve_place (complex_ring,l) h v /\
               f IN ring_carrier l /\ ~(f = ring_0 l) /\
               z IN ball(Cx(&0),rho v)
               ==> has_meromorphic_order
                    (\u. curve_eval (complex_ring,l) h (gam v u) f)
                    z (curve_ord l (gam v z) f) /\
                   (&0 <= curve_ord l (gam v z) f
                    ==> (\u. curve_eval (complex_ring,l) h (gam v u) f)
                        analytic_on {z})) /\
      curve_place (complex_ring,l) h v /\ curve_place (complex_ring,l) h w /\
      open U /\ U SUBSET ball(Cx(&0),rho v)
      ==> open {z | z IN ball(Cx(&0),rho w) /\ gam w z IN IMAGE (gam v) U}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v:B->bool`]
    CURVE_UNIFORMIZER) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(curve_uniformizer (l:B ring) (v:B->bool) = ring_0 l)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `curve_ord (l:B ring) v (curve_uniformizer l v) = &1` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `v:B->bool`;
    `(rho:(B->bool)->real) v`; `(gam:(B->bool)->complex->(B->bool)) v`]
    cce_r29b) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  REWRITE_TAC[GSYM INTERIOR_EQ] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[INTERIOR_SUBSET] THEN
  REWRITE_TAC[SUBSET; IN_INTERIOR_EVENTUALLY; IN_ELIM_THM] THEN
  X_GEN_TAC `z2:complex` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(gam:(B->bool)->complex->(B->bool)) w z2 IN IMAGE (gam v) U`
  THEN REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `z1:complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`;
    `(gam:(B->bool)->complex->(B->bool)) v`;
    `(gam:(B->bool)->complex->(B->bool)) w`;
    `curve_uniformizer (l:B ring) (v:B->bool)`; `U:complex->bool`;
    `ball(Cx(&0),(rho:(B->bool)->real) w)`; `z1:complex`; `z2:complex`]
    CURVE_LOCAL_PARAM_AGREE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[EVENTUALLY_IN_OPEN; OPEN_BALL]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `eventually (\z. curve_eval (complex_ring,l) h
      ((gam:(B->bool)->complex->(B->bool)) w z)
      (curve_uniformizer (l:B ring) (v:B->bool)) IN U) (at z2)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\z. curve_eval (complex_ring,l) h
      ((gam:(B->bool)->complex->(B->bool)) w z)
      (curve_uniformizer (l:B ring) (v:B->bool))`; `{z2:complex}`;
      `z2:complex`] ANALYTIC_ON_IMP_DIFFERENTIABLE_AT) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_SING] THEN
      MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
        `(gam:(B->bool)->complex->(B->bool)) v z1`;
        `curve_uniformizer (l:B ring) (v:B->bool)`]
        CURVE_PLACE_ORD_NONNEG) THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`w:B->bool`;
        `curve_uniformizer (l:B ring) (v:B->bool)`; `z2:complex`]) THEN
      ASM_SIMP_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT) THEN
    REWRITE_TAC[CONTINUOUS_AT; TENDSTO_ALT] THEN
    DISCH_THEN(MP_TAC o SPEC `U:complex->bool`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ball(Cx(&0),(rho:(B->bool)->real) w)`; `z2:complex`]
    EVENTUALLY_IN_OPEN) THEN ASM_REWRITE_TAC[OPEN_BALL] THEN
  UNDISCH_TAC
   `eventually (\z. curve_eval (complex_ring,l) h
      ((gam:(B->bool)->complex->(B->bool)) w z)
      (curve_uniformizer (l:B ring) (v:B->bool)) IN U) (at z2)` THEN
  UNDISCH_TAC
   `eventually (\z. (gam:(B->bool)->complex->(B->bool)) w z =
      gam v (curve_eval (complex_ring,l) h (gam w z)
             (curve_uniformizer (l:B ring) (v:B->bool)))) (at z2)` THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `curve_eval (complex_ring,l) h
    ((gam:(B->bool)->complex->(B->bool)) w z)
    (curve_uniformizer (l:B ring) (v:B->bool))` THEN
  ASM_REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC) in
let cce_r29chart = prove
 (`!(l:B ring) (h:complex->B) (rho:(B->bool)->real)
    (gam:(B->bool)->complex->(B->bool)) (v:B->bool)
    (TP:(B->bool)topology).
      field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
      (!v. curve_place (complex_ring,l) h v
           ==> &0 < rho v /\ gam v (Cx(&0)) = v) /\
      (!v z. curve_place (complex_ring,l) h v
             ==> curve_place (complex_ring,l) h (gam v z)) /\
      (!v z. curve_place (complex_ring,l) h v /\ z IN ball(Cx(&0),rho v)
             ==> curve_ord l (gam v z)
                  (ring_sub l (curve_uniformizer l v) (h z)) = &1) /\
      (!v f z. curve_place (complex_ring,l) h v /\
               f IN ring_carrier l /\ ~(f = ring_0 l) /\
               z IN ball(Cx(&0),rho v)
               ==> has_meromorphic_order
                    (\u. curve_eval (complex_ring,l) h (gam v u) f)
                    z (curve_ord l (gam v z) f) /\
                   (&0 <= curve_ord l (gam v z) f
                    ==> (\u. curve_eval (complex_ring,l) h (gam v u) f)
                        analytic_on {z})) /\
      curve_place (complex_ring,l) h v /\
      topspace TP = {w | curve_place (complex_ring,l) h w} /\
      (!s. open_in TP s
           ==> open_in (subtopology euclidean (ball(Cx(&0),rho v)))
                {x | x IN ball(Cx(&0),rho v) /\ gam v x IN s}) /\
      (!u. open u ==> open_in TP (IMAGE (gam v) (u INTER ball(Cx(&0),rho v))))
      ==> partial_homeomorphism (TP,euclidean)
           (IMAGE (gam v) (ball(Cx(&0),rho v)),
            (\w. curve_eval (complex_ring,l) h w (curve_uniformizer l v)),
            gam v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `v:B->bool`;
    `(rho:(B->bool)->real) v`; `(gam:(B->bool)->complex->(B->bool)) v`]
    cce_r29b) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `{w | curve_place (complex_ring,l) (h:complex->B) w} INTER
    IMAGE ((gam:(B->bool)->complex->(B->bool)) v)
     (ball(Cx(&0),(rho:(B->bool)->real) v)) =
    IMAGE (gam v) (ball(Cx(&0),rho v))` ASSUME_TAC THENL
   [REWRITE_TAC[SET_RULE
      `!s t:(B->bool)->bool. s INTER t = t <=> t SUBSET s`; SUBSET;
      FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[partial_homeomorphism] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `(:complex)`) THEN
    REWRITE_TAC[OPEN_UNIV; INTER_UNIV]; ALL_TAC] THEN
  CONJ_TAC THENL [REWRITE_TAC[GSYM OPEN_IN; OPEN_BALL]; ALL_TAC] THEN
  REWRITE_TAC[homeomorphic_maps; TOPSPACE_SUBTOPOLOGY; TOPSPACE_EUCLIDEAN;
    INTER_UNIV] THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY; TOPSPACE_SUBTOPOLOGY] THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN
    REWRITE_TAC[continuous_map; TOPSPACE_SUBTOPOLOGY; TOPSPACE_EUCLIDEAN;
      IN_UNIV; GSYM OPEN_IN] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `u:complex->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
    EXISTS_TAC `IMAGE ((gam:(B->bool)->complex->(B->bool)) v)
      (u INTER ball(Cx(&0),(rho:(B->bool)->real) v))` THEN
    ASM_SIMP_TAC[] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_INTER; IN_IMAGE] THEN
    X_GEN_TAC `y:B->bool` THEN EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `z:complex`
        STRIP_ASSUME_TAC) MP_TAC) THEN ASM_SIMP_TAC[] THEN DISCH_TAC THEN
      CONJ_TAC THEN EXISTS_TAC `z:complex` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `z:complex`
        STRIP_ASSUME_TAC) (K ALL_TAC)) THEN ASM_SIMP_TAC[] THEN
      EXISTS_TAC `z:complex` THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY;
      TOPSPACE_EUCLIDEAN_SUBTOPOLOGY; SUBSET_REFL] THEN
    REWRITE_TAC[continuous_map; TOPSPACE_EUCLIDEAN_SUBTOPOLOGY] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[]]) in
let cce_r29tp = prove
 (`!(l:B ring) (h:complex->B) (rho:(B->bool)->real)
    (gam:(B->bool)->complex->(B->bool)) (v:B->bool) (U:complex->bool).
      field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
      (!v. curve_place (complex_ring,l) h v
           ==> &0 < rho v /\ gam v (Cx(&0)) = v) /\
      (!v z. curve_place (complex_ring,l) h v
             ==> curve_place (complex_ring,l) h (gam v z)) /\
      (!v z. curve_place (complex_ring,l) h v /\ z IN ball(Cx(&0),rho v)
             ==> curve_ord l (gam v z)
                  (ring_sub l (curve_uniformizer l v) (h z)) = &1) /\
      (!v f z. curve_place (complex_ring,l) h v /\
               f IN ring_carrier l /\ ~(f = ring_0 l) /\
               z IN ball(Cx(&0),rho v)
               ==> has_meromorphic_order
                    (\u. curve_eval (complex_ring,l) h (gam v u) f)
                    z (curve_ord l (gam v z) f) /\
                   (&0 <= curve_ord l (gam v z) f
                    ==> (\u. curve_eval (complex_ring,l) h (gam v u) f)
                        analytic_on {z})) /\
      curve_place (complex_ring,l) h v /\
      open U /\ U SUBSET ball(Cx(&0),rho v)
      ==> open_in
           (topology
             {s | s SUBSET {w | curve_place (complex_ring,l) h w} /\
                  !k. curve_place (complex_ring,l) h k
                      ==> open_in (subtopology euclidean (ball(Cx(&0),rho k)))
                           {x | x IN topspace (subtopology euclidean
                                                (ball(Cx(&0),rho k))) /\
                                gam k x IN s}})
           (IMAGE (gam v) U)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`curve_place (complex_ring,l) (h:complex->B)`;
    `\k:B->bool. subtopology euclidean
                  (ball(Cx(&0),(rho:(B->bool)->real) k))`;
    `gam:(B->bool)->complex->(B->bool)`;
    `{w:B->bool | curve_place (complex_ring,l) h w}`]
      OPEN_IN_TOPSPACE_FINAL_TOPOLOGY) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `rho:(B->bool)->real`;
    `gam:(B->bool)->complex->(B->bool)`; `v:B->bool`; `w:B->bool`;
    `U:complex->bool`] cce_r29c2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC OPEN_SUBSET THEN ASM_REWRITE_TAC[] THEN SET_TAC[]) in
let cce_r29d2 = prove
 (`!(l:B ring) (h:complex->B) (rho:(B->bool)->real)
    (gam:(B->bool)->complex->(B->bool)) (v:B->bool) (w:B->bool).
      field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
      (!v. curve_place (complex_ring,l) h v
           ==> &0 < rho v /\ gam v (Cx(&0)) = v) /\
      (!v z. curve_place (complex_ring,l) h v
             ==> curve_place (complex_ring,l) h (gam v z)) /\
      (!v z. curve_place (complex_ring,l) h v /\ z IN ball(Cx(&0),rho v)
             ==> curve_ord l (gam v z)
                  (ring_sub l (curve_uniformizer l v) (h z)) = &1) /\
      (!v f z. curve_place (complex_ring,l) h v /\
               f IN ring_carrier l /\ ~(f = ring_0 l) /\
               z IN ball(Cx(&0),rho v)
               ==> has_meromorphic_order
                    (\u. curve_eval (complex_ring,l) h (gam v u) f)
                    z (curve_ord l (gam v z) f) /\
                   (&0 <= curve_ord l (gam v z) f
                    ==> (\u. curve_eval (complex_ring,l) h (gam v u) f)
                        analytic_on {z})) /\
      curve_place (complex_ring,l) h v /\ curve_place (complex_ring,l) h w
      ==> ((\x. curve_eval (complex_ring,l) h x (curve_uniformizer l w)) o
           gam v) holomorphic_on
          IMAGE (\x. curve_eval (complex_ring,l) h x (curve_uniformizer l v))
                (IMAGE (gam v) (ball(Cx(&0),rho v)) INTER
                 IMAGE (gam w) (ball(Cx(&0),rho w)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w:B->bool`]
    CURVE_UNIFORMIZER) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(curve_uniformizer (l:B ring) (w:B->bool) = ring_0 l)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `curve_ord (l:B ring) w (curve_uniformizer l w) = &1` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `v:B->bool`;
    `(rho:(B->bool)->real) v`; `(gam:(B->bool)->complex->(B->bool)) v`]
    cce_r29b) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `w:B->bool`;
    `(rho:(B->bool)->real) w`; `(gam:(B->bool)->complex->(B->bool)) w`]
    cce_r29b) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
  EXISTS_TAC `{z | z IN ball(Cx(&0),(rho:(B->bool)->real) v) /\
                   (gam:(B->bool)->complex->(B->bool)) v z IN
                   IMAGE (gam w) (ball(Cx(&0),rho w))}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ANALYTIC_IMP_HOLOMORPHIC THEN
    ONCE_REWRITE_TAC[ANALYTIC_ON_ANALYTIC_AT] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_IMAGE; o_DEF] THEN
    X_GEN_TAC `z:complex` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `z2:complex` STRIP_ASSUME_TAC)) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`v:B->bool`;
      `curve_uniformizer (l:B ring) (w:B->bool)`; `z:complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`]
      CURVE_PLACE_ORD_NONNEG) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INTER; IN_ELIM_THM] THEN
    REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `z1:complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[]]) in
let cce_r29e = prove
 (`!(l:B ring) (h:complex->B) (x:B) (rho:(B->bool)->real)
    (gam:(B->bool)->complex->(B->bool)) (TP:(B->bool)topology).
      field_extension (complex_ring,l) h /\
      transcendental_over (complex_ring,l) h x /\
      finite_extension
       (subfield_generated l
         (x INSERT IMAGE h (ring_carrier complex_ring)),l) I /\
      curve_over (complex_ring,l) h /\
      (!v. curve_place (complex_ring,l) h v
           ==> &0 < rho v /\ gam v (Cx(&0)) = v) /\
      (!v z. curve_place (complex_ring,l) h v
             ==> curve_place (complex_ring,l) h (gam v z)) /\
      (!v z. curve_place (complex_ring,l) h v /\ z IN ball(Cx(&0),rho v)
             ==> curve_ord l (gam v z)
                  (ring_sub l (curve_uniformizer l v) (h z)) = &1) /\
      (!v f z. curve_place (complex_ring,l) h v /\
               f IN ring_carrier l /\ ~(f = ring_0 l) /\
               z IN ball(Cx(&0),rho v)
               ==> has_meromorphic_order
                    (\u. curve_eval (complex_ring,l) h (gam v u) f)
                    z (curve_ord l (gam v z) f) /\
                   (&0 <= curve_ord l (gam v z) f
                    ==> (\u. curve_eval (complex_ring,l) h (gam v u) f)
                        analytic_on {z})) /\
      topspace TP = {w | curve_place (complex_ring,l) h w} /\
      (!v s. curve_place (complex_ring,l) h v /\ open_in TP s
             ==> open_in (subtopology euclidean (ball(Cx(&0),rho v)))
                  {z | z IN ball(Cx(&0),rho v) /\ gam v z IN s})
      ==> compact_space TP`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`;
    `rho:(B->bool)->real`; `gam:(B->bool)->complex->(B->bool)`;
    `curve_uniformizer (l:B ring)`] CURVE_LOCAL_PARAM_FINITE_COVER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    MESON_TAC[ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`]
      CURVE_UNIFORMIZER];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM]] THEN
  MAP_EVERY X_GEN_TAC [`vs:(B->bool)->bool`; `r:(B->bool)->real`] THEN
  STRIP_TAC THEN REWRITE_TAC[compact_space] THEN
  SUBGOAL_THEN
   `topspace (TP:(B->bool)topology) =
    UNIONS (IMAGE (\v. IMAGE ((gam:(B->bool)->complex->(B->bool)) v)
                          (cball(Cx(&0),(r:(B->bool)->real) v))) vs)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_UNIONS; EXISTS_IN_IMAGE; IN_IMAGE] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; IN_CBALL_0] THEN
    X_GEN_TAC `w:B->bool` THEN EQ_TAC THENL
     [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `v:B->bool` (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC))) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC COMPACT_IN_UNIONS THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC IMAGE_COMPACT_IN THEN
  EXISTS_TAC
   `subtopology euclidean (ball(Cx(&0),(rho:(B->bool)->real) v))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; COMPACT_IN_EUCLIDEAN] THEN
    REWRITE_TAC[COMPACT_CBALL] THEN
    SUBGOAL_THEN `(r:(B->bool)->real) v < rho v` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_CBALL; IN_BALL] THEN MESON_TAC[REAL_LET_TRANS];
    REWRITE_TAC[continuous_map; TOPSPACE_EUCLIDEAN_SUBTOPOLOGY] THEN
    ASM_SIMP_TAC[IN_ELIM_THM]]) in
let cce_haus =
  let symsep = prove
   (`!(top:(A->bool)topology) (P:(A->bool)->bool).
       (!x y. P x /\ P y /\ (?f. f IN x /\ ~(f IN y))
              ==> ?u v. open_in top u /\ open_in top v /\ x IN u /\
                        y IN v /\ DISJOINT u v)
       ==> !x y. P x /\ P y /\ ~(x = y)
                 ==> ?u v. open_in top u /\ open_in top v /\ x IN u /\
                           y IN v /\ DISJOINT u v`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`x:A->bool`; `y:A->bool`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(?f:A. f IN x /\ ~(f IN y)) \/ (?f:A. f IN y /\ ~(f IN x))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `~(x:A->bool = y)` THEN REWRITE_TAC[EXTENSION] THEN
      MESON_TAC[];
      ASM_SMT_TAC[];
      ASM_SMT_TAC[DISJOINT_SYM]]) in
  prove
 (`!(l:B ring) (h:complex->B) (rho:(B->bool)->real)
    (gam:(B->bool)->complex->(B->bool)).
      field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
      (!v. curve_place (complex_ring,l) h v
           ==> &0 < rho v /\ gam v (Cx(&0)) = v) /\
      (!v z. curve_place (complex_ring,l) h v
             ==> curve_place (complex_ring,l) h (gam v z)) /\
      (!v z. curve_place (complex_ring,l) h v /\ z IN ball(Cx(&0),rho v)
             ==> curve_ord l (gam v z)
                  (ring_sub l (curve_uniformizer l v) (h z)) = &1) /\
      (!v f z. curve_place (complex_ring,l) h v /\
               f IN ring_carrier l /\ ~(f = ring_0 l) /\
               z IN ball(Cx(&0),rho v)
               ==> has_meromorphic_order
                    (\u. curve_eval (complex_ring,l) h (gam v u) f)
                    z (curve_ord l (gam v z) f) /\
                   (&0 <= curve_ord l (gam v z) f
                    ==> (\u. curve_eval (complex_ring,l) h (gam v u) f)
                        analytic_on {z}))
      ==> hausdorff_space
           (topology
             {s | s SUBSET {w | curve_place (complex_ring,l) h w} /\
                  !k. curve_place (complex_ring,l) h k
                      ==> open_in (subtopology euclidean (ball(Cx(&0),rho k)))
                           {x | x IN topspace (subtopology euclidean
                                                (ball(Cx(&0),rho k))) /\
                                gam k x IN s}})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`curve_place (complex_ring,l) (h:complex->B)`;
    `\k:B->bool. subtopology euclidean
                  (ball(Cx(&0),(rho:(B->bool)->real) k))`;
    `gam:(B->bool)->complex->(B->bool)`;
    `{w:B->bool | curve_place (complex_ring,l) h w}`]
      OPEN_IN_TOPSPACE_FINAL_TOPOLOGY) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[hausdorff_space; CONJUNCT2 th]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN MATCH_MP_TAC symsep THEN
  MAP_EVERY X_GEN_TAC [`v:B->bool`; `w:B->bool`] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `rho:(B->bool)->real`;
    `gam:(B->bool)->complex->(B->bool)`] CURVE_CHART_IMAGES_SEPARATE_PLACES)
      THEN
  EXISTS_TAC `f:B` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC cce_r29tp THEN ASM_REWRITE_TAC[]) in
let cce_opgen = prove
 (`!(T0:A topology) (Q:K->bool) (rho:K->real) (f:K->complex->A)
    (u:A->bool).
     (!s. open_in T0 s <=>
          s SUBSET u /\
          !k. Q k
              ==> open_in (subtopology euclidean (ball(Cx(&0),rho k)))
                   {x | x IN topspace (subtopology euclidean
                                        (ball(Cx(&0),rho k))) /\
                        f k x IN s})
     ==> !k s. Q k /\ open_in T0 s
               ==> open_in (subtopology euclidean (ball(Cx(&0),rho k)))
                    {x | x IN ball(Cx(&0),rho k) /\ f k x IN s}`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) in
let cce_asm = prove
 (`!(l:B ring) (h:complex->B) (x:B) (rho:(B->bool)->real)
    (gam:(B->bool)->complex->(B->bool)).
      field_extension (complex_ring,l) h /\
      transcendental_over (complex_ring,l) h x /\
      finite_extension
       (subfield_generated l
         (x INSERT IMAGE h (ring_carrier complex_ring)),l) I /\
      curve_over (complex_ring,l) h /\
      (!v. curve_place (complex_ring,l) h v
           ==> &0 < rho v /\ gam v (Cx(&0)) = v) /\
      (!v z. curve_place (complex_ring,l) h v
             ==> curve_place (complex_ring,l) h (gam v z)) /\
      (!v z. curve_place (complex_ring,l) h v /\ z IN ball(Cx(&0),rho v)
             ==> curve_ord l (gam v z)
                  (ring_sub l (curve_uniformizer l v) (h z)) = &1) /\
      (!v f z. curve_place (complex_ring,l) h v /\
               f IN ring_carrier l /\ ~(f = ring_0 l) /\
               z IN ball(Cx(&0),rho v)
               ==> has_meromorphic_order
                    (\u. curve_eval (complex_ring,l) h (gam v u) f)
                    z (curve_ord l (gam v z) f) /\
                   (&0 <= curve_ord l (gam v z) f
                    ==> (\u. curve_eval (complex_ring,l) h (gam v u) f)
                        analytic_on {z}))
      ==> ?tp src cmap cinv.
            curve_complex_charts l h (tp,src,cmap,cinv) /\
            complex_manifold (tp,src,cmap,cinv) /\
            compact_space tp /\ hausdorff_space tp /\ connected_space tp /\
            curve_charts_meromorphic l h (tp,src,cmap,cinv)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`curve_place (complex_ring,l) (h:complex->B)`;
    `\k:B->bool. subtopology euclidean
                  (ball(Cx(&0),(rho:(B->bool)->real) k))`;
    `gam:(B->bool)->complex->(B->bool)`;
    `{w:B->bool | curve_place (complex_ring,l) h w}`]
      OPEN_IN_TOPSPACE_FINAL_TOPOLOGY) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
   let ts = CONJUNCT2 th
   and opd = BETA_RULE(MATCH_MP cce_opgen (CONJUNCT1 th)) in
   let t0 = rand(lhand(concl ts)) in
   let r29b = SPECL [`l:B ring`; `h:complex->B`; `v:B->bool`;
     `(rho:(B->bool)->real) v`; `(gam:(B->bool)->complex->(B->bool)) v`]
     cce_r29b in
   EXISTS_TAC t0 THEN
   EXISTS_TAC `\v:B->bool. IMAGE ((gam:(B->bool)->complex->(B->bool)) v)
                                 (ball(Cx(&0),(rho:(B->bool)->real) v))` THEN
   EXISTS_TAC `\v:B->bool. \w:B->bool. curve_eval (complex_ring,l)
                (h:complex->B) w (curve_uniformizer l v)` THEN
   EXISTS_TAC `gam:(B->bool)->complex->(B->bool)` THEN
   MATCH_MP_TAC(TAUT `p1 /\ (p1 ==> p2) /\ p3 /\ p4 /\ p6 /\
                      (p1 /\ p3 /\ p6 ==> p5)
                      ==> p1 /\ p2 /\ p3 /\ p4 /\ p5 /\ p6`) THEN
   REPEAT CONJ_TAC THENL
    [REWRITE_TAC[curve_complex_charts; complex_charted_space; ts] THEN
     REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
     MP_TAC r29b THEN
     ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(fun r -> REWRITE_TAC[r])] THEN
     MATCH_MP_TAC cce_r29chart THEN ASM_REWRITE_TAC[ts] THEN CONJ_TAC THEN
     REPEAT STRIP_TAC THENL
      [MATCH_MP_TAC opd THEN ASM_REWRITE_TAC[];
       MATCH_MP_TAC cce_r29tp THEN ASM_REWRITE_TAC[] THEN
       ASM_SIMP_TAC[OPEN_INTER; OPEN_BALL; INTER_SUBSET]];
     REWRITE_TAC[curve_complex_charts; complex_manifold] THEN STRIP_TAC THEN
     ASM_REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
     MATCH_MP_TAC cce_r29d2 THEN ASM_REWRITE_TAC[];
     MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`;
       `rho:(B->bool)->real`; `gam:(B->bool)->complex->(B->bool)`; t0]
       cce_r29e) THEN ASM_REWRITE_TAC[ts; opd];
     MATCH_MP_TAC cce_haus THEN ASM_REWRITE_TAC[];
     REWRITE_TAC[curve_charts_meromorphic] THEN REPEAT STRIP_TAC THEN
     MP_TAC r29b THEN
     ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(fun r -> REWRITE_TAC[r])] THEN
     FIRST_X_ASSUM(MP_TAC o SPECL [`v:B->bool`; `f:B`; `Cx(&0)`]) THEN
     ASM_SIMP_TAC[CENTRE_IN_BALL];
     STRIP_TAC THEN
     MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; t0;
       `\v:B->bool. IMAGE ((gam:(B->bool)->complex->(B->bool)) v)
                          (ball(Cx(&0),(rho:(B->bool)->real) v))`;
       `\v:B->bool. \w:B->bool. curve_eval (complex_ring,l)
                (h:complex->B) w (curve_uniformizer l v)`;
       `gam:(B->bool)->complex->(B->bool)`]
       CURVE_COMPLEX_CHARTS_CONNECTED) THEN
     ASM_REWRITE_TAC[]])) in
prove
 (`!(l:B ring) (h:complex->B) x.
      field_extension (complex_ring,l) h /\
      transcendental_over (complex_ring,l) h x /\
      finite_extension
       (subfield_generated l
         (x INSERT IMAGE h (ring_carrier complex_ring)),l) I /\
      curve_over (complex_ring,l) h
      ==> ?tp src cmap cinv.
            curve_complex_charts l h (tp,src,cmap,cinv) /\
            complex_manifold (tp,src,cmap,cinv) /\
            compact_space tp /\ hausdorff_space tp /\ connected_space tp /\
            curve_charts_meromorphic l h (tp,src,cmap,cinv)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:B ring`; `h:complex->B`; `x:B`] cce_r29a) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rho:(B->bool)->real`
   (X_CHOOSE_THEN `gam:(B->bool)->complex->(B->bool)` ASSUME_TAC)) THEN
  MATCH_MP_TAC cce_asm THEN
  MAP_EVERY EXISTS_TAC [`x:B`; `rho:(B->bool)->real`;
    `gam:(B->bool)->complex->(B->bool)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `v:B->bool`) THEN
  ASM_SIMP_TAC[]);;
