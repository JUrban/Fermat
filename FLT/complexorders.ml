(* ========================================================================= *)
(* Orders of zeros and poles of complex functions at a point: the predicates *)
(* meromorphic_at f z and has_meromorphic_order f z n (f has order n at z, n *)
(* an integer), the analytic order analytic_order f z, their basic algebra   *)
(* and their invariance under analytic changes of coordinates. There are 27  *)
(* main theorems; the other 12 theorems and the tactic AN_EVENTUALLY_TAC are *)
(* their helpers.                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 38 of the 39 theorems of this file are kept.  *)

needs "Multivariate/cauchy.ml";;

(* ========================================================================= *)
(* Definitions.                                                              *)
(* ========================================================================= *)

let meromorphic_at = new_definition
 `meromorphic_at (f:complex->complex) (z:complex) <=>
        ?n. (\w. (w - z) pow n * f w) analytic_on {z}`;;

let has_meromorphic_order = new_definition
 `has_meromorphic_order (f:complex->complex) (z:complex) (n:int) <=>
        ?fa. fa analytic_on {z} /\ ~(fa z = Cx(&0)) /\
            eventually
             (\w. f w =
                  (if &0 <= n then (w - z) pow num_of_int n
                   else inv((w - z) pow num_of_int(--n))) * fa w)
             (at z)`;;

(* analytic_order f z is 0 when f is not analytic at z or is locally zero *)
(* there. *)
let analytic_order = new_definition
 `analytic_order (f:complex->complex) (z:complex) =
        if f analytic_on {z} /\
           (?n. ~(higher_complex_derivative n f z = Cx(&0)))
        then minimal n. ~(higher_complex_derivative n f z = Cx(&0))
        else 0`;;

(* ========================================================================= *)
(* Eventually near a point, and analyticity at a point.                      *)
(* ========================================================================= *)

let EVENTUALLY_AT_NE = prove
 (`!z:complex. eventually (\w. ~(w = z)) (at z)`,
  GEN_TAC THEN REWRITE_TAC[EVENTUALLY_AT] THEN EXISTS_TAC `&1:real` THEN
  REWRITE_TAC[REAL_LT_01; DIST_NZ] THEN MESON_TAC[]);;

let EVENTUALLY_AT_OF_BALL = prove
 (`!P (z:real^N) r.
        &0 < r /\ (!w. w IN ball(z,r) ==> P w) ==> eventually P (at z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EVENTUALLY_AT] THEN
  EXISTS_TAC `r:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:real^N` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_BALL] THEN
  ONCE_REWRITE_TAC[DIST_SYM] THEN ASM_REWRITE_TAC[]);;

let EVENTUALLY_AT_COMPOSE_NE = prove
 (`!P (g:real^M->real^N) w0.
        g continuous (at w0) /\ eventually (\w. ~(g w = g w0)) (at w0) /\
        eventually P (at (g w0))
        ==> eventually (\w. P(g w)) (at w0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EVENTUALLY_AT; continuous_at] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(MP_TAC o SPEC `d2:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d3:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min d1 d3:real` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  X_GEN_TAC `w:real^M` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM DIST_NZ] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let AN_EVENTUALLY_TAC (v:term) =
  let is_ev tm =
    try fst(dest_const(fst(strip_comb tm))) = "eventually"
    with Failure _ -> false in
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_ev(concl th) then MP_TAC th else NO_TAC)) THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
    EVENTUALLY_MONO)) THEN
  X_GEN_TAC v THEN REWRITE_TAC[];;

let ANALYTIC_AT_TRANSFORM = prove
 (`!f g (z:complex) d.
        f analytic_on {z} /\ &0 < d /\ (!w. dist(w,z) < d ==> f w = g w)
        ==> g analytic_on {z}`,
  REWRITE_TAC[analytic_on; IN_SING; FORALL_UNWIND_THM2] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC)
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min e d:real` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN
  EXISTS_TAC `f:complex->complex` THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_BALL; REAL_LT_MIN] THEN ASM_MESON_TAC[DIST_SYM];
    MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
    EXISTS_TAC `ball(z:complex,e)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBSET_BALL THEN REAL_ARITH_TAC]);;

let ANALYTIC_AT_EVENTUALLY_EQ_AT = prove
 (`!f g (z:complex).
        f analytic_on {z} /\ g analytic_on {z} /\
        eventually (\w. f w = g w) (at z)
        ==> f z = g z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(f:complex->complex) continuous (at z) /\
                (g:complex->complex) continuous (at z)`
  MP_TAC THENL
   [ASM_MESON_TAC[ANALYTIC_ON_IMP_DIFFERENTIABLE_AT; IN_SING;
                  COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT];
    REWRITE_TAC[CONTINUOUS_AT] THEN STRIP_TAC] THEN
  MATCH_MP_TAC(ISPEC `at (z:complex)` LIM_UNIQUE) THEN
  EXISTS_TAC `f:complex->complex` THEN ASM_REWRITE_TAC[TRIVIAL_LIMIT_AT] THEN
  MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC `g:complex->complex` THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN ASM_REWRITE_TAC[]);;

let ANALYTIC_AT_EVENTUALLY_NONZERO = prove
 (`!f (z:complex).
        f analytic_on {z} /\ ~(f z = Cx(&0))
        ==> eventually (\w. ~(f w = Cx(&0))) (at z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:complex->complex`; `z:complex`; `Cx(&0)`]
    CONTINUOUS_AT_AVOID) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[ANALYTIC_ON_IMP_DIFFERENTIABLE_AT; IN_SING;
                  COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[EVENTUALLY_AT] THEN EXISTS_TAC `e:real` THEN
  ASM_MESON_TAC[DIST_SYM]);;

let COMPLEX_POW_MUL_CANCEL_LE = prove
 (`!x:complex p q u v.
        ~(x = Cx(&0)) /\ p <= q /\ x pow p * u = x pow q * v
        ==> u = x pow (q - p) * v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LE_EXISTS] THEN
  REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN DISCH_TAC THEN
  X_GEN_TAC `d:num` THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ADD_SUB2; COMPLEX_POW_ADD] THEN
  SUBGOAL_THEN `~((x:complex) pow p = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]; CONV_TAC COMPLEX_FIELD]);;

let ANALYTIC_AT_POW_EVENTUALLY_EQ = prove
 (`!fa ga (z:complex) p q.
        fa analytic_on {z} /\ ga analytic_on {z} /\
        ~(fa z = Cx(&0)) /\ ~(ga z = Cx(&0)) /\
        eventually (\w. (w - z) pow p * fa w = (w - z) pow q * ga w) (at z)
        ==> p = q`,
  SUBGOAL_THEN
   `!fa ga (z:complex) p q.
        fa analytic_on {z} /\ ga analytic_on {z} /\ ~(fa z = Cx(&0)) /\
        eventually (\w. (w - z) pow p * fa w = (w - z) pow q * ga w) (at z)
        ==> ~(p < q)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(fa:complex->complex) z = (z - z) pow (q - p) * ga z`
    MP_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
       [`fa:complex->complex`; `\w:complex. (w - z) pow (q - p) * ga w`;
        `z:complex`] ANALYTIC_AT_EVENTUALLY_EQ_AT)) THEN
      ASM_SIMP_TAC[ANALYTIC_AT_MUL; ANALYTIC_AT_POW; ANALYTIC_AT_SUB;
                   ANALYTIC_ON_ID; ANALYTIC_ON_CONST] THEN
      MP_TAC(ISPEC `z:complex` EVENTUALLY_AT_NE) THEN
      UNDISCH_TAC
       `eventually (\w. (w - z) pow p * fa w = (w - z) pow q * ga w)
                   (at (z:complex))` THEN
      REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
        EVENTUALLY_MONO)) THEN
      X_GEN_TAC `w:complex` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
      MATCH_MP_TAC COMPLEX_POW_MUL_CANCEL_LE THEN
      ASM_SIMP_TAC[COMPLEX_SUB_0; LT_IMP_LE];
      ASM_SIMP_TAC[COMPLEX_SUB_REFL; COMPLEX_POW_ZERO; COMPLEX_MUL_LZERO;
                   ARITH_RULE `(p:num) < q ==> ~(q - p = 0)`]];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ARITH_RULE `~((p:num) < q) /\ ~(q < p) ==> p = q`) THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THENL
     [MAP_EVERY EXISTS_TAC [`fa:complex->complex`; `ga:complex->complex`;
                            `z:complex`] THEN ASM_REWRITE_TAC[];
      MAP_EVERY EXISTS_TAC [`ga:complex->complex`; `fa:complex->complex`;
                            `z:complex`] THEN ASM_REWRITE_TAC[] THEN
      ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN ASM_REWRITE_TAC[]]]);;

let ANALYTIC_AT_EVENTUALLY_NE = prove
 (`!(g:complex->complex) w0.
        g analytic_on {w0} /\ ~(complex_derivative g w0 = Cx(&0))
        ==> eventually (\w. ~(g w = g w0)) (at w0)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [ANALYTIC_AT_BALL]) THEN
  MP_TAC(ISPECL [`g:complex->complex`; `ball(w0:complex,e)`; `1`]
    (INST [`w0:complex`,`z:complex`] HOLOMORPHIC_FACTOR_ORDER_OF_ZERO)) THEN
  ASM_REWRITE_TAC[OPEN_BALL; CENTRE_IN_BALL; HIGHER_COMPLEX_DERIVATIVE_1;
                  ARITH_RULE `0 < 1`; ARITH_RULE `~(0 < (m:num) /\ m < 1)`;
                  COMPLEX_POW_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:complex->complex` (X_CHOOSE_THEN `r:real`
    STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[EVENTUALLY_AT] THEN EXISTS_TAC `r:real` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(w:complex) IN ball(w0,r) /\ ~(w = w0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_BALL] THEN ONCE_REWRITE_TAC[DIST_SYM] THEN
    ASM_REWRITE_TAC[DIST_NZ];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN ASM_SIMP_TAC[COMPLEX_ENTIRE] THEN
  ASM_REWRITE_TAC[COMPLEX_SUB_0]);;

let EVENTUALLY_AT_COMPOSE_ANALYTIC = prove
 (`!P (g:complex->complex) w0.
        g analytic_on {w0} /\ ~(complex_derivative g w0 = Cx(&0)) /\
        eventually P (at (g w0))
        ==> eventually (\w. P(g w)) (at w0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EVENTUALLY_AT_COMPOSE_NE THEN
  ASM_SIMP_TAC[ANALYTIC_AT_EVENTUALLY_NE] THEN
  MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
  MATCH_MP_TAC ANALYTIC_ON_IMP_DIFFERENTIABLE_AT THEN
  EXISTS_TAC `{w0:complex}` THEN ASM_REWRITE_TAC[IN_SING]);;

(* ========================================================================= *)
(* The analytic order: the factorization f = (w - z)^n g with g(z) <> 0.     *)
(* ========================================================================= *)

let ANALYTIC_ORDER_FACTOR = prove
 (`!(f:complex->complex) z.
        f analytic_on {z} /\ ~(eventually (\w. f w = Cx(&0)) (at z))
        ==> ?g r. &0 < r /\ g holomorphic_on ball(z,r) /\
                  (!w. w IN ball(z,r) ==> ~(g w = Cx(&0))) /\
                  (!w. w IN ball(z,r)
                       ==> f w = (w - z) pow (analytic_order f z) * g w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [analytic_on]) THEN
  REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?n. ~(higher_complex_derivative n f (z:complex) = Cx(&0))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_FORALL_THM] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~(eventually (\w. (f:complex->complex) w = Cx(&0)) (at z))` THEN
    REWRITE_TAC[NOT_CLAUSES; EVENTUALLY_AT] THEN
    EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
    MATCH_MP_TAC HOLOMORPHIC_FUN_EQ_0_ON_BALL THEN
    MAP_EVERY EXISTS_TAC [`z:complex`; `e:real`] THEN
    ASM_REWRITE_TAC[IN_BALL] THEN ONCE_REWRITE_TAC[DIST_SYM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(higher_complex_derivative (analytic_order f z) f (z:complex) =
      Cx(&0)) /\
    (!m. m < analytic_order f z
         ==> higher_complex_derivative m f z = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[analytic_order] THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MINIMAL]) THEN
    REWRITE_TAC[NOT_CLAUSES];
    ALL_TAC] THEN
  ASM_CASES_TAC `analytic_order (f:complex->complex) z = 0` THENL
   [UNDISCH_TAC `~(higher_complex_derivative (analytic_order f z) f
                   (z:complex) = Cx(&0))` THEN
    ASM_REWRITE_TAC[higher_complex_derivative] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:complex->complex`; `z:complex`; `Cx(&0)`]
      CONTINUOUS_AT_AVOID) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[ANALYTIC_ON_IMP_DIFFERENTIABLE_AT; IN_SING;
                    COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT];
      DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC)] THEN
    MAP_EVERY EXISTS_TAC [`f:complex->complex`; `min d e:real`] THEN
    ASM_REWRITE_TAC[REAL_LT_MIN; complex_pow; COMPLEX_MUL_LID; IN_BALL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
      EXISTS_TAC `ball(z:complex,e)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SUBSET_BALL THEN REAL_ARITH_TAC;
      ASM_SIMP_TAC[]];
    MP_TAC(ISPECL [`f:complex->complex`; `ball(z:complex,e)`;
                   `analytic_order (f:complex->complex) z`]
      HOLOMORPHIC_FACTOR_ORDER_OF_ZERO) THEN
    ASM_SIMP_TAC[OPEN_BALL; CENTRE_IN_BALL; LE_1] THEN
    SUBGOAL_THEN `(f:complex->complex) z = Cx(&0)` SUBST1_TAC THENL
     [MP_TAC(ASSUME `!m. m < analytic_order f z
                         ==> higher_complex_derivative m f (z:complex) =
                             Cx(&0)`) THEN
      DISCH_THEN(MP_TAC o SPEC `0`) THEN
      REWRITE_TAC[higher_complex_derivative] THEN ASM_SIMP_TAC[LE_1];
      REWRITE_TAC[COMPLEX_SUB_RZERO] THEN
      REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN CONV_TAC TAUT]]);;

let ANALYTIC_ORDER_UNIQUE = prove
 (`!(f:complex->complex) g z n r.
        &0 < r /\ g holomorphic_on ball(z,r) /\ ~(g z = Cx(&0)) /\
        (!w. w IN ball(z,r) ==> f w = (w - z) pow n * g w)
        ==> analytic_order f z = n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(g:complex->complex) analytic_on {z}` ASSUME_TAC THENL
   [REWRITE_TAC[ANALYTIC_AT_BALL] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\w:complex. f w = (w - z) pow n * g w`; `z:complex`;
                 `r:real`] EVENTUALLY_AT_OF_BALL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(f:complex->complex) analytic_on {z}` ASSUME_TAC THENL
   [MATCH_MP_TAC ANALYTIC_AT_TRANSFORM THEN
    MAP_EVERY EXISTS_TAC [`\w:complex. (w - z) pow n * g w`; `r:real`] THEN
    ASM_SIMP_TAC[ANALYTIC_AT_MUL; ANALYTIC_AT_POW; ANALYTIC_AT_SUB;
                 ANALYTIC_ON_ID; ANALYTIC_ON_CONST] THEN
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_BALL] THEN
    ONCE_REWRITE_TAC[DIST_SYM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(eventually (\w. (f:complex->complex) w = Cx(&0)) (at z))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`g:complex->complex`; `z:complex`]
      ANALYTIC_AT_EVENTUALLY_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPEC `z:complex` EVENTUALLY_AT_NE) THEN DISCH_TAC THEN
    SUBGOAL_THEN `eventually (\w:complex. F) (at z)` MP_TAC THENL
     [AN_EVENTUALLY_TAC `w:complex` THEN STRIP_TAC THEN
      UNDISCH_TAC `(f:complex->complex) w = (w - z) pow n * g w` THEN
      DISCH_THEN(MP_TAC o SYM) THEN
      ASM_REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_POW_EQ_0; COMPLEX_SUB_0];
      REWRITE_TAC[EVENTUALLY_FALSE; TRIVIAL_LIMIT_AT]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`f:complex->complex`; `z:complex`] ANALYTIC_ORDER_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:complex->complex` (X_CHOOSE_THEN `s:real`
    STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC ANALYTIC_AT_POW_EVENTUALLY_EQ THEN
  MAP_EVERY EXISTS_TAC [`h:complex->complex`; `g:complex->complex`;
                        `z:complex`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ANALYTIC_AT_BALL] THEN ASM_MESON_TAC[];
    ASM_SMT_TAC[CENTRE_IN_BALL];
    MP_TAC(ISPECL [`\w:complex. f w = (w - z) pow analytic_order f z * h w`;
                   `z:complex`; `s:real`] EVENTUALLY_AT_OF_BALL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    AN_EVENTUALLY_TAC `w:complex` THEN MESON_TAC[]]);;

let ANALYTIC_ORDER_EQ_0 = prove
 (`!(f:complex->complex) z.
        f analytic_on {z} /\ ~(f z = Cx(&0)) ==> analytic_order f z = 0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ANALYTIC_ORDER_UNIQUE THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ANALYTIC_AT_BALL]) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`f:complex->complex`; `r:real`] THEN
  ASM_REWRITE_TAC[complex_pow; COMPLEX_MUL_LID]);;

let ANALYTIC_ORDER_POS = prove
 (`!(f:complex->complex) z.
        f analytic_on {z} /\ ~(eventually (\w. f w = Cx(&0)) (at z)) /\
        f z = Cx(&0)
        ==> 0 < analytic_order f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`f:complex->complex`; `z:complex`] ANALYTIC_ORDER_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` (X_CHOOSE_THEN `r:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (MP_TAC o SPEC `z:complex`)
                       (MP_TAC o SPEC `z:complex`)))))) THEN
  ASM_REWRITE_TAC[CENTRE_IN_BALL; COMPLEX_SUB_REFL; COMPLEX_POW_ZERO;
                  LT_NZ] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_LID] THEN MESON_TAC[]);;

(* ========================================================================= *)
(* The meromorphic order.                                                    *)
(* ========================================================================= *)

let HAS_MEROMORPHIC_ORDER_ALT = prove
 (`!f (z:complex) n.
        has_meromorphic_order f z n <=>
        ?fa a b. n = &b - &a /\ fa analytic_on {z} /\ ~(fa z = Cx(&0)) /\
                 eventually (\w. (w - z) pow a * f w = (w - z) pow b * fa w)
                            (at z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[has_meromorphic_order; EVENTUALLY_AT] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `fa:complex->complex` (CONJUNCTS_THEN2
      ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC)))) THEN
    EXISTS_TAC `fa:complex->complex` THEN
    ASM_CASES_TAC `&0:int <= n` THENL
     [MAP_EVERY EXISTS_TAC [`0`; `num_of_int n`] THEN
      ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_SUB_RZERO] THEN
      EXISTS_TAC `d:real` THEN
      ASM_REWRITE_TAC[complex_pow; COMPLEX_MUL_LID] THEN
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w:complex`) THEN ASM_REWRITE_TAC[];
      MAP_EVERY EXISTS_TAC [`num_of_int(--n)`; `0`] THEN
      ASM_SIMP_TAC[INT_OF_NUM_OF_INT;
                   INT_ARITH `~(&0:int <= n) ==> &0 <= --n`] THEN
      CONJ_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
      EXISTS_TAC `d:real` THEN
      ASM_REWRITE_TAC[complex_pow; COMPLEX_MUL_LID] THEN
      X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
      SUBGOAL_THEN `~(w:complex = z)` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[DIST_NZ]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w:complex`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `~((w - z:complex) pow num_of_int(--n) = Cx(&0))`
      MP_TAC THENL
       [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; COMPLEX_SUB_0];
        CONV_TAC COMPLEX_FIELD]];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`fa:complex->complex`; `a:num`; `b:num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC)))) THEN
    EXISTS_TAC `fa:complex->complex` THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(w - z:complex = Cx(&0))` ASSUME_TAC THENL
     [REWRITE_TAC[COMPLEX_SUB_0] THEN ASM_REWRITE_TAC[DIST_NZ]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:complex`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INT_SUB_LE; INT_OF_NUM_LE] THEN COND_CASES_TAC THENL
     [ASM_SIMP_TAC[INT_OF_NUM_SUB; NUM_OF_INT_OF_NUM] THEN
      SUBGOAL_THEN `(w - z:complex) pow b =
                    (w - z) pow (b - a) * (w - z) pow a`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GSYM COMPLEX_POW_ADD; SUB_ADD]; ALL_TAC] THEN
      SUBGOAL_THEN `~((w - z:complex) pow a = Cx(&0))` MP_TAC THENL
       [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]; CONV_TAC COMPLEX_FIELD];
      RULE_ASSUM_TAC(REWRITE_RULE[NOT_LE]) THEN
      ASM_SIMP_TAC[INT_NEG_SUB; INT_OF_NUM_SUB; NUM_OF_INT_OF_NUM;
                   LT_IMP_LE] THEN
      SUBGOAL_THEN `(w - z:complex) pow a =
                    (w - z) pow (a - b) * (w - z) pow b`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GSYM COMPLEX_POW_ADD; SUB_ADD; LT_IMP_LE];
        ALL_TAC] THEN
      SUBGOAL_THEN `~((w - z:complex) pow b = Cx(&0)) /\
                    ~((w - z:complex) pow (a - b) = Cx(&0))` MP_TAC THENL
       [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]; CONV_TAC COMPLEX_FIELD]]]);;

let HAS_MEROMORPHIC_ORDER_EVENTUALLY_NONZERO = prove
 (`!f (z:complex) n.
        has_meromorphic_order f z n
        ==> eventually (\w. ~(f w = Cx(&0))) (at z)`,
  REWRITE_TAC[HAS_MEROMORPHIC_ORDER_ALT; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`f:complex->complex`; `z:complex`; `n:int`;
                       `fa:complex->complex`; `a:num`; `b:num`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `z:complex` EVENTUALLY_AT_NE) THEN
  MP_TAC(ISPECL [`fa:complex->complex`; `z:complex`]
    ANALYTIC_AT_EVENTUALLY_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN AN_EVENTUALLY_TAC `w:complex` THEN
  STRIP_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `(w - z:complex) pow a * f w = (w - z) pow b * fa w` THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
  ASM_REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_POW_EQ_0; COMPLEX_SUB_0]);;

let HAS_MEROMORPHIC_ORDER_UNIQUE = prove
 (`!(f:complex->complex) z m n.
        has_meromorphic_order f z m /\ has_meromorphic_order f z n
        ==> m = n`,
  REWRITE_TAC[HAS_MEROMORPHIC_ORDER_ALT] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `fa:complex->complex` (X_CHOOSE_THEN `a:num`
     (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC)))
   (X_CHOOSE_THEN `ga:complex->complex` (X_CHOOSE_THEN `c:num`
     (X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC)))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `b + c:num = d + a` MP_TAC THENL
   [MATCH_MP_TAC ANALYTIC_AT_POW_EVENTUALLY_EQ THEN
    MAP_EVERY EXISTS_TAC [`fa:complex->complex`; `ga:complex->complex`;
                          `z:complex`] THEN
    ASM_REWRITE_TAC[] THEN AN_EVENTUALLY_TAC `w:complex` THEN
    REWRITE_TAC[COMPLEX_POW_ADD] THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_ADD] THEN
    INT_ARITH_TAC]);;

let HAS_MEROMORPHIC_ORDER_EVENTUALLY_EQ = prove
 (`!(f:complex->complex) g z n.
        has_meromorphic_order f z n /\ eventually (\w. f w = g w) (at z)
        ==> has_meromorphic_order g z n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[has_meromorphic_order] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `fa:complex->complex`
    STRIP_ASSUME_TAC) ASSUME_TAC) THEN
  EXISTS_TAC `fa:complex->complex` THEN ASM_REWRITE_TAC[] THEN
  AN_EVENTUALLY_TAC `w:complex` THEN MESON_TAC[]);;

let HAS_MEROMORPHIC_ORDER_EVENTUALLY_ANALYTIC = prove
 (`!(f:complex->complex) z n.
        has_meromorphic_order f z n
        ==> eventually (\w. f analytic_on {w}) (at z)`,
  REWRITE_TAC[HAS_MEROMORPHIC_ORDER_ALT; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`f:complex->complex`; `z:complex`; `n:int`;
                       `fa:complex->complex`; `a:num`; `b:num`] THEN
  REWRITE_TAC[EVENTUALLY_AT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC o
     GEN_REWRITE_RULE I [ANALYTIC_AT_BALL])
    (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC)))) THEN
  EXISTS_TAC `min d e:real` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(w:complex = z)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[DIST_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `(\x:complex. (x - z) pow a) analytic_on {w} /\
                (\x:complex. (x - z) pow b) analytic_on {w}`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[ANALYTIC_AT_POW; ANALYTIC_AT_SUB; ANALYTIC_ON_ID;
             ANALYTIC_ON_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN `(fa:complex->complex) analytic_on {w}` ASSUME_TAC THENL
   [MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN EXISTS_TAC `ball(z:complex,e)` THEN
    ASM_SIMP_TAC[ANALYTIC_ON_OPEN; OPEN_BALL; SING_SUBSET; IN_BALL] THEN
    ONCE_REWRITE_TAC[DIST_SYM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\x:complex. inv((x - z) pow a)) analytic_on {w}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ANALYTIC_ON_INV THEN
    ASM_REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2; COMPLEX_POW_EQ_0;
                    COMPLEX_SUB_0];
    ALL_TAC] THEN
  MATCH_MP_TAC ANALYTIC_AT_TRANSFORM THEN
  MAP_EVERY EXISTS_TAC
   [`\x:complex. (x - z) pow b * fa x * inv((x - z) pow a)`;
    `min (dist(w:complex,z)) (d - dist(w,z))`] THEN
  ASM_SIMP_TAC[ANALYTIC_AT_MUL; REAL_LT_MIN; REAL_SUB_LT] THEN
  X_GEN_TAC `x:complex` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < dist(x:complex,z) /\ dist(x,z) < d`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`dist(x:complex,w) < dist(w,z)`; `dist(x:complex,w) < d - dist(w,z)`] THEN
    CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:complex`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(x:complex = z)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[DIST_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `~((x - z:complex) pow a = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; COMPLEX_SUB_0]; CONV_TAC COMPLEX_FIELD]);;

let HAS_MEROMORPHIC_ORDER_ANALYTIC = prove
 (`!(f:complex->complex) z.
        f analytic_on {z} /\ ~(eventually (\w. f w = Cx(&0)) (at z))
        ==> has_meromorphic_order f z (&(analytic_order f z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`f:complex->complex`; `z:complex`] ANALYTIC_ORDER_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` (X_CHOOSE_THEN `r:real`
    STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[HAS_MEROMORPHIC_ORDER_ALT] THEN
  MAP_EVERY EXISTS_TAC [`g:complex->complex`; `0`;
                        `analytic_order (f:complex->complex) z`] THEN
  REWRITE_TAC[INT_SUB_RZERO; complex_pow; COMPLEX_MUL_LID] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ANALYTIC_AT_BALL] THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[CENTRE_IN_BALL];
    MATCH_MP_TAC EVENTUALLY_AT_OF_BALL THEN EXISTS_TAC `r:real` THEN
    ASM_REWRITE_TAC[]]);;

let HAS_MEROMORPHIC_ORDER_NONPOS_ANALYTIC = prove
 (`!(f:complex->complex) g z n.
        has_meromorphic_order f z n /\ n <= &0 /\
        g analytic_on {z} /\ eventually (\w. f w = g w) (at z)
        ==> n = &0 /\ ~(g z = Cx(&0))`,
  REWRITE_TAC[HAS_MEROMORPHIC_ORDER_ALT] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `fa:complex->complex` (X_CHOOSE_THEN `a:num`
     (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC)))
   STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(b:num) <= a` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
    UNDISCH_TAC `n <= &0:int` THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(z - z:complex) pow (a - b) * g z = fa z` MP_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
     [`\w:complex. (w - z) pow (a - b) * g w`; `fa:complex->complex`;
      `z:complex`] ANALYTIC_AT_EVENTUALLY_EQ_AT)) THEN
    ASM_SIMP_TAC[ANALYTIC_AT_MUL; ANALYTIC_AT_POW; ANALYTIC_AT_SUB;
                 ANALYTIC_ON_ID; ANALYTIC_ON_CONST] THEN
    MP_TAC(ISPEC `z:complex` EVENTUALLY_AT_NE) THEN DISCH_TAC THEN
    AN_EVENTUALLY_TAC `w:complex` THEN STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC COMPLEX_POW_MUL_CANCEL_LE THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_0] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_POW_ZERO] THEN COND_CASES_TAC THENL
   [REWRITE_TAC[COMPLEX_MUL_LID] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INT_SUB_0; INT_OF_NUM_EQ] THEN
    MAP_EVERY UNDISCH_TAC [`(a:num) - b = 0`; `(b:num) <= a`] THEN
    ARITH_TAC;
    REWRITE_TAC[COMPLEX_MUL_LZERO] THEN DISCH_THEN(MP_TAC o SYM) THEN
    ASM_REWRITE_TAC[]]);;

let HAS_MEROMORPHIC_ORDER_NONNEG = prove
 (`!(f:complex->complex) z n.
        has_meromorphic_order f z n
        ==> (&0 <= n <=>
             ?g. g analytic_on {z} /\ eventually (\w. f w = g w) (at z))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [has_meromorphic_order]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `fa:complex->complex` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\w:complex. (w - z) pow (num_of_int n) * fa w` THEN
    ASM_SIMP_TAC[ANALYTIC_AT_MUL; ANALYTIC_AT_POW; ANALYTIC_AT_SUB;
                 ANALYTIC_ON_ID; ANALYTIC_ON_CONST];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `g:complex->complex` THEN
    STRIP_TAC THEN REWRITE_TAC[GSYM INT_NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:complex->complex`; `g:complex->complex`; `z:complex`;
                   `n:int`] HAS_MEROMORPHIC_ORDER_NONPOS_ANALYTIC) THEN
    ASM_SIMP_TAC[INT_LT_IMP_LE] THEN STRIP_TAC THEN
    UNDISCH_TAC `n < &0:int` THEN ASM_REWRITE_TAC[INT_LT_REFL]]);;

let HAS_MEROMORPHIC_ORDER_POS = prove
 (`!(f:complex->complex) z n.
        has_meromorphic_order f z n
        ==> (&0 < n <=>
             ?g. g analytic_on {z} /\ g z = Cx(&0) /\
                 eventually (\w. f w = g w) (at z))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `~(num_of_int n = 0)` ASSUME_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `int_of_num`) THEN
      ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_LT_IMP_LE] THEN
      UNDISCH_TAC `&0:int < n` THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [has_meromorphic_order]) THEN
    ASM_SIMP_TAC[INT_LT_IMP_LE] THEN
    DISCH_THEN(X_CHOOSE_THEN `fa:complex->complex` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\w:complex. (w - z) pow (num_of_int n) * fa w` THEN
    ASM_SIMP_TAC[ANALYTIC_AT_MUL; ANALYTIC_AT_POW; ANALYTIC_AT_SUB;
                 ANALYTIC_ON_ID; ANALYTIC_ON_CONST] THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_POW_ZERO; COMPLEX_MUL_LZERO];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `g:complex->complex` THEN
    STRIP_TAC THEN REWRITE_TAC[GSYM INT_NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:complex->complex`; `g:complex->complex`; `z:complex`;
                   `n:int`] HAS_MEROMORPHIC_ORDER_NONPOS_ANALYTIC) THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Meromorphic functions: a function locally zero, or one with an order.     *)
(* ========================================================================= *)

let MEROMORPHIC_AT_ANALYTIC = prove
 (`!(f:complex->complex) z. f analytic_on {z} ==> meromorphic_at f z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[meromorphic_at] THEN
  EXISTS_TAC `0` THEN ASM_REWRITE_TAC[complex_pow; COMPLEX_MUL_LID; ETA_AX]);;

let HAS_MEROMORPHIC_ORDER_IMP_MEROMORPHIC_AT = prove
 (`!(f:complex->complex) z n.
        has_meromorphic_order f z n ==> meromorphic_at f z`,
  REWRITE_TAC[HAS_MEROMORPHIC_ORDER_ALT; EVENTUALLY_AT;
              LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`f:complex->complex`; `z:complex`; `n:int`;
                       `fa:complex->complex`; `a:num`; `b:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC)))) THEN
  REWRITE_TAC[meromorphic_at] THEN EXISTS_TAC `SUC a` THEN
  MATCH_MP_TAC ANALYTIC_AT_TRANSFORM THEN
  MAP_EVERY EXISTS_TAC
   [`\w:complex. (w - z) pow (SUC b) * fa w`; `d:real`] THEN
  ASM_SIMP_TAC[ANALYTIC_AT_MUL; ANALYTIC_AT_POW; ANALYTIC_AT_SUB;
               ANALYTIC_ON_ID; ANALYTIC_ON_CONST] THEN
  X_GEN_TAC `w:complex` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `w:complex = z` THENL
   [ASM_REWRITE_TAC[COMPLEX_SUB_REFL; complex_pow; COMPLEX_MUL_LZERO];
    FIRST_X_ASSUM(MP_TAC o SPEC `w:complex`) THEN
    ASM_REWRITE_TAC[GSYM DIST_NZ] THEN
    REWRITE_TAC[complex_pow] THEN CONV_TAC COMPLEX_RING]);;

let MEROMORPHIC_AT_EVENTUALLY_EQ = prove
 (`!(f:complex->complex) g z.
        meromorphic_at f z /\ eventually (\w. f w = g w) (at z)
        ==> meromorphic_at g z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[meromorphic_at; EVENTUALLY_AT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `m:num`)
    (X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `SUC m` THEN MATCH_MP_TAC ANALYTIC_AT_TRANSFORM THEN
  MAP_EVERY EXISTS_TAC
   [`\w:complex. (w - z) * (w - z) pow m * f w`; `d:real`] THEN
  ASM_SIMP_TAC[ANALYTIC_AT_MUL; ANALYTIC_AT_SUB; ANALYTIC_ON_ID;
               ANALYTIC_ON_CONST] THEN
  X_GEN_TAC `w:complex` THEN REWRITE_TAC[complex_pow] THEN DISCH_TAC THEN
  ASM_CASES_TAC `w:complex = z` THENL
   [ASM_REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO];
    FIRST_X_ASSUM(MP_TAC o SPEC `w:complex`) THEN
    ASM_REWRITE_TAC[GSYM DIST_NZ] THEN SIMP_TAC[COMPLEX_MUL_ASSOC]]);;

let MEROMORPHIC_AT_CASES = prove
 (`!(f:complex->complex) z.
        meromorphic_at f z
        ==> eventually (\w. f w = Cx(&0)) (at z) \/
            ?n. has_meromorphic_order f z n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[meromorphic_at] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
  ASM_CASES_TAC
   `eventually (\w. (w - z) pow m * (f:complex->complex) w = Cx(&0)) (at z)`
  THENL
   [DISJ1_TAC THEN MP_TAC(ISPEC `z:complex` EVENTUALLY_AT_NE) THEN
    DISCH_TAC THEN AN_EVENTUALLY_TAC `w:complex` THEN
    REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_POW_EQ_0; COMPLEX_SUB_0] THEN
    CONV_TAC TAUT;
    DISJ2_TAC THEN
    MP_TAC(ISPECL [`\w:complex. (w - z) pow m * f w`; `z:complex`]
      ANALYTIC_ORDER_FACTOR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` (X_CHOOSE_THEN `r:real`
      STRIP_ASSUME_TAC)) THEN
    REWRITE_TAC[HAS_MEROMORPHIC_ORDER_ALT] THEN
    MAP_EVERY EXISTS_TAC
     [`&(analytic_order (\w:complex. (w - z) pow m * f w) z) - &m:int`;
      `g:complex->complex`; `m:num`;
      `analytic_order (\w:complex. (w - z) pow m * f w) z`] THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ANALYTIC_AT_BALL] THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[CENTRE_IN_BALL];
      MATCH_MP_TAC EVENTUALLY_AT_OF_BALL THEN EXISTS_TAC `r:real` THEN
      ASM_REWRITE_TAC[]]]);;

(* ========================================================================= *)
(* Algebra of orders and of meromorphic functions.                           *)
(* ========================================================================= *)

let HAS_MEROMORPHIC_ORDER_CONST = prove
 (`!(c:complex) (z:complex).
        ~(c = Cx(&0)) ==> has_meromorphic_order (\w. c) z (&0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HAS_MEROMORPHIC_ORDER_ALT] THEN
  MAP_EVERY EXISTS_TAC [`\w:complex. (c:complex)`; `0`; `0`] THEN
  ASM_REWRITE_TAC[ANALYTIC_ON_CONST; INT_SUB_REFL; EVENTUALLY_TRUE]);;

let HAS_MEROMORPHIC_ORDER_SUB_POW = prove
 (`!(z:complex) k. has_meromorphic_order (\w. (w - z) pow k) z (&k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HAS_MEROMORPHIC_ORDER_ALT] THEN
  MAP_EVERY EXISTS_TAC [`\w:complex. Cx(&1)`; `0`; `k:num`] THEN
  REWRITE_TAC[ANALYTIC_ON_CONST; INT_SUB_RZERO; CX_INJ; REAL_OF_NUM_EQ;
              ARITH_EQ; complex_pow; COMPLEX_MUL_LID; COMPLEX_MUL_RID;
              EVENTUALLY_TRUE]);;

let HAS_MEROMORPHIC_ORDER_MUL = prove
 (`!(f:complex->complex) g z m n.
        has_meromorphic_order f z m /\ has_meromorphic_order g z n
        ==> has_meromorphic_order (\w. f w * g w) z (m + n)`,
  REWRITE_TAC[HAS_MEROMORPHIC_ORDER_ALT] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `fa:complex->complex` (X_CHOOSE_THEN `a:num`
     (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC)))
   (X_CHOOSE_THEN `ga:complex->complex` (X_CHOOSE_THEN `c:num`
     (X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC
   [`\w:complex. (fa:complex->complex) w * ga w`; `a + c:num`;
    `b + d:num`] THEN
  ASM_SIMP_TAC[ANALYTIC_AT_MUL; COMPLEX_ENTIRE] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC;
    AN_EVENTUALLY_TAC `w:complex` THEN REWRITE_TAC[COMPLEX_POW_ADD] THEN
    CONV_TAC COMPLEX_RING]);;

let HAS_MEROMORPHIC_ORDER_POW = prove
 (`!(f:complex->complex) z n k.
        has_meromorphic_order f z n
        ==> has_meromorphic_order (\w. f w pow k) z (&k * n)`,
  MAP_EVERY X_GEN_TAC [`f:complex->complex`; `z:complex`; `n:int`] THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[complex_pow; INT_MUL_LZERO] THEN
    MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_CONST THEN
    REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ];
    REWRITE_TAC[complex_pow; GSYM INT_OF_NUM_SUC;
                INT_ARITH `(k + &1) * n:int = n + k * n`] THEN
    MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
     [`f:complex->complex`; `\w:complex. (f:complex->complex) w pow k`]
     HAS_MEROMORPHIC_ORDER_MUL)) THEN
    ASM_REWRITE_TAC[]]);;

let HAS_MEROMORPHIC_ORDER_INV = prove
 (`!(f:complex->complex) z n.
        has_meromorphic_order f z n
        ==> has_meromorphic_order (\w. inv(f w)) z (--n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HAS_MEROMORPHIC_ORDER_EVENTUALLY_NONZERO) THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[HAS_MEROMORPHIC_ORDER_ALT] THEN
  DISCH_THEN(X_CHOOSE_THEN `fa:complex->complex` (X_CHOOSE_THEN `a:num`
     (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC))) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`fa:complex->complex`; `z:complex`]
    ANALYTIC_AT_EVENTUALLY_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `z:complex` EVENTUALLY_AT_NE) THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`\w:complex. inv((fa:complex->complex) w)`;
                        `b:num`; `a:num`] THEN
  ASM_REWRITE_TAC[COMPLEX_INV_EQ_0; INT_NEG_SUB] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ANALYTIC_ON_INV THEN
    ASM_REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2];
    AN_EVENTUALLY_TAC `w:complex` THEN CONV_TAC COMPLEX_FIELD]);;

let HAS_MEROMORPHIC_ORDER_ADD_GE = prove
 (`!(f:complex->complex) g z m n.
        has_meromorphic_order f z m /\ has_meromorphic_order g z n
        ==> eventually (\w. f w + g w = Cx(&0)) (at z) \/
            ?p. int_min m n <= p /\
                has_meromorphic_order (\w. f w + g w) z p`,
  REWRITE_TAC[HAS_MEROMORPHIC_ORDER_ALT] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `fa:complex->complex` (X_CHOOSE_THEN `a:num`
     (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC)))
   (X_CHOOSE_THEN `ga:complex->complex` (X_CHOOSE_THEN `c:num`
      (X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC)))) THEN
  ABBREV_TAC `k = MIN (b + c) (a + d)` THEN
  SUBGOAL_THEN
   `k + ((b + c) - k) = b + c:num /\ k + ((a + d) - k) = a + d:num`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `eventually (\w. (w - z) pow (a + c) * ((f:complex->complex) w + g w) =
                    (w - z) pow k *
                    ((w - z) pow ((b + c) - k) * fa w +
                     (w - z) pow ((a + d) - k) * ga w)) (at z)`
  ASSUME_TAC THENL
   [AN_EVENTUALLY_TAC `w:complex` THEN
    SUBGOAL_THEN
     `(w - z:complex) pow b * (w - z) pow c =
      (w - z) pow k * (w - z) pow ((b + c) - k) /\
      (w - z:complex) pow a * (w - z) pow d =
      (w - z) pow k * (w - z) pow ((a + d) - k)`
    MP_TAC THENL
     [ASM_REWRITE_TAC[GSYM COMPLEX_POW_ADD]; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_POW_ADD] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_CASES_TAC
   `eventually (\w. (w - z) pow ((b + c) - k) * (fa:complex->complex) w +
                    (w - z) pow ((a + d) - k) * ga w = Cx(&0)) (at z)`
  THENL
   [DISJ1_TAC THEN MP_TAC(ISPEC `z:complex` EVENTUALLY_AT_NE) THEN
    DISCH_TAC THEN AN_EVENTUALLY_TAC `w:complex` THEN STRIP_TAC THEN
    UNDISCH_TAC
     `(w - z) pow (a + c) * ((f:complex->complex) w + g w) =
      (w - z) pow k *
      ((w - z) pow ((b + c) - k) * fa w +
       (w - z) pow ((a + d) - k) * ga w)` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ENTIRE; COMPLEX_POW_EQ_0;
                    COMPLEX_SUB_0];
    DISJ2_TAC] THEN
  MP_TAC(ISPECL
   [`\w:complex. (w - z) pow ((b + c) - k) * fa w +
                 (w - z) pow ((a + d) - k) * ga w`; `z:complex`]
   ANALYTIC_ORDER_FACTOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ANALYTIC_AT_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC ANALYTIC_AT_MUL THEN
    ASM_SIMP_TAC[ANALYTIC_AT_POW; ANALYTIC_AT_SUB; ANALYTIC_ON_ID;
                 ANALYTIC_ON_CONST];
    ALL_TAC] THEN
  ABBREV_TAC
   `N = analytic_order (\w:complex. (w - z) pow ((b + c) - k) * fa w +
                                   (w - z) pow ((a + d) - k) * ga w) z` THEN
  DISCH_THEN(X_CHOOSE_THEN `h:complex->complex` (X_CHOOSE_THEN `r:real`
    (STRIP_ASSUME_TAC o BETA_RULE))) THEN
  EXISTS_TAC `&(k + N) - &(a + c):int` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `k = b + c \/ k = a + d:num` MP_TAC THENL
     [EXPAND_TAC "k" THEN ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_EQ] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`h:complex->complex`; `a + c:num`; `k + N:num`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ANALYTIC_AT_BALL] THEN EXISTS_TAC `r:real` THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[CENTRE_IN_BALL];
    MP_TAC(ISPECL
     [`\w:complex. (w - z) pow ((b + c) - k) * fa w +
                   (w - z) pow ((a + d) - k) * ga w =
                   (w - z) pow N * h w`; `z:complex`; `r:real`]
     EVENTUALLY_AT_OF_BALL) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    AN_EVENTUALLY_TAC `w:complex` THEN
    REWRITE_TAC[COMPLEX_POW_ADD] THEN CONV_TAC COMPLEX_RING]);;

let MEROMORPHIC_AT_MUL = prove
 (`!(f:complex->complex) g z.
        meromorphic_at f z /\ meromorphic_at g z
        ==> meromorphic_at (\w. f w * g w) z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[meromorphic_at] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `m:num`) (X_CHOOSE_TAC `n:num`)) THEN
  EXISTS_TAC `m + n:num` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\w:complex. (w - z) pow (m + n) * f w * g w) =
    (\w. ((w - z) pow m * f w) * ((w - z) pow n * g w))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    REWRITE_TAC[COMPLEX_POW_ADD] THEN CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC ANALYTIC_AT_MUL THEN ASM_REWRITE_TAC[]]);;

let MEROMORPHIC_AT_ADD = prove
 (`!(f:complex->complex) g z.
        meromorphic_at f z /\ meromorphic_at g z
        ==> meromorphic_at (\w. f w + g w) z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[meromorphic_at] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `m:num`) (X_CHOOSE_TAC `n:num`)) THEN
  EXISTS_TAC `m + n:num` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\w:complex. (w - z) pow (m + n) * (f w + g w)) =
    (\w. (w - z) pow n * ((w - z) pow m * f w) +
         (w - z) pow m * ((w - z) pow n * g w))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    REWRITE_TAC[COMPLEX_POW_ADD] THEN CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC ANALYTIC_AT_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC ANALYTIC_AT_MUL THEN
    ASM_SIMP_TAC[ANALYTIC_AT_POW; ANALYTIC_AT_SUB; ANALYTIC_ON_ID;
                 ANALYTIC_ON_CONST]]);;

let MEROMORPHIC_AT_INV = prove
 (`!(f:complex->complex) z.
        meromorphic_at f z ==> meromorphic_at (\w. inv(f w)) z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(DISJ_CASES_TAC o MATCH_MP MEROMORPHIC_AT_CASES) THENL
   [MATCH_MP_TAC MEROMORPHIC_AT_EVENTUALLY_EQ THEN
    EXISTS_TAC `\w:complex. Cx(&0)` THEN
    SIMP_TAC[MEROMORPHIC_AT_ANALYTIC; ANALYTIC_ON_CONST] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
      EVENTUALLY_MONO)) THEN
    SIMP_TAC[COMPLEX_INV_0];
    FIRST_X_ASSUM(X_CHOOSE_THEN `n:int` (ACCEPT_TAC o
      MATCH_MP HAS_MEROMORPHIC_ORDER_IMP_MEROMORPHIC_AT o
      MATCH_MP HAS_MEROMORPHIC_ORDER_INV))]);;

(* ========================================================================= *)
(* Invariance under analytic changes of coordinates (nonzero derivative).    *)
(* ========================================================================= *)

let HAS_MEROMORPHIC_ORDER_COMPOSE = prove
 (`!(f:complex->complex) g w0 n.
        g analytic_on {w0} /\ ~(complex_derivative g w0 = Cx(&0)) /\
        has_meromorphic_order f (g w0) n
        ==> has_meromorphic_order (f o g) w0 n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HAS_MEROMORPHIC_ORDER_ALT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `fa:complex->complex` (X_CHOOSE_THEN `a:num`
     (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL
   [`\y:complex. (y - (g:complex->complex) w0) pow a * f y =
                 (y - g w0) pow b * fa y`;
    `g:complex->complex`; `w0:complex`] EVENTUALLY_AT_COMPOSE_ANALYTIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC
   `eventually (\w. (w - g w0) pow a * (f:complex->complex) w =
                    (w - g w0) pow b * fa w)
              (at ((g:complex->complex) w0))` THEN
  DISCH_THEN(K ALL_TAC) THEN
  X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC
   (GEN_REWRITE_RULE I [ANALYTIC_AT_BALL]
     (ASSUME `(g:complex->complex) analytic_on {w0}`)) THEN
  MP_TAC(ISPECL [`g:complex->complex`; `ball(w0:complex,e)`; `1`]
    (INST [`w0:complex`,`z:complex`] HOLOMORPHIC_FACTOR_ORDER_OF_ZERO)) THEN
  ASM_REWRITE_TAC[OPEN_BALL; CENTRE_IN_BALL; HIGHER_COMPLEX_DERIVATIVE_1;
                  ARITH_RULE `0 < 1`; ARITH_RULE `~(0 < (m:num) /\ m < 1)`;
                  COMPLEX_POW_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:complex->complex` (X_CHOOSE_THEN `r:real`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(u:complex->complex) analytic_on {w0} /\ ~(u w0 = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[ANALYTIC_AT_BALL] THEN EXISTS_TAC `r:real` THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[CENTRE_IN_BALL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\w:complex. (g:complex->complex) w - g w0 = (w - w0) * u w /\
                 ~(u w = Cx(&0))`; `w0:complex`; `r:real`]
   EVENTUALLY_AT_OF_BALL) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\w. (fa:complex->complex) ((g:complex->complex) w))
                analytic_on {w0}` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM o_DEF] THEN MATCH_MP_TAC ANALYTIC_ON_COMPOSE THEN
    ASM_REWRITE_TAC[IMAGE_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\w. inv((u:complex->complex) w pow a)) analytic_on {w0}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ANALYTIC_ON_INV THEN
    ASM_SIMP_TAC[ANALYTIC_AT_POW; IN_SING; FORALL_UNWIND_THM2;
                 COMPLEX_POW_EQ_0];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`\w:complex. (u:complex->complex) w pow b * fa((g:complex->complex) w) *
                 inv(u w pow a)`;
    `a:num`; `b:num`] THEN
  ASM_REWRITE_TAC[o_THM] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ANALYTIC_AT_MUL THEN ASM_SIMP_TAC[ANALYTIC_AT_POW] THEN
    MATCH_MP_TAC ANALYTIC_AT_MUL THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_POW_EQ_0; COMPLEX_INV_EQ_0];
    AN_EVENTUALLY_TAC `w:complex` THEN STRIP_TAC THEN
    UNDISCH_TAC
     `((g:complex->complex) w - g w0) pow a * f (g w) =
      (g w - g w0) pow b * fa (g w)` THEN
    ASM_REWRITE_TAC[COMPLEX_POW_MUL] THEN
    SUBGOAL_THEN `~((u:complex->complex) w pow a = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]; CONV_TAC COMPLEX_FIELD]]);;

let MEROMORPHIC_AT_COMPOSE = prove
 (`!(f:complex->complex) g w0.
        g analytic_on {w0} /\ ~(complex_derivative g w0 = Cx(&0)) /\
        meromorphic_at f (g w0)
        ==> meromorphic_at (f o g) w0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (DISJ_CASES_TAC o MATCH_MP MEROMORPHIC_AT_CASES))) THENL
   [MATCH_MP_TAC MEROMORPHIC_AT_EVENTUALLY_EQ THEN
    EXISTS_TAC `\w:complex. Cx(&0)` THEN
    REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
     [SIMP_TAC[MEROMORPHIC_AT_ANALYTIC; ANALYTIC_ON_CONST];
      MP_TAC(ISPECL [`\y:complex. (f:complex->complex) y = Cx(&0)`;
                     `g:complex->complex`; `w0:complex`]
        EVENTUALLY_AT_COMPOSE_ANALYTIC) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
        EVENTUALLY_MONO)) THEN
      SIMP_TAC[]];
    FIRST_X_ASSUM(X_CHOOSE_TAC `n:int`) THEN
    MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_IMP_MEROMORPHIC_AT THEN
    EXISTS_TAC `n:int` THEN MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_COMPOSE THEN
    ASM_REWRITE_TAC[]]);;
