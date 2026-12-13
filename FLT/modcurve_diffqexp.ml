(* ========================================================================= *)
(* q-expansions of differentials on the modular curves X_0(N).               *)
(*                                                                           *)
(* The definition laurent_theta (q d/dq on Laurent series), LAURENT_THETA,   *)
(* LAURENT_THETA_DERIVATION; X0_DIFF_QEXP_INJECTIVE (via                     *)
(* LAURENT_THETA_MODULAR_JQ, X0_KAHLER_DJ_BASIS, X0_DIFF_QEXP_D and          *)
(* X0_DIFF_QEXP_LINEAR).                                                     *)
(*                                                                           *)
(* The needs lines load the Laurent series field and the q-expansion of j    *)
(* first, then the Kahler differentials of curves and the function fields    *)
(* of X_0(N) as curves (FLT/modcurve_curve.ml).                              *)
(*                                                                           *)
(* LAURENT_THETA_MUL, the Leibniz rule theta(x y) = x theta(y) + y           *)
(* theta(x) in explicit form.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 8 theorems of this file are kept.    *)

needs "FLT/laurentfield.ml";;
needs "FLT/modcurve_laurent.ml";;
needs "FLT/modcurve_jq.ml";;
needs "FLT/curvekahler.ml";;
needs "FLT/modcurve_curve.ml";;
(* ------------------------------------------------------------------------- *)
(* q d/dq on Laurent series, dj spans the Kahler module, and the             *)
(* q-expansion of differentials.                                             *)
(* ------------------------------------------------------------------------- *)

let laurent_theta = new_definition
 `laurent_theta (k:A ring) z =
        laurent_of k (\i. ring_mul k (ring_of_int k i) (laurent_coeff k i z))`;;

let LAURENT_THETA = prove
 (`!(k:A ring) z.
        field k /\ z IN ring_carrier(laurent_field k)
        ==> laurent_theta k z IN ring_carrier(laurent_field k) /\
            !i. laurent_coeff k i (laurent_theta k z) =
                ring_mul k (ring_of_int k i) (laurent_coeff k i z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_COEFF_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN
  MP_TAC(ISPECL [`k:A ring`;
    `\i. ring_mul (k:A ring) (ring_of_int k i) (laurent_coeff k i z)`;
    `b:int`] LAURENT_OF) THEN
  REWRITE_TAC[laurent_theta] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_MUL; RING_OF_INT; LAURENT_COEFF_IN_CARRIER;
               RING_MUL_RZERO]);;

let LAURENT_THETA_DERIVATION = prove
 (`!(k:A ring).
        field k
        ==> derivation (k,laurent_field k) (laurent_const k)
                       (ring_module(laurent_field k)) (laurent_theta k)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[DERIVATION_RING_MODULE] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[LAURENT_THETA];
    MAP_EVERY X_GEN_TAC [`x:((1->num)->A)#((1->num)->A)->bool`;
                         `y:((1->num)->A)#((1->num)->A)->bool`] THEN
    STRIP_TAC THEN MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
    ASM_SIMP_TAC[LAURENT_THETA; RING_ADD; LAURENT_COEFF_ADD;
                 LAURENT_COEFF_IN_CARRIER; RING_ADD_LDISTRIB; RING_OF_INT];
    MAP_EVERY X_GEN_TAC [`x:((1->num)->A)#((1->num)->A)->bool`;
                         `y:((1->num)->A)#((1->num)->A)->bool`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `x:((1->num)->A)#((1->num)->A)->bool`]
      LAURENT_COEFF_BOUNDED) THEN
    MP_TAC(ISPECL [`k:A ring`; `y:((1->num)->A)#((1->num)->A)->bool`]
      LAURENT_COEFF_BOUNDED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b1:int`) THEN
    DISCH_THEN(X_CHOOSE_TAC `b2:int`) THEN
    ABBREV_TAC `n = num_of_int(abs b1 + abs b2)` THEN
    SUBGOAL_THEN
     `!j. j < --(&n) ==> laurent_coeff k j x = ring_0 (k:A ring) /\
                         laurent_coeff k j y = ring_0 k`
    ASSUME_TAC THENL
     [EXPAND_TAC "n" THEN
      SIMP_TAC[INT_OF_NUM_OF_INT;
               INT_ARITH `!a b:int. &0 <= abs a + abs b`] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
    ASM_SIMP_TAC[LAURENT_THETA; RING_MUL; RING_ADD] THEN
    X_GEN_TAC `i:int` THEN
    SUBGOAL_THEN
     `ring_mul (laurent_field k) y (laurent_theta k x) =
      ring_mul (laurent_field k) (laurent_theta (k:A ring) x) y`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[LAURENT_THETA]; ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_COEFF_ADD; RING_MUL; LAURENT_THETA] THEN
    MP_TAC(ISPECL [`k:A ring`; `x:((1->num)->A)#((1->num)->A)->bool`;
      `y:((1->num)->A)#((1->num)->A)->bool`; `n:num`; `i:int`]
      LAURENT_COEFF_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `x:((1->num)->A)#((1->num)->A)->bool`;
      `laurent_theta k (y:((1->num)->A)#((1->num)->A)->bool)`; `n:num`;
      `i:int`] LAURENT_COEFF_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`;
      `laurent_theta k (x:((1->num)->A)#((1->num)->A)->bool)`;
      `y:((1->num)->A)#((1->num)->A)->bool`; `n:num`; `i:int`]
      LAURENT_COEFF_MUL) THEN
    ASM_SIMP_TAC[LAURENT_THETA; RING_MUL_RZERO; RING_OF_INT] THEN
    REPEAT(DISCH_THEN(K ALL_TAC)) THEN
    ASM_SIMP_TAC[GSYM RING_SUM_ADD; GSYM RING_SUM_LMUL; FINITE_INT_SEG;
                 RING_MUL; RING_OF_INT; LAURENT_COEFF_IN_CARRIER] THEN
    MP_TAC(ISPECL [`k:A ring`;
     `\a. ring_mul (k:A ring) (laurent_coeff k a
       (x:((1->num)->A)#((1->num)->A)->bool))
          (ring_mul k (ring_of_int k (i - a)) (laurent_coeff k (i - a)
            (y:((1->num)->A)#((1->num)->A)->bool)))`;
     `\a. ring_mul k (ring_mul k (ring_of_int k a) (laurent_coeff k a
       (x:((1->num)->A)#((1->num)->A)->bool)))
          (laurent_coeff (k:A ring) (i - a)
            (y:((1->num)->A)#((1->num)->A)->bool))`;
     `{j:int | --(&n) <= j /\ j <= i + &n}`] RING_SUM_ADD) THEN
    REWRITE_TAC[FINITE_INT_SEG] THEN ANTS_TAC THENL
     [X_GEN_TAC `a:int` THEN DISCH_TAC THEN CONJ_TAC THEN
      REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[RING_OF_INT; LAURENT_COEFF_IN_CARRIER];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:int` THEN DISCH_TAC THEN
    REWRITE_TAC[RING_OF_INT_SUB] THEN
    SUBGOAL_THEN
     `ring_of_int k i IN ring_carrier k /\
      ring_of_int k j IN ring_carrier k /\
      laurent_coeff k j (x:((1->num)->A)#((1->num)->A)->bool) IN ring_carrier k
        /\
      laurent_coeff k (i - j) (y:((1->num)->A)#((1->num)->A)->bool) IN
        ring_carrier (k:A ring)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_OF_INT; LAURENT_COEFF_IN_CARRIER]; ALL_TAC] THEN
    RING_TAC;
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
    ASM_SIMP_TAC[LAURENT_THETA; LAURENT_CONST; RING_0; LRF_COEFF_0] THEN
    GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_LZERO; RING_OF_INT;
                 RING_OF_INT_OF_NUM; RING_OF_NUM_0]]);;

let LAURENT_THETA_MUL = prove
 (`!(k:A ring) x y.
        field k /\ x IN ring_carrier(laurent_field k) /\
        y IN ring_carrier(laurent_field k)
        ==> laurent_theta k (ring_mul (laurent_field k) x y) =
            ring_add (laurent_field k)
              (ring_mul (laurent_field k) x (laurent_theta k y))
              (ring_mul (laurent_field k) y (laurent_theta k x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_THETA_DERIVATION) THEN
  ASM_REWRITE_TAC[derivation; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
  ASM_MESON_TAC[]);;

let LAURENT_THETA_MODULAR_JQ = prove
 (`!(k:A ring).
        field k
        ==> ~(laurent_theta k (modular_jq k) = ring_0(laurent_field k))`,
  GEN_TAC THEN DISCH_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM `laurent_coeff (k:A ring) (--(&1))`) THEN
  ASM_SIMP_TAC[LAURENT_THETA; MODULAR_JQ; LRF_COEFF_0] THEN
  CONV_TAC(DEPTH_CONV INT_RED_CONV) THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM; MODULAR_JNUM_0; RING_OF_INT_NEG;
              RING_OF_INT_OF_NUM; RING_OF_NUM_1] THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_NEG; RING_1; RING_NEG_EQ_0;
               FIELD_NONTRIVIAL]);;

let X0_KAHLER_DJ_BASIS = prove
 (`!n l. ~(n = 0) /\ l = x0_function_field_full complex_ring n
         ==> kahler_d (complex_ring,l) (laurent_const complex_ring)
                      (modular_jq complex_ring) IN
             group_carrier(FST(kahler_module (complex_ring,l)
                                (laurent_const complex_ring))) /\
             ~(kahler_d (complex_ring,l) (laurent_const complex_ring)
                        (modular_jq complex_ring) =
               group_id(FST(kahler_module (complex_ring,l)
                             (laurent_const complex_ring)))) /\
             !om. om IN group_carrier(FST(kahler_module (complex_ring,l)
                                           (laurent_const complex_ring)))
                  ==> ?!x. x IN ring_carrier l /\
                           om = SND(kahler_module (complex_ring,l)
                                     (laurent_const complex_ring)) x
                                   (kahler_d (complex_ring,l)
                                     (laurent_const complex_ring)
                                     (modular_jq complex_ring))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `x0_function_field_full complex_ring n`;
                 `laurent_const complex_ring`; `modular_jq complex_ring`]
    KAHLER_D_BASIS_SEPARABLE) THEN
  ASM_SIMP_TAC[X0_FULL_FIELD_EXTENSION; X0_FULL_JQ_TRANSCENDENTAL;
               X0_FULL_SEPARABLE_OVER_JQ; FIELD_COMPLEX_RING] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let X0_DIFF_QEXP_LINEAR = prove
 (`!n l x om om'.
        ~(n = 0) /\ l = x0_function_field_full complex_ring n /\
        x IN ring_carrier l /\
        om IN group_carrier(FST(kahler_module (complex_ring,l)
                                 (laurent_const complex_ring))) /\
        om' IN group_carrier(FST(kahler_module (complex_ring,l)
                                  (laurent_const complex_ring)))
        ==> curve_kahler_coeff (complex_ring,l) (laurent_const complex_ring)
             (modular_jq complex_ring)
             (group_mul (FST(kahler_module (complex_ring,l)
                              (laurent_const complex_ring)))
               (SND(kahler_module (complex_ring,l)
                     (laurent_const complex_ring)) x om) om') =
            ring_add l
             (ring_mul l x
               (curve_kahler_coeff (complex_ring,l)
                 (laurent_const complex_ring) (modular_jq complex_ring) om))
             (curve_kahler_coeff (complex_ring,l)
               (laurent_const complex_ring) (modular_jq complex_ring) om')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `x0_function_field_full complex_ring n`;
                 `laurent_const complex_ring`; `modular_jq complex_ring`]
    CURVE_KAHLER_COEFF_SEPARABLE) THEN
  ASM_SIMP_TAC[X0_FULL_FIELD_EXTENSION; X0_FULL_JQ_TRANSCENDENTAL;
               X0_FULL_SEPARABLE_OVER_JQ; FIELD_COMPLEX_RING] THEN
  STRIP_TAC THEN
  W(fun (_,w) ->
      let z = rand(lhs w) in
      let om = rand(lhand z) and om' = rand z in
      FIRST_X_ASSUM(fun th -> MP_TAC(SPEC om th) THEN MP_TAC(SPEC om' th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
    GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o RAND_CONV o RAND_CONV)
     [SYM th])) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV o RAND_CONV)
     [SYM th])) THEN
  MP_TAC(ISPECL [`n:num`; `x0_function_field_full complex_ring n`]
    X0_KAHLER_DJ_BASIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY (fun th -> ASSUME_TAC(GSYM(REWRITE_RULE[PAIR; MODULE_KAHLER_MODULE]
   (ISPECL [`x0_function_field_full complex_ring n`;
            `FST(kahler_module
                  (complex_ring,x0_function_field_full complex_ring n)
                  (laurent_const complex_ring))`;
            `SND(kahler_module
                  (complex_ring,x0_function_field_full complex_ring n)
                  (laurent_const complex_ring))`] th))))
   [MODULE_MUL_SMUL; MODULE_ADD_SMUL] THEN
  ASM_SIMP_TAC[RING_MUL; RING_ADD]);;

let X0_DIFF_QEXP_INJECTIVE = prove
 (`!n l om om'.
        ~(n = 0) /\ l = x0_function_field_full complex_ring n /\
        om IN group_carrier(FST(kahler_module (complex_ring,l)
                                 (laurent_const complex_ring))) /\
        om' IN group_carrier(FST(kahler_module (complex_ring,l)
                                  (laurent_const complex_ring))) /\
        ring_mul (laurent_field complex_ring)
         (curve_kahler_coeff (complex_ring,l) (laurent_const complex_ring)
           (modular_jq complex_ring) om)
         (laurent_theta complex_ring (modular_jq complex_ring)) =
        ring_mul (laurent_field complex_ring)
         (curve_kahler_coeff (complex_ring,l) (laurent_const complex_ring)
           (modular_jq complex_ring) om')
         (laurent_theta complex_ring (modular_jq complex_ring))
        ==> om = om'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  MP_TAC(ISPECL [`complex_ring`; `x0_function_field_full complex_ring n`;
                 `laurent_const complex_ring`; `modular_jq complex_ring`]
    CURVE_KAHLER_COEFF_SEPARABLE) THEN
  ASM_SIMP_TAC[X0_FULL_FIELD_EXTENSION; X0_FULL_JQ_TRANSCENDENTAL;
               X0_FULL_SEPARABLE_OVER_JQ; FIELD_COMPLEX_RING] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_SUBFIELD) THEN
  REWRITE_TAC[FIELD_COMPLEX_RING] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET o CONJUNCT2) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_RCANCEL_EQ; FIELD_IMP_INTEGRAL_DOMAIN;
               LAURENT_FIELD; FIELD_COMPLEX_RING; LAURENT_THETA; MODULAR_JQ;
               LAURENT_THETA_MODULAR_JQ] THEN
  DISCH_TAC THEN
  W(fun (_,w) ->
      let om,om' = dest_eq w in
      FIRST_X_ASSUM(fun th -> MP_TAC(SPEC om th) THEN MP_TAC(SPEC om' th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN FIRST_ASSUM ACCEPT_TAC);;
