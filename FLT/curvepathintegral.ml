(* ========================================================================= *)
(* Primitives and path integrals of Kahler differentials along paths on the  *)
(* places of a complex algebraic curve, read in the complex charts.          *)
(*                                                                           *)
(* Constants:                                                                *)
(*   curve_primitive_along   a primitive of a differential along a path      *)
(*   curve_path_integral     the path integral of a differential along a     *)
(*                           path                                            *)
(*                                                                           *)
(* Lemmas: REAL_INTERVAL_GLUE_UP_TO_CONSTANTS (gluing over [0,1] up to a     *)
(* constant on each piece), CURVE_COMPLEX_CHARTS_READ_ANALYTIC_IN_SOURCE,    *)
(* CURVE_READ_DIFFERENTIAL_CHART_CHANGE (the chart-change law of the read    *)
(* differential).                                                            *)
(*                                                                           *)
(* Main theorems:                                                            *)
(*   CURVE_PRIMITIVE_ALONG_EXISTS_UNIQUE                                     *)
(*   CURVE_PRIMITIVE_ALONG_REGULAR                                           *)
(*   CURVE_PATH_INTEGRAL_GROUP_SUM                                           *)
(*   CURVE_PATH_INTEGRAL_LOOP_COMBINATION                                    *)
(*   CURVE_PRIMITIVE_ALONG_COMPOSE_CHART                                     *)
(*   CURVE_MEROMORPHIC_ORDER_OF_PERIODS                                      *)
(*   CURVE_PRINCIPAL_DIVISOR_OF_PERIODS                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 10 theorems of this file are kept.   *)

needs "FLT/curvecomplex.ml";;
needs "Multivariate/metric_lemmas.ml";;

(* ------------------------------------------------------------------------- *)
(* Constants.                                                                *)
(* ------------------------------------------------------------------------- *)

let curve_primitive_along = new_definition
 `curve_primitive_along (l:B ring) (h:complex->B)
    (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
     cmap:(B->bool)->(B->bool)->complex,cinv:(B->bool)->complex->(B->bool))
    (om:(B->B)->bool) (gam:real->(B->bool)) (pr:real->complex) <=>
        !t0. t0 IN real_interval[&0,&1]
             ==> ?prim e d.
                   &0 < e /\ &0 < d /\
                   (!z. norm(z - cmap (gam t0) (gam t0)) < e
                        ==> (prim has_complex_derivative
                             curve_read_differential l h (tp,src,cmap,cinv)
                               (gam t0) om z) (at z)) /\
                   (!t. t IN real_interval[&0,&1] /\ abs(t - t0) < d
                        ==> pr t = prim(cmap (gam t0) (gam t)))`;;

let curve_path_integral = new_definition
 `curve_path_integral (l:B ring) (h:complex->B)
    (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
     cmap:(B->bool)->(B->bool)->complex,cinv:(B->bool)->complex->(B->bool))
    (om:(B->B)->bool) (gam:real->(B->bool)) =
        if ?pr. curve_primitive_along l h (tp,src,cmap,cinv) om gam pr
        then (@pr. curve_primitive_along l h (tp,src,cmap,cinv) om gam pr)
               (&1) -
             (@pr. curve_primitive_along l h (tp,src,cmap,cinv) om gam pr)
               (&0)
        else Cx(&0)`;;

(* Gluing over [0,1]: local functions whose differences are locally          *)
(* constant glue to one function, up to a constant on each piece.            *)
let REAL_INTERVAL_GLUE_UP_TO_CONSTANTS = prove
 (`!(f:real->real->complex) d.
      (!s. s IN real_interval[&0,&1] ==> &0 < d s) /\
      (!s t u. s IN real_interval[&0,&1] /\ t IN real_interval[&0,&1] /\
               u IN real_interval[&0,&1] /\
               abs(u - s) < d s /\ abs(u - t) < d t
               ==> ?e. &0 < e /\
                       !w. w IN real_interval[&0,&1] /\ abs(w - u) < e
                           ==> f s w - f t w = f s u - f t u)
      ==> ?pr. !s. s IN real_interval[&0,&1]
                   ==> ?c. !w. w IN real_interval[&0,&1] /\ abs(w - s) < d s
                               ==> pr w = f s w + c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!s t u v. s IN real_interval[&0,&1] /\ t IN real_interval[&0,&1] /\
              u IN real_interval[&0,&1] /\ v IN real_interval[&0,&1] /\
              abs(u - s) < (d:real->real) s /\ abs(u - t) < d t /\
              abs(v - s) < d s /\ abs(v - t) < d t
              ==> (f:real->real->complex) s v - f t v = f s u - f t u`
  (LABEL_TAC "l1") THENL
   [MAP_EVERY X_GEN_TAC [`s:real`; `t:real`; `u:real`; `v:real`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\x:real^1. (f:real->real->complex) s (drop x) - f t (drop x)`;
      `IMAGE lift {w:real | w IN real_interval[&0,&1] /\
                            abs(w - s) < (d:real->real) s /\ abs(w - t) < d t}`]
     LOCALLY_CONSTANT_IMP_CONSTANT) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[GSYM IS_REALINTERVAL_CONNECTED; is_realinterval] THEN
        REWRITE_TAC[IN_ELIM_THM; IN_REAL_INTERVAL] THEN
        (* a <= c <= b, a and b in [0,1] and both balls: so is c *)
        REAL_ARITH_TAC;
        REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        X_GEN_TAC `x:real` THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`s:real`; `t:real`; `x:real`]) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC
         `IMAGE lift {w:real | w IN real_interval[&0,&1] /\
                               abs(w - s) < (d:real->real) s /\
                               abs(w - t) < d t} INTER ball(lift x,e)` THEN
        SIMP_TAC[OPEN_IN_OPEN_INTER; OPEN_BALL] THEN
        ASM_REWRITE_TAC[IN_INTER; IN_IMAGE_LIFT_DROP; LIFT_DROP; CENTRE_IN_BALL;
                        IN_ELIM_THM] THEN
        REWRITE_TAC[FORALL_LIFT; IN_INTER; IN_IMAGE_LIFT_DROP; LIFT_DROP;
                    IN_BALL; DIST_LIFT; IN_ELIM_THM] THEN
        X_GEN_TAC `y:real` THEN STRIP_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        (* abs(x - y) < e ==> abs(y - x) < e *)
        ASM_REAL_ARITH_TAC];
      DISCH_THEN(X_CHOOSE_THEN `c:complex` (fun th ->
        MP_TAC(SPEC `lift v` th) THEN MP_TAC(SPEC `lift u` th))) THEN
      ASM_REWRITE_TAC[IN_IMAGE_LIFT_DROP; LIFT_DROP; IN_ELIM_THM] THEN
      REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?n. ~(n = 0) /\
        !k. k < n
            ==> ?s. s IN real_interval[&0,&1] /\
                    !w. w IN real_interval[&0,&1] /\
                        &k / &n <= w /\ w <= (&k + &1) / &n
                        ==> abs(w - s) < (d:real->real) s`
  (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THENL
   [MP_TAC(ISPECL
     [`real_euclidean_metric`; `real_interval[&0,&1]`;
      `IMAGE (\s:real. mball real_euclidean_metric (s,(d:real->real) s))
             (real_interval[&0,&1])`]
     LEBESGUE_COVERING_LEMMA) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[MTOPOLOGY_REAL_EUCLIDEAN_METRIC;
                    COMPACT_IN_EUCLIDEANREAL_INTERVAL];
        REWRITE_TAC[IMAGE_EQ_EMPTY; REAL_INTERVAL_EQ_EMPTY] THEN
        (* ~(&1 < &0) *)
        REAL_ARITH_TAC;
        REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN
        X_GEN_TAC `x:real` THEN DISCH_TAC THEN EXISTS_TAC `x:real` THEN
        ASM_SIMP_TAC[CENTRE_IN_MBALL; REAL_EUCLIDEAN_METRIC; IN_UNIV];
        REWRITE_TAC[FORALL_IN_IMAGE; OPEN_IN_MBALL]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPEC `r:real` REAL_ARCH_INV) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `{w:real | w IN real_interval[&0,&1] /\
                &k / &n <= w /\ w <= (&k + &1) / &n}`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [SIMP_TAC[SUBSET; IN_ELIM_THM];
        MATCH_MP_TAC MDIAMETER_LE THEN
        REWRITE_TAC[REAL_EUCLIDEAN_METRIC; SUBSET_UNIV; IN_ELIM_THM] THEN
        CONJ_TAC THENL
         [DISJ2_TAC THEN
          (* &0 < r ==> &0 <= r *)
          ASM_REAL_ARITH_TAC;
          MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN
          REWRITE_TAC[IN_REAL_INTERVAL; real_div; REAL_ADD_RDISTRIB;
                      REAL_MUL_LID] THEN
          (* x, y in [k/n,k/n + 1/n] and 1/n < r: abs(y - x) <= r *)
          ASM_REAL_ARITH_TAC]];
      ALL_TAC] THEN
    REWRITE_TAC[EXISTS_IN_IMAGE] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:real` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_MBALL; REAL_EUCLIDEAN_METRIC;
                IN_UNIV] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k <= n
        ==> ?g:real->complex.
              !s. s IN real_interval[&0,&1]
                  ==> ?c. !w. w IN real_interval[&0,&1] /\
                              w <= &k / &n /\ abs(w - s) < (d:real->real) s
                              ==> g w = (f:real->real->complex) s w + c`
  (MP_TAC o SPEC `n:num`) THENL
   [INDUCT_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `\w:real. Cx(&0)` THEN
      X_GEN_TAC `s:real` THEN DISCH_TAC THEN
      EXISTS_TAC `--((f:real->real->complex) s (&0))` THEN
      REWRITE_TAC[real_div; REAL_MUL_LZERO; IN_REAL_INTERVAL] THEN
      X_GEN_TAC `w:real` THEN STRIP_TAC THEN
      SUBGOAL_THEN `w:real = &0` SUBST1_TAC THENL
       [(* &0 <= w /\ w <= &0 ==> w = &0 *)
        ASM_REAL_ARITH_TAC;
        REWRITE_TAC[COMPLEX_ADD_RINV]];
      ALL_TAC] THEN
    REWRITE_TAC[LE_SUC_LT; GSYM REAL_OF_NUM_SUC] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_SIMP_TAC[LT_IMP_LE] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:real->complex` (LABEL_TAC "g")) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:real`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "a"))) THEN
    EXISTS_TAC
     `\w:real. if w <= &k / &n then (g:real->complex) w
               else (f:real->real->complex) a w +
                    (g(&k / &n) - f a (&k / &n))` THEN
    X_GEN_TAC `s:real` THEN DISCH_TAC THEN
    REMOVE_THEN "g" (MP_TAC o SPEC `s:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:complex` (LABEL_TAC "c")) THEN
    ASM_CASES_TAC
     `?w0:real. w0 IN real_interval[&0,&1] /\ w0 <= &k / &n /\
                abs(w0 - s) < (d:real->real) s` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `w0:real` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `c:complex` THEN X_GEN_TAC `w:real` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THENL
       [USE_THEN "c" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `&k / &n IN real_interval[&0,&1] /\
        abs(&k / &n - s) < (d:real->real) s /\
        abs(&k / &n - a) < d a /\ abs(w - a) < d a`
      STRIP_ASSUME_TAC THENL
       [RULE_ASSUM_TAC(REWRITE_RULE[IN_REAL_INTERVAL]) THEN
        REWRITE_TAC[IN_REAL_INTERVAL] THEN
        REPEAT CONJ_TAC THEN TRY(USE_THEN "a" MATCH_MP_TAC) THEN
        (* from w0 <= k/n < w <= (k+1)/n, w0 and w in [0,1] and in B_s *)
        ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      USE_THEN "l1"
       (MP_TAC o SPECL [`s:real`; `a:real`; `&k / &n`; `w:real`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(g:real->complex)(&k / &n) =
        (f:real->real->complex) s (&k / &n) + (c:complex)`
      SUBST1_TAC THENL
       [USE_THEN "c" MATCH_MP_TAC THEN ASM_REWRITE_TAC[REAL_LE_REFL];
        CONV_TAC COMPLEX_RING];
      FIRST_X_ASSUM(LABEL_TAC "n0" o REWRITE_RULE[NOT_EXISTS_THM])] THEN
    ASM_CASES_TAC
     `?w1:real. w1 IN real_interval[&0,&1] /\ w1 <= (&k + &1) / &n /\
                abs(w1 - s) < (d:real->real) s` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `w1:real` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC
       `(f:real->real->complex) a w1 +
        ((g:real->complex)(&k / &n) - f a (&k / &n)) - f s w1` THEN
      X_GEN_TAC `w:real` THEN STRIP_TAC THEN
      REMOVE_THEN "n0" (fun th ->
        MP_TAC(SPEC `w:real` th) THEN MP_TAC(SPEC `w1:real` th)) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "l1"
       (MP_TAC o SPECL [`s:real`; `a:real`; `w1:real`; `w:real`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN USE_THEN "a" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN
        (* ~(x <= k/n) ==> k/n <= x *)
        ASM_REAL_ARITH_TAC;
        CONV_TAC COMPLEX_RING];
      EXISTS_TAC `Cx(&0)` THEN X_GEN_TAC `w:real` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w:real` o REWRITE_RULE[NOT_EXISTS_THM]) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&n / &n = &1` SUBST1_TAC THENL
   [ASM_SIMP_TAC[REAL_DIV_REFL; REAL_OF_NUM_EQ]; REWRITE_TAC[LE_REFL]] THEN
  DISCH_THEN(X_CHOOSE_TAC `pr:real->complex`) THEN
  EXISTS_TAC `pr:real->complex` THEN X_GEN_TAC `s:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:real`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:complex` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `w:real` THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* A chart read of a function is analytic at every point of the              *)
(* chart source where the function is regular.                               *)
let CURVE_COMPLEX_CHARTS_READ_ANALYTIC_IN_SOURCE = prove
 (`!(l:B ring) (h:complex->B) tp src cmap cinv v w f.
      field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
      curve_complex_charts l h (tp,src,cmap,cinv) /\
      complex_manifold (tp,src,cmap,cinv) /\ hausdorff_space tp /\
      curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
      curve_place (complex_ring,l) h v /\ w IN src v /\ f IN w
      ==> (\z. curve_eval (complex_ring,l) h (cinv v z) f) analytic_on
          {cmap v w}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_complex_charts]) THEN
  FIRST_ASSUM(LABEL_TAC "cs" o GEN_REWRITE_RULE I [complex_charted_space]) THEN
  USE_THEN "cs" (MP_TAC o SPEC `v:B->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; STRIP_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PARTIAL_HOMEOMORPHISM_IMP) THEN
  REWRITE_TAC[SUBSET] THEN STRIP_TAC THEN
  SUBGOAL_THEN `curve_place (complex_ring,l) (h:complex->B) w` ASSUME_TAC THENL
   [SUBGOAL_THEN `(w:B->bool) IN topspace tp` MP_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  USE_THEN "cs" (MP_TAC o SPEC `w:B->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; STRIP_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PARTIAL_HOMEOMORPHISM_IMP) THEN
  REWRITE_TAC[SUBSET] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
                 `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `w:B->bool`; `f:B`]
         CURVE_COMPLEX_CHARTS_READ_ANALYTIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `v:B->bool`;
                 `w:B->bool`]
         COMPLEX_MANIFOLD_TRANSITION_ANALYTIC) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(IMAGE ((cmap:(B->bool)->(B->bool)->complex) v)
                  ((src:(B->bool)->(B->bool)->bool) v INTER src w))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM OPEN_IN_EUCLIDEAN] THEN
    MATCH_MP_TAC PARTIAL_HOMEOMORPHISM_OPEN_IMAGE THEN
    MAP_EVERY EXISTS_TAC
     [`tp:(B->bool)topology`; `(src:(B->bool)->(B->bool)->bool) v`;
      `(cinv:(B->bool)->complex->(B->bool)) v`] THEN
    ASM_REWRITE_TAC[INTER_SUBSET] THEN MATCH_MP_TAC OPEN_IN_INTER THEN
    RULE_ASSUM_TAC(REWRITE_RULE[partial_homeomorphism]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN IMAGE ((cmap:(B->bool)->(B->bool)->complex) v)
                   ((src:(B->bool)->(B->bool)->bool) v INTER src w)
        ==> curve_eval (complex_ring,l) (h:complex->B)
              ((cinv:(B->bool)->complex->(B->bool)) w (cmap w (cinv v z))) f =
            curve_eval (complex_ring,l) h (cinv v z) f`
  (LABEL_TAC "ag") THENL
   [REWRITE_TAC[FORALL_IN_IMAGE; IN_INTER] THEN
    X_GEN_TAC `q:B->bool` THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\z. curve_eval (complex_ring,l) (h:complex->B)
            ((cinv:(B->bool)->complex->(B->bool)) w z) f) o
     ((cmap:(B->bool)->(B->bool)->complex) w o cinv v)) analytic_on
    {cmap v w}`
  MP_TAC THENL
   [MATCH_MP_TAC ANALYTIC_ON_COMPOSE_GEN THEN
    EXISTS_TAC `{(cmap:(B->bool)->(B->bool)->complex) w w}` THEN
    ASM_REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY; IN_SING; o_THM] THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN
    EXISTS_TAC `IMAGE ((cmap:(B->bool)->(B->bool)->complex) v)
                      ((src:(B->bool)->(B->bool)->bool) v INTER src w)` THEN
    ASM_REWRITE_TAC[SING_SUBSET; IN_IMAGE; IN_INTER] THEN
    EXISTS_TAC `w:B->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[analytic_on; IN_SING; FORALL_UNWIND_THM2] THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `IMAGE ((cmap:(B->bool)->(B->bool)->complex) v)
                      ((src:(B->bool)->(B->bool)->bool) v INTER src w)`
         OPEN_CONTAINS_BALL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `(cmap:(B->bool)->(B->bool)->complex) v w`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_IMAGE; IN_INTER] THEN EXISTS_TAC `w:B->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e2:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "b2"))) THEN
  EXISTS_TAC `min (e1:real) (e2:real)` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN
  EXISTS_TAC
   `(\z. curve_eval (complex_ring,l) (h:complex->B)
           ((cinv:(B->bool)->complex->(B->bool)) w z) f) o
    ((cmap:(B->bool)->(B->bool)->complex) w o cinv v)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[o_THM] THEN X_GEN_TAC `z:complex` THEN
    REWRITE_TAC[IN_BALL; REAL_LT_MIN] THEN STRIP_TAC THEN
    REMOVE_THEN "ag" MATCH_MP_TAC THEN
    REMOVE_THEN "b2" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[IN_BALL];
    MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
    EXISTS_TAC `ball((cmap:(B->bool)->(B->bool)->complex) v w,e1)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_BALL THEN
    (* arithmetic: min e1 e2 <= e1, e1 e2 : real *)
    REWRITE_TAC[REAL_MIN_MIN]]);;

(* The chart-change law of the read differential.                            *)
let CURVE_READ_DIFFERENTIAL_CHART_CHANGE = prove
 (`!(l:B ring) (h:complex->B) x tp src cmap cinv om v w.
      field_extension (complex_ring,l) h /\
      transcendental_over (complex_ring,l) h x /\
      finite_extension
       (subfield_generated l
         (x INSERT IMAGE h (ring_carrier complex_ring)),l) I /\
      curve_over (complex_ring,l) h /\
      curve_complex_charts l h (tp,src,cmap,cinv) /\
      complex_manifold (tp,src,cmap,cinv) /\ hausdorff_space tp /\
      curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
      om IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
      curve_place (complex_ring,l) h v /\ w IN src v /\
      curve_kahler_coeff (complex_ring,l) h (curve_uniformizer l v) om
        IN w /\
      curve_uniformizer l v IN w
      ==> ?e. &0 < e /\
              !z. norm(z - cmap w w) < e
                  ==> cinv w z IN src v /\
                      curve_read_differential l h (tp,src,cmap,cinv) w om z =
                      curve_read_differential l h (tp,src,cmap,cinv) v om
                        (cmap v (cinv w z)) *
                      complex_derivative (\y. cmap v (cinv w y)) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_complex_charts]) THEN
  FIRST_ASSUM(LABEL_TAC "cs" o GEN_REWRITE_RULE I [complex_charted_space]) THEN
  USE_THEN "cs" (MP_TAC o SPEC `v:B->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; STRIP_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PARTIAL_HOMEOMORPHISM_IMP) THEN
  REWRITE_TAC[SUBSET] THEN STRIP_TAC THEN
  SUBGOAL_THEN `curve_place (complex_ring,l) (h:complex->B) w` ASSUME_TAC THENL
   [SUBGOAL_THEN `(w:B->bool) IN topspace tp` MP_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  USE_THEN "cs" (MP_TAC o SPEC `w:B->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; STRIP_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PARTIAL_HOMEOMORPHISM_IMP) THEN
  REWRITE_TAC[SUBSET] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(cinv:(B->bool)->complex->(B->bool)) w (cmap w w) = w`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `SND(kahler_module (complex_ring,l) (h:complex->B))
     (curve_kahler_coeff (complex_ring,l) h (curve_uniformizer l v) om)
     (kahler_d (complex_ring,l) h (curve_uniformizer l v)) = om`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_KAHLER_COEFF_SMUL_CHAR0 THEN
    MAP_EVERY EXISTS_TAC [`x:B`; `v:B->bool`] THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v:B->bool`]
           CURVE_UNIFORMIZER) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[transcendental_over]) THEN
    ASM_SIMP_TAC[RING_CHAR_COMPLEX_RING; FINITE_IMP_ALGEBRAIC_EXTENSION;
                 INT_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `w:B->bool`;
                 `v:B->bool`]
         COMPLEX_MANIFOLD_TRANSITION_ANALYTIC) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; o_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(IMAGE ((cmap:(B->bool)->(B->bool)->complex) w)
                  ((src:(B->bool)->(B->bool)->bool) w INTER src v))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM OPEN_IN_EUCLIDEAN] THEN
    MATCH_MP_TAC PARTIAL_HOMEOMORPHISM_OPEN_IMAGE THEN
    MAP_EVERY EXISTS_TAC
     [`tp:(B->bool)topology`; `(src:(B->bool)->(B->bool)->bool) w`;
      `(cinv:(B->bool)->complex->(B->bool)) w`] THEN
    ASM_REWRITE_TAC[INTER_SUBSET] THEN MATCH_MP_TAC OPEN_IN_INTER THEN
    RULE_ASSUM_TAC(REWRITE_RULE[partial_homeomorphism]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN IMAGE ((cmap:(B->bool)->(B->bool)->complex) w)
                   ((src:(B->bool)->(B->bool)->bool) w INTER src v)
        ==> (cinv:(B->bool)->complex->(B->bool)) v (cmap v (cinv w u)) =
            cinv w u`
  (LABEL_TAC "ag") THENL
   [REWRITE_TAC[FORALL_IN_IMAGE; IN_INTER] THEN
    X_GEN_TAC `q:B->bool` THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
                 `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `v:B->bool`; `w:B->bool`;
                 `curve_uniformizer l (v:B->bool)`]
                     CURVE_COMPLEX_CHARTS_READ_ANALYTIC_IN_SOURCE) THEN
  ASM_REWRITE_TAC[analytic_on; IN_SING; FORALL_UNWIND_THM2] THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
                 `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `w:B->bool`;
                 `curve_uniformizer l (v:B->bool)`;
                 `curve_kahler_coeff (complex_ring,l) (h:complex->B)
                   (curve_uniformizer l v) om`]
         CURVE_READ_DIFFERENTIAL_SMUL_KAHLER_D) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[CURVE_KAHLER_COEFF_IN_CARRIER]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[EVENTUALLY_AT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `d:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ev"))) (LABEL_TAC "pt")) THEN
  SUBGOAL_THEN
   `(\y. (cmap:(B->bool)->(B->bool)->complex) v
          ((cinv:(B->bool)->complex->(B->bool)) w y)) continuous at (cmap w w)`
  MP_TAC THENL
   [MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `IMAGE ((cmap:(B->bool)->(B->bool)->complex) w)
                      ((src:(B->bool)->(B->bool)->bool) w INTER src v)` THEN
    ASM_SIMP_TAC[ANALYTIC_IMP_HOLOMORPHIC; IN_IMAGE; IN_INTER] THEN
    EXISTS_TAC `w:B->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[continuous_at] THEN
  DISCH_THEN(MP_TAC o SPEC `e1:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d3:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c3"))) THEN
  MP_TAC(ISPEC `IMAGE ((cmap:(B->bool)->(B->bool)->complex) w)
                      ((src:(B->bool)->(B->bool)->bool) w INTER src v)`
         OPEN_CONTAINS_BALL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `(cmap:(B->bool)->(B->bool)->complex) w w`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_IMAGE; IN_INTER] THEN EXISTS_TAC `w:B->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e2:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "b2"))) THEN
  EXISTS_TAC `min (d:real) (min (e2:real) (d3:real))` THEN
  ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(z:complex) IN IMAGE ((cmap:(B->bool)->(B->bool)->complex) w)
                  ((src:(B->bool)->(B->bool)->bool) w INTER src v)`
  (LABEL_TAC "zo") THENL
   [USE_THEN "b2" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    REWRITE_TAC[IN_BALL; dist] THEN ONCE_REWRITE_TAC[NORM_SUB] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(cinv:(B->bool)->complex->(B->bool)) w z IN
                (src:(B->bool)->(B->bool)->bool) v`
  (LABEL_TAC "zv") THENL
   [USE_THEN "zo" (MP_TAC o REWRITE_RULE[IN_IMAGE; IN_INTER]) THEN
    DISCH_THEN(X_CHOOSE_THEN `q:B->bool` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_read_differential l (h:complex->B) (tp,src,cmap,cinv) w om z =
    curve_eval (complex_ring,l) h ((cinv:(B->bool)->complex->(B->bool)) w z)
      (curve_kahler_coeff (complex_ring,l) h (curve_uniformizer l v) om) *
    complex_derivative
      (\u. curve_eval (complex_ring,l) h (cinv w u) (curve_uniformizer l v)) z`
  SUBST1_TAC THENL
   [ASM_CASES_TAC `z = (cmap:(B->bool)->(B->bool)->complex) w w` THENL
     [ASM_REWRITE_TAC[];
      USE_THEN "ev" MATCH_MP_TAC THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[DIST_POS_LT]; ASM_REWRITE_TAC[dist]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `complex_derivative
     (\u. curve_eval (complex_ring,l) (h:complex->B)
           ((cinv:(B->bool)->complex->(B->bool)) w u) (curve_uniformizer l v))
     z =
    complex_derivative
     (\u. curve_eval (complex_ring,l) h (cinv v u) (curve_uniformizer l v))
     ((cmap:(B->bool)->(B->bool)->complex) v (cinv w z)) *
    complex_derivative (\y. cmap v (cinv w y)) z`
  (LABEL_TAC "ch") THENL
   [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
    MAP_EVERY EXISTS_TAC
     [`(\u. curve_eval (complex_ring,l) (h:complex->B)
            ((cinv:(B->bool)->complex->(B->bool)) v u)
            (curve_uniformizer l v)) o
       (\y. (cmap:(B->bool)->(B->bool)->complex) v (cinv w y))`;
      `IMAGE ((cmap:(B->bool)->(B->bool)->complex) w)
             ((src:(B->bool)->(B->bool)->bool) w INTER src v)`] THEN
    ASM_REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
     [X_GEN_TAC `u:complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC COMPLEX_DIFF_CHAIN_AT THEN BETA_TAC THEN
      REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
      CONJ_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THENL
       [EXISTS_TAC `IMAGE ((cmap:(B->bool)->(B->bool)->complex) w)
                     ((src:(B->bool)->(B->bool)->bool) w INTER src v)` THEN
        ASM_SIMP_TAC[ANALYTIC_IMP_HOLOMORPHIC];
        EXISTS_TAC `ball((cmap:(B->bool)->(B->bool)->complex) v w,e1)` THEN
        ASM_REWRITE_TAC[OPEN_BALL; IN_BALL] THEN
        ONCE_REWRITE_TAC[DIST_SYM] THEN
        USE_THEN "c3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[dist]]];
    ALL_TAC] THEN
  REWRITE_TAC[curve_read_differential] THEN
  USE_THEN "zo" (fun th -> USE_THEN "ag" (fun ag ->
    REWRITE_TAC[MATCH_MP ag th])) THEN
  USE_THEN "ch" SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_ASSOC]);;

let CURVE_PRIMITIVE_ALONG_EXISTS_UNIQUE =
  let h4 = prove
 (`!(l:B ring) (h:complex->B) x tp src cmap cinv om w.
      field_extension (complex_ring,l) h /\
      transcendental_over (complex_ring,l) h x /\
      finite_extension
       (subfield_generated l
         (x INSERT IMAGE h (ring_carrier complex_ring)),l) I /\
      curve_over (complex_ring,l) h /\
      curve_complex_charts l h (tp,src,cmap,cinv) /\
      complex_manifold (tp,src,cmap,cinv) /\ hausdorff_space tp /\
      curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
      om IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
      curve_place (complex_ring,l) h w /\
      &0 <= curve_ord l w
             (curve_kahler_coeff (complex_ring,l) h (curve_uniformizer l w)
               om)
      ==> ?e. &0 < e /\
              curve_read_differential l h (tp,src,cmap,cinv) w om
                holomorphic_on ball(cmap w w,e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `curve_kahler_coeff (complex_ring,l) (h:complex->B)
                      (curve_uniformizer l w) om IN w` ASSUME_TAC THENL
   [ASM_CASES_TAC `curve_kahler_coeff (complex_ring,l) (h:complex->B)
                      (curve_uniformizer l w) om = ring_0 l` THENL
     [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w:B->bool`;
                     `curve_kahler_coeff (complex_ring,l) (h:complex->B)
                      (curve_uniformizer l w) om`] CURVE_PLACE_MEM_ORD) THEN
      ASM_REWRITE_TAC[CURVE_KAHLER_COEFF_IN_CARRIER]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w:B->bool`]
         CURVE_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
                 `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `w:B->bool`;
                 `curve_kahler_coeff (complex_ring,l) (h:complex->B)
                      (curve_uniformizer l w) om`]
         CURVE_COMPLEX_CHARTS_READ_ANALYTIC) THEN
  ASM_REWRITE_TAC[analytic_on; IN_SING; FORALL_UNWIND_THM2] THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
                 `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `w:B->bool`;
                 `curve_uniformizer l (w:B->bool)`]
         CURVE_COMPLEX_CHARTS_READ_ANALYTIC) THEN
  ASM_REWRITE_TAC[analytic_on; IN_SING; FORALL_UNWIND_THM2] THEN
  DISCH_THEN(X_CHOOSE_THEN `e2:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min (e1:real) (e2:real)` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  SUBGOAL_THEN
   `curve_read_differential l h (tp,src,cmap,cinv) w om =
    (\z. (\z. curve_eval (complex_ring,l) (h:complex->B)
                 ((cinv:(B->bool)->complex->(B->bool)) w z)
                 (curve_kahler_coeff (complex_ring,l) h
                   (curve_uniformizer l w) om)) z *
         complex_derivative
          (\u. curve_eval (complex_ring,l) h (cinv w u)
                 (curve_uniformizer l w)) z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; curve_read_differential]; ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
     EXISTS_TAC `ball((cmap:(B->bool)->(B->bool)->complex) w w,e1)` THEN
     ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_BALL THEN
     (* arithmetic: min e1 e2 <= e1, e2; e1 e2 : real *)
     REWRITE_TAC[REAL_MIN_MIN];
    REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC HOLOMORPHIC_COMPLEX_DERIVATIVE THEN
    REWRITE_TAC[OPEN_BALL] THEN
     MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
     EXISTS_TAC `ball((cmap:(B->bool)->(B->bool)->complex) w w,e2)` THEN
     ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_BALL THEN
     (* arithmetic: min e1 e2 <= e1, e2; e1 e2 : real *)
     REWRITE_TAC[REAL_MIN_MIN]]) in
  let pb = prove
 (`!(l:B ring) (h:complex->B) (x:B) (tp:(B->bool)topology)
    (src:(B->bool)->(B->bool)->bool) (cmap:(B->bool)->(B->bool)->complex)
    (cinv:(B->bool)->complex->(B->bool)) (gam:real->(B->bool)) (f:B)
    (t0:real).
     field_extension (complex_ring,l) h /\
     transcendental_over (complex_ring,l) h x /\
     finite_extension
      (subfield_generated l
        (x INSERT IMAGE h (ring_carrier complex_ring)),l) I /\
     curve_complex_charts l h (tp,src,cmap,cinv) /\ hausdorff_space tp /\
     path_in tp gam /\ f IN ring_carrier l /\
     t0 IN real_interval[&0,&1] /\ f IN gam t0
     ==> ?d. &0 < d /\
             !t. t IN real_interval[&0,&1] /\ abs(t - t0) < d ==> f IN gam t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PATH_IN_LOCALLY_IN_OPEN) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "top") (MP_TAC o SPECL
   [`topspace tp DIFF {w | curve_place (complex_ring,l:B ring) (h:complex->B) w
                           /\ ~((f:B) IN w)}`; `t0:real`])) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_DIFF; IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `closed_in tp {w | curve_place (complex_ring,l:B ring) (h:complex->B) w
                        /\ ~((f:B) IN w)}`
     (fun th -> REWRITE_TAC[REWRITE_RULE[closed_in] th]) THEN
    MP_TAC(ISPEC `tp:(B->bool)topology` T1_SPACE_CLOSED_IN_FINITE) THEN
    ASM_SIMP_TAC[HAUSDORFF_IMP_T1_SPACE] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_POLES_FINITE_TRANSCENDENTAL THEN
      EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(fun th -> REWRITE_TAC
        [CONJUNCT1(GEN_REWRITE_RULE I [curve_complex_charts] th)]) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:real` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN
  ASM_REWRITE_TAC[IN_DIFF; IN_ELIM_THM] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC
    [CONJUNCT1(GEN_REWRITE_RULE I [curve_complex_charts] th)]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONV_TAC TAUT) in
  let pc = prove
 (`!(l:B ring) (h:complex->B) x tp src cmap cinv om gam.
      field_extension (complex_ring,l) h /\
      transcendental_over (complex_ring,l) h x /\
      finite_extension
       (subfield_generated l
         (x INSERT IMAGE h (ring_carrier complex_ring)),l) I /\
      curve_over (complex_ring,l) h /\
      curve_complex_charts l h (tp,src,cmap,cinv) /\
      complex_manifold (tp,src,cmap,cinv) /\ hausdorff_space tp /\
      curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
      om IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
      path_in tp gam /\
      (!t. t IN real_interval[&0,&1]
           ==> &0 <= curve_ord l (gam t)
                      (curve_kahler_coeff (complex_ring,l) h
                        (curve_uniformizer l (gam t)) om))
      ==> !t0. t0 IN real_interval[&0,&1]
               ==> ?prim e d.
                     &0 < e /\ &0 < d /\
                     (!z. norm(z - cmap (gam t0) (gam t0)) < e
                          ==> (prim has_complex_derivative
                               curve_read_differential l h (tp,src,cmap,cinv)
                                 (gam t0) om z) (at z)) /\
                     (!t. t IN real_interval[&0,&1] /\ abs(t - t0) < d
                          ==> gam t IN src (gam t0) /\
                              norm(cmap (gam t0) (gam t) -
                                   cmap (gam t0) (gam t0)) < e /\
                              curve_uniformizer l (gam t0) IN gam t /\
                              curve_kahler_coeff (complex_ring,l) h
                                (curve_uniformizer l (gam t0)) om IN gam t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `t0:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `&0 <= curve_ord l ((gam:real->(B->bool)) t0)
           (curve_kahler_coeff (complex_ring,l) (h:complex->B)
             (curve_uniformizer l (gam t0)) om)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_complex_charts]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PATH_IN_LOCALLY_IN_OPEN) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "top") (LABEL_TAC "nbhd")) THEN
  SUBGOAL_THEN
   `curve_place (complex_ring,l:B ring) (h:complex->B)
      ((gam:real->(B->bool)) t0)` ASSUME_TAC THENL
   [USE_THEN "top" (MP_TAC o C MP (ASSUME `t0 IN real_interval[&0,&1]`) o
      SPEC `t0:real`) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`;
                 `(gam:real->(B->bool)) t0`] COMPLEX_CHARTED_SPACE_CHART) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
                 `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `om:(B->B)->bool`;
                 `(gam:real->(B->bool)) t0`] h4) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`curve_read_differential l h (tp,src,cmap,cinv)
       ((gam:real->(B->bool)) t0) om`;
    `ball(cmap ((gam:real->(B->bool)) t0) (gam t0):complex,e)`;
    `{}:complex->bool`] HOLOMORPHIC_CONVEX_PRIMITIVE) THEN
  ASM_SIMP_TAC[CONVEX_BALL; FINITE_EMPTY; DIFF_EMPTY; INTERIOR_OPEN;
               OPEN_BALL; HOLOMORPHIC_ON_IMP_CONTINUOUS_ON] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `ball(cmap ((gam:real->(B->bool)) t0) (gam t0):complex,e)` THEN
    ASM_REWRITE_TAC[OPEN_BALL];
    DISCH_THEN(X_CHOOSE_THEN `prim:complex->complex` (LABEL_TAC "prim"))] THEN
  USE_THEN "nbhd" (MP_TAC o SPECL
   [`{y | y IN (src:(B->bool)->(B->bool)->bool) ((gam:real->(B->bool)) t0) /\
          (cmap:(B->bool)->(B->bool)->complex) (gam t0) y IN
          ball(cmap (gam t0) (gam t0),e)}`; `t0:real`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM; CENTRE_IN_BALL] THEN
    MATCH_MP_TAC COMPLEX_CHARTED_SPACE_OPEN_PREIMAGE THEN
    EXISTS_TAC `cinv:(B->bool)->complex->(B->bool)` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; OPEN_BALL];
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `d1:real` (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "d1")))] THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
                 `(gam:real->(B->bool)) t0`] CURVE_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
                 `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`;
                 `gam:real->(B->bool)`;
                 `curve_uniformizer (l:B ring) ((gam:real->(B->bool)) t0)`;
                 `t0:real`] pb) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `d2:real` (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "d2")))] THEN
  SUBGOAL_THEN
   `curve_kahler_coeff (complex_ring,l) (h:complex->B)
      (curve_uniformizer l ((gam:real->(B->bool)) t0)) om IN gam t0`
   ASSUME_TAC THENL
   [ASM_CASES_TAC
     `curve_kahler_coeff (complex_ring,l) (h:complex->B)
        (curve_uniformizer l ((gam:real->(B->bool)) t0)) om = ring_0 l` THENL
     [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
                     `(gam:real->(B->bool)) t0`;
                     `curve_kahler_coeff (complex_ring,l) (h:complex->B)
                      (curve_uniformizer l ((gam:real->(B->bool)) t0)) om`]
                    CURVE_PLACE_MEM_ORD) THEN
      ASM_REWRITE_TAC[CURVE_KAHLER_COEFF_IN_CARRIER]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
                 `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`;
                 `gam:real->(B->bool)`;
                 `curve_kahler_coeff (complex_ring,l) (h:complex->B)
                    (curve_uniformizer l ((gam:real->(B->bool)) t0)) om`;
                 `t0:real`] pb) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CURVE_KAHLER_COEFF_IN_CARRIER];
    DISCH_THEN(X_CHOOSE_THEN `d3:real` (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "d3")))] THEN
  MAP_EVERY EXISTS_TAC [`prim:complex->complex`; `e:real`;
                        `min d1 (min d2 d3):real`] THEN
  ASM_REWRITE_TAC[REAL_LT_MIN] THEN CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `z IN ball(cmap ((gam:real->(B->bool)) t0) (gam t0):complex,e)`
     ASSUME_TAC THENL
     [REWRITE_TAC[IN_BALL; dist] THEN ONCE_REWRITE_TAC[NORM_SUB] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "prim" (MP_TAC o SPEC `z:complex`) THEN
    ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_WITHIN_OPEN; OPEN_BALL];
    X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    REMOVE_THEN "d1" (MP_TAC o SPEC `t:real`) THEN
    REMOVE_THEN "d2" (MP_TAC o SPEC `t:real`) THEN
    REMOVE_THEN "d3" (MP_TAC o SPEC `t:real`) THEN
    ASM_REWRITE_TAC[IN_BALL; dist; NORM_SUB] THEN CONV_TAC TAUT]) in
  let pd = prove
 (`!(tp:A topology) src cmap cinv rv rp (v:A) (P:A)
    (prim:complex->complex) e e1.
     complex_charted_space (tp,src,cmap,cinv) /\
     complex_manifold (tp,src,cmap,cinv) /\ v IN topspace tp /\
     P IN src v /\ &0 < e /\ norm(cmap v P - cmap v v) < e /\ &0 < e1 /\
     (!z. norm(z - cmap v v) < e
          ==> (prim has_complex_derivative rv z) (at z)) /\
     (!z. norm(z - cmap P P) < e1
          ==> cinv P z IN src v /\
              rp z = rv (cmap v (cinv P z)) *
                     complex_derivative (\y. cmap v (cinv P y)) z)
     ==> ?r. &0 < r /\
             !z. norm(z - cmap P P) < r
                 ==> ((\z. prim(cmap v (cinv P z))) has_complex_derivative
                      rp z) (at z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  POP_ASSUM(fun th1 -> POP_ASSUM(fun th2 ->
    LABEL_TAC "der" th2 THEN LABEL_TAC "e1" th1)) THEN
  MP_TAC(ISPECL [`tp:A topology`; `src:A->A->bool`; `cmap:A->A->complex`;
                 `cinv:A->complex->A`; `v:A`; `P:A`]
                COMPLEX_MANIFOLD_POINT_CHART) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`tp:A topology`; `src:A->A->bool`; `cmap:A->A->complex`;
                 `cinv:A->complex->A`; `P:A`] COMPLEX_CHARTED_SPACE_CHART) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "inv1")
      (LABEL_TAC "inv2"))))) THEN
  FIRST_ASSUM(MP_TAC o SPEC `(cmap:A->A->complex) P P` o
    GEN_REWRITE_RULE I [OPEN_CONTAINS_BALL]) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e2:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`tp:A topology`; `src:A->A->bool`; `cmap:A->A->complex`;
                 `cinv:A->complex->A`; `P:A`; `v:A`]
                COMPLEX_MANIFOLD_TRANSITION_ANALYTIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "an" o REWRITE_RULE[o_DEF] o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!z. norm(z - (cmap:A->A->complex) P P) < min e1 e2
        ==> (\y. cmap v ((cinv:A->complex->A) P y))
            complex_differentiable (at z)`
   (LABEL_TAC "diff") THENL
   [X_GEN_TAC `z:complex` THEN REWRITE_TAC[REAL_LT_MIN] THEN STRIP_TAC THEN
    SUBGOAL_THEN `z IN IMAGE ((cmap:A->A->complex) P) (src (P:A))`
     ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      REWRITE_TAC[IN_BALL; dist] THEN ONCE_REWRITE_TAC[NORM_SUB] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "inv2" (MP_TAC o SPEC `z:complex`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "e1" (MP_TAC o SPEC `z:complex`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    MATCH_MP_TAC ANALYTIC_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `IMAGE ((cmap:A->A->complex) P) (src P INTER src (v:A))` THEN
    USE_THEN "an" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[IN_IMAGE; IN_INTER] THEN
    EXISTS_TAC `(cinv:A->complex->A) P z` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(cinv:A->complex->A) P (cmap P P) = P` ASSUME_TAC THENL
   [USE_THEN "inv1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "diff" (MP_TAC o SPEC `(cmap:A->A->complex) P P`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_NORM_0; REAL_LT_MIN];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT) THEN
  REWRITE_TAC[continuous_at; dist] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `e - norm((cmap:A->A->complex) v P - cmap v v)`) THEN
  ASM_REWRITE_TAC[REAL_SUB_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `e3:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "e3"))) THEN
  EXISTS_TAC `min (e1:real) (min (e2:real) (e3:real))` THEN
      ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
  SUBGOAL_THEN `norm((cmap:A->A->complex) v ((cinv:A->complex->A) P z) -
                     cmap v v) < e` ASSUME_TAC THENL
   [REMOVE_THEN "e3" (MP_TAC o SPEC `z:complex`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; CONV_TAC NORM_ARITH];
    ALL_TAC] THEN
  USE_THEN "e1" (MP_TAC o SPEC `z:complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  MP_TAC(ISPECL
   [`\y. (cmap:A->A->complex) v ((cinv:A->complex->A) P y)`;
    `prim:complex->complex`;
    `complex_derivative (\y. (cmap:A->A->complex) v
                               ((cinv:A->complex->A) P y)) z`;
    `(rv:complex->complex) ((cmap:A->A->complex) v ((cinv:A->complex->A) P z))`;
    `z:complex`] COMPLEX_DIFF_CHAIN_AT) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
    USE_THEN "diff" MATCH_MP_TAC THEN ASM_REWRITE_TAC[REAL_LT_MIN];
    USE_THEN "der" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]) in
  let pe = prove
 (`!(tp:(B->bool)topology) src cmap cinv (gam:real->(B->bool))
     (g:complex->complex) u r.
     complex_charted_space (tp,src,cmap,cinv) /\ path_in tp gam /\
     u IN real_interval[&0,&1] /\ &0 < r /\
     (!z. norm(z - cmap (gam u) (gam u)) < r
          ==> (g has_complex_derivative Cx(&0)) (at z))
     ==> ?e. &0 < e /\
             !w. w IN real_interval[&0,&1] /\ abs(w - u) < e
                 ==> gam w IN src (gam u) /\
                     g(cmap (gam u) (gam w)) = g(cmap (gam u) (gam u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PATH_IN_LOCALLY_IN_OPEN) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "top") (LABEL_TAC "nbhd")) THEN
  SUBGOAL_THEN `(gam:real->(B->bool)) u IN topspace tp` ASSUME_TAC THENL
   [USE_THEN "top" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
      `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `(gam:real->(B->bool))
                     u`]
                COMPLEX_CHARTED_SPACE_CHART) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`g:complex->complex`;
                 `ball((cmap:(B->bool)->(B->bool)->complex) (gam u)
                     ((gam:real->(B->bool)) u),r)`]
                HAS_COMPLEX_DERIVATIVE_ZERO_CONSTANT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[CONVEX_BALL; IN_BALL; dist] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_AT_WITHIN THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ONCE_REWRITE_TAC[NORM_SUB] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_BALL; dist] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:complex` (LABEL_TAC "c"))] THEN
  USE_THEN "nbhd" (MP_TAC o SPECL
   [`{y | y IN (src:(B->bool)->(B->bool)->bool) ((gam:real->(B->bool)) u) /\
          (cmap:(B->bool)->(B->bool)->complex) (gam u) y IN ball(cmap (gam u)
              (gam u),r)}`;
    `u:real`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM; CENTRE_IN_BALL] THEN
    MATCH_MP_TAC COMPLEX_CHARTED_SPACE_OPEN_PREIMAGE THEN
    EXISTS_TAC `cinv:(B->bool)->complex->(B->bool)` THEN
        ASM_REWRITE_TAC[OPEN_BALL];
    REWRITE_TAC[IN_ELIM_THM; IN_BALL; dist] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real` (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "dd")))] THEN
  EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:real` THEN STRIP_TAC THEN
  REMOVE_THEN "dd" (MP_TAC o SPEC `w:real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REMOVE_THEN "c" (fun th ->
    MP_TAC(SPEC `(cmap:(B->bool)->(B->bool)->complex) (gam u)
        ((gam:real->(B->bool)) w)` th) THEN
    MP_TAC(SPEC `(cmap:(B->bool)->(B->bool)->complex) (gam u)
        ((gam:real->(B->bool)) u)` th)) THEN
  ASM_REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_NORM_0] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]) in
  let pe1 = prove
 (`!(l:B ring) (h:complex->B) x tp src cmap cinv om v P
    (prim:complex->complex) e.
      field_extension (complex_ring,l) h /\
      transcendental_over (complex_ring,l) h x /\
      finite_extension
       (subfield_generated l
         (x INSERT IMAGE h (ring_carrier complex_ring)),l) I /\
      curve_over (complex_ring,l) h /\
      curve_complex_charts l h (tp,src,cmap,cinv) /\
      complex_manifold (tp,src,cmap,cinv) /\ hausdorff_space tp /\
      curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
      om IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
      curve_place (complex_ring,l) h v /\ P IN src v /\
      curve_kahler_coeff (complex_ring,l) h (curve_uniformizer l v) om
        IN P /\
      curve_uniformizer l v IN P /\ &0 < e /\
      (!z. norm(z - cmap v v) < e
           ==> (prim has_complex_derivative
                curve_read_differential l h (tp,src,cmap,cinv) v om z)
               (at z)) /\
      norm(cmap v P - cmap v v) < e
      ==> ?r. &0 < r /\
              !z. norm(z - cmap P P) < r
                  ==> ((\z. prim(cmap v (cinv P z))) has_complex_derivative
                       curve_read_differential l h (tp,src,cmap,cinv) P om z)
                      (at z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_complex_charts]) THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
                 `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `om:(B->B)->bool`;
                 `v:B->bool`; `P:B->bool`] CURVE_READ_DIFFERENTIAL_CHART_CHANGE)
                     THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC pd THEN
  MAP_EVERY EXISTS_TAC
   [`tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
    `curve_read_differential (l:B ring) (h:complex->B) (tp,src,cmap,cinv)
       (v:B->bool) (om:(B->B)->bool)`; `e:real`; `e1:real`] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]) in
  let pe2 = prove
 (`!(tp:(B->bool)topology) src cmap cinv (gam:real->(B->bool))
    (p1:complex->complex) p2 v1 v2 rp u r1 r2.
     complex_charted_space (tp,src,cmap,cinv) /\ path_in tp gam /\
     u IN real_interval[&0,&1] /\ &0 < r1 /\ &0 < r2 /\
     (!z. norm(z - cmap (gam u) (gam u)) < r1
          ==> ((\z. p1(cmap v1 (cinv (gam u) z))) has_complex_derivative
               rp z) (at z)) /\
     (!z. norm(z - cmap (gam u) (gam u)) < r2
          ==> ((\z. p2(cmap v2 (cinv (gam u) z))) has_complex_derivative
               rp z) (at z))
     ==> ?e. &0 < e /\
             !w. w IN real_interval[&0,&1] /\ abs(w - u) < e
                 ==> p1(cmap v1 (gam w)) - p2(cmap v2 (gam w)) =
                     p1(cmap v1 (gam u)) - p2(cmap v2 (gam u))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  POP_ASSUM(fun th2 -> POP_ASSUM(fun th1 ->
    LABEL_TAC "d1" th1 THEN LABEL_TAC "d2" th2)) THEN
  FIRST_ASSUM(MP_TAC o SPEC `u:real` o CONJUNCT1 o MATCH_MP
      PATH_IN_LOCALLY_IN_OPEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`;
                 `(gam:real->(B->bool)) u`] COMPLEX_CHARTED_SPACE_CHART) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `gam:real->(B->bool)`;
                 `\z. (p1:complex->complex)
                        ((cmap:(B->bool)->(B->bool)->complex) v1
                          ((cinv:(B->bool)->complex->(B->bool))
                            ((gam:real->(B->bool)) u) z)) -
                      (p2:complex->complex) (cmap v2 (cinv (gam u) z))`;
                 `u:real`; `min (r1:real) (r2:real)`] pe) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_MIN] THEN X_GEN_TAC `z:complex` THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\z. (p1:complex->complex)
             ((cmap:(B->bool)->(B->bool)->complex) v1
               ((cinv:(B->bool)->complex->(B->bool))
                 ((gam:real->(B->bool)) u) z))`;
      `(rp:complex->complex) z`;
      `\z. (p2:complex->complex)
             ((cmap:(B->bool)->(B->bool)->complex) v2
               ((cinv:(B->bool)->complex->(B->bool))
                 ((gam:real->(B->bool)) u) z))`;
      `(rp:complex->complex) z`; `at (z:complex)`]
     HAS_COMPLEX_DERIVATIVE_SUB) THEN
    REWRITE_TAC[COMPLEX_SUB_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [USE_THEN "d1" MATCH_MP_TAC; USE_THEN "d2" MATCH_MP_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC o BETA_RULE) THEN
  EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:real` THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_SIMP_TAC[]) in
  let pf = prove
 (`!(l:B ring) (h:complex->B) x tp src cmap cinv om gam.
      field_extension (complex_ring,l) h /\
      transcendental_over (complex_ring,l) h x /\
      finite_extension
       (subfield_generated l
         (x INSERT IMAGE h (ring_carrier complex_ring)),l) I /\
      curve_over (complex_ring,l) h /\
      curve_complex_charts l h (tp,src,cmap,cinv) /\
      complex_manifold (tp,src,cmap,cinv) /\ hausdorff_space tp /\
      curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
      om IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
      path_in tp gam /\
      (!t. t IN real_interval[&0,&1]
           ==> &0 <= curve_ord l (gam t)
                      (curve_kahler_coeff (complex_ring,l) h
                        (curve_uniformizer l (gam t)) om))
      ==> ?pr. curve_primitive_along l h (tp,src,cmap,cinv) om gam pr`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP pc) THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `prim:real->complex->complex`
   (X_CHOOSE_THEN `e:real->real`
     (X_CHOOSE_THEN `d:real->real` (LABEL_TAC "C")))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_complex_charts]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PATH_IN_LOCALLY_IN_OPEN) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "top") (K ALL_TAC)) THEN
  SUBGOAL_THEN
   `!s u. s IN real_interval[&0,&1] /\ u IN real_interval[&0,&1] /\
          abs(u - s) < (d:real->real) s
          ==> ?r. &0 < r /\
                  !z:complex.
                    norm(z - cmap ((gam:real->(B->bool)) u) (gam u)) < r
                    ==> ((\z:complex. (prim:real->complex->complex) s
                                        (cmap (gam s) (cinv (gam u) z)))
                         has_complex_derivative
                         curve_read_differential l h (tp,src,cmap,cinv)
                           (gam u) om z) (at z)`
  (LABEL_TAC "R") THENL
   [MAP_EVERY X_GEN_TAC [`s:real`; `u:real`] THEN STRIP_TAC THEN
    USE_THEN "C" (MP_TAC o C MP (ASSUME `s IN real_interval[&0,&1]`) o
      SPEC `s:real`) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `u:real`)))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MATCH_MP_TAC pe1 THEN
    MAP_EVERY EXISTS_TAC [`x:B`; `(e:real->real) s`] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "top" (MP_TAC o C MP (ASSUME `s IN real_interval[&0,&1]`) o
      SPEC `s:real`) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\s w. (prim:real->complex->complex) s
             (cmap ((gam:real->(B->bool)) s) (gam w))`;
    `d:real->real`] REAL_INTERVAL_GLUE_UP_TO_CONSTANTS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `s:real` THEN DISCH_TAC THEN
      USE_THEN "C" (MP_TAC o C MP (ASSUME `s IN real_interval[&0,&1]`) o
        SPEC `s:real`) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`s:real`; `t:real`; `u:real`] THEN
      STRIP_TAC THEN BETA_TAC THEN
      USE_THEN "R" (MP_TAC o SPECL [`s:real`; `u:real`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `r1:real` STRIP_ASSUME_TAC) THEN
      USE_THEN "R" (MP_TAC o SPECL [`t:real`; `u:real`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `r2:real` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL
       [`tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
        `cmap:(B->bool)->(B->bool)->complex`;
        `cinv:(B->bool)->complex->(B->bool)`; `gam:real->(B->bool)`;
        `(prim:real->complex->complex) s`; `(prim:real->complex->complex) t`;
        `(gam:real->(B->bool)) s`; `(gam:real->(B->bool)) t`;
        `curve_read_differential l h (tp,src,cmap,cinv)
           ((gam:real->(B->bool)) u) om`;
        `u:real`; `r1:real`; `r2:real`] pe2) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `pr:real->complex` (LABEL_TAC "G" o BETA_RULE)) THEN
  EXISTS_TAC `pr:real->complex` THEN
  REWRITE_TAC[curve_primitive_along] THEN
  X_GEN_TAC `t0:real` THEN DISCH_TAC THEN
  USE_THEN "G" (MP_TAC o C MP (ASSUME `t0 IN real_interval[&0,&1]`) o
    SPEC `t0:real`) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:complex` (LABEL_TAC "c")) THEN
  USE_THEN "C" (MP_TAC o C MP (ASSUME `t0 IN real_interval[&0,&1]`) o
    SPEC `t0:real`) THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`\z:complex. (prim:real->complex->complex) t0 z + c`;
    `(e:real->real) t0`; `(d:real->real) t0`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`(prim:real->complex->complex) t0`;
      `curve_read_differential l h (tp,src,cmap,cinv)
         ((gam:real->(B->bool)) t0) om z`;
      `\z:complex. c:complex`; `Cx(&0)`; `at(z:complex)`]
     HAS_COMPLEX_DERIVATIVE_ADD) THEN
    ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_CONST; COMPLEX_ADD_RID];
    X_GEN_TAC `t:real` THEN STRIP_TAC THEN BETA_TAC THEN
    USE_THEN "c" (MP_TAC o SPEC `t:real`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]]) in
  let pg1 = prove
 (`!(l:B ring) (h:complex->B) tp src cmap cinv om gam pr pr'.
      complex_charted_space (tp,src,cmap,cinv) /\ path_in tp gam /\
      curve_primitive_along l h (tp,src,cmap,cinv) om gam pr /\
      curve_primitive_along l h (tp,src,cmap,cinv) om gam pr'
      ==> !t0. t0 IN real_interval[&0,&1]
               ==> ?k. &0 < k /\
                       !t. t IN real_interval[&0,&1] /\ abs(t - t0) < k
                           ==> pr t - pr' t = pr t0 - pr' t0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `t0:real` THEN DISCH_TAC THEN
  MP_TAC(ASSUME `curve_primitive_along (l:B ring) (h:complex->B)
                   (tp,src,cmap,cinv) om gam pr`) THEN
  MP_TAC(ASSUME `curve_primitive_along (l:B ring) (h:complex->B)
                   (tp,src,cmap,cinv) om gam pr'`) THEN
  REWRITE_TAC[curve_primitive_along] THEN
  DISCH_THEN(MP_TAC o C MP (ASSUME `t0 IN real_interval[&0,&1]`) o
    SPEC `t0:real`) THEN
  DISCH_THEN(X_CHOOSE_THEN `p2:complex->complex` (X_CHOOSE_THEN `e2:real`
    (X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(MP_TAC o C MP (ASSUME `t0 IN real_interval[&0,&1]`) o
    SPEC `t0:real`) THEN
  DISCH_THEN(X_CHOOSE_THEN `p1:complex->complex` (X_CHOOSE_THEN `e1:real`
    (X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL
   [`tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
    `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `gam:real->(B->bool)`;
    `\z:complex. (p1:complex->complex) z - p2 z`; `t0:real`;
    `min (e1:real) e2`] pe) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_MIN] THEN
    X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`p1:complex->complex`;
      `curve_read_differential l h (tp,src,cmap,cinv)
         ((gam:real->(B->bool)) t0) om z`;
      `p2:complex->complex`;
      `curve_read_differential l h (tp,src,cmap,cinv)
         ((gam:real->(B->bool)) t0) om z`; `at(z:complex)`]
     HAS_COMPLEX_DERIVATIVE_SUB) THEN
    ASM_SIMP_TAC[COMPLEX_SUB_REFL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e3:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "k"))) THEN
  EXISTS_TAC `min (d1:real) (min d2 e3)` THEN
  ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  X_GEN_TAC `t:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(pr:real->complex) t =
    (p1:complex->complex)
      ((cmap:(B->bool)->(B->bool)->complex) ((gam:real->(B->bool)) t0) (gam t))
          /\
    (pr':real->complex) t = (p2:complex->complex)(cmap (gam t0) (gam t)) /\
    pr t0 = p1(cmap (gam t0) (gam t0)) /\
    pr' t0 = p2(cmap (gam t0) (gam t0))`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[REAL_SUB_REFL; REAL_ABS_NUM]; ALL_TAC] THEN
  USE_THEN "k" (MP_TAC o SPEC `t:real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  BETA_TAC THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2)) in
  let pg = prove
 (`!(l:B ring) (h:complex->B) tp src cmap cinv om gam pr pr'.
      complex_charted_space (tp,src,cmap,cinv) /\ path_in tp gam /\
      curve_primitive_along l h (tp,src,cmap,cinv) om gam pr /\
      curve_primitive_along l h (tp,src,cmap,cinv) om gam pr'
      ==> !t. t IN real_interval[&0,&1]
              ==> pr t - pr' t = pr(&0) - pr'(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL pg1) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "L") THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 IN real_interval[&0,&1]` ASSUME_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\x:real^1. (pr:real->complex)(drop x) - pr'(drop x)`;
    `IMAGE lift (real_interval[&0,&1])`] LOCALLY_CONSTANT_IMP_CONSTANT) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GSYM IS_REALINTERVAL_CONNECTED; is_realinterval] THEN
      REWRITE_TAC[IN_REAL_INTERVAL] THEN REAL_ARITH_TAC;
      REWRITE_TAC[FORALL_IN_IMAGE] THEN
      X_GEN_TAC `x:real` THEN DISCH_TAC THEN
      USE_THEN "L" (MP_TAC o C MP (ASSUME `x IN real_interval[&0,&1]`) o
        SPEC `x:real`) THEN
      DISCH_THEN(X_CHOOSE_THEN `k:real` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `IMAGE lift (real_interval[&0,&1]) INTER ball(lift x,k)` THEN
      SIMP_TAC[OPEN_IN_OPEN_INTER; OPEN_BALL] THEN
      ASM_REWRITE_TAC[IN_INTER; IN_IMAGE_LIFT_DROP; LIFT_DROP;
                      CENTRE_IN_BALL] THEN
      REWRITE_TAC[FORALL_LIFT; IN_INTER; IN_IMAGE_LIFT_DROP; LIFT_DROP;
                  IN_BALL; DIST_LIFT] THEN
      X_GEN_TAC `y:real` THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC];
    DISCH_THEN(X_CHOOSE_THEN `c:complex` (fun th ->
      MP_TAC(SPEC `lift(&0)` th) THEN MP_TAC(SPEC `lift t` th))) THEN
    ASM_REWRITE_TAC[IN_IMAGE_LIFT_DROP; LIFT_DROP] THEN
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]]) in
  prove
 (`!(l:B ring) (h:complex->B) x tp src cmap cinv om gam.
      field_extension (complex_ring,l) h /\
      transcendental_over (complex_ring,l) h x /\
      finite_extension
       (subfield_generated l
         (x INSERT IMAGE h (ring_carrier complex_ring)),l) I /\
      curve_over (complex_ring,l) h /\
      curve_complex_charts l h (tp,src,cmap,cinv) /\
      complex_manifold (tp,src,cmap,cinv) /\ hausdorff_space tp /\
      curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
      om IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
      path_in tp gam /\
      (!t. t IN real_interval[&0,&1]
           ==> &0 <= curve_ord l (gam t)
                      (curve_kahler_coeff (complex_ring,l) h
                        (curve_uniformizer l (gam t)) om))
      ==> (?pr. curve_primitive_along l h (tp,src,cmap,cinv) om gam pr) /\
          (!pr pr'.
             curve_primitive_along l h (tp,src,cmap,cinv) om gam pr /\
             curve_primitive_along l h (tp,src,cmap,cinv) om gam pr'
             ==> !t. t IN real_interval[&0,&1]
                     ==> pr t - pr' t = pr(&0) - pr'(&0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP pf);
    POP_ASSUM STRIP_ASSUME_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [curve_complex_charts]) THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL pg) THEN ASM_REWRITE_TAC[]]);;

let CURVE_PRIMITIVE_ALONG_REGULAR = prove
 (`!(l:B ring) (h:complex->B) x tp src cmap cinv om gam.
      field_extension (complex_ring,l) h /\
      transcendental_over (complex_ring,l) h x /\
      finite_extension
       (subfield_generated l
         (x INSERT IMAGE h (ring_carrier complex_ring)),l) I /\
      curve_over (complex_ring,l) h /\
      curve_complex_charts l h (tp,src,cmap,cinv) /\
      complex_manifold (tp,src,cmap,cinv) /\ hausdorff_space tp /\
      curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
      om IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
      (!w. curve_place (complex_ring,l) h w
           ==> ?f. f IN w /\
                   om = SND(kahler_module (complex_ring,l) h) f
                         (kahler_d (complex_ring,l) h
                           (curve_uniformizer l w))) /\
      path_in tp gam
      ==> (?pr. curve_primitive_along l h (tp,src,cmap,cinv) om gam pr) /\
          (!pr pr'.
             curve_primitive_along l h (tp,src,cmap,cinv) om gam pr /\
             curve_primitive_along l h (tp,src,cmap,cinv) om gam pr'
             ==> !t. t IN real_interval[&0,&1]
                     ==> pr t - pr' t = pr(&0) - pr'(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL CURVE_PRIMITIVE_ALONG_EXISTS_UNIQUE) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `curve_place (complex_ring,l) (h:complex->B) ((gam:real->(B->bool)) t)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `path_in tp (gam:real->(B->bool))` THEN
    REWRITE_TAC[path_in] THEN
    DISCH_THEN(MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [curve_complex_charts]) THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[TOPSPACE_EUCLIDEANREAL_SUBTOPOLOGY; SUBSET; FORALL_IN_IMAGE;
                IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `x:B`]
    CURVE_REGULAR_DIFF_AT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION; PERFECT_FIELD_CHAR_0;
                 RING_CHAR_COMPLEX_RING; FIELD_COMPLEX_RING] THEN
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER);
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`(gam:real->(B->bool)) t`; `om:(B->B)->bool`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let CURVE_PATH_INTEGRAL_GROUP_SUM =
  let ev = prove
 (`!(l:B ring) (h:complex->B) w s (c:C->complex) (g:C->B).
      field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
      curve_place (complex_ring,l) h w /\ FINITE s /\
      (!i. i IN s ==> g i IN w)
      ==> ring_sum l s (\i. ring_mul l (h(c i)) (g i)) IN w /\
          curve_eval (complex_ring,l) h w
            (ring_sum l s (\i. ring_mul l (h(c i)) (g i))) =
          vsum s (\i. c i * curve_eval (complex_ring,l) h w (g i))`,
  let rsv = prove
   (`!(f:C->complex) s. FINITE s ==> ring_sum complex_ring s f = vsum s f`,
    GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    SIMP_TAC[RING_SUM_CLAUSES; VSUM_CLAUSES; COMPLEX_RING_CLAUSES;
             IN_UNIV; COMPLEX_VEC_0]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `curve_place_degree (complex_ring,l) (h:complex->B) w = 1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_DEGREE_COMPLEX THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN
   `!i. i IN s ==> ring_mul l ((h:complex->B)(c i)) ((g:C->B) i) IN w`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:C` THEN DISCH_TAC THEN
    UNDISCH_TAC `(w:B->bool) subring_of l` THEN REWRITE_TAC[subring_of] THEN
    STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w:B->bool`;
    `s:C->bool`; `\i. ring_mul l ((h:complex->B)(c i)) ((g:C->B) i)`]
    CURVE_EVAL_RING_SUM) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  ASM_SIMP_TAC[rsv] THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `i:C` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[CURVE_EVAL_MUL; CURVE_EVAL_CONST; COMPLEX_RING_CLAUSES;
               IN_UNIV]) in
  let rn = prove
 (`!(l:B ring) (h:complex->B) x tp src cmap cinv P s (f:C->B).
      field_extension (complex_ring,l) h /\
      transcendental_over (complex_ring,l) h x /\
      finite_extension
       (subfield_generated l
         (x INSERT IMAGE h (ring_carrier complex_ring)),l) I /\
      curve_complex_charts l h (tp,src,cmap,cinv) /\ hausdorff_space tp /\
      curve_place (complex_ring,l) h P /\ FINITE s /\
      (!i. i IN s ==> f i IN ring_carrier l /\ f i IN P)
      ==> ?e. &0 < e /\
              !z. norm(z - cmap P P) < e
                  ==> curve_place (complex_ring,l) h (cinv P z) /\
                      !i. i IN s ==> f i IN cinv P z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [curve_complex_charts]) THEN
  SUBGOAL_THEN `(P:B->bool) IN topspace tp` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [curve_complex_charts]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC `bad = {w | curve_place (complex_ring,l) (h:complex->B) w /\
                         ?i. i IN s /\ ~((f:C->B) i IN w)}` THEN
  SUBGOAL_THEN `open_in tp (topspace tp DIFF (bad:(B->bool)->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC OPEN_IN_DIFF THEN REWRITE_TAC[OPEN_IN_TOPSPACE] THEN
    MATCH_MP_TAC CLOSED_IN_HAUSDORFF_FINITE THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "bad" THEN CONJ_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [curve_complex_charts]) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `UNIONS (IMAGE (\i. {w | curve_place (complex_ring,l)
         (h:complex->B) w /\ ~((f:C->B) i IN w)}) s)` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE] THEN
        X_GEN_TAC `i:C` THEN DISCH_TAC THEN
        MATCH_MP_TAC CURVE_POLES_FINITE_TRANSCENDENTAL THEN
        EXISTS_TAC `x:B` THEN ASM_SIMP_TAC[];
        REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN
        X_GEN_TAC `w:B->bool` THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `i:C`)) THEN
        EXISTS_TAC `i:C` THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
    `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `P:B->bool`]
    COMPLEX_CHARTED_SPACE_CHART) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
    `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `P:B->bool`;
    `(topspace tp DIFF (bad:(B->bool)->bool)) INTER
     (src:(B->bool)->(B->bool)->bool) P`]
    COMPLEX_CHARTED_SPACE_OPEN_IMAGE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[OPEN_IN_INTER; INTER_SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[OPEN_CONTAINS_BALL] THEN
  DISCH_THEN(MP_TAC o SPEC `(cmap:(B->bool)->(B->bool)->complex) P P`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[IN_INTER; IN_DIFF] THEN
    EXPAND_TAC "bad" THEN
    REWRITE_TAC[IN_ELIM_THM; DE_MORGAN_THM; NOT_EXISTS_THM;
                TAUT `~(a /\ ~b) <=> a ==> b`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex` o GEN_REWRITE_RULE I [SUBSET]) THEN
  REWRITE_TAC[IN_BALL; dist; IN_IMAGE; IN_INTER; IN_DIFF] THEN
  ONCE_REWRITE_TAC[NORM_SUB] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B->bool`
    (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)) THEN
  ASM_SIMP_TAC[] THEN
  UNDISCH_TAC `~((w:B->bool) IN bad)` THEN
  UNDISCH_TAC `(w:B->bool) IN topspace tp` THEN
  FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [curve_complex_charts]) THEN
  EXPAND_TAC "bad" THEN
  REWRITE_TAC[IN_ELIM_THM; DE_MORGAN_THM; NOT_EXISTS_THM;
              TAUT `~(a /\ ~b) <=> a ==> b`] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[]) in
  prove
 (`!(l:B ring) (h:complex->B) tp src cmap cinv (s:A->bool) c th gam.
      field_extension (complex_ring,l) h /\
      curve_over (complex_ring,l) h /\
      finitely_generated_extension (complex_ring,l) h /\
      curve_complex_charts l h (tp,src,cmap,cinv) /\
      complex_manifold (tp,src,cmap,cinv) /\ hausdorff_space tp /\
      curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
      FINITE s /\
      (!i. i IN s
           ==> th i IN group_carrier(FST(kahler_module (complex_ring,l) h))) /\
      path_in tp gam /\
      (!i t. i IN s /\ t IN real_interval[&0,&1]
             ==> &0 <= curve_ord l (gam t)
                        (curve_kahler_coeff (complex_ring,l) h
                          (curve_uniformizer l (gam t)) (th i))) /\
      (!i. i IN s
           ==> ?pr. curve_primitive_along l h (tp,src,cmap,cinv) (th i)
                      gam pr)
      ==> (?pr. curve_primitive_along l h (tp,src,cmap,cinv)
                 (group_sum (FST(kahler_module (complex_ring,l) h)) s
                   (\i. SND(kahler_module (complex_ring,l) h) (h(c i))
                          (th i)))
                 gam pr) /\
          curve_path_integral l h (tp,src,cmap,cinv)
           (group_sum (FST(kahler_module (complex_ring,l) h)) s
             (\i. SND(kahler_module (complex_ring,l) h) (h(c i)) (th i)))
           gam =
          vsum s
           (\i. c i *
                curve_path_integral l h (tp,src,cmap,cinv) (th i) gam)`,
(REPEAT GEN_TAC THEN STRIP_TAC) THEN
(MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`]
    CURVE_OVER_TRANSCENDENTAL_EXISTS) THEN
  ANTS_TAC THENL
  [ASM_SIMP_TAC[PERFECT_FIELD_CHAR_0; RING_CHAR_COMPLEX_RING;
                FIELD_COMPLEX_RING];
   DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC)]) THEN
(SUBGOAL_THEN `!z. (h:complex->B) z IN ring_carrier l` ASSUME_TAC THENL
  [UNDISCH_TAC `field_extension (complex_ring,l) (h:complex->B)` THEN
   REWRITE_TAC[field_extension; ring_monomorphism; ring_homomorphism;
     SUBSET; FORALL_IN_IMAGE; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
   STRIP_TAC THEN ASM_REWRITE_TAC[];
   ALL_TAC]) THEN
(ABBREV_TAC `om = group_sum (FST(kahler_module (complex_ring,l)
   (h:complex->B))) (s:A->bool)
   (\i. SND(kahler_module (complex_ring,l) h) (h((c:A->complex) i)) (th i))`)
       THEN
(SUBGOAL_THEN `om IN group_carrier(FST(kahler_module (complex_ring,l)
   (h:complex->B)))` ASSUME_TAC THENL
  [EXPAND_TAC "om" THEN REWRITE_TAC[GROUP_SUM]; ALL_TAC]) THEN
(SUBGOAL_THEN `!t. t IN real_interval[&0,&1]
   ==> curve_place (complex_ring,l) (h:complex->B) ((gam:real->(B->bool)) t)`
  ASSUME_TAC THENL
  [X_GEN_TAC `t:real` THEN DISCH_TAC THEN
   UNDISCH_TAC `path_in tp (gam:real->(B->bool))` THEN
   REWRITE_TAC[path_in] THEN
   DISCH_THEN(MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
   FIRST_ASSUM(MP_TAC o CONJUNCT1 o
     GEN_REWRITE_RULE I [curve_complex_charts]) THEN
   DISCH_THEN SUBST1_TAC THEN
   REWRITE_TAC[TOPSPACE_EUCLIDEANREAL_SUBTOPOLOGY; SUBSET; FORALL_IN_IMAGE;
               IN_ELIM_THM] THEN
   DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
   ALL_TAC]) THEN
(SUBGOAL_THEN `!w. curve_place (complex_ring,l) (h:complex->B) w
   ==> curve_kahler_coeff (complex_ring,l) h (curve_uniformizer l w)
         (om:(B->B)->bool) =
       ring_sum l (s:A->bool)
        (\i. ring_mul l (h((c:A->complex) i))
          (curve_kahler_coeff (complex_ring,l) h (curve_uniformizer l w)
            ((th:A->(B->B)->bool) i)))`
  ASSUME_TAC THENL
  [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN EXPAND_TAC "om" THEN
   MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w:B->bool`;
     `s:A->bool`; `\i. (h:complex->B)((c:A->complex) i)`;
     `th:A->(B->B)->bool`] CURVE_KAHLER_COEFF_GROUP_SUM) THEN
   REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[PERFECT_FIELD_CHAR_0; RING_CHAR_COMPLEX_RING;
                 FIELD_COMPLEX_RING];
    DISCH_THEN ACCEPT_TAC];
   ALL_TAC]) THEN
(SUBGOAL_THEN `!t. t IN real_interval[&0,&1]
   ==> &0 <= curve_ord l ((gam:real->(B->bool)) t)
        (curve_kahler_coeff (complex_ring,l) (h:complex->B)
          (curve_uniformizer l (gam t)) (om:(B->B)->bool))`
  ASSUME_TAC THENL
  [X_GEN_TAC `t:real` THEN DISCH_TAC THEN
   SUBGOAL_THEN
    `curve_place (complex_ring,l) (h:complex->B) ((gam:real->(B->bool)) t)`
   ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
   MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
     `(gam:real->(B->bool)) t`] CURVE_PLACE_MEM_ORD_ZERO) THEN
   ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
   ASM_SIMP_TAC[] THEN
   MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `(gam:real->(B->bool)) t`;
     `s:A->bool`; `c:A->complex`;
     `\i. curve_kahler_coeff (complex_ring,l) (h:complex->B)
           (curve_uniformizer l ((gam:real->(B->bool)) t))
           ((th:A->(B->B)->bool) i)`] ev) THEN
   REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[CURVE_KAHLER_COEFF_IN_CARRIER];
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[CURVE_ORD_0; INT_LE_REFL; REAL_LE_REFL]];
   ALL_TAC]) THEN
(MP_TAC(SPEC_ALL CURVE_PRIMITIVE_ALONG_EXISTS_UNIQUE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)])
      THEN
(ABBREV_TAC `pr = \i:A. @q. curve_primitive_along l (h:complex->B)
   (tp,src,cmap,cinv) ((th:A->(B->B)->bool) i) gam q`) THEN
(SUBGOAL_THEN `!i. i IN s
   ==> curve_primitive_along l (h:complex->B) (tp,src,cmap,cinv)
         ((th:A->(B->B)->bool) i) gam ((pr:A->real->complex) i) /\
       curve_path_integral l h (tp,src,cmap,cinv) (th i) gam =
       pr i (&1) - pr i (&0)`
  ASSUME_TAC THENL
  [X_GEN_TAC `i:A` THEN DISCH_TAC THEN EXPAND_TAC "pr" THEN REWRITE_TAC[] THEN
   SUBGOAL_THEN `?q. curve_primitive_along l (h:complex->B) (tp,src,cmap,cinv)
     ((th:A->(B->B)->bool) i) gam q` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
   FIRST_ASSUM(ASSUME_TAC o SELECT_RULE) THEN
   ASM_REWRITE_TAC[curve_path_integral];
   ALL_TAC]) THEN
(SUBGOAL_THEN `curve_primitive_along l (h:complex->B) (tp,src,cmap,cinv)
   (om:(B->B)->bool) gam
   (\t. vsum (s:A->bool) (\i. (c:A->complex) i * (pr:A->real->complex) i t))`
  ASSUME_TAC THENL
 [((REWRITE_TAC[curve_primitive_along] THEN X_GEN_TAC `t0:real` THEN
  DISCH_TAC) THEN
(SUBGOAL_THEN
   `curve_place (complex_ring,l) (h:complex->B) ((gam:real->(B->bool)) t0)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
    `(gam:real->(B->bool)) t0`] CURVE_PLACE_MEM_ORD_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
(SUBGOAL_THEN `!i. ?prim e d. i IN s
   ==> &0 < e /\ &0 < d /\
       (!z. norm (z - cmap ((gam:real->(B->bool)) t0) (gam t0)) < e
            ==> (prim has_complex_derivative
                 curve_read_differential l (h:complex->B) (tp,src,cmap,cinv)
                  (gam t0) ((th:A->(B->B)->bool) i) z) (at z)) /\
       (!t. t IN real_interval [&0,&1] /\ abs (t - t0) < d
            ==> (pr:A->real->complex) i t = prim (cmap (gam t0) (gam t)))`
  MP_TAC THENL
  [X_GEN_TAC `i:A` THEN ASM_CASES_TAC `(i:A) IN s` THEN ASM_REWRITE_TAC[] THEN
   SUBGOAL_THEN `curve_primitive_along l (h:complex->B) (tp,src,cmap,cinv)
     ((th:A->(B->B)->bool) i) gam ((pr:A->real->complex) i)` MP_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
   REWRITE_TAC[curve_primitive_along] THEN
   DISCH_THEN(MP_TAC o SPEC `t0:real`) THEN ASM_REWRITE_TAC[] THEN
   DISCH_THEN(fun th -> REWRITE_TAC[th]);
   REWRITE_TAC[SKOLEM_THM] THEN
   DISCH_THEN(X_CHOOSE_THEN `pp:A->complex->complex`
    (X_CHOOSE_THEN `ee:A->real` (X_CHOOSE_THEN `dd:A->real` ASSUME_TAC)))]) THEN
(MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`;
    `tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
    `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `(gam:real->(B->bool)) t0`;
    `s:A->bool`;
    `\i. curve_kahler_coeff (complex_ring,l) (h:complex->B)
          (curve_uniformizer l ((gam:real->(B->bool)) t0))
          ((th:A->(B->B)->bool) i)`] rn) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
  [ASM_SIMP_TAC[CURVE_KAHLER_COEFF_IN_CARRIER];
   DISCH_THEN(X_CHOOSE_THEN `e0:real` STRIP_ASSUME_TAC)]) THEN
(EXISTS_TAC `\z. vsum (s:A->bool)
     (\i. (c:A->complex) i * (pp:A->complex->complex) i z)` THEN
  EXISTS_TAC `inf(e0 INSERT IMAGE (ee:A->real) s)` THEN
  EXISTS_TAC `inf(&1 INSERT IMAGE (dd:A->real) s)` THEN REWRITE_TAC[]) THEN
(ASM_SIMP_TAC[REAL_LT_INF_FINITE; FINITE_INSERT; FINITE_IMAGE;
  NOT_INSERT_EMPTY; FORALL_IN_INSERT; FORALL_IN_IMAGE; REAL_LT_01]) THEN
(CONJ_TAC THENL
 [((X_GEN_TAC `z:complex` THEN STRIP_TAC) THEN
(SUBGOAL_THEN `curve_read_differential l (h:complex->B) (tp,src,cmap,cinv)
   ((gam:real->(B->bool)) t0) (om:(B->B)->bool) z =
   vsum (s:A->bool) (\i. (c:A->complex) i *
     curve_read_differential l h (tp,src,cmap,cinv) (gam t0)
       ((th:A->(B->B)->bool) i) z)`
  SUBST1_TAC THENL
  [REWRITE_TAC[curve_read_differential] THEN ASM_SIMP_TAC[] THEN
   MP_TAC(ISPECL [`l:B ring`; `h:complex->B`;
     `(cinv:(B->bool)->complex->(B->bool)) ((gam:real->(B->bool)) t0) z`;
     `s:A->bool`; `c:A->complex`;
     `\i. curve_kahler_coeff (complex_ring,l) (h:complex->B)
           (curve_uniformizer l ((gam:real->(B->bool)) t0))
           ((th:A->(B->B)->bool) i)`] ev) THEN
   REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
   ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; COMPLEX_MUL_ASSOC];
   ALL_TAC]) THEN
(MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_VSUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_LMUL_AT THEN
  REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[]));
  (X_GEN_TAC `t:real` THEN STRIP_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `i:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[])]));
  ALL_TAC]) THEN
(CONJ_TAC THENL
  [EXISTS_TAC `\t. vsum (s:A->bool)
     (\i. (c:A->complex) i * (pr:A->real->complex) i t)` THEN
   ASM_REWRITE_TAC[];
   ALL_TAC]) THEN
(SUBGOAL_THEN `vsum (s:A->bool) (\i. (c:A->complex) i *
     curve_path_integral l (h:complex->B) (tp,src,cmap,cinv)
      ((th:A->(B->B)->bool) i) gam) =
   vsum s (\i. c i * ((pr:A->real->complex) i (&1) - pr i (&0)))`
  SUBST1_TAC THENL [MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC]) THEN
(REWRITE_TAC[curve_path_integral] THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o SELECT_RULE)) THEN
(FIRST_ASSUM(MP_TAC o SPECL
   [`@q. curve_primitive_along l (h:complex->B) (tp,src,cmap,cinv)
      (om:(B->B)->bool) gam q`;
    `\t. vsum (s:A->bool)
      (\i. (c:A->complex) i * (pr:A->real->complex) i t)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `(&1:real)`) THEN
  REWRITE_TAC[IN_REAL_INTERVAL; REAL_POS; REAL_LE_REFL]) THEN
(REWRITE_TAC[COMPLEX_SUB_LDISTRIB] THEN
  SIMP_TAC[VSUM_SUB; ASSUME `FINITE (s:A->bool)`] THEN DISCH_TAC THEN
  MATCH_MP_TAC(COMPLEX_RING
    `(a1:complex) - v1 = a0 - v0 ==> a1 - a0 = v1 - v0`) THEN
  FIRST_ASSUM ACCEPT_TAC));;

let CURVE_PRIMITIVE_ALONG_COMPOSE_CHART = prove
 (`!(l:B ring) (h:complex->B) x tp src cmap cinv om v u pv gam.
      field_extension (complex_ring,l) h /\
      transcendental_over (complex_ring,l) h x /\
      finite_extension
       (subfield_generated l
         (x INSERT IMAGE h (ring_carrier complex_ring)),l) I /\
      curve_over (complex_ring,l) h /\
      curve_complex_charts l h (tp,src,cmap,cinv) /\
      complex_manifold (tp,src,cmap,cinv) /\ hausdorff_space tp /\
      curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
      om IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
      curve_place (complex_ring,l) h v /\
      open_in tp u /\ u SUBSET src v /\
      (!w. w IN u
           ==> &0 <= curve_ord l w
                      (curve_kahler_coeff (complex_ring,l) h
                        (curve_uniformizer l w) om)) /\
      (!w. w IN u
           ==> curve_kahler_coeff (complex_ring,l) h
                 (curve_uniformizer l v) om IN w) /\
      (!w. w IN u ==> curve_uniformizer l v IN w) /\
      (!w. w IN u
           ==> (pv has_complex_derivative
                curve_read_differential l h (tp,src,cmap,cinv) v om
                  (cmap v w))
               (at (cmap v w))) /\
      path_in tp gam /\
      (!t. t IN real_interval[&0,&1] ==> gam t IN u)
      ==> curve_primitive_along l h (tp,src,cmap,cinv) om gam
           (\t. pv(cmap v (gam t)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[curve_primitive_along] THEN
  X_GEN_TAC `t0:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_complex_charts]) THEN
  SUBGOAL_THEN `(gam:real->(B->bool)) t0 IN u` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `P = (gam:real->(B->bool)) t0` THEN
  SUBGOAL_THEN `P IN topspace(tp:(B->bool)topology)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `v IN topspace(tp:(B->bool)topology)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `P IN (src:(B->bool)->(B->bool)->bool) v` ASSUME_TAC THENL
   [UNDISCH_TAC `u SUBSET (src:(B->bool)->(B->bool)->bool) v` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
    `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `om:(B->B)->bool`; `v:B->bool`;
    `P:B->bool`] CURVE_READ_DIFFERENTIAL_CHART_CHANGE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "e1"))) THEN
  MP_TAC(ISPECL [`tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
    `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `P:B->bool`]
    COMPLEX_CHARTED_SPACE_CHART) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "inv1")
      (LABEL_TAC "inv2"))))) THEN
  MP_TAC(ISPECL [`tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
    `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `P:B->bool`;
    `u INTER (src:(B->bool)->(B->bool)->bool) P`]
    COMPLEX_CHARTED_SPACE_OPEN_IMAGE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[OPEN_IN_INTER; INTER_SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[OPEN_CONTAINS_BALL] THEN
  DISCH_THEN(MP_TAC o SPEC `(cmap:(B->bool)->(B->bool)->complex) P P`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[IN_INTER]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e2:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
    `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `P:B->bool`; `v:B->bool`]
    COMPLEX_MANIFOLD_TRANSITION_ANALYTIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "an" o REWRITE_RULE[o_DEF] o CONJUNCT1) THEN
  MP_TAC(ISPECL [`tp:(B->bool)topology`; `gam:real->(B->bool)`]
    PATH_IN_LOCALLY_IN_OPEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`(src:(B->bool)->(B->bool)->bool) P`; `t0:real`]
    o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "d"))) THEN
  EXISTS_TAC `\z. (pv:complex->complex)
    ((cmap:(B->bool)->(B->bool)->complex) v
     ((cinv:(B->bool)->complex->(B->bool)) P z))` THEN
  EXISTS_TAC `min (e1:real) (e2:real)` THEN EXISTS_TAC `d:real` THEN
  ASM_REWRITE_TAC[REAL_LT_MIN] THEN CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex` o GEN_REWRITE_RULE I [SUBSET]) THEN
    REWRITE_TAC[IN_BALL; dist; IN_IMAGE; IN_INTER] THEN
    ONCE_REWRITE_TAC[NORM_SUB] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:B->bool`
      (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `w IN (src:(B->bool)->(B->bool)->bool) v` ASSUME_TAC THENL
     [UNDISCH_TAC `u SUBSET (src:(B->bool)->(B->bool)->bool) v` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(cinv:(B->bool)->complex->(B->bool)) P
                    ((cmap:(B->bool)->(B->bool)->complex) P w) = w`
     ASSUME_TAC THENL
     [USE_THEN "inv1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "e1" (MP_TAC o SPEC
      `(cmap:(B->bool)->(B->bool)->complex) P w`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL
     [`\y. (cmap:(B->bool)->(B->bool)->complex) v
             ((cinv:(B->bool)->complex->(B->bool)) P y)`;
      `pv:complex->complex`;
      `complex_derivative (\y. (cmap:(B->bool)->(B->bool)->complex) v
         ((cinv:(B->bool)->complex->(B->bool)) P y)) (cmap P w)`;
      `curve_read_differential l (h:complex->B) (tp,src,cmap,cinv) v om
         ((cmap:(B->bool)->(B->bool)->complex) v
          ((cinv:(B->bool)->complex->(B->bool)) P (cmap P w)))`;
      `(cmap:(B->bool)->(B->bool)->complex) P w`] COMPLEX_DIFF_CHAIN_AT) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
      MATCH_MP_TAC ANALYTIC_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `IMAGE ((cmap:(B->bool)->(B->bool)->complex) P)
                    (src P INTER src (v:B->bool))` THEN
      USE_THEN "an" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[IN_IMAGE; IN_INTER] THEN
      EXISTS_TAC `w:B->bool` THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    USE_THEN "d" (MP_TAC o SPEC `t:real`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "inv1" (fun th -> ASM_SIMP_TAC[th])]);;
