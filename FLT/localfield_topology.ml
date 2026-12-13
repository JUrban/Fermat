(* ========================================================================= *)
(* Local fields, the topology of the completed fields. Section 1 attaches to *)
(* an absolute value f on a                                                  *)
(* field k (absolute_value of ANT/dedekind_absolute.ml) the metric           *)
(* absolute_value_metric k f, with distance f(x - y) on ring_carrier k       *)
(* (ABSOLUTE_VALUE_METRIC_FIELD). When f is nonarchimedean its balls and its *)
(* unit sphere are open and closed (OPEN_IN_NONARCHIMEDEAN_MCBALL_FIELD,     *)
(* CLOPEN_IN_NONARCHIMEDEAN_UNIT_SPHERE_FIELD). Addition, negation and       *)
(* multiplication are continuous (CONTINUOUS_MAP_ABSOLUTE_VALUE_ADD_FIELD,   *)
(* _NEG_FIELD and _MUL_FIELD), and so is inversion on the nonzero elements   *)
(* (CONTINUOUS_MAP_ABSOLUTE_VALUE_INV), stated as continuous_map facts for   *)
(* the topological rings and groups of the adeles. The metric is general.    *)
(* Section 2 treats a field of fractions of a discrete valuation ring: the   *)
(* ring is the closed unit ball and its units are the unit sphere, both open *)
(* and closed; the field is complete if the ring is adically complete, and   *)
(* then locally compact, with compact unit ball and units, if the residue    *)
(* field is finite. Section 3 applies this to the completed fields K_P of    *)
(* FLT/localfield.ml (DEDEKIND_ADIC_COMPLETION_FIELD_TOPOLOGY and            *)
(* DEDEKIND_ADIC_COMPLETION_UNITS_TOPOLOGY), in which r is dense in O_P      *)
(* (DEDEKIND_ADIC_COMPLETION_RING_DENSE_TOPOLOGY) and the field of fractions *)
(* of r is dense (DEDEKIND_ADIC_COMPLETION_FIELD_DENSE_TOPOLOGY).            *)
(* ========================================================================= *)
(* Pruned for this repository: 17 of the 18 theorems of this file are kept.  *)

needs "Multivariate/metric.ml";;
needs "Algebra/completion.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "FLT/localfield.ml";;

(* ------------------------------------------------------------------------- *)
(* The metric of an absolute value. For an absolute value f on a field k,    *)
(* f(1) = 1 and f(-x) = f(x) (ABSOLUTE_VALUE_1, ABSOLUTE_VALUE_NEG), so      *)
(* (x,y) |-> f(x - y) is a metric on ring_carrier k. When f is               *)
(* nonarchimedean it is an ultrametric                                       *)
(* (NONARCHIMEDEAN_ABSOLUTE_VALUE_METRIC_FIELD), and so every closed ball of *)
(* positive radius is open, and the unit sphere {x | f x = 1} is open and    *)
(* closed. The ring operations are continuous for the product topology, by   *)
(* the usual estimates f(xy - ab) <= f(a) f(y - b) + f(x - a) f(y), and      *)
(* inversion is continuous on the nonzero elements, since f(1/a - 1/x) f(a)  *)
(* f(x) = f(a - x).                                                          *)
(* ------------------------------------------------------------------------- *)

let absolute_value_metric = new_definition
 `absolute_value_metric (k:A ring) (f:A->real) =
        metric(ring_carrier k,\(x,y). f(ring_sub k x y))`;;

let ABSOLUTE_VALUE_METRIC_FIELD = prove
 (`!k (f:A->real).
        field k /\ absolute_value k f
        ==> mspace(absolute_value_metric k f) = ring_carrier k /\
            mdist(absolute_value_metric k f) =
              \(x,y). f(ring_sub k x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[absolute_value_metric] THEN
  MATCH_MP_TAC METRIC THEN REWRITE_TAC[is_metric_space] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [absolute_value]) THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `ring_sub k y x:A`]
      ABSOLUTE_VALUE_NEG) THEN
    ASM_SIMP_TAC[RING_SUB; RING_NEG_SUB];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`; `z:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_sub k x z:A = ring_add k (ring_sub k x y) (ring_sub k y z)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub k x z:A = ring_add k (ring_sub k x y) (ring_sub k y z)`) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_SUB]]]);;

let NONARCHIMEDEAN_ABSOLUTE_VALUE_METRIC_FIELD = prove
 (`!k (f:A->real) x y z.
        field k /\ nonarchimedean_absolute_value k f /\
        x IN ring_carrier k /\ y IN ring_carrier k /\ z IN ring_carrier k
        ==> mdist(absolute_value_metric k f) (x,z) <=
            max (mdist(absolute_value_metric k f) (x,y))
                (mdist(absolute_value_metric k f) (y,z))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_METRIC_FIELD] THEN
  SUBGOAL_THEN
   `ring_sub k x z:A = ring_add k (ring_sub k x y) (ring_sub k y z)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_sub k x z:A = ring_add k (ring_sub k x y) (ring_sub k y z)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
  ASM_SIMP_TAC[RING_SUB]);;

let OPEN_IN_NONARCHIMEDEAN_MCBALL_FIELD = prove
 (`!k (f:A->real) a r.
        field k /\ nonarchimedean_absolute_value k f /\ &0 < r
        ==> open_in (mtopology(absolute_value_metric k f))
                    (mcball (absolute_value_metric k f) (a,r))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[OPEN_IN_MTOPOLOGY; MCBALL_SUBSET_MSPACE] THEN
  X_GEN_TAC `y:A` THEN REWRITE_TAC[IN_MCBALL] THEN STRIP_TAC THEN
  EXISTS_TAC `r:real` THEN ASM_REWRITE_TAC[SUBSET; IN_MBALL; IN_MCBALL] THEN
  X_GEN_TAC `z:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ABSOLUTE_VALUE_METRIC_FIELD]) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `a:A`; `y:A`; `z:A`]
    NONARCHIMEDEAN_ABSOLUTE_VALUE_METRIC_FIELD) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_METRIC_FIELD]; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let CLOPEN_IN_NONARCHIMEDEAN_UNIT_SPHERE_FIELD = prove
 (`!k (f:A->real).
        field k /\ nonarchimedean_absolute_value k f
        ==> open_in (mtopology(absolute_value_metric k f))
                    {x | x IN ring_carrier k /\ f x = &1} /\
            closed_in (mtopology(absolute_value_metric k f))
                      {x | x IN ring_carrier k /\ f x = &1}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[OPEN_IN_MTOPOLOGY; ABSOLUTE_VALUE_METRIC_FIELD; SUBSET;
                 IN_ELIM_THM; IN_MBALL] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN EXISTS_TAC `&1:real` THEN
    REWRITE_TAC[REAL_LT_01] THEN X_GEN_TAC `y:A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPECL [`x:A`; `ring_neg k (ring_sub k x y):A`] th) THEN
      MP_TAC(SPECL [`y:A`; `ring_sub k x y:A`] th)) THEN
    ASM_SIMP_TAC[RING_SUB; RING_NEG; ABSOLUTE_VALUE_NEG] THEN
    SUBGOAL_THEN
     `ring_add k y (ring_sub k x y) = x /\
      ring_add k x (ring_neg k (ring_sub k x y)) = y:A`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_add k y (ring_sub k x y) = x /\
        ring_add k x (ring_neg k (ring_sub k x y)) = y:A`) THEN
      ASM_REWRITE_TAC[];
      ASM_REAL_ARITH_TAC];
    SUBGOAL_THEN
     `{x | x IN ring_carrier k /\ (f:A->real) x = &1} =
      mcball (absolute_value_metric k f) (ring_0 k,&1) DIFF
      mball (absolute_value_metric k f) (ring_0 k,&1)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DIFF; IN_MCBALL; IN_MBALL] THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_METRIC_FIELD; RING_0] THEN
      X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN ring_carrier k` THEN
      ASM_SIMP_TAC[RING_SUB_LZERO; ABSOLUTE_VALUE_NEG] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC CLOSED_IN_DIFF THEN
      REWRITE_TAC[CLOSED_IN_MCBALL; OPEN_IN_MBALL]]]);;

let CONTINUOUS_MAP_ABSOLUTE_VALUE_ADD_FIELD = prove
 (`!k (f:A->real).
        field k /\ absolute_value k f
        ==> continuous_map
             (prod_topology (mtopology(absolute_value_metric k f))
                            (mtopology(absolute_value_metric k f)),
              mtopology(absolute_value_metric k f))
             (\(x,y). ring_add k x y)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM MTOPOLOGY_PROD_METRIC; METRIC_CONTINUOUS_MAP] THEN
  REWRITE_TAC[CONJUNCT1 PROD_METRIC; FORALL_PAIR_THM; IN_CROSS] THEN
  MP_TAC(ISPECL [`absolute_value_metric k (f:A->real)`;
                 `absolute_value_metric k (f:A->real)`]
    COMPONENT_LE_PROD_METRIC) THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_METRIC_FIELD; RING_ADD] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `e:real`] THEN STRIP_TAC THEN
  EXISTS_TAC `e / &2` THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a:A`; `b:A`; `x:A`; `y:A`]) THEN
  SUBGOAL_THEN
   `ring_sub k (ring_add k a b) (ring_add k x y):A =
    ring_add k (ring_sub k a x) (ring_sub k b y)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_sub k (ring_add k a b) (ring_add k x y):A =
      ring_add k (ring_sub k a x) (ring_sub k b y)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`ring_sub k a x:A`; `ring_sub k b y:A`] o
    CONJUNCT2 o CONJUNCT2 o GEN_REWRITE_RULE I [absolute_value]) THEN
  ASM_SIMP_TAC[RING_SUB] THEN ASM_REAL_ARITH_TAC);;

let CONTINUOUS_MAP_ABSOLUTE_VALUE_NEG_FIELD = prove
 (`!k (f:A->real).
        field k /\ absolute_value k f
        ==> continuous_map (mtopology(absolute_value_metric k f),
                            mtopology(absolute_value_metric k f))
                           (ring_neg k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[METRIC_CONTINUOUS_MAP] THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_METRIC_FIELD; RING_NEG] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `e:real`] THEN STRIP_TAC THEN
  EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub k (ring_neg k a) (ring_neg k x):A =
    ring_neg k (ring_sub k a x)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_sub k (ring_neg k a) (ring_neg k x):A =
      ring_neg k (ring_sub k a x)`) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[ABSOLUTE_VALUE_NEG; RING_SUB]]);;

let CONTINUOUS_MAP_ABSOLUTE_VALUE_MUL_FIELD = prove
 (`!k (f:A->real).
        field k /\ absolute_value k f
        ==> continuous_map
             (prod_topology (mtopology(absolute_value_metric k f))
                            (mtopology(absolute_value_metric k f)),
              mtopology(absolute_value_metric k f))
             (\(x,y). ring_mul k x y)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM MTOPOLOGY_PROD_METRIC; METRIC_CONTINUOUS_MAP] THEN
  REWRITE_TAC[CONJUNCT1 PROD_METRIC; FORALL_PAIR_THM; IN_CROSS] THEN
  MP_TAC(ISPECL [`absolute_value_metric k (f:A->real)`;
                 `absolute_value_metric k (f:A->real)`]
    COMPONENT_LE_PROD_METRIC) THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_METRIC_FIELD; RING_MUL] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [absolute_value]) THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `e:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= (f:A->real) a /\ &0 <= f b` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `min (&1) (e / ((f:A->real) a + f b + &1))` THEN
  ASM_SIMP_TAC[REAL_LT_MIN; REAL_LT_01; REAL_LT_DIV;
               REAL_ARITH `&0 <= x /\ &0 <= y ==> &0 < x + y + &1:real`] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a:A`; `b:A`; `x:A`; `y:A`] o
    check (fun th -> length(fst(strip_forall(concl th))) = 4)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub k (ring_mul k a b) (ring_mul k x y):A =
    ring_add k (ring_mul k a (ring_sub k b y))
               (ring_mul k (ring_sub k a x) y)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_sub k (ring_mul k a b) (ring_mul k x y):A =
      ring_add k (ring_mul k a (ring_sub k b y))
                 (ring_mul k (ring_sub k a x) y)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->real) y <= f b + f(ring_sub k b y)` ASSUME_TAC THENL
   [SUBGOAL_THEN `y:A = ring_add k b (ring_neg k (ring_sub k b y))`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])
    THENL
     [MATCH_MP_TAC(RING_RULE
       `y:A = ring_add k b (ring_neg k (ring_sub k b y))`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `ring_sub k b y:A`]
      ABSOLUTE_VALUE_NEG) THEN
    ASM_SIMP_TAC[RING_SUB] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SUB; RING_NEG];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC
   `(f:A->real) a * f(ring_sub k b y) + f(ring_sub k a x) * f y` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `(f:A->real)(ring_mul k a (ring_sub k b y)) +
      f(ring_mul k (ring_sub k a x) y)` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL; RING_SUB];
      ASM_SIMP_TAC[RING_SUB; REAL_LE_REFL]];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `!fa fb u v w d e:real.
        &0 <= fa /\ &0 <= fb /\ &0 <= u /\ &0 <= v /\
        fa * u <= fa * d /\ v * w <= v * (fb + &1) /\
        v * (fb + &1) < d * (fb + &1) /\ d * (fa + fb + &1) <= e
        ==> fa * u + v * w < e`) THEN
  MAP_EVERY EXISTS_TAC
   [`(f:A->real) b`;
    `min (&1) (e / ((f:A->real) a + f b + &1))`] THEN
  ASM_SIMP_TAC[RING_SUB] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[RING_SUB] THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[GSYM REAL_LE_RDIV_EQ;
                 REAL_ARITH `&0 <= x /\ &0 <= y ==> &0 < x + y + &1:real`] THEN
    REAL_ARITH_TAC]);;

let CONTINUOUS_MAP_ABSOLUTE_VALUE_INV = prove
 (`!k (f:A->real).
        field k /\ absolute_value k f
        ==> continuous_map
             (subtopology (mtopology(absolute_value_metric k f))
                          (ring_carrier k DELETE ring_0 k),
              mtopology(absolute_value_metric k f))
             (ring_inv k)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM MTOPOLOGY_SUBMETRIC; METRIC_CONTINUOUS_MAP] THEN
  ASM_SIMP_TAC[SUBMETRIC; ABSOLUTE_VALUE_METRIC_FIELD; RING_INV; IN_INTER;
               IN_DELETE] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `e:real`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [absolute_value]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pos")
   (CONJUNCTS_THEN2 (LABEL_TAC "mul") (LABEL_TAC "add"))) THEN
  SUBGOAL_THEN `&0 < (f:A->real) a` ASSUME_TAC THENL
   [USE_THEN "pos" (MP_TAC o SPEC `a:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `min ((f:A->real) a / &2) (e * f a * f a / &2)` THEN
  ASM_SIMP_TAC[REAL_LT_MIN; REAL_HALF; REAL_LT_MUL] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul k (ring_sub k (ring_inv k a) (ring_inv k x)) (ring_mul k a x) =
    ring_neg k (ring_sub k a x):A`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `ring_mul k a a' = ring_1 k /\ ring_mul k x x' = ring_1 k
      ==> ring_mul k (ring_sub k a' x') (ring_mul k a x):A =
          ring_neg k (ring_sub k a x)`)) THEN
    ASM_SIMP_TAC[FIELD_MUL_RINV; RING_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:A->real)(ring_sub k (ring_inv k a) (ring_inv k x)) * (f a * f x) =
    f(ring_sub k a x)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o AP_TERM `f:A->real`) THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_NEG; RING_SUB; RING_INV; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->real) a <= f(ring_sub k a x) + f x` ASSUME_TAC THENL
   [USE_THEN "add" (MP_TAC o SPECL [`ring_sub k a x:A`; `x:A`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN MATCH_MP_TAC(RING_RULE
     `ring_add k (ring_sub k a x) x = a:A`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < (f:A->real) a * f x /\ f(ring_sub k a x) < e * (f a * f x)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LTE_TRANS THEN
      EXISTS_TAC `e * (f:A->real) a * f a / &2` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM(MATCH_MP REAL_LT_RMUL_EQ
    (ASSUME `&0 < (f:A->real) a * f x`))] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Discrete valuation rings. For a DVR r with maximal ideal m and a field of *)
(* fractions k, and c > 1, the function f x = c zpow --v_m(x) (with f 0 = 0) *)
(* is a nonarchimedean absolute value (DEDEKIND_VALUATION_ABSOLUTE_VALUE of  *)
(* ANT/dedekind_absolute.ml), and the image of r is its closed unit ball     *)
(* (DVR_DEDEKIND_VALUATION of ANT/dedekind_valuation.ml), so it is open and  *)
(* closed (DVR_ABSOLUTE_VALUE_UNIT_BALL). The powers m^n are the balls of    *)
(* radius c^-n (DVR_ABSOLUTE_VALUE_IDEAL_POW). If r is adically complete     *)
(* then k is complete (DVR_ABSOLUTE_VALUE_MCOMPLETE): a Cauchy sequence has  *)
(* a subsequence whose differences lie in the m^n, which converges in r. If  *)
(* moreover r/m is finite then the r/m^n are finite, so the unit ball is     *)
(* totally bounded and hence compact (DVR_ABSOLUTE_VALUE_COMPACT_UNIT_BALL), *)
(* and k is locally compact (DVR_ABSOLUTE_VALUE_LOCALLY_COMPACT). The units  *)
(* of r are the elements of valuation 0, so their image is the unit sphere,  *)
(* open and closed, and compact under the same hypotheses                    *)
(* (DVR_ABSOLUTE_VALUE_UNITS). Applied to the completion O_P of a Dedekind   *)
(* domain at a nonzero prime this gives the valuation topology on K_P.       *)
(* ------------------------------------------------------------------------- *)

let DVR_ABSOLUTE_VALUE_UNIT_BALL = prove
 (`!r k (h:A->B) m c f.
        DVR r /\ maximal_ideal r m /\ field_of_fractions (r,k) h /\
        &1 < c /\
        (!x. f x = if x = ring_0 k then &0
                   else c zpow --(dedekind_valuation (r,k) h m x))
        ==> nonarchimedean_absolute_value k f /\
            IMAGE h (ring_carrier r) =
            mcball (absolute_value_metric k f) (ring_0 k,&1) /\
            open_in (mtopology(absolute_value_metric k f))
                    (IMAGE h (ring_carrier r)) /\
            closed_in (mtopology(absolute_value_metric k f))
                      (IMAGE h (ring_carrier r))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "fdef"))))) THEN
  SUBGOAL_THEN `field(k:B ring)` ASSUME_TAC THENL
   [UNDISCH_TAC `field_of_fractions (r:A ring,k:B ring) h` THEN
    SIMP_TAC[field_of_fractions];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(m = {ring_0(r:A ring)})` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MAXIMAL_IDEAL_0]) THEN
    UNDISCH_TAC `DVR(r:A ring)` THEN ASM_REWRITE_TAC[DVR_IFF_LOCAL_DEDEKIND];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `m:A->bool`; `c:real`;
                 `f:B->real`] DEDEKIND_VALUATION_ABSOLUTE_VALUE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DVR_IMP_DEDEKIND; MAXIMAL_IMP_PRIME_IDEAL]; STRIP_TAC] THEN
  REMOVE_THEN "fdef" (K ALL_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `m:A->bool`]
      DVR_DEDEKIND_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_MCBALL] THEN
    X_GEN_TAC `x:B` THEN ASM_CASES_TAC `(x:B) IN ring_carrier k` THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_METRIC_FIELD; RING_0; RING_SUB_LZERO;
                 ABSOLUTE_VALUE_NEG];
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[CLOSED_IN_MCBALL] THEN
    MATCH_MP_TAC OPEN_IN_NONARCHIMEDEAN_MCBALL_FIELD THEN
    ASM_REWRITE_TAC[REAL_LT_01]]);;

let DVR_ABSOLUTE_VALUE_IDEAL_POW = prove
 (`!r k (h:A->B) m c f a n.
        DVR r /\ maximal_ideal r m /\ field_of_fractions (r,k) h /\
        &1 < c /\
        (!x. f x = if x = ring_0 k then &0
                   else c zpow --(dedekind_valuation (r,k) h m x)) /\
        a IN ring_carrier r
        ==> (a IN ideal_pow r m n <=> f(h a) <= c zpow --(&n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `dedekind_domain (r:A ring) /\ prime_ideal r m /\ ~(m = {ring_0 r}) /\
    ring_monomorphism(r,k) (h:A->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DVR_IMP_DEDEKIND; MAXIMAL_IMP_PRIME_IDEAL] THEN CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[MAXIMAL_IDEAL_0]) THEN
      UNDISCH_TAC `DVR(r:A ring)` THEN ASM_REWRITE_TAC[DVR_IFF_LOCAL_DEDEKIND];
      UNDISCH_TAC `field_of_fractions (r:A ring,k:B ring) h` THEN
      SIMP_TAC[field_of_fractions]];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ASM_CASES_TAC `a:A = ring_0 r` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
    ASM_SIMP_TAC[REAL_ZPOW_LE; REAL_ARITH `&1 < c ==> &0 <= c:real`] THEN
    MATCH_MP_TAC IN_RING_IDEAL_0 THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; MAXIMAL_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((h:A->B) a = ring_0 k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[DEDEKIND_IN_IDEAL_POW_VALUATION; DEDEKIND_VALUATION_IMAGE] THEN
  ABBREV_TAC `j = ideal_valuation r m (ideal_generated r {a:A})` THEN
  EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC REAL_ZPOW_MONO THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; INT_LE_NEG2; INT_OF_NUM_LE];
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[NOT_LE; REAL_NOT_LE] THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_ZPOW_MONO_LT THEN
    ASM_REWRITE_TAC[INT_LT_NEG2; INT_OF_NUM_LT]]);;

let DVR_ABSOLUTE_VALUE_MCOMPLETE = prove
 (`!r k (h:A->B) m c f.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        field_of_fractions (r,k) h /\ &1 < c /\
        (!x. f x = if x = ring_0 k then &0
                   else c zpow --(dedekind_valuation (r,k) h m x))
        ==> mcomplete (absolute_value_metric k f)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fdef")))))) THEN
  SUBGOAL_THEN `field(k:B ring) /\ ring_monomorphism(r,k) (h:A->B)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `field_of_fractions (r:A ring,k:B ring) h` THEN
    SIMP_TAC[field_of_fractions];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `m:A->bool`; `c:real`;
                 `f:B->real`] DVR_ABSOLUTE_VALUE_UNIT_BALL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ball") (K ALL_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN
   `!a:A n. a IN ring_carrier r
            ==> (a IN ideal_pow r m n <=> f((h:A->B) a) <= c zpow --(&n))`
  (LABEL_TAC "pow") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `m:A->bool`; `c:real`;
                   `f:B->real`; `a:A`; `n:num`]
      DVR_ABSOLUTE_VALUE_IDEAL_POW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  REMOVE_THEN "fdef" (K ALL_TAC) THEN
  SUBGOAL_THEN `&0 < c /\ !j. &0 < c zpow --(&j)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_ZPOW_LT; REAL_ARITH `&1 < c ==> &0 < c:real`];
    ALL_TAC] THEN
  REWRITE_TAC[mcomplete] THEN X_GEN_TAC `x:num->B` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[cauchy_in]) THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_METRIC_FIELD] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN `j:num` o SPEC `(c:real) zpow --(&j)` o
    check (fun th -> is_forall(concl th) &&
                     fst(dest_var(fst(dest_forall(concl th)))) = "e")) THEN
  ASM_REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num->num`) THEN
  MP_TAC(ISPECL [`(N:num->num) 0`;
                 `\a j. MAX (a + 1) ((N:num->num)(SUC j))`] num_RECURSION) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num->num` (LABEL_TAC "srec")) THEN
  SUBGOAL_THEN `(!j. (N:num->num) j <= s j) /\ (!j. s j < s(SUC j))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[LE_REFL] THEN
    REWRITE_TAC[MAX] THEN ARITH_TAC;
    REMOVE_THEN "srec" (K ALL_TAC)] THEN
  SUBGOAL_THEN `!i j. i < j ==> (s:num->num) i < s j` ASSUME_TAC THENL
   [MATCH_MP_TAC TRANSITIVE_STEPWISE_LT THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. f(ring_sub k ((x:num->B)(s(SUC j))) (x(s j))) < c zpow --(&j)`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `(s:num->num) j` THEN ASM_SIMP_TAC[LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:B. y IN ring_carrier k ==> &0 <= (f:B->real) y`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [absolute_value]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. (c:real) zpow --(&j) <= &1` ASSUME_TAC THENL
   [GEN_TAC THEN SUBST1_TAC(SYM(SPEC `c:real` REAL_ZPOW_0)) THEN
    MATCH_MP_TAC REAL_ZPOW_MONO THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; INT_ARITH `--(&j:int) <= &0`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. (f:B->real)(ring_sub k ((x:num->B)(s j)) (x(s 0))) <= &1`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [ASM_SIMP_TAC[RING_SUB_REFL] THEN
      FIRST_ASSUM(MP_TAC o SPEC `ring_0 k:B` o CONJUNCT1 o
        GEN_REWRITE_RULE I [absolute_value]) THEN
      SIMP_TAC[RING_0] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `max ((f:B->real)(ring_sub k ((x:num->B)(s(SUC j))) (x(s j))))
          (f(ring_sub k (x(s j)) (x(s 0))))` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `ring_sub k ((x:num->B)(s(SUC j))) (x(s 0)) =
        ring_add k (ring_sub k (x(s(SUC j))) (x(s j)))
                   (ring_sub k (x(s j)) (x(s 0)))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `ring_sub k (a:B) c =
          ring_add k (ring_sub k a b) (ring_sub k b c)`) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
      ASM_SIMP_TAC[RING_SUB];
      ASM_REWRITE_TAC[REAL_MAX_LE] THEN
      MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC REAL_LTE_TRANS THEN
      EXISTS_TAC `(c:real) zpow --(&j)` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. ?b. ring_sub k ((x:num->B)(s j)) (x(s 0)) = (h:A->B) b /\
            b IN ring_carrier r`
  MP_TAC THENL
   [X_GEN_TAC `j:num` THEN REWRITE_TAC[GSYM IN_IMAGE] THEN
    USE_THEN "ball" SUBST1_TAC THEN
    ASM_SIMP_TAC[IN_MCBALL; ABSOLUTE_VALUE_METRIC_FIELD; RING_0; RING_SUB;
                 RING_SUB_LZERO; ABSOLUTE_VALUE_NEG];
    REWRITE_TAC[SKOLEM_THM; FORALL_AND_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:num->A`
     (CONJUNCTS_THEN2 (LABEL_TAC "beq") ASSUME_TAC))] THEN
  SUBGOAL_THEN
   `!j. ring_sub r ((b:num->A)(SUC j)) (b j) IN ideal_pow r m j`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN USE_THEN "pow" (fun th ->
      W(MP_TAC o PART_MATCH (lhand o rand) th o snd)) THEN
    ASM_SIMP_TAC[RING_SUB] THEN
    ASM_SIMP_TAC[] THEN
    USE_THEN "beq" (fun th -> REWRITE_TAC[GSYM th]) THEN
    MATCH_MP_TAC REAL_LT_IMP_LE THEN
    SUBGOAL_THEN
     `ring_sub k (ring_sub k ((x:num->B)(s(SUC j))) (x(s 0)))
                 (ring_sub k (x(s j)) (x(s 0))) =
      ring_sub k (x(s(SUC j))) (x(s j))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub k (ring_sub k (a:B) c) (ring_sub k b c) = ring_sub k a b`)
      THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] ADICALLY_COMPLETE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `b:num->A` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_add k ((x:num->B)(s 0)) ((h:A->B) a)` THEN
  MATCH_MP_TAC CAUCHY_IN_CONVERGENT_SUBSEQUENCE THEN
  EXISTS_TAC `s:num->num` THEN ASM_REWRITE_TAC[LIMIT_METRIC] THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_METRIC_FIELD; o_THM; RING_ADD;
               RING_HOMOMORPHISM_IN_CARRIER] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:real`; `inv(e:real)`] REAL_ARCH_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `J:num`) THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `J:num` THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier k` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k ((x:num->B)(s j)) (ring_add k (x(s 0)) ((h:A->B) a)) =
    ring_neg k (ring_sub k (h a) (ring_sub k (x(s j)) (x(s 0))))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_sub k (a:B) (ring_add k c d) =
      ring_neg k (ring_sub k d (ring_sub k a c))`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_NEG; RING_SUB] THEN
  USE_THEN "beq" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `(f:B->real)(ring_sub k ((h:A->B) a) (h((b:num->A) j))) =
    f(h(ring_sub r a (b j)))`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `(c:real) zpow --(&j)` THEN
  CONJ_TAC THENL
   [USE_THEN "pow" (fun th ->
      W(MP_TAC o PART_MATCH (rand o rand)
        (SPEC `ring_sub r a ((b:num->A) j)` th) o snd)) THEN
    ASM_SIMP_TAC[RING_SUB];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `(c:real) zpow --(&J)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_ZPOW_MONO THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; INT_LE_NEG2; INT_OF_NUM_LE];
    REWRITE_TAC[REAL_ZPOW_NEG; REAL_ZPOW_NUM] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_INV] THEN
    MATCH_MP_TAC REAL_LT_INV2 THEN ASM_SIMP_TAC[REAL_LT_INV_EQ]]);;

let DVR_ABSOLUTE_VALUE_COMPACT_UNIT_BALL = prove
 (`!r k (h:A->B) m c f.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        FINITE(ring_carrier(quotient_ring r m)) /\
        field_of_fractions (r,k) h /\ &1 < c /\
        (!x. f x = if x = ring_0 k then &0
                   else c zpow --(dedekind_valuation (r,k) h m x))
        ==> compact_in (mtopology(absolute_value_metric k f))
                       (IMAGE h (ring_carrier r))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "fdef"))))))) THEN
  SUBGOAL_THEN `field(k:B ring) /\ ring_monomorphism(r,k) (h:A->B)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `field_of_fractions (r:A ring,k:B ring) h` THEN
    SIMP_TAC[field_of_fractions];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  SUBGOAL_THEN `!z. z IN ring_carrier r ==> (h:A->B) z IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `m:A->bool`; `c:real`;
                 `f:B->real`] DVR_ABSOLUTE_VALUE_MCOMPLETE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `m:A->bool`; `c:real`;
                 `f:B->real`] DVR_ABSOLUTE_VALUE_UNIT_BALL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ball") STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN
   `!a:A n. a IN ring_carrier r
            ==> (a IN ideal_pow r m n <=> f((h:A->B) a) <= c zpow --(&n))`
  (LABEL_TAC "pow") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `m:A->bool`; `c:real`;
                   `f:B->real`; `a:A`; `n:num`]
      DVR_ABSOLUTE_VALUE_IDEAL_POW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  REMOVE_THEN "fdef" (K ALL_TAC) THEN
  USE_THEN "ball" SUBST1_TAC THEN
  MP_TAC(ISPECL [`absolute_value_metric k (f:B->real)`;
                 `mcball (absolute_value_metric k (f:B->real)) (ring_0 k,&1)`]
    TOTALLY_BOUNDED_IN_EQ_COMPACT_CLOSURE_OF) THEN
  ASM_REWRITE_TAC[MCBALL_SUBSET_MSPACE] THEN
  REWRITE_TAC[REWRITE_RULE[GSYM CLOSURE_OF_EQ] (SPEC_ALL CLOSED_IN_MCBALL)] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REMOVE_THEN "ball" (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[totally_bounded_in] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:real`; `inv(e:real)`] REAL_ARCH_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `J:num`) THEN
  EXISTS_TAC
   `IMAGE (\C. (h:A->B)(@b. b IN C))
          (ring_carrier(quotient_ring r (ideal_pow r m J)))` THEN
  SUBGOAL_THEN `ring_ideal r (ideal_pow r m J:A->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!C. C IN ring_carrier(quotient_ring r (ideal_pow r m J))
        ==> (@b. b IN C) IN C /\ (@b:A. b IN C) IN ring_carrier r`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC(MESON[]
     `(?b. b IN s) /\ (!b. b IN s ==> b IN t)
      ==> (@b:A. b IN s) IN s /\ (@b. b IN s) IN t`) THEN
    CONJ_TAC THENL
     [EXISTS_TAC `a:A` THEN MATCH_MP_TAC IN_RING_COSET_SELF THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM SUBSET] THEN MATCH_MP_TAC RING_COSET THEN
      ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN
    MATCH_MP_TAC FINITE_QUOTIENT_RING_IDEAL_POW THEN
    ASM_SIMP_TAC[DEDEKIND_IMP_NOETHERIAN; DVR_IMP_DEDEKIND];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[FUN_IN_IMAGE];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; UNIONS_GSPEC; IN_ELIM_THM] THEN
  X_GEN_TAC `b:A` THEN DISCH_TAC THEN
  EXISTS_TAC `(h:A->B)(@a. a IN ring_coset r (ideal_pow r m J) b)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_coset r (ideal_pow r m J) (b:A)` THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `a = @a:A. a IN ring_coset r (ideal_pow r m J) b` THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier r /\ ring_sub r a b IN ideal_pow r m J`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `ring_coset r (ideal_pow r m J) (b:A)` o
      check (is_forall o concl)) THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
    ASM_SMT_TAC[IN_RING_COSET; RING_COSET_EQ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IN_MBALL; ABSOLUTE_VALUE_METRIC_FIELD] THEN
  SUBGOAL_THEN
   `(f:B->real)(ring_sub k ((h:A->B) a) (h b)) = f(h(ring_sub r a b))`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `(c:real) zpow --(&J)` THEN
  CONJ_TAC THENL
   [USE_THEN "pow" (fun th ->
      W(MP_TAC o PART_MATCH (rand o rand)
        (SPEC `ring_sub r a (b:A)` th) o snd)) THEN
    ASM_SIMP_TAC[RING_SUB];
    REWRITE_TAC[REAL_ZPOW_NEG; REAL_ZPOW_NUM] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_INV] THEN
    MATCH_MP_TAC REAL_LT_INV2 THEN ASM_SIMP_TAC[REAL_LT_INV_EQ]]);;

let DVR_ABSOLUTE_VALUE_LOCALLY_COMPACT = prove
 (`!r k (h:A->B) m c f.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        FINITE(ring_carrier(quotient_ring r m)) /\
        field_of_fractions (r,k) h /\ &1 < c /\
        (!x. f x = if x = ring_0 k then &0
                   else c zpow --(dedekind_valuation (r,k) h m x))
        ==> locally_compact_space (mtopology(absolute_value_metric k f))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(MATCH_MP DVR_ABSOLUTE_VALUE_COMPACT_UNIT_BALL th) THEN
    MP_TAC th) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "fdef"))))))) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `m:A->bool`; `c:real`;
                 `f:B->real`] DVR_ABSOLUTE_VALUE_UNIT_BALL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REMOVE_THEN "fdef" (K ALL_TAC) THEN
  SUBGOAL_THEN `field(k:B ring)` ASSUME_TAC THENL
   [UNDISCH_TAC `field_of_fractions (r:A ring,k:B ring) h` THEN
    SIMP_TAC[field_of_fractions];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  REWRITE_TAC[locally_compact_space; TOPSPACE_MTOPOLOGY] THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_METRIC_FIELD] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  EXISTS_TAC `mcball (absolute_value_metric k f) (y:B,&1)` THEN
  EXISTS_TAC `mcball (absolute_value_metric k f) (y:B,&1)` THEN
  ASM_SIMP_TAC[OPEN_IN_NONARCHIMEDEAN_MCBALL_FIELD; REAL_LT_01; SUBSET_REFL;
               CENTRE_IN_MCBALL; ABSOLUTE_VALUE_METRIC_FIELD; REAL_POS] THEN
  SUBGOAL_THEN
   `mcball (absolute_value_metric k f) (y:B,&1) =
    IMAGE (\z. ring_add k y z)
          (mcball (absolute_value_metric k (f:B->real)) (ring_0 k,&1))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `z:B` THEN
    REWRITE_TAC[IN_IMAGE; IN_MCBALL] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_METRIC_FIELD; RING_0] THEN EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC `ring_sub k z (y:B)` THEN
      ASM_SIMP_TAC[RING_SUB; RING_SUB_LZERO; ABSOLUTE_VALUE_NEG] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(RING_RULE `z:B = ring_add k y (ring_sub k z y)`) THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`k:B ring`; `f:B->real`; `ring_sub k (y:B) z`]
          ABSOLUTE_VALUE_NEG) THEN
        ASM_SIMP_TAC[RING_SUB; RING_NEG_SUB]];
      DISCH_THEN(X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[RING_ADD] THEN
      SUBGOAL_THEN `ring_sub k y (ring_add k y w):B = ring_neg k w`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `ring_sub k y (ring_add k y w):B = ring_neg k w`) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      UNDISCH_TAC `(f:B->real)(ring_sub k (ring_0 k) (w:B)) <= &1` THEN
      ASM_SIMP_TAC[RING_SUB_LZERO]];
    ALL_TAC] THEN
  MATCH_MP_TAC IMAGE_COMPACT_IN THEN
  EXISTS_TAC `mtopology(absolute_value_metric k (f:B->real))` THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[METRIC_CONTINUOUS_MAP] THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_METRIC_FIELD; RING_ADD] THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `e:real`] THEN STRIP_TAC THEN
  EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:B` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub k (ring_add k y a) (ring_add k y z):B = ring_sub k a z`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_sub k (ring_add k y a) (ring_add k y z):B = ring_sub k a z`) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

let DVR_ABSOLUTE_VALUE_UNITS = prove
 (`!r k (h:A->B) m c f.
        DVR r /\ maximal_ideal r m /\ field_of_fractions (r,k) h /\
        &1 < c /\
        (!x. f x = if x = ring_0 k then &0
                   else c zpow --(dedekind_valuation (r,k) h m x))
        ==> IMAGE h {u | ring_unit r u} =
            {x | x IN ring_carrier k /\ f x = &1} /\
            open_in (mtopology(absolute_value_metric k f))
                    (IMAGE h {u | ring_unit r u}) /\
            closed_in (mtopology(absolute_value_metric k f))
                      (IMAGE h {u | ring_unit r u}) /\
            (adically_complete r m /\ FINITE(ring_carrier(quotient_ring r m))
             ==> compact_in (mtopology(absolute_value_metric k f))
                            (IMAGE h {u | ring_unit r u}))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "fdef"))))) THEN
  SUBGOAL_THEN `field(k:B ring)` ASSUME_TAC THENL
   [UNDISCH_TAC `field_of_fractions (r:A ring,k:B ring) h` THEN
    SIMP_TAC[field_of_fractions];
    ALL_TAC] THEN
  SUBGOAL_THEN `nonarchimedean_absolute_value k (f:B->real)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `m:A->bool`; `c:real`;
                   `f:B->real`] DVR_ABSOLUTE_VALUE_UNIT_BALL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n:int. (c:real) zpow n = &1 <=> n = &0` ASSUME_TAC THENL
   [GEN_TAC THEN EQ_TAC THEN SIMP_TAC[REAL_ZPOW_0] THEN DISCH_TAC THEN
    MATCH_MP_TAC(INT_ARITH `~(n < &0) /\ ~(&0 < n) ==> n:int = &0`) THEN
    CONJ_TAC THEN DISCH_TAC THENL
     [MP_TAC(SPECL [`c:real`; `n:int`; `&0:int`] REAL_ZPOW_MONO_LT);
      MP_TAC(SPECL [`c:real`; `&0:int`; `n:int`] REAL_ZPOW_MONO_LT)] THEN
    ASM_REWRITE_TAC[REAL_ZPOW_0] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (h:A->B) {u | ring_unit r u} =
    {x | x IN ring_carrier k /\ (f:B->real) x = &1}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `m:A->bool`]
      DVR_DEDEKIND_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN
    REMOVE_THEN "fdef" (fun th -> REWRITE_TAC[th]) THEN
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ; INT_NEG_EQ_0];
    ALL_TAC] THEN
  SUBST1_TAC(ASSUME
   `IMAGE (h:A->B) {u | ring_unit r u} =
    {x | x IN ring_carrier k /\ (f:B->real) x = &1}`) THEN
  MP_TAC(ISPECL [`k:B ring`; `f:B->real`]
    CLOPEN_IN_NONARCHIMEDEAN_UNIT_SPHERE_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th] THEN ASSUME_TAC(CONJUNCT2 th)) THEN
  STRIP_TAC THEN MATCH_MP_TAC CLOSED_COMPACT_IN THEN
  EXISTS_TAC `IMAGE (h:A->B) (ring_carrier r)` THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `m:A->bool`; `c:real`;
                   `f:B->real`] DVR_ABSOLUTE_VALUE_COMPACT_UNIT_BALL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    REWRITE_TAC[SYM(ASSUME
     `IMAGE (h:A->B) {u | ring_unit r u} =
      {x | x IN ring_carrier k /\ (f:B->real) x = &1}`)] THEN
    MATCH_MP_TAC IMAGE_SUBSET THEN
    SIMP_TAC[SUBSET; IN_ELIM_THM; RING_UNIT_IN_CARRIER];
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The completed fields. For a Dedekind domain r and a nonzero prime P, O_P  *)
(* = adic_completion_ring r P is an adically complete DVR                    *)
(* (DEDEKIND_ADIC_COMPLETION of FLT/localfield.ml), so section 2 applies to  *)
(* K_P = fraction_ring O_P with any c > 1: f = c zpow --v is a               *)
(* nonarchimedean absolute value, K_P is Hausdorff and complete, the image   *)
(* of O_P is the closed unit ball, open and closed, and when r/P is finite   *)
(* it is compact and K_P is locally compact                                  *)
(* (DEDEKIND_ADIC_COMPLETION_FIELD_TOPOLOGY). The image of the units of O_P  *)
(* is the unit sphere, open and closed, and compact when r/P is finite       *)
(* (DEDEKIND_ADIC_COMPLETION_UNITS_TOPOLOGY). The image of r is dense in     *)
(* that of O_P (DEDEKIND_ADIC_COMPLETION_RING_DENSE_TOPOLOGY), and the image *)
(* of the field of fractions k of r is dense in K_P                          *)
(* (DEDEKIND_ADIC_COMPLETION_FIELD_DENSE_TOPOLOGY). Both come from the       *)
(* algebraic approximations of FLT/localfield.ml: each element of O_P is     *)
(* the image of some a IN r plus an element of m^n                           *)
(* (DEDEKIND_ADIC_COMPLETION_APPROX), and similarly for K_P and k            *)
(* (DEDEKIND_ADIC_COMPLETION_FIELD_DENSE).                                   *)
(* ------------------------------------------------------------------------- *)

let DEDEKIND_ADIC_COMPLETION_FIELD_TOPOLOGY = prove
 (`!(r:A ring) P kp jp mp c f.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        kp = fraction_ring(adic_completion_ring r P) /\
        jp = ring_fractionate (adic_completion_ring r P)
               {a | ring_regular (adic_completion_ring r P) a} /\
        mp = ideal_generated (adic_completion_ring r P)
               (IMAGE (adic_completion_ring_map r P) P) /\
        &1 < c /\
        (!x. f x = if x = ring_0 kp then &0
                   else c zpow --(dedekind_valuation
                                   (adic_completion_ring r P,kp) jp mp x))
        ==> nonarchimedean_absolute_value kp f /\
            hausdorff_space (mtopology(absolute_value_metric kp f)) /\
            mcomplete (absolute_value_metric kp f) /\
            IMAGE jp (ring_carrier(adic_completion_ring r P)) =
            mcball (absolute_value_metric kp f) (ring_0 kp,&1) /\
            open_in (mtopology(absolute_value_metric kp f))
                    (IMAGE jp (ring_carrier(adic_completion_ring r P))) /\
            closed_in (mtopology(absolute_value_metric kp f))
                      (IMAGE jp (ring_carrier(adic_completion_ring r P))) /\
            (FINITE(ring_carrier(quotient_ring r P))
             ==> compact_in (mtopology(absolute_value_metric kp f))
                   (IMAGE jp (ring_carrier(adic_completion_ring r P))) /\
                 locally_compact_space
                   (mtopology(absolute_value_metric kp f)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  SUBGOAL_THEN
   `field_of_fractions
     (adic_completion_ring r P,fraction_ring(adic_completion_ring r P))
     (ring_fractionate (adic_completion_ring r P)
       {a | ring_regular (adic_completion_ring r (P:A->bool)) a})`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_OF_FRACTIONS_FRACTION_RING; DVR_IMP_DEDEKIND;
                 DEDEKIND_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`adic_completion_ring r (P:A->bool)`;
    `fraction_ring(adic_completion_ring r (P:A->bool))`;
    `ring_fractionate (adic_completion_ring r P)
       {a | ring_regular (adic_completion_ring r (P:A->bool)) a}`;
    `ideal_generated (adic_completion_ring r P)
       (IMAGE (adic_completion_ring_map r P) (P:A->bool))`;
    `c:real`;
    `f:((num->A->bool)#(num->A->bool)->bool)->real`]
   DVR_ABSOLUTE_VALUE_UNIT_BALL) THEN
  MP_TAC(ISPECL
   [`adic_completion_ring r (P:A->bool)`;
    `fraction_ring(adic_completion_ring r (P:A->bool))`;
    `ring_fractionate (adic_completion_ring r P)
       {a | ring_regular (adic_completion_ring r (P:A->bool)) a}`;
    `ideal_generated (adic_completion_ring r P)
       (IMAGE (adic_completion_ring_map r P) (P:A->bool))`;
    `c:real`;
    `f:((num->A->bool)#(num->A->bool)->bool)->real`]
   DVR_ABSOLUTE_VALUE_MCOMPLETE) THEN
  MP_TAC(ISPECL
   [`adic_completion_ring r (P:A->bool)`;
    `fraction_ring(adic_completion_ring r (P:A->bool))`;
    `ring_fractionate (adic_completion_ring r P)
       {a | ring_regular (adic_completion_ring r (P:A->bool)) a}`;
    `ideal_generated (adic_completion_ring r P)
       (IMAGE (adic_completion_ring_map r P) (P:A->bool))`;
    `c:real`;
    `f:((num->A->bool)#(num->A->bool)->bool)->real`]
   DVR_ABSOLUTE_VALUE_COMPACT_UNIT_BALL) THEN
  MP_TAC(ISPECL
   [`adic_completion_ring r (P:A->bool)`;
    `fraction_ring(adic_completion_ring r (P:A->bool))`;
    `ring_fractionate (adic_completion_ring r P)
       {a | ring_regular (adic_completion_ring r (P:A->bool)) a}`;
    `ideal_generated (adic_completion_ring r P)
       (IMAGE (adic_completion_ring_map r P) (P:A->bool))`;
    `c:real`;
    `f:((num->A->bool)#(num->A->bool)->bool)->real`]
   DVR_ABSOLUTE_VALUE_LOCALLY_COMPACT) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(quotient_ring r (P:A->bool))) <=>
    FINITE(ring_carrier(quotient_ring (adic_completion_ring r P)
            (ideal_generated (adic_completion_ring r P)
              (IMAGE (adic_completion_ring_map r P) P))))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC ISOMORPHIC_RING_FINITENESS THEN
    ASM_REWRITE_TAC[];
    SIMP_TAC[HAUSDORFF_SPACE_MTOPOLOGY]]);;

let DEDEKIND_ADIC_COMPLETION_UNITS_TOPOLOGY = prove
 (`!(r:A ring) P kp jp mp c f.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        kp = fraction_ring(adic_completion_ring r P) /\
        jp = ring_fractionate (adic_completion_ring r P)
               {a | ring_regular (adic_completion_ring r P) a} /\
        mp = ideal_generated (adic_completion_ring r P)
               (IMAGE (adic_completion_ring_map r P) P) /\
        &1 < c /\
        (!x. f x = if x = ring_0 kp then &0
                   else c zpow --(dedekind_valuation
                                   (adic_completion_ring r P,kp) jp mp x))
        ==> IMAGE jp {u | ring_unit (adic_completion_ring r P) u} =
            {x | x IN ring_carrier kp /\ f x = &1} /\
            open_in (mtopology(absolute_value_metric kp f))
                    (IMAGE jp {u | ring_unit (adic_completion_ring r P) u}) /\
            closed_in (mtopology(absolute_value_metric kp f))
                      (IMAGE jp {u | ring_unit (adic_completion_ring r P) u}) /\
            (FINITE(ring_carrier(quotient_ring r P))
             ==> compact_in (mtopology(absolute_value_metric kp f))
                   (IMAGE jp {u | ring_unit (adic_completion_ring r P) u}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  SUBGOAL_THEN
   `field_of_fractions
     (adic_completion_ring r P,fraction_ring(adic_completion_ring r P))
     (ring_fractionate (adic_completion_ring r P)
       {a | ring_regular (adic_completion_ring r (P:A->bool)) a})`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_OF_FRACTIONS_FRACTION_RING; DVR_IMP_DEDEKIND;
                 DEDEKIND_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`adic_completion_ring r (P:A->bool)`;
    `fraction_ring(adic_completion_ring r (P:A->bool))`;
    `ring_fractionate (adic_completion_ring r P)
       {a | ring_regular (adic_completion_ring r (P:A->bool)) a}`;
    `ideal_generated (adic_completion_ring r P)
       (IMAGE (adic_completion_ring_map r P) (P:A->bool))`;
    `c:real`;
    `f:((num->A->bool)#(num->A->bool)->bool)->real`]
   DVR_ABSOLUTE_VALUE_UNITS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(quotient_ring r (P:A->bool))) <=>
    FINITE(ring_carrier(quotient_ring (adic_completion_ring r P)
            (ideal_generated (adic_completion_ring r P)
              (IMAGE (adic_completion_ring_map r P) P))))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC ISOMORPHIC_RING_FINITENESS THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[]]);;

let DEDEKIND_ADIC_COMPLETION_FIELD_DENSE_TOPOLOGY = prove
 (`!r k (h:A->B) P kp jp mp c f.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        field_of_fractions (r,k) h /\
        kp = fraction_ring(adic_completion_ring r P) /\
        jp = ring_fractionate (adic_completion_ring r P)
               {a | ring_regular (adic_completion_ring r P) a} /\
        mp = ideal_generated (adic_completion_ring r P)
               (IMAGE (adic_completion_ring_map r P) P) /\
        &1 < c /\
        (!x. f x = if x = ring_0 kp then &0
                   else c zpow --(dedekind_valuation
                                   (adic_completion_ring r P,kp) jp mp x))
        ==> mtopology(absolute_value_metric kp f) closure_of
            IMAGE (fraction_field_map (r,k) h kp
                    (jp o adic_completion_ring_map r P))
                  (ring_carrier k) =
            ring_carrier kp`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (LABEL_TAC "fdef"))))))))) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`;
    `fraction_ring(adic_completion_ring r (P:A->bool))`;
    `ring_fractionate (adic_completion_ring r P)
       {a | ring_regular (adic_completion_ring r (P:A->bool)) a}`;
    `ideal_generated (adic_completion_ring r P)
       (IMAGE (adic_completion_ring_map r P) (P:A->bool))`;
    `c:real`; `f:((num->A->bool)#(num->A->bool)->bool)->real`]
    DEDEKIND_ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field_of_fractions
     (adic_completion_ring r P,
      fraction_ring(adic_completion_ring r (P:A->bool)))
     (ring_fractionate (adic_completion_ring r P)
       {a | ring_regular (adic_completion_ring r (P:A->bool)) a})`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_OF_FRACTIONS_FRACTION_RING; DVR_IMP_DEDEKIND;
                 DEDEKIND_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(fraction_ring(adic_completion_ring r (P:A->bool)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FRACTION_FIELD; DVR_IMP_DEDEKIND;
                 DEDEKIND_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  REWRITE_TAC[METRIC_CLOSURE_OF; EXTENSION; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_METRIC_FIELD] THEN
  X_GEN_TAC `z:(num->A->bool)#(num->A->bool)->bool` THEN
  EQ_TAC THENL [SIMP_TAC[]; DISCH_TAC THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:real`; `inv(e:real)`] REAL_ARCH_POW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `n:num`)] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `P:A->bool`;
                 `z:(num->A->bool)#(num->A->bool)->bool`; `n:num`]
    DEDEKIND_ADIC_COMPLETION_FIELD_DENSE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `t:num->A->bool`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(t:num->A->bool) IN ring_carrier(adic_completion_ring r P)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE `!s t. s SUBSET t /\ (x:B) IN s ==> x IN t`) THEN
    EXISTS_TAC
     `ideal_pow (adic_completion_ring r P)
       (ideal_generated (adic_completion_ring r P)
         (IMAGE (adic_completion_ring_map r P) (P:A->bool))) n` THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW;
                 MAXIMAL_IMP_RING_IDEAL];
    ALL_TAC] THEN
  EXISTS_TAC
   `fraction_field_map (r,k) h
     (fraction_ring(adic_completion_ring r (P:A->bool)))
     (ring_fractionate (adic_completion_ring r P)
       {a | ring_regular (adic_completion_ring r (P:A->bool)) a} o
      adic_completion_ring_map r P) (y:B)` THEN
  CONJ_TAC THENL [REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `u = fraction_field_map (r,k) h
         (fraction_ring(adic_completion_ring r (P:A->bool)))
         (ring_fractionate (adic_completion_ring r P)
           {a | ring_regular (adic_completion_ring r (P:A->bool)) a} o
          adic_completion_ring_map r P) (y:B)` THEN
  ABBREV_TAC
   `w = ring_fractionate (adic_completion_ring r P)
         {a | ring_regular (adic_completion_ring r (P:A->bool)) a}
         (t:num->A->bool)` THEN
  SUBGOAL_THEN
   `u IN ring_carrier(fraction_ring(adic_completion_ring r (P:A->bool))) /\
    w IN ring_carrier(fraction_ring(adic_completion_ring r P))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["u"; "w"] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `P:A->bool`]
        DEDEKIND_ADIC_COMPLETION_FIELD) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
        CONJUNCT1 o CONJUNCT2) THEN
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
        RING_HOMOMORPHISM_IN_CARRIER)) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[fraction_ring] THEN
      MATCH_MP_TAC RING_FRACTIONATE_IN_CARRIER THEN
      ASM_SIMP_TAC[RING_MULTSYS_REGULAR]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:((num->A->bool)#(num->A->bool)->bool)->real) w <=
                (c:real) zpow --(&n)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`adic_completion_ring r (P:A->bool)`;
      `fraction_ring(adic_completion_ring r (P:A->bool))`;
      `ring_fractionate (adic_completion_ring r P)
         {a | ring_regular (adic_completion_ring r (P:A->bool)) a}`;
      `ideal_generated (adic_completion_ring r P)
         (IMAGE (adic_completion_ring_map r P) (P:A->bool))`;
      `c:real`; `f:((num->A->bool)#(num->A->bool)->bool)->real`;
      `t:num->A->bool`; `n:num`] DVR_ABSOLUTE_VALUE_IDEAL_POW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "w" THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "fdef" (K ALL_TAC) THEN
  ASM_SIMP_TAC[IN_MBALL; ABSOLUTE_VALUE_METRIC_FIELD] THEN
  SUBGOAL_THEN
   `ring_sub (fraction_ring(adic_completion_ring r (P:A->bool)))
             (ring_add (fraction_ring(adic_completion_ring r P)) u w) u = w`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE `ring_sub k (ring_add k a b) a = b:C`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ADD] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `(c:real) zpow --(&n)` THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_ZPOW_NEG; REAL_ZPOW_NUM] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_INV] THEN
  MATCH_MP_TAC REAL_LT_INV2 THEN ASM_SIMP_TAC[REAL_LT_INV_EQ]);;
