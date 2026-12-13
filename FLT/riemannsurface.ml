(* ========================================================================= *)
(* Complex charted spaces and complex manifolds with charts indexed by       *)
(* points:                                                                   *)
(* partial homeomorphisms, chart transitions, meromorphic functions and      *)
(* their orders read in the charts, Liouville's theorem, the constancy of    *)
(* functions without poles on a compact connected complex manifold, the      *)
(* linear dependence of more than deg D + 1 functions with poles bounded by  *)
(* D, paths, and the sheets of a covering map. There are 14 API theorems;    *)
(* the other 17 theorems are their helpers.                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 11 of the 30 theorems of this file are kept.  *)

needs "FLT/complexorders.ml";;

(* ========================================================================= *)
(* Definitions.                                                              *)
(* ========================================================================= *)

(* A partial homeomorphism: source s, map f, inverse fi, target the image of *)
(* s *)
let partial_homeomorphism = new_definition
 `partial_homeomorphism (tp:A topology,tp':B topology)
                        (s:A->bool,f:A->B,fi:B->A) <=>
        open_in tp s /\ open_in tp' (IMAGE f s) /\
        homeomorphic_maps (subtopology tp s,subtopology tp' (IMAGE f s))
                          (f,fi)`;;

(* A complex charted space (atlas = the charts at the points)               *)
let complex_charted_space = new_definition
 `complex_charted_space
    (tp:A topology,src:A->A->bool,cmap:A->A->complex,cinv:A->complex->A) <=>
        !v. v IN topspace tp
            ==> v IN src v /\
                partial_homeomorphism (tp,euclidean) (src v,cmap v,cinv v)`;;

(* A complex manifold: a complex charted space with analytic transitions    *)
let complex_manifold = new_definition
 `complex_manifold
    (tp:A topology,src:A->A->bool,cmap:A->A->complex,cinv:A->complex->A) <=>
        complex_charted_space (tp,src,cmap,cinv) /\
        !v w. v IN topspace tp /\ w IN topspace tp
              ==> (cmap w o cinv v) holomorphic_on
                  IMAGE (cmap v) (src v INTER src w)`;;

(* ========================================================================= *)
(* Partial homeomorphisms.                                                   *)
(* ========================================================================= *)

let PARTIAL_HOMEOMORPHISM_IMP = prove
 (`!(tp:A topology) (tp':B topology) s f fi.
        partial_homeomorphism (tp,tp') (s,f,fi)
        ==> s SUBSET topspace tp /\ IMAGE f s SUBSET topspace tp' /\
            (!x. x IN s ==> f x IN IMAGE f s /\ fi(f x) = x) /\
            (!y. y IN IMAGE f s ==> fi y IN s /\ f(fi y) = y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[partial_homeomorphism; homeomorphic_maps] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP OPEN_IN_SUBSET)
   (CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP OPEN_IN_SUBSET)
    (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE)
       MP_TAC)))) THEN
  REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN ASM SET_TAC[]);;

let PARTIAL_HOMEOMORPHISM_SYM = prove
 (`!(tp:A topology) (tp':B topology) s f fi.
        partial_homeomorphism (tp,tp') (s,f,fi)
        ==> partial_homeomorphism (tp',tp) (IMAGE f s,fi,f) /\
            IMAGE fi (IMAGE f s) = s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PARTIAL_HOMEOMORPHISM_IMP) THEN
  SUBGOAL_THEN `IMAGE (fi:B->A) (IMAGE f s) = s` ASSUME_TAC THENL
   [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[partial_homeomorphism]) THEN
  ASM_REWRITE_TAC[partial_homeomorphism] THEN
  ONCE_REWRITE_TAC[HOMEOMORPHIC_MAPS_SYM] THEN ASM_REWRITE_TAC[]);;

let PARTIAL_HOMEOMORPHISM_OPEN_IMAGE = prove
 (`!(tp:A topology) (tp':B topology) s f fi u.
        partial_homeomorphism (tp,tp') (s,f,fi) /\ open_in tp u /\
        u SUBSET s
        ==> open_in tp' (IMAGE f u)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[partial_homeomorphism] THEN STRIP_TAC THEN
  MATCH_MP_TAC OPEN_IN_TRANS_FULL THEN EXISTS_TAC `IMAGE (f:A->B) s` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A->B`; `subtopology tp (s:A->bool)`;
                 `subtopology tp' (IMAGE (f:A->B) s)`; `u:A->bool`]
    HOMEOMORPHIC_MAP_OPENNESS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC HOMEOMORPHIC_MAPS_IMP_MAP THEN
      EXISTS_TAC `fi:B->A` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN
      MP_TAC(ISPECL [`tp:A topology`; `u:A->bool`] OPEN_IN_SUBSET) THEN
      ASM SET_TAC[]];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
    EXISTS_TAC `u:A->bool` THEN ASM SET_TAC[]]);;

(* ========================================================================= *)
(* Charts of a complex charted space; transitions of a complex manifold.     *)
(* ========================================================================= *)

let COMPLEX_CHARTED_SPACE_CHART = prove
 (`!(tp:A topology) src cmap cinv v.
        complex_charted_space (tp,src,cmap,cinv) /\ v IN topspace tp
        ==> v IN src v /\ open_in tp (src v) /\
            open(IMAGE (cmap v) (src v)) /\
            (!x. x IN src v ==> cinv v (cmap v x) = x) /\
            (!z. z IN IMAGE (cmap v) (src v)
                 ==> cinv v z IN src v /\ cmap v (cinv v z) = z)`,
  REWRITE_TAC[complex_charted_space] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:A`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PARTIAL_HOMEOMORPHISM_IMP) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[partial_homeomorphism; OPEN_IN_EUCLIDEAN]) THEN
  ASM_SIMP_TAC[]);;

let COMPLEX_CHARTED_SPACE_OPEN_IMAGE = prove
 (`!(tp:A topology) src cmap cinv v u.
        complex_charted_space (tp,src,cmap,cinv) /\ v IN topspace tp /\
        open_in tp u /\ u SUBSET src v
        ==> open(IMAGE (cmap v) u)`,
  REWRITE_TAC[complex_charted_space] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM OPEN_IN_EUCLIDEAN] THEN
  MATCH_MP_TAC PARTIAL_HOMEOMORPHISM_OPEN_IMAGE THEN
  MAP_EVERY EXISTS_TAC [`tp:A topology`; `(src:A->A->bool) v`;
                        `(cinv:A->complex->A) v`] THEN
  ASM_SIMP_TAC[]);;

let COMPLEX_CHARTED_SPACE_OPEN_PREIMAGE = prove
 (`!(tp:A topology) src cmap cinv v (s:complex->bool).
        complex_charted_space (tp,src,cmap,cinv) /\ v IN topspace tp /\
        open s
        ==> open_in tp {y | y IN src v /\ cmap v y IN s}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`tp:A topology`; `src:A->A->bool`; `cmap:A->A->complex`;
                 `cinv:A->complex->A`; `v:A`] COMPLEX_CHARTED_SPACE_CHART) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `v:A` (GEN_REWRITE_RULE I [complex_charted_space]
    (ASSUME `complex_charted_space
               (tp:A topology,src:A->A->bool,cmap:A->A->complex,
                cinv:A->complex->A)`))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP PARTIAL_HOMEOMORPHISM_SYM) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `{y | y IN (src:A->A->bool) v /\ (cmap:A->A->complex) v y IN s} =
    IMAGE ((cinv:A->complex->A) v) (IMAGE (cmap v) (src v) INTER s)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_INTER] THEN
    X_GEN_TAC `y:A` THEN EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC `(cmap:A->A->complex) v y` THEN
      ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `z0:complex` MP_TAC) THEN
      DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC MP_TAC) THEN
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `x0:A` STRIP_ASSUME_TAC)
                   MP_TAC) THEN
      ASM_SIMP_TAC[]];
    MATCH_MP_TAC PARTIAL_HOMEOMORPHISM_OPEN_IMAGE THEN
    MAP_EVERY EXISTS_TAC
     [`euclidean:complex topology`;
      `IMAGE ((cmap:A->A->complex) v) (src v)`; `(cmap:A->A->complex) v`] THEN
    ASM_REWRITE_TAC[INTER_SUBSET; OPEN_IN_EUCLIDEAN] THEN
    ASM_SIMP_TAC[OPEN_INTER]]);;

let COMPLEX_MANIFOLD_TRANSITION_ANALYTIC = prove
 (`!(tp:A topology) src cmap cinv v w.
        complex_manifold (tp,src,cmap,cinv) /\
        v IN topspace tp /\ w IN topspace tp
        ==> (cmap w o cinv v) analytic_on IMAGE (cmap v) (src v INTER src w) /\
            !z. z IN IMAGE (cmap v) (src v INTER src w)
                ==> ~(complex_derivative (cmap w o cinv v) z = Cx(&0))`,
  REWRITE_TAC[complex_manifold] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [complex_charted_space]) THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `v:A` th) THEN MP_TAC(SPEC `w:A` th)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `open(IMAGE ((cmap:A->A->complex) v) (src v INTER src w))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM OPEN_IN_EUCLIDEAN] THEN
    MATCH_MP_TAC PARTIAL_HOMEOMORPHISM_OPEN_IMAGE THEN
    MAP_EVERY EXISTS_TAC [`tp:A topology`; `(src:A->A->bool) v`;
                          `(cinv:A->complex->A) v`] THEN
    ASM_REWRITE_TAC[INTER_SUBSET] THEN MATCH_MP_TAC OPEN_IN_INTER THEN
    ASM_SMT_TAC[partial_homeomorphism];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ANALYTIC_ON_OPEN] THEN
  MP_TAC(ISPECL [`(cmap:A->A->complex) w o (cinv:A->complex->A) v`;
                 `IMAGE ((cmap:A->A->complex) v) (src v INTER src w)`]
    HOLOMORPHIC_INJECTIVE_IMP_REGULAR) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(MATCH_MP PARTIAL_HOMEOMORPHISM_IMP (ASSUME
   `partial_homeomorphism (tp,euclidean)
     ((src:A->A->bool) v,(cmap:A->A->complex) v,(cinv:A->complex->A) v)`)) THEN
  MP_TAC(MATCH_MP PARTIAL_HOMEOMORPHISM_IMP (ASSUME
   `partial_homeomorphism (tp,euclidean)
     ((src:A->A->bool) w,(cmap:A->A->complex) w,(cinv:A->complex->A) w)`)) THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE; IN_INTER;
              o_THM] THEN
  X_GEN_TAC `x:A` THEN REPEAT DISCH_TAC THEN X_GEN_TAC `y:A` THEN
  REPEAT DISCH_TAC THEN
  POP_ASSUM(MP_TAC o AP_TERM `(cinv:A->complex->A) w`) THEN
  ASM_SIMP_TAC[]);;

let COMPLEX_MANIFOLD_TRANSITION_AT = prove
 (`!(tp:A topology) src cmap cinv v w x.
        complex_manifold (tp,src,cmap,cinv) /\
        v IN topspace tp /\ w IN topspace tp /\ x IN src v /\ x IN src w
        ==> (cmap w o cinv v) analytic_on {cmap v x} /\
            ~(complex_derivative (cmap w o cinv v) (cmap v x) = Cx(&0)) /\
            (cmap w o cinv v) (cmap v x) = cmap w x /\
            eventually (\z. cinv w ((cmap w o cinv v) z) = cinv v z)
                       (at (cmap v x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`tp:A topology`; `src:A->A->bool`; `cmap:A->A->complex`;
                 `cinv:A->complex->A`; `v:A`; `w:A`]
    COMPLEX_MANIFOLD_TRANSITION_ANALYTIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [complex_manifold]) THEN
  MP_TAC(ISPECL [`tp:A topology`; `src:A->A->bool`; `cmap:A->A->complex`;
                 `cinv:A->complex->A`; `v:A`] COMPLEX_CHARTED_SPACE_CHART) THEN
  MP_TAC(ISPECL [`tp:A topology`; `src:A->A->bool`; `cmap:A->A->complex`;
                 `cinv:A->complex->A`; `w:A`] COMPLEX_CHARTED_SPACE_CHART) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(cmap:A->A->complex) v x IN IMAGE (cmap v) (src v INTER src w)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[IN_INTER]; ALL_TAC] THEN
  SUBGOAL_THEN `open(IMAGE ((cmap:A->A->complex) v) (src v INTER src w))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COMPLEX_CHARTED_SPACE_OPEN_IMAGE THEN
    MAP_EVERY EXISTS_TAC [`tp:A topology`; `src:A->A->bool`;
                          `cinv:A->complex->A`] THEN
    ASM_SIMP_TAC[OPEN_IN_INTER; INTER_SUBSET];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN
    EXISTS_TAC `IMAGE ((cmap:A->A->complex) v) (src v INTER src w)` THEN
    ASM_REWRITE_TAC[SING_SUBSET];
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[o_THM];
    MATCH_MP_TAC EVENTUALLY_AT_OF_BALL THEN
    MP_TAC(GEN_REWRITE_RULE I [OPEN_CONTAINS_BALL] (ASSUME
     `open(IMAGE ((cmap:A->A->complex) v) (src v INTER src w))`)) THEN
    DISCH_THEN(MP_TAC o SPEC `(cmap:A->A->complex) v x`) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `r:real` THEN
    REWRITE_TAC[SUBSET] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IN_IMAGE; IN_INTER; o_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN ASM_SIMP_TAC[]]);;

let COMPLEX_MANIFOLD_POINT_CHART = prove
 (`!(tp:A topology) src cmap cinv v x.
        complex_manifold (tp,src,cmap,cinv) /\
        v IN topspace tp /\ x IN src v
        ==> x IN topspace tp /\ x IN src x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [complex_manifold]) THEN
  MP_TAC(ISPECL [`tp:A topology`; `src:A->A->bool`; `cmap:A->A->complex`;
                 `cinv:A->complex->A`; `v:A`] COMPLEX_CHARTED_SPACE_CHART) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN topspace tp` ASSUME_TAC THENL
   [ASM_MESON_TAC[OPEN_IN_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`tp:A topology`; `src:A->A->bool`; `cmap:A->A->complex`;
                 `cinv:A->complex->A`; `x:A`] COMPLEX_CHARTED_SPACE_CHART) THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* Paths in a topological space.                                             *)
(* ========================================================================= *)

let PATH_IN_AFFINE_REPARAM = prove
 (`!(top:A topology) g (s:real->bool) (a:real) b.
        path_in top g /\
        (!t. t IN s ==> &0 <= a * t + b /\ a * t + b <= &1)
        ==> continuous_map (subtopology euclideanreal s,top)
                           (\t. g(a * t + b))`,
  REWRITE_TAC[path_in] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\t:real. (g:real->A)((a:real) * t + b)) =
                g o (\t. a * t + b)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `subtopology euclideanreal (real_interval[&0,&1])` THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD THEN
    REWRITE_TAC[CONTINUOUS_MAP_REAL_CONST] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_LMUL THEN REWRITE_TAC[CONTINUOUS_MAP_ID];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_EUCLIDEANREAL_SUBTOPOLOGY;
                IN_REAL_INTERVAL] THEN
    ASM_SIMP_TAC[]]);;

let PATH_IN_REVERSE = prove
 (`!(top:A topology) g. path_in top g ==> path_in top (\t:real. g(&1 - t))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[path_in] THEN
  MP_TAC(ISPECL [`top:A topology`; `g:real->A`; `real_interval[&0,&1]`;
                 `-- &1:real`; `&1:real`] PATH_IN_AFFINE_REPARAM) THEN
  REWRITE_TAC[REAL_ARITH `!t:real. -- &1 * t + &1 = &1 - t`;
              IN_REAL_INTERVAL] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;
