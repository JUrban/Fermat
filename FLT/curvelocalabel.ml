(* ========================================================================= *)
(* Local statements on a compact complex curve for the theorem of Abel and   *)
(* Jacobi: chart balls on which the regular differentials have primitives,   *)
(* the comparison of two charts, and the local theorem of Abel, in exact     *)
(* form, for a fibre of simple zeros.                                        *)
(*                                                                           *)
(* Chart balls (CURVE_CHART_GOOD_BALL). Every place v has a chart ball on    *)
(* which the uniformizer of v and the coefficients of the regular            *)
(* differentials b i with respect to it are regular, and on which the b i    *)
(* read in the chart at v have primitives. Two charts                        *)
(* (CURVE_CHART_PRIMITIVE_COMPARE). For a point w of such a ball of v, the   *)
(* differences of the primitives at v, taken along the transition from the   *)
(* chart at w, are the differences of the primitives at w.                   *)
(*                                                                           *)
(* A fibre of simple zeros (CURVE_SIMPLE_FIBRE_LOCAL_ABEL).                  *)
(* Let f be a nonconstant function on the curve and t0 a complex number such *)
(* that all zeros of f - t0 are simple. For t near t0 the zeros of f - t     *)
(* are simple too and there is exactly one of them in a small chart ball     *)
(* around each zero w of f - t0, the point a w t, which depends              *)
(* holomorphically on t. If Phi w i is a primitive, on that ball, of the     *)
(* regular differential b i read in the chart at w, then the sum over the    *)
(* zeros w of Phi w i (a w t) - Phi w i (centre) is 0                        *)
(* (CURVE_SIMPLE_FIBRE_LOCAL_ABEL): its derivative in t is the sum of the    *)
(* values of g i at the zeros of f - t, where b i = g i df, and that sum is  *)
(* 0 by CURVE_FIBRE_VALUES_SUM_ZERO (the trace of a regular differential is  *)
(* regular). This is Abel's theorem along the pencil f = t without periods:  *)
(* an identity of complex numbers, not a congruence modulo the lattice.      *)
(*                                                                           *)
(* The first section holds general lemmas. No new definitions.               *)
(* ========================================================================= *)

let curvelocalabel_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/curveperiods.ml";;
needs "Multivariate/cauchy_lemmas.ml";;

let curvelocalabel_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* The local inverse of a holomorphic function with nonzero derivative, with *)
(* explicit balls.                                                           *)
(* ========================================================================= *)

let HOLOMORPHIC_LOCAL_INVERSE_BALL = prove
 (`!(f:complex->complex) c rho.
        &0 < rho /\ f holomorphic_on ball(c,rho) /\
        ~(complex_derivative f c = Cx(&0))
        ==> ?r e psi.
              &0 < r /\ r <= rho /\ &0 < e /\
              (!z. z IN ball(c,r)
                   ==> ~(complex_derivative f z = Cx(&0))) /\
              (!z z'. z IN ball(c,r) /\ z' IN ball(c,r) /\ f z = f z'
                      ==> z = z') /\
              psi (f c) = c /\
              (!t. t IN ball(f c,e)
                   ==> psi t IN ball(c,r) /\ f(psi t) = t /\
                       (psi has_complex_derivative
                        inv(complex_derivative f (psi t))) (at t)) /\
              (?d. &0 < d /\ d <= r /\
                   !z. z IN ball(c,d) ==> f z IN ball(f c,e))`,
  REPEAT GEN_TAC THEN INTRO_TAC "rho hol der" THEN
  MP_TAC(ISPECL [`f:complex->complex`; `ball(c:complex,rho)`; `c:complex`]
    HAS_COMPLEX_DERIVATIVE_LOCALLY_INJECTIVE) THEN
  ASM_REWRITE_TAC[OPEN_BALL; CENTRE_IN_BALL] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:complex->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inj")))) THEN
  MP_TAC(ISPEC `u INTER ball(c:complex,rho)` OPEN_CONTAINS_BALL) THEN
  ASM_SIMP_TAC[OPEN_INTER; OPEN_BALL] THEN
  DISCH_THEN(MP_TAC o SPEC `c:complex`) THEN
  ASM_REWRITE_TAC[IN_INTER; CENTRE_IN_BALL; SUBSET_INTER] THEN
  DISCH_THEN(X_CHOOSE_THEN `r0:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `r = min r0 rho` THEN
  SUBGOAL_THEN
   `&0 < r /\ r <= rho /\ ball(c:complex,r) SUBSET u /\
    ball(c,r) SUBSET ball(c,rho)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      TRANS_TAC SUBSET_TRANS `ball(c:complex,r0)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC SUBSET_BALL THEN ASM_REAL_ARITH_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      MATCH_MP_TAC SUBSET_BALL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:complex->complex) holomorphic_on ball(c,r) /\
    (!w z. w IN ball(c,r) /\ z IN ball(c,r) /\ f w = f z ==> w = z)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET]; ASM_MESON_TAC[SUBSET]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `ball(c:complex,r)`]
    HOLOMORPHIC_ON_INVERSE) THEN
  ASM_REWRITE_TAC[OPEN_BALL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "op")
   (X_CHOOSE_THEN `psi:complex->complex` (CONJUNCTS_THEN2 (LABEL_TAC "ph")
     (CONJUNCTS_THEN2 (LABEL_TAC "dd") (CONJUNCTS_THEN2 (LABEL_TAC "gf")
       (LABEL_TAC "fg")))))) THEN
  USE_THEN "op" (MP_TAC o SPEC `(f:complex->complex) c` o
    GEN_REWRITE_RULE I [OPEN_CONTAINS_BALL]) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[CENTRE_IN_BALL];
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC)] THEN
  MAP_EVERY EXISTS_TAC [`r:real`; `e:real`; `psi:complex->complex`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_INJECTIVE_IMP_REGULAR THEN
    ASM_REWRITE_TAC[OPEN_BALL];
    USE_THEN "gf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[CENTRE_IN_BALL];
    X_GEN_TAC `t:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t:complex) IN IMAGE (f:complex->complex) (ball(c,r))`
    MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:complex` (CONJUNCTS_THEN2 SUBST_ALL_TAC
      ASSUME_TAC)) THEN
    USE_THEN "gf" (fun th -> ASM_SIMP_TAC[th]) THEN
    SUBGOAL_THEN
     `inv(complex_derivative (f:complex->complex) z) =
      complex_derivative psi (f z)`
    SUBST1_TAC THENL
     [USE_THEN "dd" (MP_TAC o SPEC `z:complex`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
    USE_THEN "ph" (MP_TAC o SPEC `(f:complex->complex) z` o
      GEN_REWRITE_RULE I
       [MATCH_MP HOLOMORPHIC_ON_OPEN (ASSUME
         `open (IMAGE (f:complex->complex) (ball(c,r)))`)]) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[complex_differentiable]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:complex->complex) continuous at c` MP_TAC THENL
   [MP_TAC(ISPECL [`f:complex->complex`; `ball(c:complex,r)`]
      CONTINUOUS_ON_EQ_CONTINUOUS_AT) THEN
    ASM_SIMP_TAC[OPEN_BALL; HOLOMORPHIC_ON_IMP_CONTINUOUS_ON] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[CENTRE_IN_BALL];
    ALL_TAC] THEN
  REWRITE_TAC[continuous_at] THEN
  DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d0:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min d0 r` THEN
  ASM_REWRITE_TAC[REAL_LT_MIN; REAL_MIN_LE; REAL_LE_REFL; IN_BALL] THEN
  X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[DIST_SYM] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ONCE_REWRITE_TAC[DIST_SYM] THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Finitely many points of a Hausdorff space have pairwise disjoint open     *)
(* neighbourhoods.                                                           *)
(* ------------------------------------------------------------------------- *)

let HAUSDORFF_SPACE_FINITE_DISJOINT_OPEN = prove
 (`!(tp:A topology) s.
     hausdorff_space tp /\ FINITE s /\ s SUBSET topspace tp
     ==> ?O. (!v. v IN s ==> open_in tp (O v) /\ v IN O v) /\
             (!v w. v IN s /\ w IN s /\ ~(v = w) ==> DISJOINT (O v) (O w))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] o
                GEN_REWRITE_RULE I [hausdorff_space]) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`U:A->A->A->bool`; `V:A->A->A->bool`] THEN
  DISCH_TAC THEN
  EXISTS_TAC `\v:A. INTERS (topspace (tp:A topology) INSERT
               IMAGE (\w:A. (U:A->A->A->bool) v w INTER
                            (V:A->A->A->bool) w v) (s DELETE v))` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `v:A` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_INTERS THEN
      ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; FINITE_DELETE;
                   NOT_INSERT_EMPTY] THEN
      REWRITE_TAC[FORALL_IN_INSERT; FORALL_IN_IMAGE; OPEN_IN_TOPSPACE;
                  IN_DELETE] THEN
      X_GEN_TAC `w:A` THEN STRIP_TAC THEN MATCH_MP_TAC OPEN_IN_INTER THEN
      ASM_MESON_TAC[SUBSET];
      REWRITE_TAC[IN_INTERS; FORALL_IN_INSERT; FORALL_IN_IMAGE; IN_DELETE;
                  IN_INTER] THEN
      ASM_SMT_TAC[SUBSET]];
    MAP_EVERY X_GEN_TAC [`v:A`; `w:A`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`v:A`; `w:A`]) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[SUBSET]; STRIP_TAC] THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_INTERS;
                FORALL_IN_INSERT; FORALL_IN_IMAGE; IN_DELETE] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    UNDISCH_TAC `DISJOINT (U (v:A) (w:A)) (V v w:A->bool)` THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
    DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Near the image cmap p y of a point y of two chart domains of a complex    *)
(* manifold the transition cmap q o cinv p is defined, complex               *)
(* differentiable, and within e of its value cmap q y at the centre.         *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_MANIFOLD_TRANSITION_BALL = prove
 (`!(tp:A topology) src cmap cinv p q y e.
     complex_manifold (tp,src,cmap,cinv) /\
     p IN topspace tp /\ q IN topspace tp /\ y IN src p /\ y IN src q /\
     &0 < e
     ==> ?d. &0 < d /\
             !z. z IN ball(cmap p y,d)
                 ==> cinv p z IN src p /\ cinv p z IN src q /\
                     cmap p (cinv p z) = z /\
                     (\u. cmap q (cinv p u)) complex_differentiable at z /\
                     norm(cmap q (cinv p z) - cmap q y) < e`,
  REPEAT GEN_TAC THEN INTRO_TAC "man pt qt yp yq epos" THEN
  USE_THEN "man" (ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [complex_manifold]) THEN
  MP_TAC(ISPECL [`tp:A topology`; `src:A->A->bool`; `cmap:A->A->complex`;
                 `cinv:A->complex->A`; `p:A`] COMPLEX_CHARTED_SPACE_CHART) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "osp")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "cip")
     (LABEL_TAC "cmp"))))) THEN
  MP_TAC(ISPECL [`tp:A topology`; `src:A->A->bool`; `cmap:A->A->complex`;
                 `cinv:A->complex->A`; `q:A`] COMPLEX_CHARTED_SPACE_CHART) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "osq" o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`tp:A topology`; `src:A->A->bool`; `cmap:A->A->complex`;
                 `cinv:A->complex->A`; `p:A`;
                 `(src:A->A->bool) p INTER src q`]
    COMPLEX_CHARTED_SPACE_OPEN_IMAGE) THEN
  ASM_SIMP_TAC[OPEN_IN_INTER; INTER_SUBSET] THEN
  REWRITE_TAC[OPEN_CONTAINS_BALL] THEN
  DISCH_THEN(MP_TAC o SPEC `(cmap:A->A->complex) p y`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_IMAGE; IN_INTER] THEN EXISTS_TAC `y:A` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `d1:real`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d1")))] THEN
  MP_TAC(ISPECL [`tp:A topology`; `src:A->A->bool`; `cmap:A->A->complex`;
                 `cinv:A->complex->A`; `p:A`; `q:A`]
    COMPLEX_MANIFOLD_TRANSITION_ANALYTIC) THEN
  ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN(LABEL_TAC "an" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `(cmap:A->A->complex) p y IN IMAGE (cmap p) (src p INTER src q)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_IMAGE; IN_INTER] THEN EXISTS_TAC `y:A` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. (cmap:A->A->complex) q (cinv p x)) continuous at (cmap p y)`
  MP_TAC THENL
   [MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
    MATCH_MP_TAC ANALYTIC_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `IMAGE ((cmap:A->A->complex) p) (src p INTER src q)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[continuous_at] THEN DISCH_THEN(MP_TAC o SPEC `e:real`) THEN
  USE_THEN "cip" (fun th ->
    ASM_REWRITE_TAC[MATCH_MP th (ASSUME `(y:A) IN (src:A->A->bool) p`)]) THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d2"))) THEN
  EXISTS_TAC `min (d1:real) d2` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_BALL; REAL_LT_MIN] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `z IN IMAGE ((cmap:A->A->complex) p) (src p INTER src q)`
  (LABEL_TAC "zU") THENL
   [USE_THEN "d1" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[IN_BALL];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT
   `(d /\ e) /\ (a /\ b /\ c) ==> a /\ b /\ c /\ d /\ e`) THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC ANALYTIC_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `IMAGE ((cmap:A->A->complex) p) (src p INTER src q)` THEN
      ASM_REWRITE_TAC[];
      USE_THEN "d2" (MP_TAC o SPEC `z:complex`) THEN
      UNDISCH_TAC `dist((cmap:A->A->complex) p y,z) < d2` THEN
      CONV_TAC NORM_ARITH];
    USE_THEN "zU" (MP_TAC o REWRITE_RULE[IN_IMAGE; IN_INTER]) THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A`
      (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
    USE_THEN "cip" (fun th ->
      ASM_REWRITE_TAC[MATCH_MP th (ASSUME `(x:A) IN (src:A->A->bool) p`)])]);;

(* ========================================================================= *)
(* A simple zero of f - t0 in its own chart.                                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* At a place v where f - t0 has order 1, the function f read in the chart   *)
(* at v has a holomorphic inverse psi near t0, with explicit balls: f is one *)
(* to one on ball(cmap v v,r), with nonzero derivative there, and psi maps   *)
(* ball(t0,e) into it. The ball can be taken inside any given radius rho0    *)
(* and inside the chart image of any given open set O around v. A relation   *)
(* b i = g i df that holds near the centre of the chart, off the centre,     *)
(* holds on the punctured ball.                                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_SIMPLE_ZERO_LOCAL_INVERSE = prove
 (`!(l:B ring) (h:complex->B) tp src cmap cinv (n:num)
    (b:num->(B->B)->bool) (f:B) (t0:complex) (g:num->B)
    (O:(B->bool)->bool) (v:B->bool) (rho0:real).
       (!i. i < n
            ==> eventually
                 (\z. curve_read_differential l h (tp,src,cmap,cinv) v
                       (b i) z =
                      curve_eval (complex_ring,l) h (cinv v z) (g i) *
                      complex_derivative
                       (\u. curve_eval (complex_ring,l) h (cinv v u) f) z)
                 (at (cmap v v))) /\
       field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
       curve_complex_charts l h (tp,src,cmap,cinv) /\
       complex_manifold (tp,src,cmap,cinv) /\ hausdorff_space tp /\
       curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
       f IN ring_carrier l /\ ~(ring_sub l f (h t0) = ring_0 l) /\
       curve_place (complex_ring,l) h v /\
       curve_ord l v (ring_sub l f (h t0)) = &1 /\
       open_in tp O /\ v IN O /\ &0 < rho0
       ==> ?r e psi.
             &0 < r /\ r <= rho0 /\ &0 < e /\
             ball(cmap v v,r) SUBSET IMAGE (cmap v) (src v) /\
             (!z. z IN ball(cmap v v,r) ==> cinv v z IN O /\ f IN cinv v z) /\
             (\z. curve_eval (complex_ring,l) h (cinv v z) f) holomorphic_on
             ball(cmap v v,r) /\
             (!z. z IN ball(cmap v v,r)
                  ==> ~(complex_derivative
                         (\u. curve_eval (complex_ring,l) h (cinv v u) f) z =
                        Cx(&0))) /\
             (!z z'. z IN ball(cmap v v,r) /\ z' IN ball(cmap v v,r) /\
                     curve_eval (complex_ring,l) h (cinv v z) f =
                     curve_eval (complex_ring,l) h (cinv v z') f
                     ==> z = z') /\
             psi t0 = cmap v v /\
             (!t. t IN ball(t0,e)
                  ==> psi t IN ball(cmap v v,r) /\
                      curve_eval (complex_ring,l) h (cinv v (psi t)) f = t /\
                      (psi has_complex_derivative
                       inv(complex_derivative
                            (\u. curve_eval (complex_ring,l) h (cinv v u) f)
                            (psi t))) (at t)) /\
             (?d. &0 < d /\ d <= r /\
                  !z. z IN ball(cmap v v,d)
                      ==> curve_eval (complex_ring,l) h (cinv v z) f IN
                          ball(t0,e)) /\
             (!i z. i < n /\ z IN ball(cmap v v,r) /\ ~(z = cmap v v)
                    ==> curve_read_differential l h (tp,src,cmap,cinv) v
                         (b i) z =
                        curve_eval (complex_ring,l) h (cinv v z) (g i) *
                        complex_derivative
                         (\u. curve_eval (complex_ring,l) h (cinv v u) f) z)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "ev fe co ch man hd mer fc nz pl ord op vo rho0" THEN
  MP_TAC(ISPECL
   [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
    `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `v:B->bool`; `f:B`; `t0:complex`;
    `O:(B->bool)->bool`] CURVE_COMPLEX_CHARTS_ZERO_LOCAL_DATA) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(LAND_CONV(LAND_CONV INT_REDUCE_CONV)) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rho1:real` (CONJUNCTS_THEN2 (LABEL_TAC "rho1")
   (CONJUNCTS_THEN2 (LABEL_TAC "sub") (CONJUNCTS_THEN2 (LABEL_TAC "reg")
     (CONJUNCTS_THEN2 (LABEL_TAC "an") (CONJUNCTS_THEN2 (LABEL_TAC "val")
       (LABEL_TAC "off"))))))) THEN
  SUBGOAL_THEN
   `(v:B->bool) IN src v /\
    partial_homeomorphism (tp,euclidean)
     ((src:(B->bool)->(B->bool)->bool) v,
      (cmap:(B->bool)->(B->bool)->complex) v,
      (cinv:(B->bool)->complex->(B->bool)) v)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "ch" (MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [curve_complex_charts]) THEN
    REWRITE_TAC[complex_charted_space] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "ch" (fun th -> REWRITE_TAC
     [CONJUNCT1(GEN_REWRITE_RULE I [curve_complex_charts] th)]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PARTIAL_HOMEOMORPHISM_IMP) THEN
  SUBGOAL_THEN
   `(cinv:(B->bool)->complex->(B->bool)) v (cmap v v) = v /\ (f:B) IN v`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[]; DISCH_TAC] THEN
    USE_THEN "reg" (MP_TAC o SPEC
     `(cmap:(B->bool)->(B->bool)->complex) v v`) THEN
    REWRITE_TAC[CENTRE_IN_BALL] THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. curve_eval (complex_ring,l) (h:complex->B)
          ((cinv:(B->bool)->complex->(B->bool)) v z) f) holomorphic_on
    ball(cmap v v,rho1)`
  (LABEL_TAC "hol") THENL
   [MATCH_MP_TAC ANALYTIC_IMP_HOLOMORPHIC THEN USE_THEN "an" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(complex_derivative
       (\u. curve_eval (complex_ring,l) (h:complex->B)
             ((cinv:(B->bool)->complex->(B->bool)) v u) f)
       (cmap v v) = Cx(&0))`
  (LABEL_TAC "dc") THENL
   [MP_TAC(ISPECL
     [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`;
      `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `v:B->bool`; `v:B->bool`;
      `f:B`; `t0:complex`] CURVE_COMPLEX_CHARTS_ORD_ANALYTIC_ORDER) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN
    DISCH_THEN(MP_TAC o SYM o CONJUNCT2) THEN
    REWRITE_TAC[analytic_order] THEN COND_CASES_TAC THEN
    REWRITE_TAC[ARITH_EQ] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT2) THEN
    GEN_REWRITE_TAC LAND_CONV [MINIMAL] THEN
    ASM_REWRITE_TAC[HIGHER_COMPLEX_DERIVATIVE_1] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC(TAUT `(a <=> b) ==> ~a ==> ~b`) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM COMPLEX_SUB_RZERO] THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_SUB THEN
    REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_CONST] THEN
    REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
    USE_THEN "hol" (MP_TAC o SPEC
      `(cmap:(B->bool)->(B->bool)->complex) v v` o
      GEN_REWRITE_RULE I [MATCH_MP HOLOMORPHIC_ON_OPEN
        (ISPECL [`(cmap:(B->bool)->(B->bool)->complex) v v`; `rho1:real`]
           OPEN_BALL)]) THEN
    ASM_REWRITE_TAC[CENTRE_IN_BALL; complex_differentiable];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?d2. &0 < d2 /\
         !i z. i < n /\ z IN ball(cmap v v,d2) /\ ~(z = cmap v v)
               ==> curve_read_differential l (h:complex->B)
                    (tp,src,cmap,cinv) v (b i) z =
                   curve_eval (complex_ring,l) h (cinv v z) (g i) *
                   complex_derivative
                    (\u. curve_eval (complex_ring,l) h (cinv v u) f) z`
  (X_CHOOSE_THEN `d2:real` (CONJUNCTS_THEN2 (LABEL_TAC "d2")
     (LABEL_TAC "rd"))) THENL
   [USE_THEN "ev" (MP_TAC o REWRITE_RULE[EVENTUALLY_AT]) THEN
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
    REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `dd:num->real` THEN DISCH_THEN(LABEL_TAC "dd") THEN
    MP_TAC(ISPECL [`dd:num->real`; `{i:num | i < n}`]
      LOWER_BOUND_FINITE_SET_REAL_POS) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d2:real` (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "lo"))) THEN
    EXISTS_TAC `d2:real` THEN ASM_REWRITE_TAC[IN_BALL] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `z:complex`] THEN STRIP_TAC THEN
    USE_THEN "dd" (fun th -> MP_TAC(SPEC `z:complex`
      (CONJUNCT2(MATCH_MP th (ASSUME `(i:num) < n`))))) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "lo" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(i:num) < n`))) THEN
    UNDISCH_TAC `dist((cmap:(B->bool)->(B->bool)->complex) v v,z) < d2` THEN
    UNDISCH_TAC `~(z = (cmap:(B->bool)->(B->bool)->complex) v v)` THEN
    CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z. curve_eval (complex_ring,l) (h:complex->B)
          ((cinv:(B->bool)->complex->(B->bool)) v z) f`;
    `(cmap:(B->bool)->(B->bool)->complex) v v`;
    `min rho1 (min rho0 d2)`] HOLOMORPHIC_LOCAL_INVERSE_BALL) THEN
  REWRITE_TAC[] THEN USE_THEN "val" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_MIN] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
    EXISTS_TAC `ball((cmap:(B->bool)->(B->bool)->complex) v v,rho1)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_BALL THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` (X_CHOOSE_THEN `e:real`
   (X_CHOOSE_THEN `psi:complex->complex` (fun th ->
      MAP_EVERY EXISTS_TAC [`r:real`; `e:real`; `psi:complex->complex`] THEN
      MAP_EVERY ASSUME_TAC (CONJUNCTS th))))) THEN
  SUBGOAL_THEN `(r:real) <= rho1 /\ r <= rho0 /\ r <= d2`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(r:real) <= min rho1 (min rho0 d2)` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ball((cmap:(B->bool)->(B->bool)->complex) v v,r)
        ==> z IN ball(cmap v v,rho1) /\ z IN ball(cmap v v,d2)`
  (LABEL_TAC "in") THENL
   [REWRITE_TAC[IN_BALL] THEN GEN_TAC THEN
    MAP_EVERY UNDISCH_TAC [`(r:real) <= rho1`; `(r:real) <= d2`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    USE_THEN "sub" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    USE_THEN "reg" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
    EXISTS_TAC `ball((cmap:(B->bool)->(B->bool)->complex) v v,rho1)` THEN
    CONJ_TAC THENL [USE_THEN "hol" ACCEPT_TAC; ASM_SIMP_TAC[SUBSET]];
    MAP_EVERY X_GEN_TAC [`i:num`; `z:complex`] THEN STRIP_TAC THEN
    USE_THEN "rd" MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* The local theorem of Abel for a fibre of simple zeros, in exact form.     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Z0 = the zeros of f - t0, all simple; rho w bounds the radius at w. For t *)
(* in ball(t0,e) the zeros of f - t are the points cinv w (a w t), one in    *)
(* each chart ball of radius r w at a zero w of f - t0, and they are simple; *)
(* a w t is the only point of its ball where f has the value t; the discs    *)
(* are pairwise disjoint. For primitives Phi w i of the differentials b i    *)
(* read in the chart at w, the sum over Z0 of                                *)
(* Phi w i (a w t) - Phi w i (cmap w w) is 0. Its derivative in t is the sum *)
(* over the zeros u of f - t of (b i / df)(u), which vanishes by             *)
(* CURVE_FIBRE_VALUES_SUM_ZERO for t different from t0; a function on a ball *)
(* whose derivative vanishes off the centre is constant.                     *)
(* ------------------------------------------------------------------------- *)

let CURVE_SIMPLE_FIBRE_LOCAL_ABEL =
  let cxalg = prove
   (`algebraically_closed_field complex_ring`,
    REWRITE_TAC[algebraically_closed_field; FIELD_COMPLEX_RING] THEN
    X_GEN_TAC `p:(1->num)->complex` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[POLY_EVAL_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    MATCH_MP_TAC FTA THEN DISJ2_TAC THEN
    DISCH_THEN(MP_TAC o SPEC
      `poly_deg complex_ring (p:(1->num)->complex)`) THEN
    ASM_SIMP_TAC[IN_NUMSEG; LE_REFL; LE_1] THEN
    MP_TAC(ISPECL [`complex_ring`; `p:(1->num)->complex`] POLY_TOP_EQ_0) THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL; COMPLEX_RING_CLAUSES] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[POLY_DEG_0]) in
  let pv k v ttac = USE_THEN "V" (fun th ->
    ttac (el (k - 1) (CONJUNCTS (MP (SPEC v th)
      (ASSUME (vsubst [v,`v:B->bool`] `(v:B->bool) IN Z0`)))))) in
  let loc = ISPECL
   [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
    `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
    `f:B`; `t0:complex`; `g:num->B`; `(Oh:(B->bool)->(B->bool)->bool) v`;
    `v:B->bool`; `(rho:(B->bool)->real) v`]
    CURVE_SIMPLE_ZERO_LOCAL_INVERSE in
  let lochy =
    mk_forall(`v:B->bool`,mk_imp(`(v:B->bool) IN Z0`,lhand(concl loc))) in
  prove
 (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (n:num)
    (b:num->(B->B)->bool) (f:B) (t0:complex) (Z0:(B->bool)->bool)
    (rho:(B->bool)->real).
  field_extension (complex_ring,l) h /\
  transcendental_over (complex_ring,l) h x /\
  finite_extension
   (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
    l) I /\
  curve_over (complex_ring,l) h /\
  curve_complex_charts l h (tp,src,cmap,cinv) /\
  complex_manifold (tp,src,cmap,cinv) /\
  compact_space tp /\ hausdorff_space tp /\
  curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
  (!i. i < n
       ==> b i IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
           !w. curve_place (complex_ring,l) h w
               ==> ?g. g IN w /\
                       b i = SND(kahler_module (complex_ring,l) h) g
                              (kahler_d (complex_ring,l) h
                                (curve_uniformizer l w))) /\
  f IN ring_carrier l /\ (!t. ~(ring_sub l f (h t) = ring_0 l)) /\
  (!w. w IN Z0 <=>
       curve_place (complex_ring,l) h w /\
       &0 < curve_ord l w (ring_sub l f (h t0))) /\
  (!w. w IN Z0 ==> curve_ord l w (ring_sub l f (h t0)) = &1) /\
  (!w. w IN Z0 ==> &0 < rho w)
  ==> FINITE Z0 /\
      ?(e:real) (r:(B->bool)->real) (a:(B->bool)->complex->complex).
        &0 < e /\
        (!w. w IN Z0
             ==> &0 < r w /\ r w <= rho w /\
                 ball(cmap w w,r w) SUBSET IMAGE (cmap w) (src w)) /\
        (!w z. w IN Z0 /\ z IN ball(cmap w w,r w)
               ==> curve_place (complex_ring,l) h (cinv w z) /\
                   cinv w z IN src w /\ cmap w (cinv w z) = z /\
                   f IN cinv w z) /\
        (!w w' z z'. w IN Z0 /\ w' IN Z0 /\ z IN ball(cmap w w,r w) /\
                     z' IN ball(cmap w' w',r w') /\ cinv w z = cinv w' z'
                     ==> w = w') /\
        (!w. w IN Z0 ==> a w t0 = cmap w w) /\
        (!w t. w IN Z0 /\ t IN ball(t0,e)
               ==> a w t IN ball(cmap w w,r w) /\
                   curve_eval (complex_ring,l) h (cinv w (a w t)) f = t) /\
        (!w t z. w IN Z0 /\ t IN ball(t0,e) /\ z IN ball(cmap w w,r w) /\
                 curve_eval (complex_ring,l) h (cinv w z) f = t
                 ==> z = a w t) /\
        (!t u. t IN ball(t0,e) /\ curve_place (complex_ring,l) h u
               ==> (&0 < curve_ord l u (ring_sub l f (h t)) <=>
                    ?w. w IN Z0 /\ u = cinv w (a w t)) /\
                   (&0 < curve_ord l u (ring_sub l f (h t))
                    ==> curve_ord l u (ring_sub l f (h t)) = &1)) /\
        (!w. w IN Z0
             ==> ?d. &0 < d /\ d <= r w /\
                     !z. z IN ball(cmap w w,d)
                         ==> curve_eval (complex_ring,l) h (cinv w z) f IN
                             ball(t0,e)) /\
        (!Phi:(B->bool)->num->complex->complex.
            (!w i z. w IN Z0 /\ i < n /\ z IN ball(cmap w w,r w)
                     ==> (Phi w i has_complex_derivative
                          curve_read_differential l h (tp,src,cmap,cinv)
                            w (b i) z) (at z))
            ==> !t i. t IN ball(t0,e) /\ i < n
                      ==> vsum Z0 (\w. Phi w i (a w t) -
                                        Phi w i (cmap w w)) = Cx(&0))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe tr fin co ch man cpt hd mer reg fc nz zd simple rho" THEN
  SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
   [USE_THEN "fe" MP_TAC THEN SIMP_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `!c. (h:complex->B) c IN ring_carrier l` (LABEL_TAC "hc") THENL
   [GEN_TAC THEN MATCH_MP_TAC FIELD_EXTENSION_CARRIER THEN
    EXISTS_TAC `complex_ring` THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` (LABEL_TAC "xc") THENL
   [USE_THEN "tr" (ACCEPT_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER);
    ALL_TAC] THEN
  USE_THEN "ch" (LABEL_TAC "top" o CONJUNCT1 o
    GEN_REWRITE_RULE I [curve_complex_charts]) THEN
  SUBGOAL_THEN
   `!t u. curve_place (complex_ring,l) (h:complex->B) u /\
          &0 < curve_ord l u (ring_sub l f (h t))
          ==> f IN u /\ curve_eval (complex_ring,l) h u f = t`
  (LABEL_TAC "F1") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_sub l f ((h:complex->B) t) IN u` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `u:B->bool`;
                     `ring_sub l f ((h:complex->B) t)`]
        CURVE_PLACE_MEM_ORD) THEN
      ASM_SIMP_TAC[RING_SUB] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[INT_LT_IMP_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `(f:B) IN u` ASSUME_TAC THENL
     [SUBGOAL_THEN `f = ring_add l (ring_sub l f ((h:complex->B) t)) (h t)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_RULE `ring_add (r:B ring) (ring_sub r x y) y = x`];
        ALL_TAC] THEN
      MATCH_MP_TAC IN_SUBRING_ADD THEN
      MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `u:B->bool`]
        CURVE_PLACE_IMP) THEN
      ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `u:B->bool`; `f:B`; `t:complex`]
      CURVE_EVAL_SUB_CONST) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `u:B->bool`;
                   `ring_sub l f ((h:complex->B) t)`] CURVE_EVAL_EQ_0) THEN
    ASM_SIMP_TAC[RING_SUB; COMPLEX_RING_CLAUSES; COMPLEX_SUB_0;
                 CURVE_PLACE_DEGREE_COMPLEX;
                 INT_ARITH `&0 < x ==> &1 <= x:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (Z0:(B->bool)->bool)` (LABEL_TAC "fz") THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{w | curve_place (complex_ring,l) (h:complex->B) w /\
                     ~(ring_inv l (ring_sub l f (h t0)) IN w)}` THEN
    SUBGOAL_THEN
     `ring_inv l (ring_sub l f ((h:complex->B) t0)) IN ring_carrier l /\
      ~(ring_inv l (ring_sub l f (h t0)) = ring_0 l)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_POLES_FINITE_TRANSCENDENTAL THEN
      EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `w:B->bool` THEN
      USE_THEN "zd" (fun th -> REWRITE_TAC[th]) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w:B->bool`;
                     `ring_inv l (ring_sub l f ((h:complex->B) t0))`]
        CURVE_PLACE_MEM_ORD) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w:B->bool`;
                     `ring_sub l f ((h:complex->B) t0)`] CURVE_ORD_INV) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB]; DISCH_THEN SUBST1_TAC] THEN
      UNDISCH_TAC
       `&0 < curve_ord l (w:B->bool) (ring_sub l f ((h:complex->B) t0))` THEN
      INT_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "fz" ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `?g:num->B. ~(Z0:(B->bool)->bool = {})
       ==> !i. i < n
               ==> g i IN ring_carrier l /\
                   (b:num->(B->B)->bool) i =
                   SND(kahler_module (complex_ring,l) (h:complex->B)) (g i)
                    (kahler_d (complex_ring,l) h f) /\
                   !v. curve_place (complex_ring,l) h v /\ f IN v
                       ==> eventually
                            (\z. curve_read_differential l h
                                  ((tp:(B->bool)topology),src,cmap,cinv) v
                                  (b i) z =
                                 curve_eval (complex_ring,l) h (cinv v z)
                                  (g i) *
                                 complex_derivative
                                  (\u. curve_eval (complex_ring,l) h
                                        (cinv v u) f) z)
                            (at (cmap v v))`
  (X_CHOOSE_THEN `g:num->B` (LABEL_TAC "G")) THENL
   [ASM_CASES_TAC `Z0:(B->bool)->bool = {}` THENL
     [EXISTS_TAC `(\i. ring_0 l):num->B` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `w0:B->bool` o
      GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
    USE_THEN "zd" (fun th ->
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [th])) THEN
    SUBGOAL_THEN
     `~(curve_ord l (w0:B->bool) (ring_sub l f ((h:complex->B) t0)) = &0)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `&0 < curve_ord l (w0:B->bool) (ring_sub l f ((h:complex->B) t0))` THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
      `f:B`; `t0:complex`; `w0:B->bool`]
      CURVE_READ_DIFFERENTIAL_COEFF_KAHLER_D) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; SMT_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`tp:(B->bool)topology`; `Z0:(B->bool)->bool`]
    HAUSDORFF_SPACE_FINITE_DISJOINT_OPEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `Oh:(B->bool)->(B->bool)->bool`
      (CONJUNCTS_THEN2 (LABEL_TAC "O1") (LABEL_TAC "O2")))] THEN
  SUBGOAL_THEN lochy (fun hth ->
    MP_TAC(REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]
     (GEN `v:B->bool` (DISCH `(v:B->bool) IN Z0`
       (MATCH_MP loc (UNDISCH(SPEC `v:B->bool` hth))))))) THENL
   [X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
    USE_THEN "zd" (fun th ->
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [th])) THEN
    USE_THEN "F1" (MP_TAC o SPECL [`t0:complex`; `v:B->bool`]) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
    USE_THEN "O1" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(v:B->bool) IN Z0`))) THEN
    USE_THEN "simple" (fun th ->
      ASSUME_TAC(MATCH_MP th (ASSUME `(v:B->bool) IN Z0`))) THEN
    USE_THEN "rho" (fun th ->
      ASSUME_TAC(MATCH_MP th (ASSUME `(v:B->bool) IN Z0`))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(Z0:(B->bool)->bool = {})` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `v:B->bool` THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "G" (fun th -> MP_TAC(SPEC `v:B->bool`
     (CONJUNCT2(CONJUNCT2(MATCH_MP
       (MATCH_MP th (ASSUME `~(Z0:(B->bool)->bool = {})`))
       (ASSUME `(i:num) < n`)))))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:(B->bool)->real`
   (X_CHOOSE_THEN `ee:(B->bool)->real`
     (X_CHOOSE_THEN `a:(B->bool)->complex->complex` (LABEL_TAC "V")))) THEN
  SUBGOAL_THEN
   `!v. v IN Z0
        ==> (v:B->bool) IN src v /\
            partial_homeomorphism (tp,euclidean)
             ((src:(B->bool)->(B->bool)->bool) v,
              (cmap:(B->bool)->(B->bool)->complex) v,
              (cinv:(B->bool)->complex->(B->bool)) v)`
  (LABEL_TAC "C") THENL
   [X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
    USE_THEN "ch" (MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [curve_complex_charts]) THEN
    REWRITE_TAC[complex_charted_space] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "top" (fun th -> REWRITE_TAC[th; IN_ELIM_THM]) THEN
    USE_THEN "zd" (fun th ->
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [th])) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v z. v IN Z0 /\ z IN ball(cmap v v,r v)
          ==> curve_place (complex_ring,l) (h:complex->B) (cinv v z) /\
              (cinv:(B->bool)->complex->(B->bool)) v z IN src v /\
              (cmap:(B->bool)->(B->bool)->complex) v (cinv v z) = z /\
              f IN cinv v z /\ cinv v z IN Oh v`
  (LABEL_TAC "C2") THENL
   [MAP_EVERY X_GEN_TAC [`v:B->bool`; `z:complex`] THEN STRIP_TAC THEN
    USE_THEN "C" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(v:B->bool) IN Z0`))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PARTIAL_HOMEOMORPHISM_IMP) THEN
    pv 4 `v:B->bool` (MP_TAC o SPEC `z:complex` o REWRITE_RULE[SUBSET]) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC]) THEN
    pv 5 `v:B->bool` (MP_TAC o SPEC `z:complex`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC]) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC]) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(src:(B->bool)->(B->bool)->bool) v SUBSET topspace tp` THEN
    USE_THEN "top" (fun th -> REWRITE_TAC[th; SUBSET; IN_ELIM_THM]) THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN Z0
        ==> open_in (tp:(B->bool)topology)
             (IMAGE ((cinv:(B->bool)->complex->(B->bool)) v)
                    (ball(cmap v v,(r:(B->bool)->real) v))) /\
            v IN IMAGE (cinv v) (ball(cmap v v,r v))`
  (LABEL_TAC "D") THENL
   [X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
    USE_THEN "C" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(v:B->bool) IN Z0`))) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
      MATCH_MP PARTIAL_HOMEOMORPHISM_IMP) THEN
    DISCH_THEN(MP_TAC o C MP (ASSUME `(v:B->bool) IN src v`) o
      SPEC `v:B->bool`) THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC PARTIAL_HOMEOMORPHISM_OPEN_IMAGE THEN
      MAP_EVERY EXISTS_TAC
       [`euclidean:(complex)topology`;
        `IMAGE ((cmap:(B->bool)->(B->bool)->complex) v) (src v)`;
        `(cmap:(B->bool)->(B->bool)->complex) v`] THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o MATCH_MP PARTIAL_HOMEOMORPHISM_SYM) THEN
        SIMP_TAC[];
        REWRITE_TAC[GSYM OPEN_IN; OPEN_BALL];
        pv 4 `v:B->bool` ACCEPT_TAC];
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `(cmap:(B->bool)->(B->bool)->complex) v v` THEN
      ASM_REWRITE_TAC[CENTRE_IN_BALL] THEN pv 1 `v:B->bool` ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
    `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `f:B`; `t0:complex`;
    `Z0:(B->bool)->bool`;
    `\v:B->bool. IMAGE ((cinv:(B->bool)->complex->(B->bool)) v)
                   (ball(cmap v v,(r:(B->bool)->real) v))`]
    CURVE_COMPLEX_CHARTS_ZEROS_SUB_NEAR) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "nz" (fun th -> REWRITE_TAC[th]);
    DISCH_THEN(X_CHOOSE_THEN `e2:real`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "N")))] THEN
  MP_TAC(ISPECL [`ee:(B->bool)->real`; `Z0:(B->bool)->bool`]
    LOWER_BOUND_FINITE_SET_REAL_POS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "fz" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN pv 3 `v:B->bool` ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_THEN `e1:real`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "E1")))] THEN
  SUBGOAL_THEN `?e:real. &0 < e /\ e <= e1 /\ e <= e2`
  (X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `min (e1:real) e2` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v t. v IN Z0 /\ t IN ball(t0:complex,e)
          ==> a v t IN ball(cmap v v,r v) /\
              curve_eval (complex_ring,l) (h:complex->B)
               ((cinv:(B->bool)->complex->(B->bool)) v (a v t)) f = t /\
              (a v has_complex_derivative
               inv(complex_derivative
                    (\u. curve_eval (complex_ring,l) h (cinv v u) f)
                    (a v t))) (at t)`
  (LABEL_TAC "A") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    pv 10 `v:B->bool` MATCH_MP_TAC THEN
    USE_THEN "E1" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(v:B->bool) IN Z0`))) THEN
    MAP_EVERY UNDISCH_TAC
     [`t IN ball(t0:complex,e)`; `(e:real) <= e1`] THEN
    REWRITE_TAC[IN_BALL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN Z0
        ==> curve_eval (complex_ring,l) (h:complex->B)
             ((cinv:(B->bool)->complex->(B->bool)) w (cmap w w)) f = t0`
  (LABEL_TAC "V0") THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    pv 10 `w:B->bool` (MP_TAC o SPEC `t0:complex`) THEN
    pv 3 `w:B->bool` (fun th -> REWRITE_TAC[CENTRE_IN_BALL; th]) THEN
    pv 9 `w:B->bool` (fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w t z. w IN Z0 /\ t IN ball(t0:complex,e) /\ z IN ball(cmap w w,r w) /\
            curve_eval (complex_ring,l) (h:complex->B)
             ((cinv:(B->bool)->complex->(B->bool)) w z) f = t
            ==> z = a w t`
  (LABEL_TAC "U") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN pv 8 `w:B->bool` MATCH_MP_TAC THEN
    USE_THEN "A" (MP_TAC o SPECL [`w:B->bool`; `t:complex`]) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t w. w IN Z0 /\ t IN ball(t0:complex,e)
          ==> curve_ord l ((cinv:(B->bool)->complex->(B->bool)) w (a w t))
                (ring_sub l f ((h:complex->B) t)) = &1`
  (LABEL_TAC "Z1") THENL
   [MAP_EVERY X_GEN_TAC [`t:complex`; `w:B->bool`] THEN STRIP_TAC THEN
    USE_THEN "zd" (fun th ->
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [th])) THEN
    USE_THEN "A" (MP_TAC o SPECL [`w:B->bool`; `t:complex`]) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
    USE_THEN "C2" (MP_TAC o SPECL
     [`w:B->bool`; `(a:(B->bool)->complex->complex) w t`]) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
    pv 4 `w:B->bool` (MP_TAC o
      SPEC `(a:(B->bool)->complex->complex) w t` o REWRITE_RULE[SUBSET]) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC]) THEN
    pv 7 `w:B->bool` (MP_TAC o
      SPEC `(a:(B->bool)->complex->complex) w t`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC]) THEN
    SUBGOAL_THEN
     `(\z. curve_eval (complex_ring,l) (h:complex->B)
            ((cinv:(B->bool)->complex->(B->bool)) w z) f) analytic_on
      {(a:(B->bool)->complex->complex) w t}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN
      EXISTS_TAC `ball((cmap:(B->bool)->(B->bool)->complex) w w,
                       (r:(B->bool)->real) w)` THEN
      ASM_REWRITE_TAC[SING_SUBSET] THEN
      SIMP_TAC[ANALYTIC_ON_OPEN; OPEN_BALL] THEN
      pv 6 `w:B->bool` ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `w:B->bool`; `f:B`; `t:complex`;
      `(a:(B->bool)->complex->complex) w t`]
      CURVE_COMPLEX_CHARTS_ORD_EQ_1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t u. t IN ball(t0:complex,e) /\
          curve_place (complex_ring,l) (h:complex->B) u
          ==> (&0 < curve_ord l u (ring_sub l f (h t)) <=>
               ?w. w IN Z0 /\
                   u = (cinv:(B->bool)->complex->(B->bool)) w (a w t)) /\
              (&0 < curve_ord l u (ring_sub l f (h t))
               ==> curve_ord l u (ring_sub l f (h t)) = &1)`
  (LABEL_TAC "ZE") THENL
   [MAP_EVERY X_GEN_TAC [`t:complex`; `u:B->bool`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT
     `(p ==> q) /\ (q ==> r) /\ (r ==> p)
      ==> (p <=> q) /\ (p ==> r)`) THEN
    REPEAT CONJ_TAC THENL
     [DISCH_TAC THEN
      USE_THEN "N" (MP_TAC o SPECL [`t:complex`; `u:B->bool`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MAP_EVERY UNDISCH_TAC
         [`t IN ball(t0:complex,e)`; `(e:real) <= e2`] THEN
        REWRITE_TAC[IN_BALL] THEN CONV_TAC NORM_ARITH;
        ALL_TAC] THEN
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `v:B->bool` (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `z:complex`
         (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))) THEN
      EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
      USE_THEN "U" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "F1" (MP_TAC o SPECL
       [`t:complex`; `(cinv:(B->bool)->complex->(B->bool)) v z`]) THEN
      (ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);
      DISCH_THEN(X_CHOOSE_THEN `w:B->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
      USE_THEN "Z1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN CONV_TAC INT_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w w' z z'. w IN Z0 /\ w' IN Z0 /\ z IN ball(cmap w w,r w) /\
                z' IN ball(cmap w' w',r w') /\
                (cinv:(B->bool)->complex->(B->bool)) w z = cinv w' z'
                ==> w = w'`
  (LABEL_TAC "DJ") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    USE_THEN "O2" (MP_TAC o SPECL [`w:B->bool`; `w':B->bool`]) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
    DISCH_THEN(MP_TAC o SPEC `(cinv:(B->bool)->complex->(B->bool)) w z`) THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "C2" (MP_TAC o SPECL [`w:B->bool`; `z:complex`]) THEN
      (ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);
      FIRST_X_ASSUM SUBST1_TAC THEN
      USE_THEN "C2" (MP_TAC o SPECL [`w':B->bool`; `z':complex`]) THEN
      (ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN Z0
        ==> ?d. &0 < d /\ d <= r w /\
                !z. z IN ball(cmap w w,d)
                    ==> curve_eval (complex_ring,l) (h:complex->B)
                         ((cinv:(B->bool)->complex->(B->bool)) w z) f IN
                        ball(t0,e)`
  (LABEL_TAC "CT") THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    pv 6 `w:B->bool`
     (MP_TAC o MATCH_MP HOLOMORPHIC_ON_IMP_CONTINUOUS_ON) THEN
    SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_BALL] THEN
    DISCH_THEN(MP_TAC o SPEC `(cmap:(B->bool)->(B->bool)->complex) w w`) THEN
    pv 1 `w:B->bool` (fun th -> REWRITE_TAC[CENTRE_IN_BALL; th]) THEN
    REWRITE_TAC[continuous_at] THEN DISCH_THEN(MP_TAC o SPEC `e:real`) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "V0" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(w:B->bool) IN Z0`)]) THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cont"))) THEN
    EXISTS_TAC `min (d:real) ((r:(B->bool)->real) w)` THEN
    pv 1 `w:B->bool` (fun th ->
      ASM_REWRITE_TAC[REAL_LT_MIN; REAL_MIN_LE; REAL_LE_REFL; th]) THEN
    X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_BALL] THEN DISCH_TAC THEN
    USE_THEN "cont" (MP_TAC o SPEC `z:complex`) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_binary "real_lt" o concl)) THEN
    CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Phi:(B->bool)->num->complex->complex.
        (!w i z. w IN Z0 /\ i < n /\ z IN ball(cmap w w,r w)
                 ==> (Phi w i has_complex_derivative
                      curve_read_differential l (h:complex->B)
                        (tp,src,cmap,cinv) w (b i) z) (at z))
        ==> !t i. t IN ball(t0:complex,e) /\ i < n
                  ==> vsum Z0 (\w. Phi w i (a w t) - Phi w i (cmap w w)) =
                      Cx(&0)`
  (LABEL_TAC "EX") THENL
   [X_GEN_TAC `Phi:(B->bool)->num->complex->complex` THEN
    DISCH_THEN(LABEL_TAC "P") THEN
    MAP_EVERY X_GEN_TAC [`t1:complex`; `i:num`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `Z0:(B->bool)->bool = {}` THENL
     [ASM_REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(g:num->B) i IN ring_carrier l /\
      !w. curve_place (complex_ring,l) (h:complex->B) w
          ==> ?q. q IN w /\
                  SND(kahler_module (complex_ring,l) h) (g i)
                   (kahler_d (complex_ring,l) h f) =
                  SND(kahler_module (complex_ring,l) h) q
                   (kahler_d (complex_ring,l) h (curve_uniformizer l w))`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "KD")) THENL
     [USE_THEN "reg" (fun th ->
        MP_TAC(CONJUNCT2(MATCH_MP th (ASSUME `(i:num) < n`)))) THEN
      USE_THEN "G" (fun th -> MP_TAC(MATCH_MP
        (MATCH_MP th (ASSUME `~(Z0:(B->bool)->bool = {})`))
        (ASSUME `(i:num) < n`))) THEN
      DISCH_THEN(CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th])
        (SUBST1_TAC o CONJUNCT1)) THEN
      DISCH_THEN ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\t:complex. vsum (Z0:(B->bool)->bool)
          (\w. (Phi:(B->bool)->num->complex->complex) w i
                 ((a:(B->bool)->complex->complex) w t) -
               Phi w i ((cmap:(B->bool)->(B->bool)->complex) w w))`;
      `\t:complex. vsum (Z0:(B->bool)->bool)
          (\w. curve_read_differential (l:B ring) (h:complex->B)
                ((tp:(B->bool)topology),(src:(B->bool)->(B->bool)->bool),
                 (cmap:(B->bool)->(B->bool)->complex),
                 (cinv:(B->bool)->complex->(B->bool)))
                w ((b:num->(B->B)->bool) i)
                ((a:(B->bool)->complex->complex) w t) *
               inv(complex_derivative
                    (\u. curve_eval (complex_ring,l) h (cinv w u) (f:B))
                    (a w t)))`;
      `t0:complex`; `e:real`]
      HAS_COMPLEX_DERIVATIVE_ZERO_PUNCTURED_BALL_CONSTANT) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ALL_TAC;
      DISCH_THEN(MP_TAC o SPEC `t1:complex`) THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC]) THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
      X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
      pv 9 `w:B->bool` (fun th ->
        REWRITE_TAC[th; COMPLEX_VEC_0; COMPLEX_SUB_REFL])] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `t:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_VSUM THEN
      CONJ_TAC THENL [USE_THEN "fz" ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM COMPLEX_SUB_RZERO] THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_SUB THEN
      REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_CONST] THEN
      USE_THEN "A" (MP_TAC o SPECL [`w:B->bool`; `t:complex`]) THEN
      (ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
      MP_TAC(ISPECL
       [`(a:(B->bool)->complex->complex) w`;
        `(Phi:(B->bool)->num->complex->complex) w i`;
        `inv(complex_derivative
              (\u. curve_eval (complex_ring,l) (h:complex->B)
                    ((cinv:(B->bool)->complex->(B->bool)) w u) f)
              ((a:(B->bool)->complex->complex) w t))`;
        `curve_read_differential l (h:complex->B)
          ((tp:(B->bool)topology),(src:(B->bool)->(B->bool)->bool),
           (cmap:(B->bool)->(B->bool)->complex),
           (cinv:(B->bool)->complex->(B->bool)))
          w ((b:num->(B->B)->bool) i)
          ((a:(B->bool)->complex->complex) w t)`;
        `t:complex`] COMPLEX_DIFF_CHAIN_AT) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "P" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    X_GEN_TAC `t:complex` THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `vsum Z0 (\w:B->bool. curve_eval (complex_ring,l) (h:complex->B)
                ((cinv:(B->bool)->complex->(B->bool)) w
                  ((a:(B->bool)->complex->complex) w t))
                ((g:num->B) i))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      USE_THEN "A" (MP_TAC o SPECL [`w:B->bool`; `t:complex`]) THEN
      (ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
      SUBGOAL_THEN `~((a:(B->bool)->complex->complex) w t = cmap w w)`
      ASSUME_TAC THENL
       [DISCH_TAC THEN
        USE_THEN "V0" (fun th ->
          MP_TAC(MATCH_MP th (ASSUME `(w:B->bool) IN Z0`))) THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      pv 12 `w:B->bool` (MP_TAC o SPECL
       [`i:num`; `(a:(B->bool)->complex->complex) w t`]) THEN
      (ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC]) THEN
      MATCH_MP_TAC(COMPLEX_FIELD
       `~(d = Cx(&0)) ==> (x * d) * inv d = x`) THEN
      pv 7 `w:B->bool` MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`complex_ring`; `l:B ring`; `h:complex->B`; `x:B`; `f:B`;
      `(g:num->B) i`; `t:complex`;
      `IMAGE (\w:B->bool. (cinv:(B->bool)->complex->(B->bool)) w
                ((a:(B->bool)->complex->complex) w t)) Z0`]
      CURVE_FIBRE_VALUES_SUM_ZERO) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [REWRITE_TAC[cxalg];
        REWRITE_TAC[RING_CHAR_COMPLEX_RING];
        REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
        X_GEN_TAC `u:B->bool` THEN STRIP_TAC THEN
        USE_THEN "ZE" (MP_TAC o SPECL [`t:complex`; `u:B->bool`]) THEN
        (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
        DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC FINITE_IMAGE THEN USE_THEN "fz" ACCEPT_TAC;
        X_GEN_TAC `u:B->bool` THEN REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THENL
         [DISCH_THEN(X_CHOOSE_THEN `w:B->bool`
           (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
          USE_THEN "A" (MP_TAC o SPECL [`w:B->bool`; `t:complex`]) THEN
          (ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
          USE_THEN "C2" (MP_TAC o SPECL
           [`w:B->bool`; `(a:(B->bool)->complex->complex) w t`]) THEN
          (ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
          ASM_REWRITE_TAC[] THEN
          USE_THEN "Z1" (MP_TAC o SPECL [`t:complex`; `w:B->bool`]) THEN
          (ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC]) THEN
          CONV_TAC INT_REDUCE_CONV;
          STRIP_TAC THEN
          USE_THEN "ZE" (MP_TAC o SPECL [`t:complex`; `u:B->bool`]) THEN
          (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
          DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
          MESON_TAC[]]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `FINITE(IMAGE (\w:B->bool. (cinv:(B->bool)->complex->(B->bool)) w
                      ((a:(B->bool)->complex->complex) w t)) Z0)`
    (fun th -> REWRITE_TAC[MATCH_MP COMPLEX_RING_SUM th;
                           COMPLEX_RING_CLAUSES]) THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN USE_THEN "fz" ACCEPT_TAC; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o
      lhand o lhand o snd) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [USE_THEN "fz" ACCEPT_TAC; ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`w1:B->bool`; `w2:B->bool`] THEN
      REWRITE_TAC[] THEN STRIP_TAC THEN USE_THEN "DJ" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`(a:(B->bool)->complex->complex) w1 t`;
        `(a:(B->bool)->complex->complex) w2 t`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [USE_THEN "A" (MP_TAC o SPECL [`w1:B->bool`; `t:complex`]) THEN
        (ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);
        USE_THEN "A" (MP_TAC o SPECL [`w2:B->bool`; `t:complex`]) THEN
        (ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]])];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`e:real`; `r:(B->bool)->real`; `a:(B->bool)->complex->complex`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [pv 1 `w:B->bool` ACCEPT_TAC; pv 2 `w:B->bool` ACCEPT_TAC;
      pv 4 `w:B->bool` ACCEPT_TAC];
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th ->
      USE_THEN "C2" (fun c2 -> MP_TAC(MATCH_MP c2 th))) THEN
    SIMP_TAC[];
    USE_THEN "DJ" ACCEPT_TAC;
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN pv 9 `w:B->bool` ACCEPT_TAC;
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th ->
      USE_THEN "A" (fun ath -> MP_TAC(MATCH_MP ath th))) THEN
    SIMP_TAC[];
    USE_THEN "U" ACCEPT_TAC;
    USE_THEN "ZE" ACCEPT_TAC;
    USE_THEN "CT" ACCEPT_TAC;
    USE_THEN "EX" ACCEPT_TAC]);;

(* ========================================================================= *)
(* Chart balls on which the differentials have primitives.                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A function g that is regular at the place v is regular at all points of a *)
(* chart ball around v, and the ball can be taken inside the chart image of  *)
(* any given open set W around v.                                            *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_REGULAR_BALL = prove
 (`!(l:B ring) (h:complex->B) tp src cmap cinv (v:B->bool) (g:B)
    (W:(B->bool)->bool).
     field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
     curve_complex_charts l h (tp,src,cmap,cinv) /\
     curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
     curve_place (complex_ring,l) h v /\ g IN ring_carrier l /\ g IN v /\
     open_in tp W /\ v IN W
     ==> ?d. &0 < d /\
             !z. z IN ball(cmap v v,d)
                 ==> z IN IMAGE (cmap v) (src v) /\
                     curve_place (complex_ring,l) h (cinv v z) /\
                     cinv v z IN src v /\ cmap v (cinv v z) = z /\
                     cinv v z IN W /\ g IN cinv v z`,
  REPEAT GEN_TAC THEN INTRO_TAC "fe co ch mer pl gc gv op vw" THEN
  USE_THEN "ch" (STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [curve_complex_charts]) THEN
  SUBGOAL_THEN `(v:B->bool) IN topspace tp` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `v:B->bool`]
    COMPLEX_CHARTED_SPACE_CHART) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "os")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ci")
     (LABEL_TAC "cm"))))) THEN
  MP_TAC(ISPECL [`tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `v:B->bool`;
                 `(W:(B->bool)->bool) INTER
                  (src:(B->bool)->(B->bool)->bool) v`]
    COMPLEX_CHARTED_SPACE_OPEN_IMAGE) THEN
  ASM_SIMP_TAC[OPEN_IN_INTER; INTER_SUBSET] THEN
  REWRITE_TAC[OPEN_CONTAINS_BALL] THEN
  DISCH_THEN(MP_TAC o SPEC `(cmap:(B->bool)->(B->bool)->complex) v v`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_IMAGE; IN_INTER] THEN EXISTS_TAC `v:B->bool` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `d1:real`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d1")))] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
                 `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `v:B->bool`; `g:B`]
    CURVE_COMPLEX_CHARTS_EVENTUALLY_MEM) THEN
  ASM_REWRITE_TAC[EVENTUALLY_AT] THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d2"))) THEN
  EXISTS_TAC `min (d1:real) d2` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_BALL; REAL_LT_MIN] THEN
  STRIP_TAC THEN
  USE_THEN "d1" (MP_TAC o SPEC `z:complex` o
    REWRITE_RULE[SUBSET; IN_BALL]) THEN
  ASM_REWRITE_TAC[IN_IMAGE; IN_INTER] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B->bool`
    (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)) THEN
  USE_THEN "ci" (fun th -> REWRITE_TAC[MATCH_MP th
    (ASSUME `(y:B->bool) IN (src:(B->bool)->(B->bool)->bool) v`)]) THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `y:B->bool` THEN ASM_REWRITE_TAC[];
    USE_THEN "os" (MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    ASM_CASES_TAC `(y:B->bool) = v` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "d2" (MP_TAC o
      SPEC `(cmap:(B->bool)->(B->bool)->complex) v y`) THEN
    USE_THEN "ci" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(y:B->bool) IN (src:(B->bool)->(B->bool)->bool) v`)]) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[GSYM DIST_NZ] THEN CONJ_TAC THENL
       [DISCH_TAC THEN
        USE_THEN "ci" (fun th ->
          MP_TAC(MATCH_MP th
           (ASSUME `(y:B->bool) IN (src:(B->bool)->(B->bool)->bool) v`)) THEN
          MP_TAC(MATCH_MP th
           (ASSUME `(v:B->bool) IN (src:(B->bool)->(B->bool)->bool) v`))) THEN
        ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
        ONCE_REWRITE_TAC[DIST_SYM] THEN FIRST_ASSUM ACCEPT_TAC];
      SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Every place v has, inside any open set W around it, a chart ball of some  *)
(* radius rho on which the uniformizer of v and the coefficients of the      *)
(* regular differentials b i with respect to it are regular, and on which    *)
(* the b i read in the chart at v have primitives Phi i.                     *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_GOOD_BALL = prove
 (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (n:num)
    (b:num->(B->B)->bool) (v:B->bool) (W:(B->bool)->bool).
     field_extension (complex_ring,l) h /\
     transcendental_over (complex_ring,l) h x /\
     finite_extension
      (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
       l) I /\
     curve_over (complex_ring,l) h /\
     curve_complex_charts l h (tp,src,cmap,cinv) /\
     complex_manifold (tp,src,cmap,cinv) /\
     compact_space tp /\ hausdorff_space tp /\
     curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
     (!i. i < n
          ==> b i IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
              !w. curve_place (complex_ring,l) h w
                  ==> ?g. g IN w /\
                          b i = SND(kahler_module (complex_ring,l) h) g
                                 (kahler_d (complex_ring,l) h
                                   (curve_uniformizer l w))) /\
     curve_place (complex_ring,l) h v /\ open_in tp W /\ v IN W
     ==> ?rho (Phi:num->complex->complex).
           &0 < rho /\ curve_place (complex_ring,l) h v /\
           ball(cmap v v,rho) SUBSET IMAGE (cmap v) (src v) /\
           (!y. y IN ball(cmap v v,rho)
                ==> curve_place (complex_ring,l) h (cinv v y) /\
                    cinv v y IN src v /\ cmap v (cinv v y) = y /\
                    curve_uniformizer l v IN cinv v y /\
                    !i. i < n
                        ==> curve_kahler_coeff (complex_ring,l) h
                             (curve_uniformizer l v) (b i) IN cinv v y) /\
           (!y. y IN ball(cmap v v,rho) ==> cinv v y IN W) /\
           (!i y. i < n /\ y IN ball(cmap v v,rho)
                  ==> (Phi i has_complex_derivative
                       curve_read_differential l h (tp,src,cmap,cinv) v
                        (b i) y) (at y))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe tr fin co ch man cpt hd mer reg pl op vw" THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v:B->bool`]
    CURVE_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> curve_kahler_coeff (complex_ring,l) (h:complex->B)
             (curve_uniformizer l v) ((b:num->(B->B)->bool) i) IN v`
  (LABEL_TAC "cv") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v:B->bool`;
      `curve_kahler_coeff (complex_ring,l) (h:complex->B)
        (curve_uniformizer l v) ((b:num->(B->B)->bool) i)`]
      CURVE_PLACE_MEM_ORD_ZERO) THEN
    ASM_REWRITE_TAC[CURVE_KAHLER_COEFF_IN_CARRIER] THEN
    DISCH_THEN SUBST1_TAC THEN DISJ2_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `x:B`]
      CURVE_REGULAR_DIFF_AT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION; PERFECT_FIELD_CHAR_0;
                   RING_CHAR_COMPLEX_RING; FIELD_COMPLEX_RING] THEN
      USE_THEN "tr" (ACCEPT_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER);
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`v:B->bool`; `(b:num->(B->B)->bool) i`]) THEN
    USE_THEN "reg" (fun th ->
      let th1 = MATCH_MP th (ASSUME `(i:num) < n`) in
      ASM_REWRITE_TAC[CONJUNCT1 th1] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC(CONJUNCT2 th1) THEN ASM_REWRITE_TAC[]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
    `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `v:B->bool`;
    `curve_uniformizer l (v:B->bool)`; `W:(B->bool)->bool`]
    CURVE_CHART_REGULAR_BALL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `d0:real`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d0")))] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ?d. &0 < d /\
                !z. z IN ball(cmap v v,d)
                    ==> curve_kahler_coeff (complex_ring,l) (h:complex->B)
                         (curve_uniformizer l v) ((b:num->(B->B)->bool) i) IN
                        (cinv:(B->bool)->complex->(B->bool)) v z`
  MP_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `v:B->bool`;
      `curve_kahler_coeff (complex_ring,l) (h:complex->B)
        (curve_uniformizer l v) ((b:num->(B->B)->bool) i)`;
      `W:(B->bool)->bool`] CURVE_CHART_REGULAR_BALL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[CURVE_KAHLER_COEFF_IN_CARRIER] THEN
      USE_THEN "cv" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `d:real` THEN ASM_SIMP_TAC[]];
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
    REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `dd:num->real` THEN DISCH_THEN(LABEL_TAC "dd")] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ?prim e.
              &0 < e /\
              !z. norm(z - cmap v v) < e
                  ==> (prim has_complex_derivative
                       curve_read_differential l (h:complex->B)
                        (tp,src,cmap,cinv) v ((b:num->(B->B)->bool) i) z)
                      (at z)`
  MP_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `(b:num->(B->B)->bool) i`;
      `\t:real. (v:B->bool)`] CURVE_PRIMITIVE_ALONG_REGULAR) THEN
    ANTS_TAC THENL
     [USE_THEN "reg" (fun th -> ASM_REWRITE_TAC
       [PATH_IN_CONST; MATCH_MP th (ASSUME `(i:num) < n`)]) THEN
      USE_THEN "ch" (fun th -> REWRITE_TAC
       [CONJUNCT1(GEN_REWRITE_RULE I [curve_complex_charts] th);
        IN_ELIM_THM]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `pr:real->complex` MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[curve_primitive_along] THEN
    DISCH_THEN(MP_TAC o SPEC `&0:real`) THEN
    REWRITE_TAC[IN_REAL_INTERVAL; REAL_POS; REAL_LE_REFL] THEN
    DISCH_THEN(X_CHOOSE_THEN `prim:complex->complex`
     (X_CHOOSE_THEN `e:real` (X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC [`prim:complex->complex`; `e:real`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `Phi:num->complex->complex`
     (X_CHOOSE_THEN `ep:num->real` (LABEL_TAC "pp")) o
     REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
  MP_TAC(ISPECL [`\i:num. min ((dd:num->real) i) (ep i)`; `{i:num | i < n}`]
    LOWER_BOUND_FINITE_SET_REAL_POS) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; REAL_LT_MIN; REAL_LE_MIN] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `d3:real`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d3")))] THEN
  MAP_EVERY EXISTS_TAC
   [`min (d0:real) d3`; `Phi:num->complex->complex`] THEN
  ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  SUBGOAL_THEN
   `!y. y IN ball((cmap:(B->bool)->(B->bool)->complex) v v,min d0 d3)
        ==> y IN ball(cmap v v,d0) /\ dist(cmap v v,y) < d3`
  (LABEL_TAC "in") THENL
   [REWRITE_TAC[IN_BALL; REAL_LT_MIN] THEN SIMP_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:complex` THEN
    DISCH_THEN(fun th ->
      USE_THEN "in" (fun i -> MP_TAC(CONJUNCT1(MATCH_MP i th)))) THEN
    DISCH_THEN(fun th -> USE_THEN "d0" (fun d -> MP_TAC(MATCH_MP d th))) THEN
    SIMP_TAC[];
    X_GEN_TAC `y:complex` THEN
    DISCH_THEN(fun th ->
      USE_THEN "in" (fun i -> STRIP_ASSUME_TAC(MATCH_MP i th))) THEN
    USE_THEN "d0" (fun d -> FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP d)) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "dd" (fun th ->
      MATCH_MP_TAC(CONJUNCT2(MATCH_MP th (ASSUME `(i:num) < n`)))) THEN
    REWRITE_TAC[IN_BALL] THEN
    USE_THEN "d3" (fun th ->
      MP_TAC(CONJUNCT1(MATCH_MP th (ASSUME `(i:num) < n`)))) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_binary "real_lt" o concl)) THEN
    REAL_ARITH_TAC;
    X_GEN_TAC `y:complex` THEN
    DISCH_THEN(fun th ->
      USE_THEN "in" (fun i -> MP_TAC(CONJUNCT1(MATCH_MP i th)))) THEN
    DISCH_THEN(fun th -> USE_THEN "d0" (fun d -> MP_TAC(MATCH_MP d th))) THEN
    SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`i:num`; `y:complex`] THEN STRIP_TAC THEN
    USE_THEN "pp" (fun th ->
      MATCH_MP_TAC(CONJUNCT2(MATCH_MP th (ASSUME `(i:num) < n`)))) THEN
    FIRST_X_ASSUM(fun th ->
      USE_THEN "in" (fun i -> MP_TAC(CONJUNCT2(MATCH_MP i th)))) THEN
    USE_THEN "d3" (fun th ->
      MP_TAC(CONJUNCT2(MATCH_MP th (ASSUME `(i:num) < n`)))) THEN
    CONV_TAC NORM_ARITH]);;

(* ------------------------------------------------------------------------- *)
(* Two charts. Let w = cinv v a be a point of a chart ball of v on which the *)
(* b i have primitives Phi i, and let Psi i be primitives on a chart ball of *)
(* w. Near the centre of the chart at w the transition to the chart at v is  *)
(* within e of a, and the differences of the Phi i along it are the          *)
(* differences of the Psi i: both are primitives of b i read at w            *)
(* (CURVE_READ_DIFFERENTIAL_CHART_CHANGE and the chain rule), and two        *)
(* primitives on a ball differ by a constant. The transition back is         *)
(* continuous at a.                                                          *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_PRIMITIVE_COMPARE = prove
 (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (n:num)
    (b:num->(B->B)->bool) (v:B->bool) r (Phi:num->complex->complex) a
    (w:B->bool) r' (Psi:num->complex->complex) e.
     field_extension (complex_ring,l) h /\
     transcendental_over (complex_ring,l) h x /\
     finite_extension
      (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
       l) I /\
     curve_over (complex_ring,l) h /\
     curve_complex_charts l h (tp,src,cmap,cinv) /\
     complex_manifold (tp,src,cmap,cinv) /\
     compact_space tp /\ hausdorff_space tp /\
     curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
     (!i. i < n
          ==> b i IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
              !w. curve_place (complex_ring,l) h w
                  ==> ?g. g IN w /\
                          b i = SND(kahler_module (complex_ring,l) h) g
                                 (kahler_d (complex_ring,l) h
                                   (curve_uniformizer l w))) /\
     &0 < r /\ curve_place (complex_ring,l) h v /\
     ball(cmap v v,r) SUBSET IMAGE (cmap v) (src v) /\
     (!y. y IN ball(cmap v v,r)
          ==> curve_place (complex_ring,l) h (cinv v y) /\
              cinv v y IN src v /\ cmap v (cinv v y) = y /\
              curve_uniformizer l v IN cinv v y /\
              !i. i < n
                  ==> curve_kahler_coeff (complex_ring,l) h
                       (curve_uniformizer l v) (b i) IN cinv v y) /\
     (!i y. i < n /\ y IN ball(cmap v v,r)
            ==> (Phi i has_complex_derivative
                 curve_read_differential l h (tp,src,cmap,cinv) v (b i) y)
                (at y)) /\
     a IN ball(cmap v v,r) /\ w = cinv v a /\
     &0 < r' /\ curve_place (complex_ring,l) h w /\
     ball(cmap w w,r') SUBSET IMAGE (cmap w) (src w) /\
     (!y. y IN ball(cmap w w,r')
          ==> curve_place (complex_ring,l) h (cinv w y) /\
              cinv w y IN src w /\ cmap w (cinv w y) = y /\
              curve_uniformizer l w IN cinv w y /\
              !i. i < n
                  ==> curve_kahler_coeff (complex_ring,l) h
                       (curve_uniformizer l w) (b i) IN cinv w y) /\
     (!i y. i < n /\ y IN ball(cmap w w,r')
            ==> (Psi i has_complex_derivative
                 curve_read_differential l h (tp,src,cmap,cinv) w (b i) y)
                (at y)) /\
     &0 < e
     ==> (?d. &0 < d /\ d <= r' /\
              !z. z IN ball(cmap w w,d)
                  ==> cinv w z IN src v /\
                      cmap v (cinv w z) IN ball(cmap v v,r) /\
                      norm(cmap v (cinv w z) - a) < e /\
                      !i. i < n
                          ==> Phi i (cmap v (cinv w z)) - Phi i a =
                              Psi i z - Psi i (cmap w w)) /\
         (?d. &0 < d /\
              !y. norm(y - a) < d
                  ==> y IN ball(cmap v v,r) /\ cinv v y IN src w /\
                      norm(cmap w (cinv v y) - cmap w w) < e)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC
   "fe tr fin co ch man cpt hd mer reg rv plv subv gdv prv ain weq rw plw \
    subw gdw prw epos" THEN
  USE_THEN "gdv" (MP_TAC o SPEC `a:complex`) THEN
  (ANTS_TAC THENL [USE_THEN "ain" ACCEPT_TAC; ALL_TAC]) THEN
  REMOVE_THEN "weq" (fun th -> REWRITE_TAC[GSYM th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "wv")
   (CONJUNCTS_THEN2 (LABEL_TAC "cvw") (CONJUNCTS_THEN2 (LABEL_TAC "uw")
     (LABEL_TAC "cow"))))) THEN
  USE_THEN "ch" (STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [curve_complex_charts]) THEN
  SUBGOAL_THEN `(v:B->bool) IN topspace tp /\ (w:B->bool) IN topspace tp`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `v:B->bool`]
    COMPLEX_CHARTED_SPACE_CHART) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "osv")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "civ")
     (LABEL_TAC "cmv"))))) THEN
  MP_TAC(ISPECL [`tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `w:B->bool`]
    COMPLEX_CHARTED_SPACE_CHART) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "osw")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ciw")
     (LABEL_TAC "cmw"))))) THEN
  SUBGOAL_THEN
   `(cinv:(B->bool)->complex->(B->bool)) w
     ((cmap:(B->bool)->(B->bool)->complex) w w) = w /\
    cinv v (a:complex) = w`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "ciw" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "cvw" (SUBST1_TAC o SYM) THEN USE_THEN "civ" MATCH_MP_TAC THEN
      USE_THEN "wv" ACCEPT_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
                   `cmap:(B->bool)->(B->bool)->complex`;
                   `cinv:(B->bool)->complex->(B->bool)`; `v:B->bool`;
                   `w:B->bool`; `w:B->bool`; `e:real`]
      COMPLEX_MANIFOLD_TRANSITION_BALL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "cvw" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(X_CHOOSE_THEN `d1:real`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "t2"))) THEN
    EXISTS_TAC
     `min (d1:real)
          (r - dist((cmap:(B->bool)->(B->bool)->complex) v v,a))` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[REAL_LT_MIN; REAL_SUB_LT] THEN
      USE_THEN "ain" MP_TAC THEN REWRITE_TAC[IN_BALL];
      ALL_TAC] THEN
    X_GEN_TAC `y:complex` THEN REWRITE_TAC[REAL_LT_MIN] THEN STRIP_TAC THEN
    USE_THEN "t2" (MP_TAC o SPEC `y:complex`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_BALL] THEN
      UNDISCH_TAC `norm(y - a:complex) < d1` THEN CONV_TAC NORM_ARITH;
      ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[IN_BALL] THEN
    FIRST_X_ASSUM(MP_TAC o check
     (fun th -> is_binary "real_lt" (concl th) &&
                is_binary "real_sub" (rand(concl th)))) THEN
    CONV_TAC NORM_ARITH] THEN
  MP_TAC(ISPECL [`tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
                 `cmap:(B->bool)->(B->bool)->complex`;
                 `cinv:(B->bool)->complex->(B->bool)`; `w:B->bool`;
                 `v:B->bool`; `w:B->bool`;
                 `min (e:real)
                      (r - dist((cmap:(B->bool)->(B->bool)->complex) v v,a))`]
    COMPLEX_MANIFOLD_TRANSITION_BALL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_MIN; REAL_SUB_LT] THEN
    USE_THEN "ain" MP_TAC THEN REWRITE_TAC[IN_BALL];
    ALL_TAC] THEN
  USE_THEN "cvw" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "t1"))) THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ?e'. &0 < e' /\
                 !z. norm(z - cmap w w) < e'
                     ==> curve_read_differential l (h:complex->B)
                          (tp,src,cmap,cinv) w ((b:num->(B->B)->bool) i) z =
                         curve_read_differential l h (tp,src,cmap,cinv) v
                          (b i) (cmap v (cinv w z)) *
                         complex_derivative (\y. cmap v (cinv w y)) z`
  MP_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `(b:num->(B->B)->bool) i`;
      `v:B->bool`; `w:B->bool`] CURVE_READ_DIFFERENTIAL_CHART_CHANGE) THEN
    ANTS_TAC THENL
     [USE_THEN "reg" (fun th -> ASM_REWRITE_TAC
       [CONJUNCT1(MATCH_MP th (ASSUME `(i:num) < n`))]) THEN
      USE_THEN "cow" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(X_CHOOSE_THEN `e':real` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `e':real` THEN ASM_SIMP_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `ee:num->real` (LABEL_TAC "cc") o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
  MP_TAC(ISPECL [`ee:num->real`; `{i:num | i < n}`]
    LOWER_BOUND_FINITE_SET_REAL_POS) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `d3:real`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d3")))] THEN
  EXISTS_TAC `min (r':real) (min d1 d3)` THEN
  ASM_REWRITE_TAC[REAL_LT_MIN; REAL_MIN_LE; REAL_LE_REFL] THEN
  SUBGOAL_THEN
   `!z. z IN ball((cmap:(B->bool)->(B->bool)->complex) w w,
                  min r' (min d1 d3))
        ==> z IN ball(cmap w w,r') /\ z IN ball(cmap w w,d1) /\
            dist(cmap w w,z) < d3`
  (LABEL_TAC "in") THENL
   [REWRITE_TAC[IN_BALL; REAL_LT_MIN] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ball((cmap:(B->bool)->(B->bool)->complex) w w,d1)
        ==> (cmap:(B->bool)->(B->bool)->complex) v
              ((cinv:(B->bool)->complex->(B->bool)) w z) IN
            ball(cmap v v,r) /\
            norm(cmap v (cinv w z) - a) < e`
  (LABEL_TAC "Tz") THENL
   [X_GEN_TAC `z:complex` THEN
    DISCH_THEN(fun th -> USE_THEN "t1" (fun t -> MP_TAC(MATCH_MP t th))) THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    USE_THEN "ain" MP_TAC THEN REWRITE_TAC[IN_BALL; REAL_LT_MIN] THEN
    CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  USE_THEN "in" (fun i -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP i)) THEN
  USE_THEN "t1" (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP t)) THEN
  USE_THEN "Tz" (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP t)) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\z:complex. (Phi:num->complex->complex) i
                  ((cmap:(B->bool)->(B->bool)->complex) v
                    ((cinv:(B->bool)->complex->(B->bool)) w z)) -
                 (Psi:num->complex->complex) i z`;
    `\z:complex. curve_read_differential (l:B ring) (h:complex->B)
                  ((tp:(B->bool)topology),(src:(B->bool)->(B->bool)->bool),
                   (cmap:(B->bool)->(B->bool)->complex),
                   (cinv:(B->bool)->complex->(B->bool)))
                  w ((b:num->(B->B)->bool) i) z -
                 curve_read_differential l h (tp,src,cmap,cinv) w (b i) z`;
    `(cmap:(B->bool)->(B->bool)->complex) w w`;
    `min (r':real) (min d1 d3)`]
    HAS_COMPLEX_DERIVATIVE_ZERO_PUNCTURED_BALL_CONSTANT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING] THEN
  CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[COMPLEX_SUB_REFL]] THEN
  X_GEN_TAC `t:complex` THEN DISCH_TAC THEN
  USE_THEN "in" (fun i -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP i)) THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_SUB THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[ETA_AX] THEN USE_THEN "prw" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]] THEN
  USE_THEN "cc" (fun th -> MP_TAC(SPEC `t:complex`
    (CONJUNCT2(MATCH_MP th (ASSUME `(i:num) < n`))))) THEN
  ANTS_TAC THENL
   [USE_THEN "d3" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(i:num) < n`))) THEN
    UNDISCH_TAC `dist((cmap:(B->bool)->(B->bool)->complex) w w,t) < d3` THEN
    CONV_TAC NORM_ARITH;
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`\y:complex. (cmap:(B->bool)->(B->bool)->complex) v
                  ((cinv:(B->bool)->complex->(B->bool)) w y)`;
    `(Phi:num->complex->complex) i`;
    `complex_derivative
      (\y:complex. (cmap:(B->bool)->(B->bool)->complex) v
                    ((cinv:(B->bool)->complex->(B->bool)) w y)) t`;
    `curve_read_differential (l:B ring) (h:complex->B)
      ((tp:(B->bool)topology),(src:(B->bool)->(B->bool)->bool),
       (cmap:(B->bool)->(B->bool)->complex),
       (cinv:(B->bool)->complex->(B->bool)))
      v ((b:num->(B->B)->bool) i) (cmap v (cinv w t))`;
    `t:complex`] COMPLEX_DIFF_CHAIN_AT) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
    USE_THEN "t1" (fun t1 ->
      FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP t1 th))) THEN
    SIMP_TAC[];
    USE_THEN "prv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "Tz" (fun tz ->
      FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP tz th))) THEN
    SIMP_TAC[]]);;

the_interface := curvelocalabel_saved_interface;;
type_invention_error := curvelocalabel_saved_tie;;
