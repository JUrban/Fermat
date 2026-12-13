(* ========================================================================= *)
(* The decay of the periodized slice of a test function on Siegel sets.      *)
(*                                                                           *)
(* For a factorizable test function f on GL2 of the adeles of a number       *)
(* field k, a finite set t of matrices and y in GL2(A), x in a Siegel union  *)
(* (cuspspectral.ml: the right translates by t of a centre-cut Siegel set),  *)
(* put, with n(v) the unipotent matrix (1 v; 0 1),                           *)
(*                                                                           *)
(*   D(x,y) = sum over b in k of f(x^-1 n(b) y)                              *)
(*            - vol^-1 * integral over the adeles of f(x^-1 n(v) y) dv       *)
(*                                                                           *)
(* (the form of the hypothesis of NORM_INTEGRAL_MUL_LE_MUL_SET_INTEGRAL_     *)
(* NORM_OF_IS_CUSPIDAL_FN of FLT/cuspunfold.ml). The main theorems:          *)
(*                                                                           *)
(*   GPS_SLICE_DECAY         |D(x,y)| * (1 + H(x)) rpow m is bounded for x   *)
(*                           in the Siegel union and all y, for every real   *)
(*                           m (H = adelic_height).                          *)
(*   GPS_SIEGEL_IWASAWA      x = n(s) diag(a1,a2) ku x0 with x0 in t, ku in  *)
(*   GPS_CENTRE_CUT_IWASAWA  the maximal compact subgroup, s archimedean     *)
(*                           with |s_e| <= |u|, a1 and a2 ideles with finite *)
(*                           part 1 and real positive archimedean            *)
(*                           components, c <= a1/a2, d1 <= a1 a2 <= d2, and  *)
(*                           H(n(s) diag(a1,a2) ku) = N(a1)/N(a2).           *)
(*   GPS_SLICE_DECAY_IWASAWA the decay for x in this form.                   *)
(*   GPS_SLICE_LATTICE_SUM   the sum over nonzero b in k of the transforms   *)
(*                           of v |-> f(g1 n(v) g2) at r * b is at most      *)
(*                           bd / (1 + N(r))^n, uniformly for g1, g2 in      *)
(*                           compact sets and real r with r_e >= c > 0.      *)
(*   GPS_SLICE_FOURIER_DECAY the transform of the slice at w decays to any   *)
(*                           order in every archimedean coordinate of w.     *)
(*   GPS_SLICE_FOURIER_SUPPORT  on the lattice the transform is supported    *)
(*                           in a fractional ideal.                          *)
(*   GPS_ARCH_SLICE_DIFFERENCE_BOUND, GPS_FIN_SLICE_INVARIANT  the two       *)
(*                           local inputs: m-th differences of the           *)
(*                           archimedean slice; invariance of the finite     *)
(*                           slice under d * Ohat.                           *)
(*                                                                           *)
(* The proof: Poisson summation over k (ADELIC_SCHWARTZ_BRUHAT_POISSON_      *)
(* SUMMATION_NONZERO of FLT/adelicpoissonsb.ml) turns D into vol^-1 times    *)
(* the sum over b <> 0 of the transforms of the slice v |-> f(x^-1 n(v) y);  *)
(* by the conjugation identity GPS_SLICE_CONJUGATION this slice is a         *)
(* dilated translate of a slice with the two matrices in compact sets, and   *)
(* the lattice sum is estimated by GPS_SLICE_LATTICE_SUM. There are no real  *)
(* coordinates on the infinite adeles (no type has the degree of k as its    *)
(* dimension), so the decay of the transform is proved intrinsically, with   *)
(* finite differences of order m in place of m integrations by parts: if     *)
(* psi(x0 w) = -1 then the transform at w of the m-th difference with step   *)
(* x0 is 2^m times the transform (GPS_ADELIC_DIFFERENCE_FOURIER), and the    *)
(* m-th difference is small by ITERATED_DIFFERENCE_BOUND of                  *)
(* Multivariate/iterated_differences.ml.                                     *)
(*                                                                           *)
(* type_invention_error is switched off before every needs line (files leave *)
(* it on, and library files that invent type variables then                  *)
(* fail to load) and put back after the last one. The file pins the numeral  *)
(* priority to the reals after its needs lines and restores the interface    *)
(* at the end.                                                               *)
(* ========================================================================= *)

let cbd_gps_slice_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/adelicpoissonsb.ml";;
type_invention_error := false;;
needs "FLT/adelic_height_compact.ml";;
type_invention_error := false;;
needs "FLT/unipotentslice.ml";;
type_invention_error := false;;
needs "Multivariate/iterated_differences.ml";;
type_invention_error := cbd_gps_slice_saved_tie;;

let cbd_gps_slice_saved_interface = !the_interface;;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Integrals of functions with support in a set of                           *)
(* finite measure; iterated differences along a flow; the unipotent slices   *)
(* that meet a compact set of GL2.                                           *)
(* ------------------------------------------------------------------------- *)

(* A bounded integrable function that vanishes off a set of finite       *)
(* measure: the norm of its integral (after MEASURE_INTEGRAL_NORM_BOUND   *)
(* of FLT/automorphic.ml, which is the case s = the carrier).             *)
let GPS_MEASURE_INTEGRAL_NORM_BOUND_SUPPORT = prove
 (`!m (h:A->complex) b s.
        s IN measure_finite m /\ measure_integrable m h /\
        (!x. x IN measure_carrier m ==> norm(h x) <= b) /\
        (!x. x IN measure_carrier m /\ ~(x IN s) ==> h x = Cx(&0))
        ==> norm(measure_integral m h) <= &2 * b * measure_value m s`,
  let NNEG = prove
   (`!m (f:A->real).
          (!x. x IN measure_carrier m ==> &0 <= f x) /\
          measure_real_integrable m f
          ==> &0 <= measure_real_integral m f`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MEASURE_REAL_INTEGRABLE_POS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_POS] THEN
    MATCH_MP_TAC REAL_INTEGRAL_POS THEN
    ASM_SIMP_TAC[MEASURE_VALUE_POS]) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= dimindex(:2)
        ==> abs(measure_integral m (h:A->complex)$i) <=
            b * measure_value m (s:A->bool)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `h:A->complex`; `i:num`]
      MEASURE_INTEGRAL_COMPONENT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `s:A->bool`; `b:real`]
      MEASURE_REAL_INTEGRAL_INDICATOR_CONST) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`m:A measure_space`;
      `\x:A. if x IN s then (b:real) else &0`;
      `\x. (h:A->complex) x$i`] MEASURE_REAL_INTEGRAL_SUB)) THEN
    MP_TAC(BETA_RULE(ISPECL [`m:A measure_space`;
      `\x:A. if x IN s then (b:real) else &0`;
      `\x. (h:A->complex) x$i`] MEASURE_REAL_INTEGRAL_ADD)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!x. x IN measure_carrier m
          ==> abs((h:A->complex) x$i) <= (if x IN s then b else &0)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC `norm((h:A->complex) x)` THEN
        ASM_SIMP_TAC[COMPONENT_LE_NORM];
        ASM_SIMP_TAC[] THEN
        REWRITE_TAC[GSYM COMPLEX_VEC_0; VEC_COMPONENT; REAL_ABS_NUM;
                    REAL_LE_REFL]];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL [`m:A measure_space`;
      `\x. (if x IN s then (b:real) else &0) + (h:A->complex) x$i`] NNEG)) THEN
    MP_TAC(BETA_RULE(ISPECL [`m:A measure_space`;
      `\x. (if x IN s then (b:real) else &0) - (h:A->complex) x$i`] NNEG)) THEN
    ASM_SIMP_TAC[REAL_ARITH
      `abs(y:real) <= c ==> &0 <= c - y /\ &0 <= c + y`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum(1..dimindex(:2)) (\i. abs(measure_integral m (h:A->complex)$i))` THEN
  REWRITE_TAC[NORM_LE_L1] THEN REWRITE_TAC[DIMINDEX_2; SUM_2] THEN
  MATCH_MP_TAC(REAL_ARITH `(x:real) <= c /\ y <= c ==> x + y <= &2 * c`) THEN
  CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[DIMINDEX_2] THEN ARITH_TAC);;

(* Iterated differences along a map tr and along the flow fl of which   *)
(* tr is the time t map.                                                 *)
let GPS_ITER_DIFFERENCE_FLOW = prove
 (`!(tr:X->X) (fl:real^1->X->X) (t:real^1) (dom:X->bool).
        (!s x. x IN dom ==> tr(fl s x) = fl (s + t) x)
        ==> !m (ph:X->real^N) x s.
              x IN dom
              ==> ITER m (\u v. u v - u(tr v)) ph (fl s x) =
                  ITER m (\h s. h s - h(s + t)) (\s. ph(fl s x)) s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[ITER] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* An iterated difference vanishes where all the translates vanish.      *)
let GPS_ITER_DIFFERENCE_SUPPORT = prove
 (`!(tr:X->X) m (ph:X->real^N) x.
        ~(ITER m (\u v. u v - u(tr v)) ph x = vec 0)
        ==> ?j. j <= m /\ ~(ph(ITER j tr x) = vec 0)`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ITER] THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `0` THEN
    ASM_REWRITE_TAC[ITER; LE_REFL];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP (MESON[VECTOR_SUB_EQ]
   `~(a - b:real^N = vec 0) ==> ~(a = vec 0) \/ ~(b = vec 0)`)) THEN
  DISCH_THEN(DISJ_CASES_THEN (ANTE_RES_THEN MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    EXISTS_TAC `SUC j` THEN ASM_REWRITE_TAC[ITER_ALT; LE_SUC]]);;

(* Iterated differences of a complex multiple.                           *)
let GPS_ITER_DIFFERENCE_COMPLEX_RMUL = prove
 (`!(t:real^1) m (h:real^1->complex) c.
        ITER m (\h s. h s - h(s + t)) (\s. h s * c) =
        (\s. ITER m (\h s. h s - h(s + t)) h s * c)`,
  GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[ITER; ETA_AX] THEN
  REWRITE_TAC[FUN_EQ_THM; COMPLEX_SUB_RDISTRIB]);;

(* The unipotent slices s |-> g1 * n(s) * g2 that meet a compact set c,   *)
(* with g1 and g2 in compact sets, live in one compact set (the uniform    *)
(* form of GL2_UNIPOTENT_SLICE_COMPACT_SUPPORT of FLT/unipotentslice.ml).  *)
let GL2_UNIPOTENT_SLICE_UNIFORM_COMPACT = prove
 (`!(r:A ring) (top:A topology) q1 q2 c.
     topological_ring r top /\
     compact_in (general_linear_topology r top:(A^2^2)topology) q1 /\
     compact_in (general_linear_topology r top:(A^2^2)topology) q2 /\
     compact_in (general_linear_topology r top:(A^2^2)topology) c
     ==> ?ks. compact_in top ks /\
             !g1 g2 s.
               g1 IN q1 /\ g2 IN q2 /\ s IN ring_carrier r /\
               group_mul (general_linear_group r)
                 (group_mul (general_linear_group r) g1
                   (ring_mat2 (ring_1 r) s (ring_0 r) (ring_1 r)))
                 g2 IN c
               ==> s IN ks`,
  REWRITE_TAC[topological_ring] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `topological_group (general_linear_group r:(A^2^2)group)
                      (general_linear_topology r top)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN ring_carrier r
        ==> ring_mat2 (ring_1 r) s (ring_0 r) (ring_1 r) IN
            group_carrier(general_linear_group r:(A^2^2)group)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `top:A topology`]
      CONTINUOUS_MAP_GL2_UNIPOTENT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET;
                    FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(q1:A^2^2->bool) SUBSET group_carrier(general_linear_group r) /\
    (q2:A^2^2->bool) SUBSET group_carrier(general_linear_group r) /\
    (c:A^2^2->bool) SUBSET group_carrier(general_linear_group r)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    REWRITE_TAC[GSYM TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    MATCH_MP_TAC COMPACT_IN_SUBSET_TOPSPACE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `glr = general_linear_group (r:A ring):(A^2^2)group` THEN
  EXISTS_TAC
   `IMAGE (\p:A^2^2#A^2^2#A^2^2.
             (group_mul glr (group_mul glr (group_inv glr (FST p)) (FST(SND
               p)))
                          (group_inv glr (SND(SND p))))$1$2)
          (q1 CROSS c CROSS q2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC
     `prod_topology (general_linear_topology r top:(A^2^2)topology)
       (prod_topology (general_linear_topology r top:(A^2^2)topology)
                      (general_linear_topology r top:(A^2^2)topology))` THEN
    ASM_REWRITE_TAC[COMPACT_IN_CROSS] THEN
    MP_TAC(ISPECL
     [`prod_topology (general_linear_topology r top:(A^2^2)topology)
        (prod_topology (general_linear_topology r top:(A^2^2)topology)
                       (general_linear_topology r top:(A^2^2)topology))`;
      `r:A ring`; `top:A topology`;
      `\p:A^2^2#A^2^2#A^2^2.
          group_mul glr (group_mul glr (group_inv glr (FST p)) (FST(SND p)))
                      (group_inv glr (SND(SND p)))`; `1`; `2`]
     CONTINUOUS_MAP_GENERAL_LINEAR_COMPONENTS) THEN
    REWRITE_TAC[DIMINDEX_2; ARITH] THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    EXPAND_TAC "glr" THEN
    REPEAT((MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL ORELSE
            MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV) THEN
           ASM_REWRITE_TAC[] THEN TRY CONJ_TAC) THEN
    REPEAT((MATCH_MP_TAC CONTINUOUS_MAP_FST_OF ORELSE
            MATCH_MP_TAC CONTINUOUS_MAP_SND_OF) THEN
           REWRITE_TAC[RIGHT_EXISTS_AND_THM; UNWIND_THM1] THEN
           MESON_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_SND;
                     CONTINUOUS_MAP_FST]) THEN
    REWRITE_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g1:A^2^2`; `g2:A^2^2`; `s:A`] THEN STRIP_TAC THEN
  ABBREV_TAC `u = ring_mat2 (ring_1 r) s (ring_0 r) (ring_1 r):A^2^2` THEN
  SUBGOAL_THEN
   `(u:A^2^2) IN group_carrier glr /\ g1 IN group_carrier glr /\
    g2 IN group_carrier glr`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN
  MAP_EVERY EXISTS_TAC
   [`g1:A^2^2`; `group_mul glr (group_mul glr g1 u) (g2:A^2^2)`; `g2:A^2^2`]
     THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_mul glr (group_mul glr (group_inv glr g1)
       (group_mul glr (group_mul glr g1 u) g2)) (group_inv glr g2) = (u:A^2^2)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL; GROUP_MUL_RINV;
                 GROUP_MUL_RID] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
    EXPAND_TAC "u" THEN REWRITE_TAC[RING_MAT2_COMPONENT]]);;

(* ------------------------------------------------------------------------- *)
(* The finite projection of GL2 of the adeles; functions that vanish off a   *)
(* compact set; finite test factors.                                         *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_GL2_ADELE_FINITE = prove
 (`!(k:A ring).
     group_homomorphism
      (general_linear_group(adele_ring
        k):(((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2))group,
       general_linear_group(finite_adele_ring(ring_of_integers k)))
      (ring_matrix_map SND)`,
  GEN_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
  REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_SND]);;

let CONTINUOUS_MAP_GL2_ADELE_FINITE = prove
 (`!(k:A ring).
     number_field k
     ==> continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k):
            (((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2))topology,
           general_linear_topology (finite_adele_ring(ring_of_integers k))
            (finite_adele_topology(ring_of_integers k)))
          (ring_matrix_map SND)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `topspace (finite_adele_topology(ring_of_integers (k:A ring))) =
     ring_carrier (finite_adele_ring(ring_of_integers k)) /\
    topspace (adele_topology k) = ring_carrier (adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REWRITE_RULE[topological_ring]
      TOPOLOGICAL_RING_FINITE_ADELE_RING; TOPSPACE_ADELE_TOPOLOGY;
      DEDEKIND_RING_OF_INTEGERS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY;
               TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPEC `k:A ring` GROUP_HOMOMORPHISM_GL2_ADELE_FINITE) THEN
    REWRITE_TAC[group_homomorphism] THEN SET_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_SND_OF THEN
    EXISTS_TAC `(infinite_adele_topology (k:A ring))` THEN
    REWRITE_TAC[GSYM adele_topology] THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
    `\x:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2). SND((ring_matrix_inv (adele_ring (k:A ring)) x)$i$j)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    X_GEN_TAC
      `x:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)` THEN DISCH_TAC THEN
    MP_TAC(ISPEC `k:A ring` GROUP_HOMOMORPHISM_GL2_ADELE_FINITE) THEN
    DISCH_THEN(MP_TAC o SPEC
      `x:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)` o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT];
    MATCH_MP_TAC CONTINUOUS_MAP_SND_OF THEN
    EXISTS_TAC `(infinite_adele_topology (k:A ring))` THEN
    REWRITE_TAC[GSYM adele_topology] THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY]]);;

(* A function that vanishes off a compact set of a Hausdorff space has    *)
(* compact closed support and, if continuous, is bounded.                 *)
let GPS_COMPACT_SUPPORT_CLOSURE_OF = prove
 (`!(top:X topology) (f:X->complex) c.
     hausdorff_space top /\ compact_in top c /\
     (!x. x IN topspace top /\ ~(x IN c) ==> f x = Cx(&0))
     ==> compact_in top
           (top closure_of {x | x IN topspace top /\ ~(f x = Cx(&0))})`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CLOSED_COMPACT_IN THEN
  EXISTS_TAC `c:X->bool` THEN
  ASM_REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN
  MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN
  ASM_SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN] THEN ASM SET_TAC[]);;

let GPS_COMPACT_SUPPORT_BOUNDED = prove
 (`!(top:X topology) (f:X->complex) c.
     compact_in top c /\ continuous_map (top,euclidean) f /\
     (!x. x IN topspace top /\ ~(x IN c) ==> f x = Cx(&0))
     ==> ?b. &0 <= b /\ !x. x IN topspace top ==> norm(f x) <= b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`top:X topology`; `euclidean:complex topology`; `f:X->complex`;
    `c:X->bool`] IMAGE_COMPACT_IN) THEN
  ASM_REWRITE_TAC[COMPACT_IN_EUCLIDEAN] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b:real` THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  X_GEN_TAC `x:X` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(x:X) IN c` THEN ASM_SIMP_TAC[COMPLEX_NORM_0;
    REAL_LT_IMP_LE]);;

(* A finite test factor: open preimages, compact closed support, bound.   *)
let GPS_FIN_TEST_FACTOR_PROPERTIES = prove
 (`!(k:A ring) fq.
     number_field k /\ is_fin_test_factor k fq
     ==> (!s. open_in (general_linear_topology
       (finite_adele_ring(ring_of_integers k))
       (finite_adele_topology(ring_of_integers
       k)):(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)topology) {x |
       x IN
       (group_carrier(general_linear_group(finite_adele_ring(ring_of_integers
       k)))) /\ fq x IN s}) /\
         compact_in (general_linear_topology
           (finite_adele_ring(ring_of_integers k))
           (finite_adele_topology(ring_of_integers
           k)):(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)topology)
           ((general_linear_topology (finite_adele_ring(ring_of_integers k))
           (finite_adele_topology(ring_of_integers
           k)):(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)topology)
           closure_of {x | x IN
           (group_carrier(general_linear_group(finite_adele_ring(ring_of_integers
           k)))) /\ ~(fq x = Cx(&0))}) /\
         ?b. &0 <= b /\ !x. x IN
           (group_carrier(general_linear_group(finite_adele_ring(ring_of_integers
           k)))) ==> norm(fq x) <= b`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_fin_test_factor; LET_DEF; LET_END_DEF] THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "lc")
   (X_CHOOSE_THEN
     `c:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)->bool`
     STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `hausdorff_space((general_linear_topology
    (finite_adele_ring(ring_of_integers (k:A ring)))
    (finite_adele_topology(ring_of_integers
    k)):(((A->bool)->(num->A->bool)#(num->A->bool)->
    bool)^2^2)topology):((((A->bool)->(num->A->bool)#(num->A->bool)->
    bool)^2^2))topology)` ASSUME_TAC THENL
   [MATCH_MP_TAC HAUSDORFF_SPACE_GENERAL_LINEAR_FINITE_ADELE_TOPOLOGY THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN CONJ_TAC THENL
   [X_GEN_TAC `s:complex->bool` THEN ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN
    X_GEN_TAC `x:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "lc" (MP_TAC o SPEC
      `x:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `v:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)->bool`
     (CONJUNCTS_THEN2 (LABEL_TAC "vo")
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "vc")))) THEN
    EXISTS_TAC `v:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)->bool`
      THEN
    REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `y:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)` THEN
      DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "vo" (MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
      REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "vc" (MP_TAC o SPEC
        `y:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`(general_linear_topology
     (finite_adele_ring(ring_of_integers (k:A ring)))
     (finite_adele_topology(ring_of_integers
     k)):(((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)^2^2)topology):((((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)^2^2))topology`;
     `fq:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)->complex`;
                   `c:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)->
                     bool`] GPS_COMPACT_SUPPORT_CLOSURE_OF) THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    MP_TAC(ISPECL [`(general_linear_topology
      (finite_adele_ring(ring_of_integers (k:A ring)))
      (finite_adele_topology(ring_of_integers
      k)):(((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)^2^2)topology):((((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)^2^2))topology`;
      `fq:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)->complex`;
                   `c:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)->
                     bool`] GPS_COMPACT_SUPPORT_BOUNDED) THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[continuous_map; TOPSPACE_EUCLIDEAN; IN_UNIV;
                TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Projections of a threefold product.                                       *)
(* ------------------------------------------------------------------------- *)

let GPS_CONTINUOUS_MAP_PROJECTIONS_4 = prove
 (`!(t1:P topology) (t2:Q topology) (t3:R topology) (t4:S topology).
     continuous_map
      (prod_topology (prod_topology (prod_topology t1 t2) t3) t4,t1)
      (\x. FST(FST(FST x))) /\
     continuous_map
      (prod_topology (prod_topology (prod_topology t1 t2) t3) t4,t2)
      (\x. SND(FST(FST x))) /\
     continuous_map
      (prod_topology (prod_topology (prod_topology t1 t2) t3) t4,t3)
      (\x. SND(FST x)) /\
     continuous_map
      (prod_topology (prod_topology (prod_topology t1 t2) t3) t4,t4)
      (\x. SND x)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC
   `prod_topology (prod_topology (prod_topology (t1:P topology)
      (t2:Q topology)) (t3:R topology)) (t4:S topology)`
   CONTINUOUS_MAP_ID) THEN
  REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The archimedean slice: the m-th difference of x |-> fa(a1 n(z + x dv) a2) *)
(* is bounded by a constant times the m-th power of the step, uniformly for  *)
(* a1, a2 in compact sets, all z and all directions dv of size <= 1. The     *)
(* local lemmas up to arch_lin_deriv_at_point are copies of the local lemmas *)
(* of IS_ARCH_TEST_FACTOR_INTEGRAL_MUL of FLT/archtestconv.ml (variables     *)
(* renamed); the last four are new.                                          *)
(* ------------------------------------------------------------------------- *)

let GPS_ARCH_SLICE_DIFFERENCE_BOUND =
  (* local let continuous_map_complex_mul of FLT/archtestconv.ml copy *)
  (* of CONTINUOUS_MAP_COMPLEX_MUL of FLT/heckechar.ml *)
  let continuous_map_complex_mul = prove
   (`!top1 (f:A->complex) (h:A->complex).
          continuous_map (top1,euclidean) f /\ continuous_map (top1,euclidean) h
          ==> continuous_map (top1,euclidean) (\x. f x * h x)`,
    (* FLT/infinite_adele_mixed.ml *)
    MATCH_ACCEPT_TAC CONTINUOUS_MAP_COMPLEX_MUL_EUCLIDEAN) in
  (* local let add_direction_core of FLT/archtestconv.ml *)
  (* two-parameter additivity of a directional derivative (real^1) *)
  let add_direction_core = prove
   (`!(f2d:real^1->real^1->complex) (gg:real^1->real^1->complex) (a:complex)
      (d:real).
       &0 < d /\
       (!s r. norm s < d /\ norm r < d
              ==> ((\r'. f2d s r') has_vector_derivative gg s r) (at r)) /\
       (!e. &0 < e
            ==> ?k. &0 < k /\
                    !s r. norm s < k /\ norm r < k
                          ==> norm(gg s r - gg (vec 0) (vec 0)) < e) /\
       ((\s. f2d s (vec 0)) has_vector_derivative a) (at (vec 0))
       ==> ((\t. f2d t t) has_vector_derivative (a + gg (vec 0) (vec 0)))
           (at (vec 0))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "D")
      (CONJUNCTS_THEN2 (LABEL_TAC "C") (LABEL_TAC "A")))) THEN
    SUBGOAL_THEN `!w:complex. linear (\h:real^1. drop h % w)` ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN
      VECTOR_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `!(w:complex) bnd. norm w <= bnd ==> onorm(\h:real^1. drop h % w) <= bnd`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPEC `\h:real^1. drop h % (w:complex)` ONORM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      X_GEN_TAC `x:real^1` THEN REWRITE_TAC[NORM_MUL; GSYM NORM_1] THEN
      GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[NORM_POS_LE];
      ALL_TAC] THEN
    REWRITE_TAC[has_vector_derivative; HAS_DERIVATIVE_AT_ALT] THEN
    ASM_REWRITE_TAC[] THEN BETA_TAC THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    REMOVE_THEN "A" (MP_TAC o GEN_REWRITE_RULE I [has_vector_derivative]) THEN
    REWRITE_TAC[HAS_DERIVATIVE_AT_ALT] THEN
    DISCH_THEN(MP_TAC o SPEC `e / &2` o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `k1:real`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "K1"))) THEN
    REMOVE_THEN "C" (MP_TAC o SPEC `e / &2`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `k2:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `min (d:real) (min (k1:real) (k2:real))` THEN
    ASM_REWRITE_TAC[REAL_LT_MIN] THEN
    X_GEN_TAC `y:real^1` THEN REWRITE_TAC[VECTOR_SUB_RZERO] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\r:real^1. (f2d:real^1->real^1->complex) y r -
                  drop r % (gg:real^1->real^1->complex) (vec 0) (vec 0)`;
      `\r:real^1 h:real^1. drop h % ((gg:real^1->real^1->complex) y r -
                                     gg (vec 0) (vec 0))`;
      `segment[vec 0:real^1,y]`; `e / &2`] DIFFERENTIABLE_BOUND) THEN
    REWRITE_TAC[CONVEX_SEGMENT] THEN BETA_TAC THEN ANTS_TAC THENL
     [CONJ_TAC THEN X_GEN_TAC `r:real^1` THEN DISCH_TAC THEN
      (SUBGOAL_THEN `norm(r:real^1) <= norm(y:real^1)` ASSUME_TAC THENL
        [MP_TAC(ISPECL [`vec 0:real^1`; `y:real^1`; `r:real^1`]
           SEGMENT_BOUND) THEN
         ASM_REWRITE_TAC[VECTOR_SUB_RZERO] THEN REAL_ARITH_TAC;
         ALL_TAC]) THENL
       [MATCH_MP_TAC HAS_DERIVATIVE_AT_WITHIN THEN
        REWRITE_TAC[GSYM has_vector_derivative] THEN
        MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB THEN CONJ_TAC THENL
         [REMOVE_THEN "D" (MP_TAC o SPECL [`y:real^1`; `r:real^1`]) THEN
          REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_REAL_ARITH_TAC;
          REWRITE_TAC[has_vector_derivative] THEN
          MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN ASM_REWRITE_TAC[]];
        FIRST_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`y:real^1`; `vec 0:real^1`]) THEN
    REWRITE_TAC[ENDS_IN_SEGMENT; DROP_VEC; VECTOR_MUL_LZERO; VECTOR_SUB_RZERO;
                VECTOR_SUB_RZERO] THEN DISCH_TAC THEN
    REMOVE_THEN "K1" (MP_TAC o SPEC `y:real^1`) THEN
    REWRITE_TAC[VECTOR_SUB_RZERO] THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(f2d:real^1->real^1->complex) y y - f2d (vec 0) (vec 0) -
      drop y % (a + (gg:real^1->real^1->complex) (vec 0) (vec 0)) =
      ((f2d y y - drop y % gg (vec 0) (vec 0)) - f2d y (vec 0)) +
      (f2d y (vec 0) - f2d (vec 0) (vec 0) - drop y % a)`
    SUBST1_TAC THENL [VECTOR_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NORM_TRIANGLE_LE THEN ASM_REAL_ARITH_TAC) in
  (* local let arch_lin_entry_in_carrier of FLT/archtestconv.ml *)
  (* real-affine combinations of infinite adeles are adeles *)
  let arch_lin_entry_in_carrier = prove
   (`!(l:B ring) (x:(B->complex)->complex) (u:(B->complex)->complex) (s:real).
       x IN ring_carrier(infinite_adele_ring l) /\
       u IN ring_carrier(infinite_adele_ring l)
       ==> RESTRICTION (complex_embeddings l) (\e. x e + Cx s * u e) IN
           ring_carrier(infinite_adele_ring l)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT; IN_UNIV;
                RESTRICTION_IN_EXTENSIONAL] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[REWRITE_RULE[IN]
        RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ; CNJ_ADD; CNJ_MUL;
        CNJ_CX]) in
  (* local let infinite_adele_gl2_inv_entry_eval of FLT/archtestconv.ml *)
  (* entries of the inverse of an adelic GL2 matrix at an embedding *)
  let infinite_adele_gl2_inv_entry_eval = prove
   (`!(k:A ring) (m:((A->complex)->complex)^2^2) (e:A->complex).
       m IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
       e IN complex_embeddings k
       ==> ((ring_matrix_inv (infinite_adele_ring k) m)$1$1) e =
           inv((m$1$1) e * (m$2$2) e - (m$1$2) e * (m$2$1) e) * (m$2$2) e /\
           ((ring_matrix_inv (infinite_adele_ring k) m)$1$2) e =
           inv((m$1$1) e * (m$2$2) e - (m$1$2) e * (m$2$1) e) *
           --((m$1$2) e) /\
           ((ring_matrix_inv (infinite_adele_ring k) m)$2$1) e =
           inv((m$1$1) e * (m$2$2) e - (m$1$2) e * (m$2$1) e) *
           --((m$2$1) e) /\
           ((ring_matrix_inv (infinite_adele_ring k) m)$2$2) e =
           inv((m$1$1) e * (m$2$2) e - (m$1$2) e * (m$2$1) e) * (m$1$1) e`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(REWRITE_RULE[GENERAL_LINEAR_GROUP; IN_ELIM_THM] (ASSUME
     `(m:((A->complex)->complex)^2^2) IN
      group_carrier(general_linear_group(infinite_adele_ring(k:A ring)))`)) THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(m:((A->complex)->complex)^2^2)$1$1 IN ring_carrier(infinite_adele_ring
         k) /\
      m$1$2 IN ring_carrier(infinite_adele_ring k) /\
      m$2$1 IN ring_carrier(infinite_adele_ring k) /\
      m$2$2 IN ring_carrier(infinite_adele_ring k)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`infinite_adele_ring (k:A ring)`;
      `(m:((A->complex)->complex)^2^2)$1$1`;
          `(m:((A->complex)->complex)^2^2)$1$2`;
      `(m:((A->complex)->complex)^2^2)$2$1`;
          `(m:((A->complex)->complex)^2^2)$2$2`]
     RING_MATRIX_INV_MAT2) THEN
    MP_TAC(ISPECL
     [`infinite_adele_ring (k:A ring)`;
      `(m:((A->complex)->complex)^2^2)$1$1`;
          `(m:((A->complex)->complex)^2^2)$1$2`;
      `(m:((A->complex)->complex)^2^2)$2$1`;
          `(m:((A->complex)->complex)^2^2)$2$2`]
     RING_MATRIX_DET_MAT2) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_mat2 ((m:((A->complex)->complex)^2^2)$1$1) (m$1$2) (m$2$1) (m$2$2) =
      m`
    SUBST1_TAC THENL
     [REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; ring_mat2] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ring_mat2] THEN SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    SUBGOAL_THEN
     `(!x y. ring_mul (infinite_adele_ring (k:A ring)) x y (e:A->complex) =
             x e * y e) /\
      (!x y. ring_sub (infinite_adele_ring k) x y e = x e - y e) /\
      (!x. ring_neg (infinite_adele_ring k) x e = --(x e))`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[INFINITE_ADELE_RING; INFINITE_ADELE_RING_SUB;
                      RESTRICTION];
      ALL_TAC] THEN
    ASM_SIMP_TAC[INFINITE_ADELE_RING_INV_EVAL] THEN
    REWRITE_TAC[COMPLEX_MUL_RNEG; COMPLEX_MUL_LNEG]) in
  (* local let continuous_map_into_infinite_adele_gl2 (FLT/archtestconv.ml) *)
  (* maps into the adelic GL2: continuous entries suffice *)
  let continuous_map_into_infinite_adele_gl2 =
    let CT = REPEAT((MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL_EUCLIDEAN ORELSE
                     MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB ORELSE
                     MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_NEG_EUCLIDEAN ORELSE
                     MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_INV) THEN
                    REPEAT CONJ_TAC) THEN
             ASM_SIMP_TAC[ARITH] in
    let TOPSPACE_IAT = prove
     (`!(l:B ring). topspace(infinite_adele_topology l) =
                    ring_carrier(infinite_adele_ring l)`,
      GEN_TAC THEN REWRITE_TAC[infinite_adele_topology; TOPSPACE_SUBTOPOLOGY]
          THEN
      MATCH_MP_TAC(SET_RULE
       `(t:((B->complex)->complex)->bool) SUBSET s ==> s INTER t = t`) THEN
      REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; o_DEF; TOPSPACE_EUCLIDEAN;
                  INFINITE_ADELE_RING] THEN
      SET_TAC[]) in
    prove
   (`!(tp:C topology) (k:A ring) (f:C->((A->complex)->complex)^2^2).
       (!x. x IN topspace tp
            ==> f x IN
                group_carrier(general_linear_group(infinite_adele_ring k))) /\
       (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
              ==> continuous_map (tp,infinite_adele_topology k) (\x. f x$i$j))
       ==> continuous_map
            (tp,general_linear_topology (infinite_adele_ring k)
                                        (infinite_adele_topology k)) f`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "E")) THEN
    MP_TAC(ISPECL [`tp:C topology`; `infinite_adele_ring(k:A ring)`;
                   `infinite_adele_topology(k:A ring)`;
                   `f:C->((A->complex)->complex)^2^2`]
           CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY) THEN
    REWRITE_TAC[TOPSPACE_IAT; DIMINDEX_2] THEN
    DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    CONJ_TAC THENL [USE_THEN "E" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC]
        THEN
    REWRITE_TAC[CONTINUOUS_MAP_INTO_INFINITE_ADELES] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:C` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`general_linear_group(infinite_adele_ring(k:A ring))
           :(((A->complex)->complex)^2^2)group`;
        `(f:C->((A->complex)->complex)^2^2) x`] GROUP_INV) THEN
      ASM_SIMP_TAC[] THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix; DIMINDEX_2]
          THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!p q. 1 <= p /\ p <= 2 /\ 1 <= q /\ q <= 2
            ==> continuous_map (tp,euclidean)
                  (\x. ((f:C->((A->complex)->complex)^2^2) x$p$q) s)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      REMOVE_THEN "E" (MP_TAC o SPECL [`p:num`; `q:num`]) THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_INTO_INFINITE_ADELES] THEN BETA_TAC THEN
      DISCH_THEN(MP_TAC o SPEC `s:A->complex` o CONJUNCT2) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN topspace tp
          ==> ~(((f:C->((A->complex)->complex)^2^2) x$1$1) s * (f x$2$2) s -
              (f x$1$2) s * (f x$2$1) s = Cx(&0))`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:C` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `(f:C->((A->complex)->complex)^2^2) x`]
             IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE) THEN
      ASM_SIMP_TAC[INFINITE_ADELE_MATRIX_MAP_EVAL_MAT2;
                   COMPLEX_RING_MATRIX_DET_MAT2];
      ALL_TAC] THEN
    SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN (DISJ_CASES_THEN SUBST_ALL_TAC)) THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC `\x. inv(((f:C->((A->complex)->complex)^2^2) x$1$1) s * (f
          x$2$2) s - (f x$1$2) s * (f x$2$1) s) *
                     (f x$2$2) s`;
      MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC `\x. inv(((f:C->((A->complex)->complex)^2^2) x$1$1) s * (f
          x$2$2) s - (f x$1$2) s * (f x$2$1) s) *
                     --((f x$1$2) s)`;
      MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC `\x. inv(((f:C->((A->complex)->complex)^2^2) x$1$1) s * (f
          x$2$2) s - (f x$1$2) s * (f x$2$1) s) *
                     --((f x$2$1) s)`;
      MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC `\x. inv(((f:C->((A->complex)->complex)^2^2) x$1$1) s * (f
          x$2$2) s - (f x$1$2) s * (f x$2$1) s) *
                     (f x$1$1) s`] THEN
    (CONJ_TAC THENL [ASM_SIMP_TAC[infinite_adele_gl2_inv_entry_eval]; CT])) in
  (* local let arch_lin2_gl2_open of FLT/archtestconv.ml near *)
  (* the origin, y + s v + r w stays in the adelic GL2 *)
  let arch_lin2_gl2_open = prove
   (`!(l:B ring) lin (y:((B->complex)->complex)^2^2)
      (v:((B->complex)->complex)^2^2) (w:((B->complex)->complex)^2^2).
       number_field l /\
       (!x u s.
        (lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2) x u s =
                (lambda i j. RESTRICTION (complex_embeddings l)
                   (\e. (x$i$j) e + Cx s * (u$i$j) e))) /\
       y IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
       (!i j. v$i$j IN ring_carrier(infinite_adele_ring l)) /\
       (!i j. w$i$j IN ring_carrier(infinite_adele_ring l))
       ==> ?ob. open ob /\ vec 0 IN ob /\
               !z:real^2. z IN ob
                          ==> lin (lin y v (z$1)) w (z$2) IN
                              group_carrier
                               (general_linear_group(infinite_adele_ring l))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    EXISTS_TAC
     `INTERS (IMAGE (\e. {z:real^2 |
        (((((y:((B->complex)->complex)^2^2)$1$1) e + Cx(basis 1 dot z) *
            ((v:((B->complex)->complex)^2^2)$1$1) e) + Cx(basis 2 dot z) *
            ((w:((B->complex)->complex)^2^2)$1$1) e) *
            ((((y:((B->complex)->complex)^2^2)$2$2) e + Cx(basis 1 dot z) *
            ((v:((B->complex)->complex)^2^2)$2$2) e) + Cx(basis 2 dot z) *
            ((w:((B->complex)->complex)^2^2)$2$2) e) -
            ((((y:((B->complex)->complex)^2^2)$1$2) e + Cx(basis 1 dot z) *
                ((v:((B->complex)->complex)^2^2)$1$2) e) + Cx(basis 2 dot z) *
                ((w:((B->complex)->complex)^2^2)$1$2) e) *
                ((((y:((B->complex)->complex)^2^2)$2$1) e + Cx(basis 1 dot z)
                * ((v:((B->complex)->complex)^2^2)$2$1) e) + Cx(basis 2 dot z)
                * ((w:((B->complex)->complex)^2^2)$2$1) e)) IN (:complex) DIFF
                {Cx(&0)}}) (complex_embeddings (l:B ring)))` THEN
    MP_TAC(REWRITE_RULE[IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE]
     (ASSUME `(y:((B->complex)->complex)^2^2) IN
              group_carrier(general_linear_group(infinite_adele_ring l))`)) THEN
    SIMP_TAC[INFINITE_ADELE_MATRIX_MAP_EVAL_MAT2;
        COMPLEX_RING_MATRIX_DET_MAT2] THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_INTERS THEN
      ASM_SIMP_TAC[FINITE_IMAGE; FINITE_COMPLEX_EMBEDDINGS; FORALL_IN_IMAGE]
          THEN
      X_GEN_TAC `e:B->complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
      SIMP_TAC[OPEN_DIFF; OPEN_UNIV; CLOSED_SING] THEN X_GEN_TAC `z:real^2` THEN
      REPEAT((MATCH_MP_TAC CONTINUOUS_SUB ORELSE MATCH_MP_TAC CONTINUOUS_ADD
          ORELSE
              MATCH_MP_TAC CONTINUOUS_COMPLEX_MUL) THEN CONJ_TAC) THEN
      REWRITE_TAC[CONTINUOUS_CONST; CONTINUOUS_AT_CX_DOT];
      REWRITE_TAC[INTERS_IMAGE; IN_ELIM_THM; IN_DIFF; IN_UNIV; IN_SING] THEN
      REWRITE_TAC[DOT_RZERO; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[INTERS_IMAGE; IN_ELIM_THM; IN_DIFF; IN_UNIV; IN_SING] THEN
      X_GEN_TAC `z:real^2` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `!(x:((B->complex)->complex)^2^2) u s i j.
          1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
          ==>
            ((lin:((B->complex)->complex)^2^2->((B->complex)->complex)^2^2->real
                   ->((B->complex)->complex)^2^2) x u s)$i$j =
              RESTRICTION (complex_embeddings (l:B ring))
                (\e. (x$i$j) e + Cx s * (u$i$j) e)`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2]; ALL_TAC] THEN
      REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE; ring_matrix;
                  DIMINDEX_2] THEN
      SIMP_TAC[INFINITE_ADELE_MATRIX_MAP_EVAL_MAT2;
          COMPLEX_RING_MATRIX_DET_MAT2] THEN
      CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
        MATCH_MP_TAC arch_lin_entry_in_carrier THEN ASM_SIMP_TAC[ETA_AX] THEN
        MATCH_MP_TAC arch_lin_entry_in_carrier THEN ASM_SIMP_TAC[ETA_AX];
        X_GEN_TAC `e:B->complex` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `e:B->complex` o
          check (fun th -> is_forall(concl th) &&
                           can (find_term ((=) `basis 1 dot (z:real^2)`))
                               (concl th))) THEN
        ASM_SIMP_TAC[ARITH; RESTRICTION; DOT_BASIS; DIMINDEX_2]]]) in
  (* local let arch_deriv_scale_direction of FLT/archtestconv.ml *)
  (* homogeneity of a directional derivative *)
  let arch_deriv_scale_direction = prove
   (`!(lin:A->A->real->A) (q:A->complex) (x:A) (v:A) (cv:A) (c:real)
      (dv:complex).
       (!s. lin x cv s = lin x v (c * s)) /\
       ((\t. q(lin x v (drop t))) has_vector_derivative dv) (at (lift(&0)))
       ==> ((\t. q(lin x cv (drop t))) has_vector_derivative (c % dv))
           (at (lift(&0)))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[LIFT_NUM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(\t:real^1. (q:A->complex)((lin:A->A->real->A) x v (c * drop t))) =
      (\t. q(lin x v (drop t))) o (\t. c % t)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN BETA_TAC THEN
      REWRITE_TAC[DROP_CMUL];
      ALL_TAC] THEN
    SUBGOAL_THEN `c % (dv:complex) = drop(c % vec 1:real^1) % dv`
    SUBST1_TAC THENL
     [REWRITE_TAC[DROP_CMUL; DROP_VEC; REAL_MUL_RID]; ALL_TAC] THEN
    MATCH_MP_TAC VECTOR_DIFF_CHAIN_AT THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_CMUL THEN
      REWRITE_TAC[HAS_VECTOR_DERIVATIVE_ID];
      BETA_TAC THEN REWRITE_TAC[VECTOR_MUL_RZERO] THEN
      FIRST_ASSUM ACCEPT_TAC]) in
  (* local let arch_deriv_add_direction of FLT/archtestconv.ml *)
  (* additivity of directional derivatives (abstract form) *)
  let arch_deriv_add_direction = prove
   (`!(top:A topology) (lin:A->A->real->A) (q:A->complex) (dw:A->complex)
      (a:complex) (y:A) (v:A) (w:A) (vw:A).
       y IN topspace top /\
       (!x u s r. lin (lin x u s) u r = lin x u (s + r)) /\
       (!x u s u'. lin (lin x u s) u' (&0) = lin x u s) /\
       (!u. lin y u (&0) = y) /\
       (!s. lin y vw s = lin (lin y v s) w s) /\
       (?d. &0 < d /\
            !s r. abs s < d /\ abs r < d
                  ==> lin (lin y v s) w r IN topspace top) /\
       (!e. &0 < e
            ==> ?k. &0 < k /\
                    !s r. abs s < k /\ abs r < k
                          ==> norm(dw(lin (lin y v s) w r) - dw y) < e) /\
       ((\t. q(lin y v (drop t))) has_vector_derivative a) (at (lift(&0))) /\
       (!x. x IN topspace top
            ==> ((\t. q(lin x w (drop t))) has_vector_derivative dw x)
                (at (lift(&0))))
       ==> ((\t. q(lin y vw (drop t))) has_vector_derivative (a + dw y))
           (at (lift(&0)))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[LIFT_NUM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "C")
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "W"))))))))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(dw:A->complex) (y:A) =
      dw((lin:A->A->real->A) (lin y v (drop(vec 0:real^1))) w (drop(vec
          0:real^1)))`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[DROP_VEC]; ALL_TAC] THEN
    MATCH_MP_TAC(BETA_RULE(ISPECL
     [`\(s:real^1) (r:real^1). (q:A->complex)((lin:A->A->real->A) (lin y v
         (drop s)) w (drop r))`;
      `\(s:real^1) (r:real^1). (dw:A->complex)((lin:A->A->real->A) (lin y v
          (drop s)) w (drop r))`]
     add_direction_core)) THEN
    EXISTS_TAC `d:real` THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`s:real^1`; `r:real^1`] THEN
      REWRITE_TAC[NORM_1] THEN STRIP_TAC THEN
      USE_THEN "W" (MP_TAC o SPEC `(lin:A->A->real->A) (lin y v (drop s)) w
          (drop r)`) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
      SUBGOAL_THEN
       `(\r':real^1. (q:A->complex)((lin:A->A->real->A) (lin y v (drop s)) w
           (drop r'))) =
        (\t. q(lin (lin (lin y v (drop s)) w (drop r)) w (drop t))) o
        (\r'. r' - r)`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM; DROP_SUB] THEN BETA_TAC THEN
        ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[REAL_ARITH `!a b:real. a + (b - a) = b`];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(dw:A->complex)((lin:A->A->real->A) (lin y v (drop s)) w (drop r)) =
        drop(vec 1 - vec 0:real^1) % dw(lin (lin y v (drop s)) w (drop r))`
      SUBST1_TAC THENL
       [REWRITE_TAC[DROP_SUB; DROP_VEC; REAL_SUB_RZERO; VECTOR_MUL_LID];
        ALL_TAC] THEN
      MATCH_MP_TAC VECTOR_DIFF_CHAIN_AT THEN CONJ_TAC THENL
       [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB THEN
        REWRITE_TAC[HAS_VECTOR_DERIVATIVE_ID; HAS_VECTOR_DERIVATIVE_CONST];
        BETA_TAC THEN REWRITE_TAC[VECTOR_SUB_REFL] THEN
        FIRST_ASSUM ACCEPT_TAC];
      REWRITE_TAC[NORM_1; DROP_VEC] THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `e:real` THEN DISCH_TAC THEN
      REMOVE_THEN "C" (MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `k:real` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `k:real` THEN ASM_SMT_TAC[];
      ASM_REWRITE_TAC[DROP_VEC]]) in
  (* local let arch_lin_zero of FLT/archtestconv.ml a      *)
  (* zero step along any direction fixes an adele matrix   *)
  let arch_lin_zero = prove
   (`!(l:B ring) (y:((B->complex)->complex)^2^2)
      (u:((B->complex)->complex)^2^2).
       ring_matrix (infinite_adele_ring l) y
       ==> ((lambda i j. RESTRICTION (complex_embeddings l)
                           (\e. (y$i$j) e + Cx(&0) * (u$i$j) e))
            :((B->complex)->complex)^2^2) = y`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN DISCH_TAC THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `t:B->complex` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`;
                   `((y:((B->complex)->complex)^2^2)$i$j)`]
           INFINITE_ADELE_EXTENSIONAL) THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM] THEN
    ASM_MESON_TAC[]) in
  (* local let arch_lin2_continuous_at0 of FLT/archtestconv.ml *)
  (* continuity along y + s v + r w at s = r = 0 *)
  let arch_lin2_continuous_at0 = prove
   (`!(l:B ring) lin (y:((B->complex)->complex)^2^2)
      (v:((B->complex)->complex)^2^2) (w:((B->complex)->complex)^2^2)
      (h:((B->complex)->complex)^2^2->complex).
       number_field l /\
       (!x u s.
        (lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2) x u s =
                (lambda i j. RESTRICTION (complex_embeddings l)
                   (\e. (x$i$j) e + Cx s * (u$i$j) e))) /\
       y IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
       (!i j. v$i$j IN ring_carrier(infinite_adele_ring l)) /\
       (!i j. w$i$j IN ring_carrier(infinite_adele_ring l)) /\
       continuous_map (general_linear_topology (infinite_adele_ring l)
                         (infinite_adele_topology l),euclidean) h
       ==> !e. &0 < e
               ==> ?k. &0 < k /\
                       !s r. abs s < k /\ abs r < k
                             ==> norm(h(lin (lin y v s) w r) - h y) < e`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "lin") STRIP_ASSUME_TAC)) THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`;
        `lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2`;
                   `y:((B->complex)->complex)^2^2`;
                       `v:((B->complex)->complex)^2^2`;
                       `w:((B->complex)->complex)^2^2`] arch_lin2_gl2_open) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `ob:real^2->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "obin")))) THEN
    SUBGOAL_THEN `ring_matrix (infinite_adele_ring l)
        (y:((B->complex)->complex)^2^2)` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE]; ALL_TAC] THEN
    MP_TAC(ASSUME `ring_matrix (infinite_adele_ring l)
        (y:((B->complex)->complex)^2^2)`) THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN DISCH_TAC THEN
    SUBGOAL_THEN `!u:((B->complex)->complex)^2^2.
        (lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2) y u (&0) = y`
     (LABEL_TAC "lin0") THENL
     [USE_THEN "lin" (fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[arch_lin_zero]; ALL_TAC] THEN
    SUBGOAL_THEN
     `continuous_map (subtopology euclidean ob,
                      general_linear_topology (infinite_adele_ring l)
                        (infinite_adele_topology l))
        (\z:real^2.
        (lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2) (lin y v (z$1)) w (z$2))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC continuous_map_into_infinite_adele_gl2 THEN
      REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY] THEN CONJ_TAC THENL
       [X_GEN_TAC `z:real^2` THEN DISCH_TAC THEN
        USE_THEN "obin" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      REPEAT STRIP_TAC THEN USE_THEN "lin" (fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN
      REWRITE_TAC[CONTINUOUS_MAP_INTO_INFINITE_ADELES;
                  TOPSPACE_EUCLIDEAN_SUBTOPOLOGY] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `z:real^2` THEN DISCH_TAC THEN
        REPEAT(MATCH_MP_TAC arch_lin_entry_in_carrier THEN
               REWRITE_TAC[ETA_AX] THEN CONJ_TAC) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `t:B->complex` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      REWRITE_TAC[CONTINUOUS_MAP_EUCLIDEAN] THEN
      MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
      X_GEN_TAC `z:real^2` THEN DISCH_TAC THEN
      SUBGOAL_THEN `!x:real^2. x$1 = basis 1 dot x /\ x$2 = basis 2 dot x`
       (fun th -> REWRITE_TAC[th]) THENL
       [SIMP_TAC[DOT_BASIS; DIMINDEX_2; ARITH]; ALL_TAC] THEN
      REPEAT((MATCH_MP_TAC CONTINUOUS_ADD ORELSE
              MATCH_MP_TAC CONTINUOUS_COMPLEX_MUL) THEN CONJ_TAC) THEN
      REWRITE_TAC[CONTINUOUS_CONST; CONTINUOUS_AT_CX_DOT];
      ALL_TAC] THEN
    SUBGOAL_THEN `((h:((B->complex)->complex)^2^2->complex) o (\z:real^2.
        (lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2) (lin y v (z$1)) w (z$2)))
            continuous_on ob` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM CONTINUOUS_MAP_EUCLIDEAN] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `general_linear_topology (infinite_adele_ring l)
                    (infinite_adele_topology l):
                        (((B->complex)->complex)^2^2)topology` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `((h:((B->complex)->complex)^2^2->complex) o (\z:real^2.
        (lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2) (lin y v (z$1)) w (z$2)))
            continuous at (vec 0)` MP_TAC THENL
     [MP_TAC(ISPECL [`(h:((B->complex)->complex)^2^2->complex) o (\z:real^2.
        (lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2) (lin y v (z$1)) w (z$2))`;
            `ob:real^2-> bool`]
             CONTINUOUS_ON_EQ_CONTINUOUS_AT) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[continuous_at; o_THM; DIST_0; VEC_COMPONENT] THEN
    USE_THEN "lin0" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(MP_TAC o SPEC `e:real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `d / &2` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`s:real`; `r:real`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `vector[s;r]:real^2`) THEN
    REWRITE_TAC[VECTOR_2; dist] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPEC `vector[s;r]:real^2` NORM_LE_L1) THEN
    REWRITE_TAC[DIMINDEX_2; SUM_2; VECTOR_2] THEN ASM_REAL_ARITH_TAC) in
  (* local let arch_deriv_add_direction_gl2 of FLT/archtestconv.ml *)
  (* additivity of directional derivatives in the adelic GL2 *)
  let arch_deriv_add_direction_gl2 =
    let LINTAC =
      USE_THEN "lin" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
      REWRITE_TAC[RESTRICTION; FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
      REPEAT CONJ_TAC THEN X_GEN_TAC `e:B->complex` THEN
      ASM_CASES_TAC `(e:B->complex) IN complex_embeddings l` THEN
      ASM_SIMP_TAC[CX_ADD; ARITH] THEN CONV_TAC COMPLEX_RING in
    prove
   (`!(l:B ring) lin (d:(((B->complex)->complex)^2^2->complex)->bool)
       (q:((B->complex)->complex)^2^2->complex)
      (y:((B->complex)->complex)^2^2) (v:((B->complex)->complex)^2^2)
          (w:((B->complex)->complex)^2^2) (vw:((B->complex)->complex)^2^2).
       number_field l /\
       (!x u s.
        (lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2) x u s =
                (lambda i j. RESTRICTION (complex_embeddings l)
                   (\e. (x$i$j) e + Cx s * (u$i$j) e))) /\
       (!q. q IN d
            ==> continuous_map (general_linear_topology (infinite_adele_ring
                l) (infinite_adele_topology l),euclidean) q /\
                !u. (!i j. u$i$j IN ring_carrier(infinite_adele_ring l))
                    ==> (!x. x IN topspace(general_linear_topology
                        (infinite_adele_ring l) (infinite_adele_topology l))
                             ==> (\t:real^1. q(lin x u (drop t)))
                                 differentiable (at (lift(&0)))) /\
                        (\x. vector_derivative
                               (\t:real^1. q(lin x u (drop t)))
                               (at (lift(&0)))) IN d) /\
       q IN d /\
       y IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
       (!i j. v$i$j IN ring_carrier(infinite_adele_ring l)) /\
       (!i j. w$i$j IN ring_carrier(infinite_adele_ring l)) /\
       (!i j e. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
                e IN complex_embeddings l
                ==> (vw$i$j) e = (v$i$j) e + (w$i$j) e)
       ==> ((\t. q(lin y vw (drop t))) has_vector_derivative
            (vector_derivative (\t. q(lin y v (drop t))) (at (lift(&0))) +
             vector_derivative (\t. q(lin y w (drop t))) (at (lift(&0)))))
           (at (lift(&0)))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "lin")
     (CONJUNCTS_THEN2 (LABEL_TAC "fam") STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `ring_matrix (infinite_adele_ring l)
        (y:((B->complex)->complex)^2^2)` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE]; ALL_TAC] THEN
    USE_THEN "fam" (MP_TAC o SPEC `q:((B->complex)->complex)^2^2->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      MP_TAC(MP (SPEC `v:((B->complex)->complex)^2^2` (CONJUNCT2 th)) (ASSUME
       `!i j. (v:((B->complex)->complex)^2^2)$i$j IN
           ring_carrier(infinite_adele_ring l)`)) THEN
      MP_TAC(MP (SPEC `w:((B->complex)->complex)^2^2` (CONJUNCT2 th)) (ASSUME
       `!i j. (w:((B->complex)->complex)^2^2)$i$j IN
           ring_carrier(infinite_adele_ring l)`))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dfw") (LABEL_TAC "dwin")) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dfv") (K ALL_TAC)) THEN
    USE_THEN "dwin" (fun th ->
      let dw = lhand(concl th) in
      USE_THEN "fam" (fun fth ->
        LABEL_TAC "dwc" (CONJUNCT1 (MP (SPEC dw fth) th))) THEN
      MP_TAC(ISPECL [`general_linear_topology (infinite_adele_ring l)
          (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology`;
        `lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2`; `q:((B-> complex)->
            complex)^2^2-> complex`; dw;
        `vector_derivative (\t:real^1.
        (q:((B-> complex)-> complex)^2^2-> complex)((lin:((B-> complex)->
            complex)^2^2-> ((B-> complex)-> complex)^2^2-> real-> ((B->
            complex)-> complex)^2^2) y v (drop t)))
                           (at (lift(&0)))`;
        `y:((B->complex)->complex)^2^2`; `v:((B->complex)->complex)^2^2`;
            `w:((B->complex)->complex)^2^2`; `vw:((B->complex)->complex)^2^2`]
            arch_deriv_add_direction) THEN
      MP_TAC(ISPECL [`l:B ring`;
        `lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2`; `y:((B-> complex)->
            complex)^2^2`; `v:((B-> complex)-> complex)^2^2`; `w:((B->
            complex)-> complex)^2^2`; dw]
                    arch_lin2_continuous_at0)) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_TAC THEN
    ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN FIRST_ASSUM ACCEPT_TAC;
      LINTAC;
      LINTAC;
      USE_THEN "lin" (fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[arch_lin_zero];
      LINTAC;
      MP_TAC(ISPECL [`l:B ring`;
        `lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2`; `y:((B-> complex)->
            complex)^2^2`; `v:((B-> complex)-> complex)^2^2`; `w:((B->
            complex)-> complex)^2^2`]
                    arch_lin2_gl2_open) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      DISCH_THEN(X_CHOOSE_THEN `ob:real^2->bool` (CONJUNCTS_THEN2 MP_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "obin")))) THEN
      REWRITE_TAC[OPEN_CONTAINS_BALL] THEN
      DISCH_THEN(MP_TAC o SPEC `vec 0:real^2`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `k:real` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `k / &2` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`s:real`; `r:real`] THEN STRIP_TAC THEN
      USE_THEN "obin" (MP_TAC o SPEC `vector[s;r]:real^2`) THEN
      REWRITE_TAC[VECTOR_2] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      REWRITE_TAC[IN_BALL_0] THEN
      MP_TAC(ISPEC `vector[s;r]:real^2` NORM_LE_L1) THEN
      REWRITE_TAC[DIMINDEX_2; SUM_2; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "dfv" (MP_TAC o SPEC `y:((B->complex)->complex)^2^2`) THEN
      REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[VECTOR_DERIVATIVE_WORKS];
      X_GEN_TAC `x:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
      USE_THEN "dfw" (MP_TAC o SPEC `x:((B->complex)->complex)^2^2`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[VECTOR_DERIVATIVE_WORKS]]) in
  (* local let arch_matrix_entries_all of FLT/archtestconv.ml *)
  (* in-range entries in S give all entries in S *)
  let arch_matrix_entries_all = prove
   (`!(cs:A->bool) (m:A^2^2).
       (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> m$i$j IN cs)
       ==> !i j. m$i$j IN cs`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `i:num`
     (INST_TYPE [`:A^2`,`:A`; `:2`,`:N`] FINITE_INDEX_INRANGE)) THEN
    MP_TAC(ISPEC `j:num` (INST_TYPE [`:2`,`:N`] FINITE_INDEX_INRANGE)) THEN
    REWRITE_TAC[DIMINDEX_2] THEN
    DISCH_THEN(X_CHOOSE_THEN `j':num` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `i':num` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]) in
  (* local let arch_adele_vsum of FLT/archtestconv.ml *)
  (* finite real combinations of infinite adeles are adeles *)
  let arch_adele_vsum = prove
   (`!(l:B ring) (rs:C->bool) (c:C->real) (z:C->(B->complex)->complex).
       FINITE rs /\
       (!r. r IN rs ==> z r IN ring_carrier(infinite_adele_ring l))
       ==> RESTRICTION (complex_embeddings l)
             (\e. vsum rs (\r. Cx(c r) * z r e)) IN
           ring_carrier(infinite_adele_ring l)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_IN_INFINITE_ADELES] THEN
    X_GEN_TAC `s:B->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[CNJ_VSUM] THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `r:C` THEN DISCH_TAC THEN REWRITE_TAC[CNJ_MUL; CNJ_CX] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC INFINITE_ADELE_CNJ THEN ASM_SIMP_TAC[]) in
  (* local let arch_deriv_vsum_direction of FLT/archtestconv.ml the *)
  (* derivative along a finite real combination of directions *)
  let arch_deriv_vsum_direction =
    let LINTAC ths =
      USE_THEN "lin" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
      REWRITE_TAC[RESTRICTION; FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
      REPEAT CONJ_TAC THEN X_GEN_TAC `e:B->complex` THEN
      ASM_CASES_TAC `(e:B->complex) IN complex_embeddings l` THEN
      ASM_SIMP_TAC(ths @ [CX_ADD; CX_MUL; COMPLEX_VEC_0; ARITH]) THEN
      CONV_TAC COMPLEX_RING in
    prove
   (`!(l:B ring) lin (d:(((B->complex)->complex)^2^2->complex)->bool)
       (q:((B->complex)->complex)^2^2->complex) (y:((B->complex)->complex)^2^2)
      (rs:C->bool) (wm:C->((B->complex)->complex)^2^2) (c:C->real).
       number_field l /\
       (!x u s.
        (lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2) x u s =
                (lambda i j. RESTRICTION (complex_embeddings l)
                   (\e. (x$i$j) e + Cx s * (u$i$j) e))) /\
       (!q. q IN d
            ==> continuous_map (general_linear_topology (infinite_adele_ring
                l) (infinite_adele_topology l),euclidean) q /\
                !u. (!i j. u$i$j IN ring_carrier(infinite_adele_ring l))
                    ==> (!x. x IN topspace(general_linear_topology
                        (infinite_adele_ring l) (infinite_adele_topology l))
                             ==> (\t:real^1. q(lin x u (drop t)))
                                 differentiable (at (lift(&0)))) /\
                        (\x. vector_derivative
                               (\t:real^1. q(lin x u (drop t)))
                               (at (lift(&0)))) IN d) /\
       q IN d /\
       y IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
       FINITE rs /\
       (!r i j. r IN rs
                ==> ((wm r)$i$j) IN ring_carrier(infinite_adele_ring l))
       ==> ((\t. q(lin y ((lambda i j. RESTRICTION (complex_embeddings l)
                             (\e. vsum rs (\r. Cx(c r) * ((wm r)$i$j) e))):
                                 ((B->complex)->complex)^2^2)
                      (drop t)))
            has_vector_derivative
            vsum rs (\r. Cx(c r) *
                        vector_derivative (\t. q(lin y (wm r) (drop t)))
                                          (at (lift(&0)))))
           (at (lift(&0)))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "lin")
     (CONJUNCTS_THEN2 (LABEL_TAC "fam") (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))))) THEN
    SUBGOAL_THEN `ring_matrix (infinite_adele_ring l)
        (y:((B->complex)->complex)^2^2)` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE]; ALL_TAC] THEN
    UNDISCH_TAC `FINITE(rs:C->bool)` THEN
    SPEC_TAC(`rs:C->bool`,`rs:C->bool`) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[VSUM_CLAUSES] THEN DISCH_THEN(K ALL_TAC) THEN
      SUBGOAL_THEN
       `!t.
        (lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2) y ((lambda i j. RESTRICTION
            (complex_embeddings l) (\e. vec 0)):((B-> complex)-> complex)^2^2)
            t = y`
       (fun th -> REWRITE_TAC[th; HAS_VECTOR_DERIVATIVE_CONST]) THEN
      X_GEN_TAC `t:real` THEN
      GEN_REWRITE_TAC RAND_CONV
       [GSYM(MP (ISPECL [`l:B ring`; `y:((B->complex)->complex)^2^2`;
           `y:((B->complex)->complex)^2^2`] arch_lin_zero)
               (ASSUME `ring_matrix (infinite_adele_ring l)
                   (y:((B->complex)->complex)^2^2)`))] THEN
      LINTAC [];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`r0:C`; `rs:C->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
    DISCH_THEN(LABEL_TAC "wins") THEN
    SIMP_TAC[VSUM_CLAUSES; ASSUME `FINITE(rs:C->bool)`;
             ASSUME `~((r0:C) IN rs)`] THEN
    SUBGOAL_THEN `!r i j. r IN rs ==> ((wm:C->((B->complex)->complex)^2^2)
        r)$i$j IN
                            ring_carrier(infinite_adele_ring l)` ASSUME_TAC
                                THENL
     [REPEAT STRIP_TAC THEN USE_THEN "wins" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_INSERT]; ALL_TAC] THEN
    SUBGOAL_THEN `!i j. ((wm:C->((B->complex)->complex)^2^2) r0)$i$j IN
                        ring_carrier(infinite_adele_ring l)` ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN USE_THEN "wins" MATCH_MP_TAC THEN
      REWRITE_TAC[IN_INSERT]; ALL_TAC] THEN
    USE_THEN "ih" (fun ih -> LABEL_TAC "ew" (MATCH_MP VECTOR_DERIVATIVE_AT
      (MP ih (ASSUME `!r i j. r IN rs ==> ((wm:C->((B->complex)->complex)^2^2)
          r)$i$j IN
                            ring_carrier(infinite_adele_ring l)`)))) THEN
    MP_TAC(ISPECL
        [`lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2`; `q:((B-> complex)->
            complex)^2^2-> complex`; `y:((B-> complex)-> complex)^2^2`;
            `(wm:C-> ((B-> complex)-> complex)^2^2) r0`;
      `(lambda i j. RESTRICTION (complex_embeddings l) (\e. Cx((c:C->real) r0)
          * (((wm:C->((B->complex)->complex)^2^2) r0)$i$j) e)):
          ((B->complex)->complex)^2^2`; `(c:C->real) r0`;
      `vector_derivative (\t:real^1.
        (q:((B-> complex)-> complex)^2^2-> complex)((lin:((B-> complex)->
            complex)^2^2-> ((B-> complex)-> complex)^2^2-> real-> ((B->
            complex)-> complex)^2^2) y ((wm:C-> ((B-> complex)-> complex)^2^2)
            r0)
         (drop t))) (at (lift(&0)))`] arch_deriv_scale_direction) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [LINTAC [];
        USE_THEN "fam" (MP_TAC o SPEC
            `q:((B->complex)->complex)^2^2->complex`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o SPEC `(wm:C->((B->complex)->complex)^2^2) r0` o
            CONJUNCT2) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o SPEC `y:((B->complex)->complex)^2^2` o CONJUNCT1)
            THEN
        REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        REWRITE_TAC[VECTOR_DERIVATIVE_WORKS]];
      DISCH_THEN(LABEL_TAC "ev" o MATCH_MP VECTOR_DERIVATIVE_AT)] THEN
    MP_TAC(ISPECL [`l:B ring`;
        `lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2`; `d:(((B-> complex)->
            complex)^2^2-> complex)-> bool`;
      `q:((B->complex)->complex)^2^2->complex`;
          `y:((B->complex)->complex)^2^2`; `(lambda i j. RESTRICTION
          (complex_embeddings l) (\e. Cx((c:C->real) r0) *
          (((wm:C->((B->complex)->complex)^2^2) r0)$i$j) e)):
          ((B->complex)->complex)^2^2`; `(lambda i j. RESTRICTION
          (complex_embeddings l) (\e. vsum (rs:C->bool) (\r. Cx((c:C->real) r)
          * (((wm:C->((B->complex)->complex)^2^2) r)$i$j) e))):
          ((B->complex)->complex)^2^2`; `(lambda i j. RESTRICTION
          (complex_embeddings l) (\e. Cx((c:C->real) r0) *
          (((wm:C->((B->complex)->complex)^2^2) r0)$i$j) e + vsum (rs:C->bool)
          (\r. Cx(c r) * ((wm r)$i$j) e))):((B->complex)->complex)^2^2`]
      arch_deriv_add_direction_gl2) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [MATCH_MP_TAC arch_matrix_entries_all THEN
        SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN REPEAT STRIP_TAC THEN
        REWRITE_TAC[RESTRICTION_IN_INFINITE_ADELES; CNJ_MUL; CNJ_CX] THEN
        REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
        MATCH_MP_TAC INFINITE_ADELE_CNJ THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC arch_matrix_entries_all THEN
        SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC arch_adele_vsum THEN ASM_SIMP_TAC[ETA_AX];
        SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; RESTRICTION]];
      ALL_TAC] THEN
    USE_THEN "ev" (fun ev -> USE_THEN "ew" (fun ew ->
      DISCH_THEN(MP_TAC o REWRITE_RULE[ev; ew; COMPLEX_CMUL]))) THEN
    REWRITE_TAC[]) in
  (* local let arch_sym_adele of FLT/archtestconv.ml *)
  (* the adele with value b at s and cnj b at the conjugate embedding *)
  let arch_sym_adele = prove
   (`!(l:B ring) (s:B->complex) (b:complex).
       s IN complex_embeddings l
       ==> RESTRICTION (complex_embeddings l)
             (\t. (if t = s then b else Cx(&0)) +
                  (if t = RESTRICTION (ring_carrier l) (cnj o s)
                   then cnj b else Cx(&0))) IN
           ring_carrier(infinite_adele_ring l)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_IN_INFINITE_ADELES] THEN
    X_GEN_TAC `t:B->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(RESTRICTION (ring_carrier l) (cnj o t) = (s:B->complex) <=>
       t = RESTRICTION (ring_carrier l) (cnj o s)) /\
      (RESTRICTION (ring_carrier l) (cnj o t) =
       RESTRICTION (ring_carrier l) (cnj o (s:B->complex)) <=> t = s)`
     (fun th -> REWRITE_TAC[th]) THENL
     [ASM_MESON_TAC[COMPLEX_EMBEDDINGS_CNJ_CNJ]; ALL_TAC] THEN
    SPEC_TAC(`t = RESTRICTION (ring_carrier l) (cnj o (s:B->complex))`,
             `p:bool`) THEN
    SPEC_TAC(`t:B->complex = s`,`q:bool`) THEN
    REPEAT GEN_TAC THEN BOOL_CASES_TAC `p:bool` THEN
    BOOL_CASES_TAC `q:bool` THEN
    REWRITE_TAC[CNJ_ADD; CNJ_CNJ; CNJ_CX] THEN CONV_TAC COMPLEX_RING) in
  (* local let arch_adele_sym_decomp of FLT/archtestconv.ml an *)
  (* infinite adele as a real combination of symmetric adeles *)
  let arch_adele_sym_decomp =
    let DELTA = prove
     (`!(es:A->bool) e (gf:A->complex).
         e IN es ==> vsum es (\s. if s = e then gf s else Cx(&0)) = gf e`,
      REPEAT STRIP_TAC THEN
      TRANS_TAC EQ_TRANS
       `vsum es (\s:A. if s = e then (gf:A->complex) e else vec 0)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_VEC_0];
        ASM_REWRITE_TAC[VSUM_DELTA]]) in
    prove
   (`!(l:B ring) (z:(B->complex)->complex) (e:B->complex).
       number_field l /\ z IN ring_carrier(infinite_adele_ring l) /\
       e IN complex_embeddings l
       ==> z e =
           vsum (complex_embeddings l)
            (\s. Cx(Re(z s) / &2) *
                 ((if e = s then Cx(&1) else Cx(&0)) +
                  (if e = RESTRICTION (ring_carrier l) (cnj o s)
                   then cnj(Cx(&1)) else Cx(&0))) +
                 Cx(Im(z s) / &2) *
                 ((if e = s then ii else Cx(&0)) +
                  (if e = RESTRICTION (ring_carrier l) (cnj o s)
                   then cnj ii else Cx(&0))))`,
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `vsum (complex_embeddings l)
        (\s. (if s = e
              then (Cx(Re((z:(B->complex)->complex) s)) + ii * Cx(Im(z s))) /
                   Cx(&2)
              else Cx(&0)) +
             (if s = RESTRICTION (ring_carrier l) (cnj o (e:B->complex))
              then (Cx(Re(z s)) - ii * Cx(Im(z s))) / Cx(&2)
              else Cx(&0)))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[VSUM_ADD; FINITE_COMPLEX_EMBEDDINGS; DELTA;
                   COMPLEX_EMBEDDINGS_CNJ] THEN
      ASM_SIMP_TAC[INFINITE_ADELE_CNJ; RE_CNJ; IM_CNJ; CX_NEG] THEN
      GEN_REWRITE_TAC LAND_CONV [COMPLEX_EXPAND] THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `s:B->complex` THEN DISCH_TAC THEN
    BETA_TAC THEN
    SUBGOAL_THEN
     `(e = RESTRICTION (ring_carrier l) (cnj o s) <=>
       s = RESTRICTION (ring_carrier l) (cnj o (e:B->complex))) /\
      (e = s <=> s = e)`
     (fun th -> REWRITE_TAC[th]) THENL
     [ASM_MESON_TAC[COMPLEX_EMBEDDINGS_CNJ_CNJ]; ALL_TAC] THEN
    SPEC_TAC(`s = RESTRICTION (ring_carrier l) (cnj o (e:B->complex))`,
             `p:bool`) THEN
    SPEC_TAC(`s:B->complex = e`,`q:bool`) THEN
    REPEAT GEN_TAC THEN BOOL_CASES_TAC `p:bool` THEN
    BOOL_CASES_TAC `q:bool` THEN
    REWRITE_TAC[CNJ_CX; CNJ_II; CX_DIV] THEN CONV_TAC COMPLEX_FIELD) in
  (* local let arch_matrix_sym_decomp of FLT/archtestconv.ml an *)
  (* adele matrix as one finite real combination of directions *)
  let arch_matrix_sym_decomp =
    let NEST = prove
     (`!(ps:A->bool) (qs:C->bool) (f:A#C->real^N).
         FINITE ps /\ FINITE qs
         ==> vsum (ps CROSS qs) f = vsum ps (\p. vsum qs (\q. f(p,q)))`,
      (* Multivariate/vectors.ml *)
      ACCEPT_TAC VSUM_CROSS) in
    prove
   (`!(l:B ring) (u:((B->complex)->complex)^2^2) i j (e:B->complex).
       number_field l /\
       (!i j. u$i$j IN ring_carrier(infinite_adele_ring l)) /\
       1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\ e IN complex_embeddings l
       ==> (u$i$j) e =
           vsum ((complex_embeddings l CROSS {T,F}) CROSS ((1..2) CROSS (1..2)))
            (\r. Cx((if SND(FST r)
                     then Re((u$FST(SND r)$SND(SND r)) (FST(FST r)))
                     else Im((u$FST(SND r)$SND(SND r)) (FST(FST r)))) / &2) *
                 (((lambda i j. RESTRICTION (complex_embeddings l)
                     (\t. (if t = FST(FST r)
                           then (if SND r = (i,j)
                                 then (if SND(FST r) then Cx(&1) else ii)
                                 else Cx(&0))
                           else Cx(&0)) +
                          (if t = RESTRICTION (ring_carrier l) (cnj o FST(FST
                              r))
                           then cnj(if SND r = (i,j)
                                    then (if SND(FST r) then Cx(&1) else ii)
                                    else Cx(&0))
                           else Cx(&0)))):((B->complex)->complex)^2^2)$i$j) e)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `(u:((B->complex)->complex)^2^2)$i$j`;
        `e:B->complex`]
                  arch_adele_sym_decomp) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; RESTRICTION] THEN
    ASM_SIMP_TAC[NEST; FINITE_CROSS; FINITE_NUMSEG; FINITE_COMPLEX_EMBEDDINGS;
                 FINITE_INSERT; FINITE_EMPTY] THEN
    REWRITE_TAC[VSUM_2; FST; SND] THEN
    SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
             NOT_IN_EMPTY; VSUM_SING] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `s:B->complex` THEN DISCH_TAC THEN
    BETA_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
    SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ARITH_EQ; COND_ID; CNJ_CX; COMPLEX_VEC_0] THEN
    REWRITE_TAC[COMPLEX_ADD_LID; COMPLEX_ADD_RID; COMPLEX_MUL_RZERO]) in
  (* local let arch_deriv_direction_decomp of FLT/archtestconv.ml the *)
  (* derivative along any direction, by the decomposition *)
  let arch_deriv_direction_decomp =
    let LINTAC =
      USE_THEN "lin" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
      REWRITE_TAC[RESTRICTION; FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
      REPEAT CONJ_TAC THEN X_GEN_TAC `e:B->complex` THEN
      ASM_CASES_TAC `(e:B->complex) IN complex_embeddings l` THEN
      ASM_SIMP_TAC[ARITH] THEN CONV_TAC COMPLEX_RING in
    prove
   (`!(l:B ring) lin (d:(((B->complex)->complex)^2^2->complex)->bool)
       (q:((B->complex)->complex)^2^2->complex)
       (y:((B->complex)->complex)^2^2) (u:((B->complex)->complex)^2^2).
       number_field l /\
       (!x u s.
        (lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2) x u s =
                (lambda i j. RESTRICTION (complex_embeddings l)
                   (\e. (x$i$j) e + Cx s * (u$i$j) e))) /\
       (!q. q IN d
            ==> continuous_map (general_linear_topology (infinite_adele_ring
                l) (infinite_adele_topology l),euclidean) q /\
                !u. (!i j. u$i$j IN ring_carrier(infinite_adele_ring l))
                    ==> (!x. x IN topspace(general_linear_topology
                        (infinite_adele_ring l) (infinite_adele_topology l))
                             ==> (\t:real^1. q(lin x u (drop t)))
                                 differentiable (at (lift(&0)))) /\
                        (\x. vector_derivative
                               (\t:real^1. q(lin x u (drop t)))
                               (at (lift(&0)))) IN d) /\
       q IN d /\
       y IN group_carrier(general_linear_group(infinite_adele_ring l)) /\
       (!i j. u$i$j IN ring_carrier(infinite_adele_ring l))
       ==> ((\t. q(lin y u (drop t))) has_vector_derivative
            vsum ((complex_embeddings l CROSS {T,F}) CROSS ((1..2) CROSS
                (1..2)))
             (\r. Cx((if SND(FST r) then
                 Re(((u:((B->complex)->complex)^2^2)$FST(SND r)$SND(SND r))
                 (FST(FST r))) else Im((u$FST(SND r)$SND(SND r)) (FST(FST
                 r)))) / &2) *
                  vector_derivative (\t. q(lin y ((lambda i j. RESTRICTION
                      (complex_embeddings l) (\t. (if t = FST(FST r) then (if
                      SND r = (i,j) then (if SND(FST r) then Cx(&1) else ii)
                      else Cx(&0)) else Cx(&0)) + (if t = RESTRICTION
                      (ring_carrier l) (cnj o FST(FST r)) then cnj(if SND r =
                      (i,j) then (if SND(FST r) then Cx(&1) else ii) else
                      Cx(&0)) else Cx(&0)))):((B->complex)->complex)^2^2)
                      (drop t)))
                                    (at (lift(&0)))))
           (at (lift(&0)))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "lin")
     (CONJUNCTS_THEN2 (LABEL_TAC "fam") STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN
     `!um:((B->complex)->complex)^2^2. (!i j e. 1 <= i /\ i <= 2 /\ 1 <= j /\ j
         <= 2 /\
                      e IN complex_embeddings l
                      ==> (um$i$j) e = ((u:((B->complex)->complex)^2^2)$i$j) e)
             ==> !t.
        (lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2) y um t = lin y u t`
     (LABEL_TAC "gen") THENL
     [GEN_TAC THEN DISCH_TAC THEN LINTAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `!i j e. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
              e IN complex_embeddings l
              ==> (((lambda i j. RESTRICTION (complex_embeddings l) (\e. vsum
                  ((complex_embeddings l CROSS {T,F}) CROSS ((1..2) CROSS
                  (1..2))) (\r. Cx((if SND(FST r) then
                  Re(((u:((B->complex)->complex)^2^2)$FST(SND r)$SND(SND r))
                  (FST(FST r))) else Im((u$FST(SND r)$SND(SND r)) (FST(FST
                  r)))) / &2) * (((lambda i j. RESTRICTION (complex_embeddings
                  l) (\t. (if t = FST(FST r) then (if SND r = (i,j) then (if
                  SND(FST r) then Cx(&1) else ii) else Cx(&0)) else Cx(&0)) +
                  (if t = RESTRICTION (ring_carrier l) (cnj o FST(FST r)) then
                  cnj(if SND r = (i,j) then (if SND(FST r) then Cx(&1) else
                  ii) else Cx(&0)) else Cx(&0)))):
                  ((B->complex)->complex)^2^2)$i$j) e))):
                  ((B->complex)->complex)^2^2)$i$j) e =
                  ((u:((B->complex)->complex)^2^2)$i$j) e`
     ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `u:((B->complex)->complex)^2^2`; `i:num`;
          `j:num`;
                     `e:B->complex`] arch_matrix_sym_decomp) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; RESTRICTION];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun ueq -> USE_THEN "gen" (fun gen ->
      LABEL_TAC "ueq" (MATCH_MP gen ueq))) THEN
    MP_TAC(ISPECL [`l:B ring`;
        `lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2`; `d:(((B-> complex)->
            complex)^2^2-> complex)-> bool`;
                   `q:((B->complex)->complex)^2^2->complex`;
                       `y:((B->complex)->complex)^2^2`; `((complex_embeddings
                       (l:B ring) CROSS {T,F}) CROSS ((1..2) CROSS (1..2)))`;
                       `(\r:((B->complex)#bool)#(num#num). (lambda i j.
                       RESTRICTION (complex_embeddings l) (\t. (if t = FST(FST
                       r) then (if SND r = (i,j) then (if SND(FST r) then
                       Cx(&1) else ii) else Cx(&0)) else Cx(&0)) + (if t =
                       RESTRICTION (ring_carrier l) (cnj o FST(FST r)) then
                       cnj(if SND r = (i,j) then (if SND(FST r) then Cx(&1)
                       else ii) else Cx(&0)) else Cx(&0)))):
                       ((B->complex)->complex)^2^2)`; `(\r:((B->complex)#bool)#
                       (num#num). (if SND(FST r) then
                       Re(((u:((B->complex)->complex)^2^2)$FST(SND r)$SND(SND
                       r)) (FST(FST r))) else Im((u$FST(SND r)$SND(SND r))
                       (FST(FST r)))) / &2)`]
                  arch_deriv_vsum_direction) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG; FINITE_INSERT; FINITE_EMPTY;
                     FINITE_COMPLEX_EMBEDDINGS];
        REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
        REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; FST; SND] THEN
        MAP_EVERY X_GEN_TAC [`s:B->complex`; `b:bool`; `i0:num`; `j0:num`] THEN
        STRIP_TAC THEN MATCH_MP_TAC arch_matrix_entries_all THEN
        SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC arch_sym_adele THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN USE_THEN "ueq" (fun th -> REWRITE_TAC[th])) in
  (* local let arch_ring_matrix_mul_eval of FLT/archtestconv.ml *)
  (* products of adele matrices, entrywise at the embeddings *)
  let arch_ring_matrix_mul_eval = prove
   (`!(l:B ring) (a:((B->complex)->complex)^2^2)
       (h:((B->complex)->complex)^2^2).
       ring_matrix (infinite_adele_ring l) a /\
       ring_matrix (infinite_adele_ring l) h
       ==> ring_matrix_mul (infinite_adele_ring l) a h =
           (lambda i j. RESTRICTION (complex_embeddings l)
              (\e. (a$i$1) e * (h$1$j) e + (a$i$2) e * (h$2$j) e))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN STRIP_TAC THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; ring_matrix_mul] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_SUM_1_2; RING_MUL; ARITH] THEN
    REWRITE_TAC[infinite_adele_ring; SUBRING_GENERATED; PRODUCT_RING] THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; RESTRICTION; FUN_EQ_THM; BETA_THM] THEN
    GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]) in
  (* local let arch_lin_shift of FLT/archtestconv.ml shifts *)
  (* of the line lin z w by a real parameter *)
  let arch_lin_shift = prove
   (`!(l:B ring) lin (z:((B->complex)->complex)^2^2)
      (w:((B->complex)->complex)^2^2) s0 t.
       (!x u s. (lin:((B->complex)->complex)^2^2->((B->complex)->complex)^2^2->
                     real->((B->complex)->complex)^2^2) x u s =
                (lambda i j. RESTRICTION (complex_embeddings l)
                   (\e. (x$i$j) e + Cx s * (u$i$j) e)))
       ==> lin (lin z w s0) w t = lin z w (s0 + t)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    REWRITE_TAC[RESTRICTION; FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
    REPEAT CONJ_TAC THEN X_GEN_TAC `e:B->complex` THEN
    ASM_CASES_TAC `(e:B->complex) IN complex_embeddings l` THEN
    ASM_REWRITE_TAC[CX_ADD] THEN CONV_TAC COMPLEX_RING) in
  (* local let arch_lin_deriv_at_point of FLT/archtestconv.ml the *)
  (* decomposed derivative along lin y w at any real point *)
  let arch_lin_deriv_at_point = prove
   (`!(l:B ring) lin (d:((((B->complex)->complex)^2^2)->complex)->bool)
       (q:((B->complex)->complex)^2^2->complex)
      (y:((B->complex)->complex)^2^2) (w:((B->complex)->complex)^2^2) s0.
       number_field l /\
       (!x u s.
        (lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2) x u s =
                (lambda i j. RESTRICTION (complex_embeddings l)
                   (\e. (x$i$j) e + Cx s * (u$i$j) e))) /\
       (!q. q IN d
            ==> continuous_map (general_linear_topology (infinite_adele_ring
                l) (infinite_adele_topology l),euclidean) q /\
                !u. (!i j. u$i$j IN ring_carrier(infinite_adele_ring l))
                    ==> (!x. x IN topspace(general_linear_topology
                        (infinite_adele_ring l) (infinite_adele_topology l))
                             ==> (\t:real^1. q(lin x u (drop t)))
                                 differentiable (at (lift(&0)))) /\
                        (\x. vector_derivative
                               (\t:real^1. q(lin x u (drop t)))
                               (at (lift(&0)))) IN d) /\
       q IN d /\
       lin y w s0 IN group_carrier(general_linear_group(infinite_adele_ring
           l)) /\
       (!i j. w$i$j IN ring_carrier(infinite_adele_ring l))
       ==> ((\t. q(lin y w (drop t))) has_vector_derivative
            vsum ((complex_embeddings l CROSS {T,F}) CROSS ((1..2) CROSS
                (1..2))) (\r. Cx((if SND(FST r) then
                Re(((w:((B->complex)->complex)^2^2)$FST(SND r)$SND(SND r))
                (FST(FST r))) else Im(((w:((B->complex)->complex)^2^2)$FST(SND
                r)$SND(SND r)) (FST(FST r)))) / &2) * vector_derivative (\t.
                q(lin (lin (y:((B->complex)->complex)^2^2)
                (w:((B->complex)->complex)^2^2) (s0:real)) ((lambda i j.
                RESTRICTION (complex_embeddings l) (\t. (if t = FST(FST r)
                then (if SND r = (i,j) then (if SND(FST r) then Cx(&1) else
                ii) else Cx(&0)) else Cx(&0)) + (if t = RESTRICTION
                (ring_carrier l) (cnj o FST(FST r)) then cnj(if SND r = (i,j)
                then (if SND(FST r) then Cx(&1) else ii) else Cx(&0)) else
                Cx(&0)))):((B->complex)->complex)^2^2) (drop t))) (at
                (lift(&0)))))
           (at (lift s0))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "lin")
     (CONJUNCTS_THEN2 (LABEL_TAC "fam") STRIP_ASSUME_TAC))) THEN
    MP_TAC(ISPECL [`l:B ring`;
        `lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2`; `d:((((B-> complex)->
            complex)^2^2)-> complex)-> bool`;
                   `q:((B->complex)->complex)^2^2->complex`;
        `(lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2) y w s0`;
                   `w:((B->complex)->complex)^2^2`]
                       arch_deriv_direction_decomp) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN
     `(\t:real^1.
        (q:((B-> complex)-> complex)^2^2-> complex)((lin:((B-> complex)->
            complex)^2^2-> ((B-> complex)-> complex)^2^2-> real-> ((B->
            complex)-> complex)^2^2) y w (drop t))) =
      (\t. q(lin (lin y w s0) w (drop t))) o (\t. t - lift s0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `t:real^1` THEN
      MP_TAC(ISPECL [`l:B ring`;
        `lin:((B-> complex)-> complex)^2^2-> ((B-> complex)-> complex)^2^2->
            real-> ((B-> complex)-> complex)^2^2`; `y:((B-> complex)->
            complex)^2^2`; `w:((B-> complex)-> complex)^2^2`; `s0:real`;
                     `drop(t - lift s0)`] arch_lin_shift) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[DROP_SUB; LIFT_DROP; REAL_ARITH `!a b:real. a + (b - a) = b`];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\t:real^1. t - lift s0`;
                   `\t:real^1.
        (q:((B-> complex)-> complex)^2^2-> complex)((lin:((B-> complex)->
            complex)^2^2-> ((B-> complex)-> complex)^2^2-> real-> ((B->
            complex)-> complex)^2^2) (lin y w s0) w (drop t))`;
                   `vec 1:real^1`;
                   `vsum ((complex_embeddings l CROSS {T,F}) CROSS ((1..2)
                       CROSS (1..2))) (\r. Cx((if SND(FST r) then
                       Re(((w:((B->complex)->complex)^2^2)$FST(SND r)$SND(SND
                       r)) (FST(FST r))) else
                       Im(((w:((B->complex)->complex)^2^2)$FST(SND r)$SND(SND
                       r)) (FST(FST r)))) / &2) * vector_derivative (\t. q(lin
                       (lin (y:((B->complex)->complex)^2^2)
                       (w:((B->complex)->complex)^2^2) (s0:real)) ((lambda i
                       j. RESTRICTION (complex_embeddings l) (\t. (if t =
                       FST(FST r) then (if SND r = (i,j) then (if SND(FST r)
                       then Cx(&1) else ii) else Cx(&0)) else Cx(&0)) + (if t
                       = RESTRICTION (ring_carrier l) (cnj o FST(FST r)) then
                       cnj(if SND r = (i,j) then (if SND(FST r) then Cx(&1)
                       else ii) else Cx(&0)) else Cx(&0)))):
                       ((B->complex)->complex)^2^2) (drop t))) (at
                       (lift(&0))))`; `lift s0`] VECTOR_DIFF_CHAIN_AT) THEN
    REWRITE_TAC[DROP_VEC; VECTOR_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `vec 1:real^1 = vec 1 - vec 0` SUBST1_TAC THENL
       [REWRITE_TAC[VECTOR_SUB_RZERO]; ALL_TAC] THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB THEN
      REWRITE_TAC[HAS_VECTOR_DERIVATIVE_ID; HAS_VECTOR_DERIVATIVE_CONST];
      REWRITE_TAC[VECTOR_SUB_REFL; GSYM LIFT_NUM] THEN FIRST_ASSUM
          ACCEPT_TAC]) in
  (* near 0, y + s v + r w stays in a given open neighbourhood of y *)
  let arch_lin2_open_nbhd = prove
   (`!(k:A ring) lin (y:(((A->complex)->complex)^2^2))
     (v:(((A->complex)->complex)^2^2)) (w:(((A->complex)->complex)^2^2))
     (uu:(((A->complex)->complex)^2^2)->bool).
       number_field k /\ (!x u s. (lin:((A->complex)->complex)^2^2->
         ((A->complex)->complex)^2^2-> real-> ((A->complex)->complex)^2^2) x u s
         = (lambda i j. RESTRICTION (complex_embeddings k) (\e. (x$i$j) e + Cx s
         * (u$i$j) e))) /\
       y IN (group_carrier(general_linear_group(infinite_adele_ring k))) /\ (!i
         j. v$i$j IN ring_carrier(infinite_adele_ring k)) /\ (!i j. w$i$j IN
         ring_carrier(infinite_adele_ring k)) /\
       open_in (general_linear_topology (infinite_adele_ring k)
         (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology) uu /\
         y IN uu
       ==> ?d. &0 < d /\
               !s r. abs s < d /\ abs r < d ==> lin (lin y v s) w r IN uu`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "lin") STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`k:A ring`; `lin:(((A->complex)->complex)^2^2->
      ((A->complex)->complex)^2^2-> real-> ((A->complex)->complex)^2^2)`;
                   `y:(((A->complex)->complex)^2^2)`;
                     `v:(((A->complex)->complex)^2^2)`;
                     `w:(((A->complex)->complex)^2^2)`] arch_lin2_gl2_open) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `ob:real^2->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "obin")))) THEN
    SUBGOAL_THEN `ring_matrix (infinite_adele_ring (k:A ring))
      (y:(((A->complex)->complex)^2^2))` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE]; ALL_TAC] THEN
    MP_TAC(ASSUME `ring_matrix (infinite_adele_ring (k:A ring))
      (y:(((A->complex)->complex)^2^2))`) THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN DISCH_TAC THEN
    SUBGOAL_THEN `!u:(((A->complex)->complex)^2^2).
      (lin:(((A->complex)->complex)^2^2-> ((A->complex)->complex)^2^2-> real->
      ((A->complex)->complex)^2^2)) y u (&0) = y`
     (LABEL_TAC "lin0") THENL
     [USE_THEN "lin" (fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[arch_lin_zero]; ALL_TAC] THEN
    SUBGOAL_THEN
     `continuous_map (subtopology euclidean ob,(general_linear_topology
       (infinite_adele_ring (k:A ring)) (infinite_adele_topology
       k):(((A->complex)->complex)^2^2)topology))
        (\z:real^2. (lin:(((A->complex)->complex)^2^2->
          ((A->complex)->complex)^2^2-> real-> ((A->complex)->complex)^2^2)) (lin
          y v (z$1)) w (z$2))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC continuous_map_into_infinite_adele_gl2 THEN
      REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY] THEN CONJ_TAC THENL
       [X_GEN_TAC `z:real^2` THEN DISCH_TAC THEN
        USE_THEN "obin" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      REPEAT STRIP_TAC THEN USE_THEN "lin" (fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN
      REWRITE_TAC[CONTINUOUS_MAP_INTO_INFINITE_ADELES;
                  TOPSPACE_EUCLIDEAN_SUBTOPOLOGY] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `z:real^2` THEN DISCH_TAC THEN
        REPEAT(MATCH_MP_TAC arch_lin_entry_in_carrier THEN
               REWRITE_TAC[ETA_AX] THEN CONJ_TAC) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `t:A->complex` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      REWRITE_TAC[CONTINUOUS_MAP_EUCLIDEAN] THEN
      MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
      X_GEN_TAC `z:real^2` THEN DISCH_TAC THEN
      SUBGOAL_THEN `!x:real^2. x$1 = basis 1 dot x /\ x$2 = basis 2 dot x`
       (fun th -> REWRITE_TAC[th]) THENL
       [SIMP_TAC[DOT_BASIS; DIMINDEX_2; ARITH]; ALL_TAC] THEN
      REPEAT((MATCH_MP_TAC CONTINUOUS_ADD ORELSE
              MATCH_MP_TAC CONTINUOUS_COMPLEX_MUL) THEN CONJ_TAC) THEN
      REWRITE_TAC[CONTINUOUS_CONST; CONTINUOUS_AT_CX_DOT];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `uu:(((A->complex)->complex)^2^2)->bool` o
      MATCH_MP (REWRITE_RULE[IMP_CONJ] OPEN_IN_CONTINUOUS_MAP_PREIMAGE)) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP OPEN_IN_OPEN_EQ th]) THEN
    REWRITE_TAC[OPEN_CONTAINS_BALL; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `vec 0:real^2` o CONJUNCT1) THEN
    REWRITE_TAC[VEC_COMPONENT] THEN
    USE_THEN "lin0" (fun th -> REWRITE_TAC[th]) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `d / &2` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`s:real`; `r:real`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `vector[s;r]:real^2` o
      REWRITE_RULE[SUBSET]) THEN
    REWRITE_TAC[IN_BALL; IN_ELIM_THM; VECTOR_2; DIST_0] THEN
    ANTS_TAC THENL
     [MP_TAC(ISPEC `vector[s;r]:real^2` NORM_LE_L1) THEN
      REWRITE_TAC[DIMINDEX_2; SUM_2; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
      SIMP_TAC[]]) in

  (* off a compact set where q vanishes, its directional derivatives vanish *)
  let arch_deriv_support = prove
   (`!(k:A ring) lin (q:(((A->complex)->complex)^2^2)->complex)
     (c:(((A->complex)->complex)^2^2)->bool) (w:(((A->complex)->complex)^2^2))
     (x:(((A->complex)->complex)^2^2)).
       number_field k /\ (!x u s. (lin:((A->complex)->complex)^2^2->
         ((A->complex)->complex)^2^2-> real-> ((A->complex)->complex)^2^2) x u s
         = (lambda i j. RESTRICTION (complex_embeddings k) (\e. (x$i$j) e + Cx s
         * (u$i$j) e))) /\
       compact_in (general_linear_topology (infinite_adele_ring k)
         (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology) c /\
       (!z. z IN (group_carrier(general_linear_group(infinite_adele_ring k))) /\
         ~(z IN c) ==> q z = Cx(&0)) /\
       (!i j. w$i$j IN ring_carrier(infinite_adele_ring k)) /\ x IN
         (group_carrier(general_linear_group(infinite_adele_ring k))) /\ ~(x IN
         c)
       ==> ((\t. q(lin x w (drop t))) has_vector_derivative Cx(&0))
           (at (lift(&0)))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "lin") STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPEC `k:A ring` TOPOLOGICAL_RING_INFINITE_ADELE_RING) THEN
    REWRITE_TAC[topological_ring] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `lin:(((A->complex)->complex)^2^2->
      ((A->complex)->complex)^2^2-> real-> ((A->complex)->complex)^2^2)`;
                   `x:(((A->complex)->complex)^2^2)`;
                     `w:(((A->complex)->complex)^2^2)`;
                     `w:(((A->complex)->complex)^2^2)`;
                   `topspace((general_linear_topology (infinite_adele_ring (k:A
                     ring)) (infinite_adele_topology
                     k):(((A->complex)->complex)^2^2)topology):((((A->complex)->
                     complex)^2^2))topology) DIFF
                     (c:(((A->complex)->complex)^2^2)->bool)`]
      arch_lin2_open_nbhd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_DIFF] THEN CONJ_TAC THENL
       [MATCH_MP_TAC OPEN_IN_DIFF THEN REWRITE_TAC[OPEN_IN_TOPSPACE] THEN
        MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC HAUSDORFF_SPACE_GENERAL_LINEAR_TOPOLOGY THEN
        ASM_REWRITE_TAC[HAUSDORFF_SPACE_INFINITE_ADELE_TOPOLOGY];
        ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_matrix (infinite_adele_ring (k:A ring))
      (x:(((A->complex)->complex)^2^2))` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE]; ALL_TAC] THEN
    SUBGOAL_THEN `!u:(((A->complex)->complex)^2^2).
      (lin:(((A->complex)->complex)^2^2-> ((A->complex)->complex)^2^2-> real->
      ((A->complex)->complex)^2^2)) x u (&0) = x`
     (LABEL_TAC "lin0") THENL
     [USE_THEN "lin" (fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[arch_lin_zero]; ALL_TAC] THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_AT THEN
    MAP_EVERY EXISTS_TAC [`\t:real^1. Cx(&0)`; `d:real`] THEN
    ASM_REWRITE_TAC[GSYM COMPLEX_VEC_0; HAS_VECTOR_DERIVATIVE_CONST] THEN
    X_GEN_TAC `t:real^1` THEN
    REWRITE_TAC[dist; NORM_1; DROP_SUB; LIFT_DROP; REAL_SUB_RZERO] THEN
    DISCH_TAC THEN CONV_TAC SYM_CONV THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`&0`; `drop t`]) THEN
    ASM_REWRITE_TAC[REAL_ABS_NUM] THEN
    USE_THEN "lin0" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[IN_DIFF; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    ASM_SMT_TAC[]) in

  (* the iterated derivatives of a compactly supported member along      *)
  (* finitely many fixed directions are bounded, uniformly in the lists   *)
  (* of a given length                                                    *)
  let arch_iter_bounded = prove
   (`!(k:A ring) lin (d:((((A->complex)->complex)^2^2)->complex)->bool)
     (c:(((A->complex)->complex)^2^2)->bool)
      (fa:(((A->complex)->complex)^2^2)->complex)
        (wd:C->(((A->complex)->complex)^2^2)) (sd:C->bool) m.
       number_field k /\ (!x u s. (lin:((A->complex)->complex)^2^2->
         ((A->complex)->complex)^2^2-> real-> ((A->complex)->complex)^2^2) x u s
         = (lambda i j. RESTRICTION (complex_embeddings k) (\e. (x$i$j) e + Cx s
         * (u$i$j) e))) /\ (!q. q IN d ==> continuous_map
         (general_linear_topology (infinite_adele_ring k)
         (infinite_adele_topology k),euclidean) q /\ !u. (!i j. u$i$j IN
         ring_carrier(infinite_adele_ring k)) ==> (!x. x IN
         topspace(general_linear_topology (infinite_adele_ring k)
         (infinite_adele_topology k)) ==> (\t:real^1. q(lin x u (drop t)))
         differentiable (at (lift(&0)))) /\ (\x. vector_derivative (\t:real^1.
         q(lin x u (drop t))) (at (lift(&0)))) IN d) /\
       fa IN d /\ compact_in (general_linear_topology (infinite_adele_ring k)
         (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology) c /\
       (!z. z IN (group_carrier(general_linear_group(infinite_adele_ring k))) /\
         ~(z IN c) ==> fa z = Cx(&0)) /\
       FINITE sd /\
       (!r i j. r IN sd ==> (wd r)$i$j IN ring_carrier (infinite_adele_ring k))
       ==> ?b. !rs x. LENGTH rs = m /\ ALL (\r. r IN sd) rs /\ x IN
         (group_carrier(general_linear_group(infinite_adele_ring k)))
                      ==> norm(ITLIST (\(r:C)
                        (q:((A->complex)->complex)^2^2->complex)
                        (x:((A->complex)->complex)^2^2). vector_derivative (\t.
                        q((lin:((A->complex)->complex)^2^2->
                        ((A->complex)->complex)^2^2-> real->
                        ((A->complex)->complex)^2^2) x (wd r) (drop t))) (at
                        (lift(&0)))) rs fa x) <= b`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "lin")
       (CONJUNCTS_THEN2 (LABEL_TAC "fam") STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN
     `!rs. ALL (\r:C. r IN sd) rs
           ==> ITLIST (\(r:C) (q:((A->complex)->complex)^2^2->complex)
             (x:((A->complex)->complex)^2^2). vector_derivative (\t.
             q((lin:((A->complex)->complex)^2^2-> ((A->complex)->complex)^2^2->
             real-> ((A->complex)->complex)^2^2) x (wd r) (drop t))) (at
             (lift(&0)))) rs fa IN d /\
               !z. z IN (group_carrier(general_linear_group(infinite_adele_ring
                 (k:A ring)))) /\ ~(z IN c) ==> ITLIST (\(r:C)
                 (q:((A->complex)->complex)^2^2->complex)
                 (x:((A->complex)->complex)^2^2). vector_derivative (\t.
                 q((lin:((A->complex)->complex)^2^2->
                 ((A->complex)->complex)^2^2-> real->
                 ((A->complex)->complex)^2^2) x (wd r) (drop t))) (at
                 (lift(&0)))) rs fa z = Cx(&0)`
    ASSUME_TAC THENL
     [LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST; ALL] THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MP th)) THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `!i j. ((wd:C->(((A->complex)->complex)^2^2)) h)$i$j IN
        ring_carrier (infinite_adele_ring (k:A ring))`
      ASSUME_TAC THENL
       [REPEAT GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      USE_THEN "fam" (MP_TAC o SPEC `ITLIST (\(r:C)
        (q:((A->complex)->complex)^2^2->complex) (x:((A->complex)->complex)^2^2).
        vector_derivative (\t. q((lin:((A->complex)->complex)^2^2->
        ((A->complex)->complex)^2^2-> real-> ((A->complex)->complex)^2^2) x (wd
        r) (drop t))) (at (lift(&0)))) (t:C list) fa`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `(wd:C->(((A->complex)->complex)^2^2)) h` o
        CONJUNCT2) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC) THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `z:(((A->complex)->complex)^2^2)` THEN STRIP_TAC THEN
      MATCH_MP_TAC VECTOR_DERIVATIVE_AT THEN
      MATCH_MP_TAC arch_deriv_support THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `c:(((A->complex)->complex)^2^2)->bool`]
        THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!rs. ?b. ALL (\r:C. r IN sd) rs
               ==> !x. x IN
                 (group_carrier(general_linear_group(infinite_adele_ring (k:A
                 ring)))) ==> norm(ITLIST (\(r:C)
                 (q:((A->complex)->complex)^2^2->complex)
                 (x:((A->complex)->complex)^2^2). vector_derivative (\t.
                 q((lin:((A->complex)->complex)^2^2->
                 ((A->complex)->complex)^2^2-> real->
                 ((A->complex)->complex)^2^2) x (wd r) (drop t))) (at
                 (lift(&0)))) rs fa x) <= b`
    MP_TAC THENL
     [X_GEN_TAC `rs:C list` THEN
      ASM_CASES_TAC `ALL (\r:C. r IN sd) rs` THENL
       [ALL_TAC; EXISTS_TAC `&0` THEN FIRST_ASSUM(fun th -> REWRITE_TAC[th])]
         THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `rs:C list`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      USE_THEN "fam" (MP_TAC o SPEC `ITLIST (\(r:C)
        (q:((A->complex)->complex)^2^2->complex) (x:((A->complex)->complex)^2^2).
        vector_derivative (\t. q((lin:((A->complex)->complex)^2^2->
        ((A->complex)->complex)^2^2-> real-> ((A->complex)->complex)^2^2) x (wd
        r) (drop t))) (at (lift(&0)))) (rs:C list) fa`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      MP_TAC(ISPECL
       [`(general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology
         k):(((A->complex)->complex)^2^2)topology):((((A->complex)->
         complex)^2^2))topology`; `euclidean:complex topology`;
        `ITLIST (\(r:C) (q:((A->complex)->complex)^2^2->complex)
          (x:((A->complex)->complex)^2^2). vector_derivative (\t.
          q((lin:((A->complex)->complex)^2^2-> ((A->complex)->complex)^2^2->
          real-> ((A->complex)->complex)^2^2) x (wd r) (drop t))) (at
          (lift(&0)))) (rs:C list) fa`; `c:(((A->complex)->complex)^2^2)->bool`]
          IMAGE_COMPACT_IN) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[COMPACT_IN_EUCLIDEAN] THEN
      DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
      REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `b:real` THEN DISCH_TAC THEN
      X_GEN_TAC `x:(((A->complex)->complex)^2^2)` THEN DISCH_TAC THEN
      ASM_CASES_TAC `(x:(((A->complex)->complex)^2^2)) IN c` THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `ITLIST (\(r:C) (q:((A->complex)->complex)^2^2->complex)
        (x:((A->complex)->complex)^2^2). vector_derivative (\t.
        q((lin:((A->complex)->complex)^2^2-> ((A->complex)->complex)^2^2-> real->
        ((A->complex)->complex)^2^2) x (wd r) (drop t))) (at (lift(&0)))) (rs:C
        list) fa x = Cx(&0)` SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[COMPLEX_NORM_0] THEN
        UNDISCH_TAC `&0 < b` THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `bf:C list->real`) THEN
    EXISTS_TAC
     `sum {rs:C list | LENGTH rs <= m /\ ALL (\r. r IN sd) rs}
          (\rs. abs(bf rs))` THEN
    MAP_EVERY X_GEN_TAC [`rs:C list`; `x:(((A->complex)->complex)^2^2)`] THEN
      STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs((bf:C list->real) rs)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `x <= b ==> x <= abs b`) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `rs:C list`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`{rs:C list}`; `{rs:C list | LENGTH rs <= m /\ ALL (\r. r IN sd) rs}`;
      `\rs:C list. abs(bf rs:real)`] SUM_SUBSET_SIMPLE) THEN
    REWRITE_TAC[SUM_SING; REAL_ABS_POS] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_LISTS_LENGTH_LE_ALL; SING_SUBSET; IN_ELIM_THM;
                 LE_REFL]) in

  (* the entries of the matrices of a compact set are bounded at the      *)
  (* embeddings                                                           *)
  let arch_entry_bound = prove
   (`!(k:A ring) (qc:(((A->complex)->complex)^2^2)->bool).
       number_field k /\ compact_in (general_linear_topology (infinite_adele_ring
         k) (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology) qc
       ==> ?b. &0 <= b /\
               !a i j em. a IN qc /\ 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
                         em IN (complex_embeddings k)
                         ==> norm((a$i$j) em) <= b`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` TOPOLOGICAL_RING_INFINITE_ADELE_RING) THEN
    REWRITE_TAC[topological_ring] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i j em. ?b. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\ em IN
       (complex_embeddings (k:A ring))
                  ==> !a:(((A->complex)->complex)^2^2). a IN qc ==> norm((a$i$j)
                    em) <= b`
    MP_TAC THENL
     [REPEAT GEN_TAC THEN
      ASM_CASES_TAC
       `1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\ (em:A->complex) IN
         (complex_embeddings (k:A ring))` THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `continuous_map ((general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology
         k):(((A->complex)->complex)^2^2)topology),euclidean)
         (\a:(((A->complex)->complex)^2^2). (a$i$j) (em:A->complex))`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL
         [`(general_linear_topology (infinite_adele_ring (k:A ring))
           (infinite_adele_topology
           k):(((A->complex)->complex)^2^2)topology):((((A->complex)->
           complex)^2^2))topology`; `(infinite_adele_topology (k:A ring))`;
           `euclidean:complex topology`;
          `\a:(((A->complex)->complex)^2^2). a$i$j`; `\z:(A->complex)->complex. z
            (em:A->complex)`]
         CONTINUOUS_MAP_COMPOSE) THEN
        REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[CONTINUOUS_MAP_INFINITE_ADELE_EVAL] THEN
        MP_TAC(ISPECL [`(infinite_adele_ring (k:A ring))`;
          `(infinite_adele_topology (k:A ring))`; `i:num`; `j:num`]
          (INST_TYPE [`:2`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY)) THEN
        ASM_REWRITE_TAC[DIMINDEX_2] THEN SIMP_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`(general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology
         k):(((A->complex)->complex)^2^2)topology):((((A->complex)->
         complex)^2^2))topology`; `euclidean:complex topology`;
        `\a:(((A->complex)->complex)^2^2). (a$i$j) (em:A->complex)`;
          `qc:(((A->complex)->complex)^2^2)->bool`]
       IMAGE_COMPACT_IN) THEN
      ASM_REWRITE_TAC[COMPACT_IN_EUCLIDEAN] THEN
      DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
      REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `bf:num->num->(A->complex)->real`) THEN
    EXISTS_TAC
     `sum ((1..2) CROSS ((1..2) CROSS (complex_embeddings (k:A ring))))
          (\(i,j,em). abs((bf:num->num->(A->complex)->real) i j em))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_POS_LE THEN
      REWRITE_TAC[FORALL_PAIR_THM; REAL_ABS_POS] THEN
      ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG; FINITE_COMPLEX_EMBEDDINGS];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs((bf:num->num->(A->complex)->real) i j em)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `x <= b ==> x <= abs b`) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`{(i:num,j:num,em:A->complex)}`; `(1..2) CROSS ((1..2) CROSS
       (complex_embeddings (k:A ring)))`;
      `\(i,j,em). abs((bf:num->num->(A->complex)->real) i j em)`]
     SUM_SUBSET_SIMPLE) THEN
    REWRITE_TAC[SUM_SING; FORALL_PAIR_THM; REAL_ABS_POS] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG; FINITE_COMPLEX_EMBEDDINGS;
                 SING_SUBSET; IN_CROSS; IN_NUMSEG]) in
  prove
   (`!(k:A ring) fa q1 q2 m.
       number_field k /\ is_arch_test_factor k fa /\
       compact_in (general_linear_topology (infinite_adele_ring k)
         (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology) q1 /\
         compact_in (general_linear_topology (infinite_adele_ring k)
         (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology) q2
       ==> ?bd. &0 <= bd /\
               !a1 a2 z dv (t:real^1).
                 a1 IN q1 /\ a2 IN q2 /\
                 z IN ring_carrier (infinite_adele_ring k) /\ dv IN ring_carrier
                   (infinite_adele_ring k) /\
                 (!em. em IN (complex_embeddings k) ==> norm(dv em) <= &1)
                 ==> norm(ITER m (\h x. h x - h(x + t))
                           (\x. fa(ring_matrix_mul (infinite_adele_ring k)
                             (ring_matrix_mul (infinite_adele_ring k) a1
                             (ring_mat2 (ring_1(infinite_adele_ring k))
                             (RESTRICTION ((complex_embeddings k)) (\em. z em +
                             Cx(drop x) * dv em)) (ring_0(infinite_adele_ring k))
                             (ring_1(infinite_adele_ring k)))) a2))
                           (vec 0)) <= bd * norm t pow m`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[is_arch_test_factor; LET_DEF; LET_END_DEF] THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `d:((((A->complex)->complex)^2^2)->complex)->bool`
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fam")))
       (X_CHOOSE_THEN `c:(((A->complex)->complex)^2^2)->bool`
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "supp"))))
     STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`k:A ring`; `q1:(((A->complex)->complex)^2^2)->bool`]
      arch_entry_bound) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b1:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "b1"))) THEN
    MP_TAC(ISPECL [`k:A ring`; `q2:(((A->complex)->complex)^2^2)->bool`]
      arch_entry_bound) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b2:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "b2"))) THEN
    SUBGOAL_THEN `FINITE ((complex_embeddings (k:A ring) CROSS {T,F}) CROSS
      ((1..2) CROSS (1..2)))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG; FINITE_INSERT; FINITE_EMPTY;
                   FINITE_COMPLEX_EMBEDDINGS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!(r:(((A->complex)#bool)#(num#num))) i j. r IN ((complex_embeddings (k:A
       ring) CROSS {T,F}) CROSS ((1..2) CROSS (1..2))) ==> (((lambda i j.
       RESTRICTION (complex_embeddings k) (\t. (if t = FST(FST r) then (if SND r
       = (i,j) then (if SND(FST r) then Cx(&1) else ii) else Cx(&0)) else Cx(&0))
       + (if t = RESTRICTION (ring_carrier k) (cnj o FST(FST r)) then cnj(if SND
       r = (i,j) then (if SND(FST r) then Cx(&1) else ii) else Cx(&0)) else
       Cx(&0)))):((A->complex)->complex)^2^2))$i$j IN ring_carrier
       (infinite_adele_ring k)`
    (LABEL_TAC "wwc") THENL
     [REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
      REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; FST; SND] THEN
      MAP_EVERY X_GEN_TAC [`s:A->complex`; `b:bool`; `i0:num`; `j0:num`] THEN
      STRIP_TAC THEN MATCH_MP_TAC arch_matrix_entries_all THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC arch_sym_adele THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `(\(x:((A->complex)->complex)^2^2)
       (u:((A->complex)->complex)^2^2) (s:real). (lambda i j. RESTRICTION
       (complex_embeddings (k:A ring)) (\e. (x$i$j) e + Cx s * (u$i$j)
       e)):((A->complex)->complex)^2^2)`;
       `d:((((A->complex)->complex)^2^2)->complex)->bool`;
       `c:(((A->complex)->complex)^2^2)->bool`;
      `fa:(((A->complex)->complex)^2^2)->complex`;
        `\r:(((A->complex)#bool)#(num#num)). ((lambda i j. RESTRICTION
        (complex_embeddings (k:A ring)) (\t. (if t = FST(FST r) then (if SND r =
        (i,j) then (if SND(FST r) then Cx(&1) else ii) else Cx(&0)) else Cx(&0))
        + (if t = RESTRICTION (ring_carrier k) (cnj o FST(FST r)) then cnj(if SND
        r = (i,j) then (if SND(FST r) then Cx(&1) else ii) else Cx(&0)) else
        Cx(&0)))):((A->complex)->complex)^2^2)`; `((complex_embeddings (k:A ring)
        CROSS {T,F}) CROSS ((1..2) CROSS (1..2)))`; `m:num`]
     arch_iter_bounded) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      USE_THEN "supp" (ACCEPT_TAC o
        REWRITE_RULE[TOPSPACE_GENERAL_LINEAR_TOPOLOGY]);
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b0:real` (LABEL_TAC "b0")) THEN
    EXISTS_TAC `(&(CARD ((complex_embeddings (k:A ring) CROSS {T,F}) CROSS
      ((1..2) CROSS (1..2)))) * b1 * b2) pow m * abs b0` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_POW_LE THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_REWRITE_TAC[REAL_POS];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC
     [`a1:(((A->complex)->complex)^2^2)`; `a2:(((A->complex)->complex)^2^2)`;
       `z:((A->complex)->complex)`; `dv:((A->complex)->complex)`; `t:real^1`]
       THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(a1:(((A->complex)->complex)^2^2)) IN
      (group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))) /\
      (a2:(((A->complex)->complex)^2^2)) IN
      (group_carrier(general_linear_group(infinite_adele_ring k)))`
      STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`(general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology
       k):(((A->complex)->complex)^2^2)topology):((((A->complex)->
       complex)^2^2))topology`; `q1:(((A->complex)->complex)^2^2)->bool`]
        COMPACT_IN_SUBSET_TOPSPACE) THEN
      MP_TAC(ISPECL [`(general_linear_topology (infinite_adele_ring (k:A ring))
        (infinite_adele_topology
        k):(((A->complex)->complex)^2^2)topology):((((A->complex)->
        complex)^2^2))topology`; `q2:(((A->complex)->complex)^2^2)->bool`]
        COMPACT_IN_SUBSET_TOPSPACE) THEN
      ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix (infinite_adele_ring (k:A ring))
      (a1:(((A->complex)->complex)^2^2)) /\ ring_matrix (infinite_adele_ring k)
      (a2:(((A->complex)->complex)^2^2))`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE]; ALL_TAC] THEN
    ABBREV_TAC `y:(((A->complex)->complex)^2^2) = ring_matrix_mul
      (infinite_adele_ring (k:A ring)) (ring_matrix_mul (infinite_adele_ring k)
      a1 (ring_mat2 (ring_1(infinite_adele_ring k)) z (ring_0(infinite_adele_ring
      k)) (ring_1(infinite_adele_ring k)))) a2` THEN
    ABBREV_TAC
     `w:(((A->complex)->complex)^2^2) = ring_matrix_mul (infinite_adele_ring (k:A
       ring)) (ring_matrix_mul (infinite_adele_ring k) a1 (ring_mat2
       (ring_0(infinite_adele_ring k)) dv (ring_0(infinite_adele_ring k))
       (ring_0(infinite_adele_ring k)))) a2` THEN
    SUBGOAL_THEN
     `!s. ring_matrix_mul (infinite_adele_ring (k:A ring)) (ring_matrix_mul
       (infinite_adele_ring k) a1 (ring_mat2 (ring_1(infinite_adele_ring k))
       (RESTRICTION ((complex_embeddings k)) (\em. z em + Cx s * dv em))
       (ring_0(infinite_adele_ring k)) (ring_1(infinite_adele_ring k)))) a2 =
          ((lambda i j. RESTRICTION (complex_embeddings k) (\e.
            ((y:(((A->complex)->complex)^2^2))$i$j) e + Cx s *
            ((w:(((A->complex)->complex)^2^2))$i$j)
            e)):((A->complex)->complex)^2^2)`
    (LABEL_TAC "line") THENL
     [GEN_TAC THEN MAP_EVERY EXPAND_TAC ["y"; "w"] THEN
      MATCH_MP_TAC GL2_INFINITE_ADELE_UNIPOTENT_LINE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\x:real^1. (fa:(((A->complex)->complex)^2^2)->complex)(ring_matrix_mul
       (infinite_adele_ring (k:A ring)) (ring_matrix_mul (infinite_adele_ring k)
       a1 (ring_mat2 (ring_1(infinite_adele_ring k)) (RESTRICTION
       ((complex_embeddings k)) (\em. z em + Cx(drop x) * dv em))
       (ring_0(infinite_adele_ring k)) (ring_1(infinite_adele_ring k)))) a2)) =
      (\x. fa(((lambda i j. RESTRICTION (complex_embeddings k) (\e.
        ((y:(((A->complex)->complex)^2^2))$i$j) e + Cx (drop x) *
        ((w:(((A->complex)->complex)^2^2))$i$j)
        e)):((A->complex)->complex)^2^2)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN AP_TERM_TAC THEN
      USE_THEN "line" MATCH_ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(!i j. (w:(((A->complex)->complex)^2^2))$i$j IN
      ring_carrier(infinite_adele_ring (k:A ring)))` ASSUME_TAC THENL
     [MATCH_MP_TAC arch_matrix_entries_all THEN
      MP_TAC(ISPECL [`(infinite_adele_ring (k:A ring))`; `ring_matrix_mul
        (infinite_adele_ring (k:A ring)) (a1:(((A->complex)->complex)^2^2))
        (ring_mat2 (ring_0(infinite_adele_ring k)) (dv:((A->complex)->complex))
        (ring_0(infinite_adele_ring k)) (ring_0(infinite_adele_ring k)))`;
                     `a2:(((A->complex)->complex)^2^2)`] RING_MATRIX_MUL) THEN
      ASM_REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!s. ((lambda i j. RESTRICTION (complex_embeddings (k:A ring))
      (\e. ((y:(((A->complex)->complex)^2^2))$i$j) e + Cx s *
      ((w:(((A->complex)->complex)^2^2))$i$j) e)):((A->complex)->complex)^2^2) IN
      (group_carrier(general_linear_group(infinite_adele_ring k)))` (LABEL_TAC
      "lgl") THENL
     [GEN_TAC THEN USE_THEN "line" (fun th -> REWRITE_TAC[GSYM th]) THEN
      REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
      REPEAT(MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1] THEN
      MATCH_MP_TAC arch_lin_entry_in_carrier THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`d:((((A->complex)->complex)^2^2)->complex)->bool`;
      `\(r:(((A->complex)#bool)#(num#num)))
        (q:(((A->complex)->complex)^2^2)->complex)
        (x:(((A->complex)->complex)^2^2)).
          vector_derivative (\t. q(((lambda i j. RESTRICTION (complex_embeddings
            (k:A ring)) (\e. (x$i$j) e + Cx (drop t) * ((((lambda i j.
            RESTRICTION (complex_embeddings k) (\t. (if t = FST(FST r) then (if
            SND r = (i,j) then (if SND(FST r) then Cx(&1) else ii) else Cx(&0))
            else Cx(&0)) + (if t = RESTRICTION (ring_carrier k) (cnj o FST(FST
            r)) then cnj(if SND r = (i,j) then (if SND(FST r) then Cx(&1) else
            ii) else Cx(&0)) else Cx(&0)))):((A->complex)->complex)^2^2))$i$j)
            e)):((A->complex)->complex)^2^2))) (at (lift(&0)))`;
      `\(q:(((A->complex)->complex)^2^2)->complex) (x:real^1). q(((lambda i j.
        RESTRICTION (complex_embeddings (k:A ring)) (\e.
        ((y:(((A->complex)->complex)^2^2))$i$j) e + Cx (drop x) *
        ((w:(((A->complex)->complex)^2^2))$i$j)
        e)):((A->complex)->complex)^2^2))`;
      `((complex_embeddings (k:A ring) CROSS {T,F}) CROSS ((1..2) CROSS
        (1..2)))`; `\r:(((A->complex)#bool)#(num#num)). ((if SND(FST r) then
        Re(((w:(((A->complex)->complex)^2^2))$FST(SND r)$SND(SND r)) (FST(FST
        r))) else Im(((w:(((A->complex)->complex)^2^2))$FST(SND r)$SND(SND r))
        (FST(FST r)))) / &2)`; `t:real^1`]
     ITERATED_DIFFERENCE_BOUND) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN CONJ_TAC THENL
       [MAP_EVERY X_GEN_TAC [`q:(((A->complex)->complex)^2^2)->complex`;
         `l:(((A->complex)#bool)#(num#num))`] THEN STRIP_TAC THEN
        USE_THEN "fam" (MP_TAC o SPEC `q:(((A->complex)->complex)^2^2)->complex`)
          THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o SPEC `((lambda i j. RESTRICTION (complex_embeddings
          (k:A ring)) (\t. (if t = FST(FST (l:(((A->complex)#bool)#(num#num))))
          then (if SND (l:(((A->complex)#bool)#(num#num))) = (i,j) then (if
          SND(FST (l:(((A->complex)#bool)#(num#num)))) then Cx(&1) else ii) else
          Cx(&0)) else Cx(&0)) + (if t = RESTRICTION (ring_carrier k) (cnj o
          FST(FST (l:(((A->complex)#bool)#(num#num))))) then cnj(if SND
          (l:(((A->complex)#bool)#(num#num))) = (i,j) then (if SND(FST
          (l:(((A->complex)#bool)#(num#num)))) then Cx(&1) else ii) else Cx(&0))
          else Cx(&0)))):((A->complex)->complex)^2^2)` o CONJUNCT2) THEN
        ANTS_TAC THENL
         [REPEAT GEN_TAC THEN USE_THEN "wwc" MATCH_MP_TAC THEN
          FIRST_ASSUM ACCEPT_TAC;
          SIMP_TAC[]];
        MAP_EVERY X_GEN_TAC [`q:(((A->complex)->complex)^2^2)->complex`;
          `x:real^1`] THEN DISCH_TAC THEN
        MP_TAC(ISPECL
         [`k:A ring`; `(\(x:((A->complex)->complex)^2^2)
           (u:((A->complex)->complex)^2^2) (s:real). (lambda i j. RESTRICTION
           (complex_embeddings (k:A ring)) (\e. (x$i$j) e + Cx s * (u$i$j)
           e)):((A->complex)->complex)^2^2)`;
           `d:((((A->complex)->complex)^2^2)->complex)->bool`;
          `q:(((A->complex)->complex)^2^2)->complex`;
            `y:(((A->complex)->complex)^2^2)`; `w:(((A->complex)->complex)^2^2)`;
            `drop x`]
         arch_lin_deriv_at_point) THEN
        REWRITE_TAC[LIFT_DROP; COMPLEX_CMUL] THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
          USE_THEN "lgl" MATCH_ACCEPT_TAC;
          REWRITE_TAC[]]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`m:num`;
      `fa:(((A->complex)->complex)^2^2)->complex`; `abs b0`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`ls:((((A->complex)#bool)#(num#num)))list`;
        `x:real^1`] THEN STRIP_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `x <= b ==> x <= abs b`) THEN
      USE_THEN "b0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "lgl" MATCH_ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `vec 0:real^1`) THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
    SUBGOAL_THEN
     `!i j e. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\ e IN (complex_embeddings
       (k:A ring))
              ==> ((w:(((A->complex)->complex)^2^2))$i$j) e =
                ((a1:(((A->complex)->complex)^2^2))$i$1) e * dv e *
                ((a2:(((A->complex)->complex)^2^2))$2$j) e`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && is_var(rhs(concl th)) &&
        fst(dest_var(rhs(concl th))) = "w")) THEN
      ASM_SIMP_TAC[arch_ring_matrix_mul_eval; RING_MATRIX_MUL;
                   RING_MATRIX_MAT2; RING_0] THEN
      ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; RESTRICTION;
                   RING_MAT2_COMPONENT; INFINITE_ADELE_RING_0_EVAL] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `sum ((complex_embeddings (k:A ring) CROSS {T,F}) CROSS ((1..2) CROSS
       (1..2))) (\r:(((A->complex)#bool)#(num#num)). abs(((if SND(FST r) then
       Re(((w:(((A->complex)->complex)^2^2))$FST(SND r)$SND(SND r)) (FST(FST r)))
       else Im(((w:(((A->complex)->complex)^2^2))$FST(SND r)$SND(SND r)) (FST(FST
       r)))) / &2))) <= &(CARD ((complex_embeddings k CROSS {T,F}) CROSS ((1..2)
       CROSS (1..2)))) * b1 * b2`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUM_BOUND THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_NUMSEG; FST; SND] THEN
      MAP_EVERY X_GEN_TAC [`em:A->complex`; `bt:bool`; `i0:num`; `j0:num`] THEN
      STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `norm(((w:(((A->complex)->complex)^2^2))$i0$j0)
        (em:A->complex))` THEN CONJ_TAC THENL
       [REWRITE_TAC[REAL_ABS_DIV; REAL_ABS_NUM] THEN
        MATCH_MP_TAC(REAL_ARITH `abs x <= n ==> abs x / &2 <= n`) THEN
        COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_NORM_GE_RE_IM];
        ALL_TAC] THEN
      ASM_SIMP_TAC[COMPLEX_NORM_MUL] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
      CONJ_TAC THENL
       [USE_THEN "b1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
        ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[NORM_POS_LE]; ALL_TAC] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
      ASM_SIMP_TAC[] THEN
      USE_THEN "b2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_MUL] THEN
    MATCH_MP_TAC(REAL_ARITH
     `x * b * n <= y * b * n ==> (x * n) * b <= (y * b) * n`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM REAL_POW_MUL] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUM_POS_LE THEN
      ASM_REWRITE_TAC[REAL_ABS_POS];
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[NORM_POS_LE]]);;

(* ------------------------------------------------------------------------- *)
(* The finite slice: one open neighbourhood of 0 in the finite adeles under  *)
(* which the slices of a finite test factor are invariant (tube lemma).      *)
(* ------------------------------------------------------------------------- *)

let GPS_FIN_SLICE_NBHD = prove
 (`!(k:A ring) fq qf1 qf2.
     number_field k /\ is_fin_test_factor k fq /\
     compact_in (general_linear_topology (finite_adele_ring(ring_of_integers
       k)) (finite_adele_topology(ring_of_integers
       k)):(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)topology) qf1
       /\ compact_in (general_linear_topology
       (finite_adele_ring(ring_of_integers k))
       (finite_adele_topology(ring_of_integers
       k)):(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)topology) qf2
     ==> ?nb. open_in (finite_adele_topology(ring_of_integers k)) nb /\
       (ring_0(finite_adele_ring(ring_of_integers k))) IN nb /\
              !p1 p2 v y.
                p1 IN qf1 /\ p2 IN qf2 /\ v IN ring_carrier
                  (finite_adele_ring(ring_of_integers k)) /\
                y IN nb /\ y IN (integral_finite_adeles(ring_of_integers k))
                ==> fq(group_mul
                  (general_linear_group(finite_adele_ring(ring_of_integers k)))
                  (group_mul
                  (general_linear_group(finite_adele_ring(ring_of_integers k)))
                  p1 (ring_mat2 (ring_1(finite_adele_ring(ring_of_integers k)))
                  (ring_add (finite_adele_ring(ring_of_integers k)) v y)
                  (ring_0(finite_adele_ring(ring_of_integers k)))
                  (ring_1(finite_adele_ring(ring_of_integers k))))) p2) =
                  fq(group_mul
                  (general_linear_group(finite_adele_ring(ring_of_integers k)))
                  (group_mul
                  (general_linear_group(finite_adele_ring(ring_of_integers k)))
                  p1 (ring_mat2 (ring_1(finite_adele_ring(ring_of_integers k)))
                  v (ring_0(finite_adele_ring(ring_of_integers k)))
                  (ring_1(finite_adele_ring(ring_of_integers k))))) p2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
    STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP GPS_FIN_TEST_FACTOR_PROPERTIES
      (CONJ (ASSUME `number_field (k:A ring)`) th)) THEN
    MP_TAC(GEN_REWRITE_RULE I [is_fin_test_factor] th)) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (X_CHOOSE_THEN
     `c:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "supp")))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "op") (K ALL_TAC)) THEN
  SUBGOAL_THEN `dedekind_domain (ring_of_integers (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `topological_ring (finite_adele_ring(ring_of_integers (k:A
    ring))) (finite_adele_topology(ring_of_integers k))` (LABEL_TAC "tr") THENL
   [ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING]; ALL_TAC] THEN
  USE_THEN "tr" (STRIP_ASSUME_TAC o REWRITE_RULE[topological_ring]) THEN
  SUBGOAL_THEN `topological_group
    ((general_linear_group(finite_adele_ring(ring_of_integers (k:A
    ring))):(((A->bool)->(num->A->bool)#(num->A->bool)->
    bool)^2^2)group):((((A->bool)->(num->A->bool)#(num->A->bool)->
    bool)^2^2))group) (general_linear_topology
    (finite_adele_ring(ring_of_integers k))
    (finite_adele_topology(ring_of_integers
    k)):(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)topology)`
  (LABEL_TAC "tg") THENL
   [MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `compact_in (finite_adele_topology(ring_of_integers (k:A ring)))
     (integral_finite_adeles(ring_of_integers k)) /\
     (integral_finite_adeles(ring_of_integers k)) SUBSET ring_carrier
     (finite_adele_ring(ring_of_integers k)) /\
    (ring_0(finite_adele_ring(ring_of_integers k))) IN
      (integral_finite_adeles(ring_of_integers k)) /\
    (!a b. a IN (integral_finite_adeles(ring_of_integers k)) /\ b IN
      (integral_finite_adeles(ring_of_integers k)) ==> ring_sub
      (finite_adele_ring(ring_of_integers k)) a b IN
      (integral_finite_adeles(ring_of_integers k)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC COMPACT_IN_INTEGRAL_FINITE_ADELES THEN
      ASM_SIMP_TAC[RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS];
      ALL_TAC] THEN
    MP_TAC(ISPEC `(ring_of_integers (k:A ring))`
      INTEGRAL_FINITE_ADELES_SUBRING) THEN
    REWRITE_TAC[subring_of; ring_sub] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN ring_carrier (finite_adele_ring(ring_of_integers (k:A ring))) ==>
     ring_mat2 (ring_1(finite_adele_ring(ring_of_integers k))) s
     (ring_0(finite_adele_ring(ring_of_integers k)))
     (ring_1(finite_adele_ring(ring_of_integers k))) IN
     (group_carrier(general_linear_group(finite_adele_ring(ring_of_integers
     k))))`
  (LABEL_TAC "unip") THENL
   [MP_TAC(ISPECL [`(finite_adele_ring(ring_of_integers (k:A ring)))`;
     `(finite_adele_topology(ring_of_integers (k:A ring)))`]
     CONTINUOUS_MAP_GL2_UNIPOTENT) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET;
                    FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(finite_adele_ring(ring_of_integers (k:A ring)))`;
    `(finite_adele_topology(ring_of_integers (k:A ring)))`;
    `qf1:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)->bool`;
    `qf2:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)->bool`;
                 `c:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)->
                   bool`] GL2_UNIPOTENT_SLICE_UNIFORM_COMPACT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `ks:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ks"))) THEN
  SUBGOAL_THEN
   `(qf1:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)->bool) SUBSET
     (group_carrier(general_linear_group(finite_adele_ring(ring_of_integers
     (k:A ring))))) /\
     (qf2:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)->bool) SUBSET
     (group_carrier(general_linear_group(finite_adele_ring(ring_of_integers
     k)))) /\
    (ks:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool) SUBSET
      ring_carrier (finite_adele_ring(ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(general_linear_topology
     (finite_adele_ring(ring_of_integers (k:A ring)))
     (finite_adele_topology(ring_of_integers
     k)):(((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)^2^2)topology):((((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)^2^2))topology`;
     `qf1:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)->bool`]
      COMPACT_IN_SUBSET_TOPSPACE) THEN
    MP_TAC(ISPECL [`(general_linear_topology
      (finite_adele_ring(ring_of_integers (k:A ring)))
      (finite_adele_topology(ring_of_integers
      k)):(((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)^2^2)topology):((((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)^2^2))topology`;
      `qf2:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)->bool`]
      COMPACT_IN_SUBSET_TOPSPACE) THEN
    MP_TAC(ISPECL [`(finite_adele_topology(ring_of_integers (k:A ring)))`;
      `ks:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`]
      COMPACT_IN_SUBSET_TOPSPACE) THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `ks1 = IMAGE
     (\p:((A->bool)->(num->A->bool)#(num->A->bool)->bool)#((A->bool)->(num->
     A->bool)#(num->A->bool)->bool). ring_sub
     (finite_adele_ring(ring_of_integers (k:A ring))) (FST p) (SND p))
                (ks CROSS (integral_finite_adeles(ring_of_integers k)))` THEN
  SUBGOAL_THEN `compact_in (finite_adele_topology(ring_of_integers (k:A ring)))
    (ks1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)` ASSUME_TAC
    THENL
   [EXPAND_TAC "ks1" THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `prod_topology (finite_adele_topology(ring_of_integers (k:A
      ring))) (finite_adele_topology(ring_of_integers k))` THEN
    ASM_REWRITE_TAC[COMPACT_IN_CROSS] THEN
    REWRITE_TAC[ring_sub] THEN
    MP_TAC(ISPECL
     [`prod_topology (finite_adele_topology(ring_of_integers (k:A ring)))
       (finite_adele_topology(ring_of_integers k))`; `prod_topology
       (finite_adele_topology(ring_of_integers (k:A ring)))
       (finite_adele_topology(ring_of_integers k))`;
       `(finite_adele_topology(ring_of_integers (k:A ring)))`;
      `\p:((A->bool)->(num->A->bool)#(num->A->bool)->bool)#((A->bool)->(num->
        A->bool)#(num->A->bool)->bool). FST p,ring_neg
        (finite_adele_ring(ring_of_integers (k:A ring))) (SND p)`;
      `\z:((A->bool)->(num->A->bool)#(num->A->bool)->bool)#((A->bool)->(num->
        A->bool)#(num->A->bool)->bool). ring_add
        (finite_adele_ring(ring_of_integers (k:A ring))) (FST z) (SND z)`]
     CONTINUOUS_MAP_COMPOSE) THEN
    REWRITE_TAC[o_DEF; FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_FST; ETA_AX] THEN
    MP_TAC(ISPECL
     [`prod_topology (finite_adele_topology(ring_of_integers (k:A ring)))
       (finite_adele_topology(ring_of_integers k))`;
       `(finite_adele_topology(ring_of_integers (k:A ring)))`;
       `(finite_adele_topology(ring_of_integers (k:A ring)))`;
      `SND:((A->bool)->(num->A->bool)#(num->A->bool)->bool)#((A->bool)->(num->
        A->bool)#(num->A->bool)->bool)->((A->bool)->(num->A->bool)#(num->A->
        bool)->bool)`; `ring_neg (finite_adele_ring(ring_of_integers (k:A
        ring)))`]
     CONTINUOUS_MAP_COMPOSE) THEN
    ASM_REWRITE_TAC[o_DEF; CONTINUOUS_MAP_SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `open_in (prod_topology (general_linear_topology
     (finite_adele_ring(ring_of_integers (k:A ring)))
     (finite_adele_topology(ring_of_integers
     k)):(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)topology)
     (general_linear_topology (finite_adele_ring(ring_of_integers k))
     (finite_adele_topology(ring_of_integers
     k)):(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)topology))
      {q:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)#(((A->bool)->
        (num->A->bool)#(num->A->bool)->bool)^2^2) | FST q IN
        (group_carrier(general_linear_group(finite_adele_ring(ring_of_integers
        k)))) /\ SND q IN
        (group_carrier(general_linear_group(finite_adele_ring(ring_of_integers
        k)))) /\
                       (fq:(((A->bool)->(num->A->bool)#(num->A->bool)->
                         bool)^2^2)->complex)(FST q) = fq(SND q)}`
  (LABEL_TAC "dopen") THENL
   [ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; FST; SND] THEN
    MAP_EVERY X_GEN_TAC
      [`a:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)`;
      `b:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)`] THEN
      STRIP_TAC THEN
    EXISTS_TAC
     `{x:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2) | x IN
       (group_carrier(general_linear_group(finite_adele_ring(ring_of_integers
       (k:A ring))))) /\
       (fq:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)->complex) x
       IN {fq(a:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2))}} CROSS
      {x:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2) | x IN
        (group_carrier(general_linear_group(finite_adele_ring(ring_of_integers
        k)))) /\
        (fq:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)->complex) x
        IN {fq(b:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2))}}`
        THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[OPEN_IN_CROSS] THEN DISJ2_TAC THEN DISJ2_TAC THEN
      CONJ_TAC THEN USE_THEN "op" MATCH_ACCEPT_TAC;
      ASM_REWRITE_TAC[IN_CROSS; IN_ELIM_THM; IN_SING];
      REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; IN_SING;
                  FST; SND] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map
     (prod_topology (prod_topology (prod_topology (general_linear_topology
       (finite_adele_ring(ring_of_integers (k:A ring)))
       (finite_adele_topology(ring_of_integers
       k)):(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)topology)
       (general_linear_topology (finite_adele_ring(ring_of_integers k))
       (finite_adele_topology(ring_of_integers
       k)):(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)topology))
       (finite_adele_topology(ring_of_integers k)))
       (finite_adele_topology(ring_of_integers k)),prod_topology
       (general_linear_topology (finite_adele_ring(ring_of_integers k))
       (finite_adele_topology(ring_of_integers
       k)):(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)topology)
       (general_linear_topology (finite_adele_ring(ring_of_integers k))
       (finite_adele_topology(ring_of_integers
       k)):(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)topology))
     (\x:((((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2#((A->bool)->
       (num->A->bool)#(num->A->bool)->bool)^2^2)#((A->bool)->(num->A->bool)#
       (num->A->bool)->bool))#((A->bool)->(num->A->bool)#(num->A->bool)->bool).
        group_mul (general_linear_group(finite_adele_ring(ring_of_integers k)))
          (group_mul (general_linear_group(finite_adele_ring(ring_of_integers
          k))) (FST(FST(FST x))) (ring_mat2
          (ring_1(finite_adele_ring(ring_of_integers k))) (ring_add
          (finite_adele_ring(ring_of_integers k)) (SND(FST x)) (SND x))
          (ring_0(finite_adele_ring(ring_of_integers k)))
          (ring_1(finite_adele_ring(ring_of_integers k))))) (SND(FST(FST x))),
        group_mul (general_linear_group(finite_adele_ring(ring_of_integers k)))
          (group_mul (general_linear_group(finite_adele_ring(ring_of_integers
          k))) (FST(FST(FST x))) (ring_mat2
          (ring_1(finite_adele_ring(ring_of_integers k))) (SND(FST x))
          (ring_0(finite_adele_ring(ring_of_integers k)))
          (ring_1(finite_adele_ring(ring_of_integers k))))) (SND(FST(FST x))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(general_linear_topology
     (finite_adele_ring(ring_of_integers (k:A ring)))
     (finite_adele_topology(ring_of_integers
     k)):(((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)^2^2)topology):((((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)^2^2))topology`; `(general_linear_topology
     (finite_adele_ring(ring_of_integers (k:A ring)))
     (finite_adele_topology(ring_of_integers
     k)):(((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)^2^2)topology):((((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)^2^2))topology`;
                   `(finite_adele_topology(ring_of_integers (k:A ring)))`;
                     `(finite_adele_topology(ring_of_integers (k:A ring)))`]
                     GPS_CONTINUOUS_MAP_PROJECTIONS_4) THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`(finite_adele_ring(ring_of_integers (k:A ring)))`;
      `(finite_adele_topology(ring_of_integers (k:A ring)))`]
      CONTINUOUS_MAP_GL2_UNIPOTENT) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    REWRITE_TAC[CONTINUOUS_MAP_PAIRED] THEN CONJ_TAC THEN
    REPEAT(MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
           REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC)) THENL
     [MP_TAC(ISPECL
       [`prod_topology (prod_topology (prod_topology (general_linear_topology
         (finite_adele_ring(ring_of_integers (k:A ring)))
         (finite_adele_topology(ring_of_integers
         k)):(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)topology)
         (general_linear_topology (finite_adele_ring(ring_of_integers k))
         (finite_adele_topology(ring_of_integers
         k)):(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)topology))
         (finite_adele_topology(ring_of_integers k)))
         (finite_adele_topology(ring_of_integers k))`;
         `(finite_adele_topology(ring_of_integers (k:A ring)))`;
         `(general_linear_topology (finite_adele_ring(ring_of_integers (k:A
         ring))) (finite_adele_topology(ring_of_integers
         k)):(((A->bool)->(num->A->bool)#(num->A->bool)->
         bool)^2^2)topology):((((A->bool)->(num->A->bool)#(num->A->bool)->
         bool)^2^2))topology`;
        `\x:((((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2#((A->
          bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)#((A->bool)->(num->
          A->bool)#(num->A->bool)->bool))#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool). ring_add (finite_adele_ring(ring_of_integers (k:A
          ring))) (SND(FST x)) (SND x)`;
        `\s:((A->bool)->(num->A->bool)#(num->A->bool)->bool). ring_mat2
          (ring_1(finite_adele_ring(ring_of_integers (k:A ring)))) s
          (ring_0(finite_adele_ring(ring_of_integers k)))
          (ring_1(finite_adele_ring(ring_of_integers k)))`]
          CONTINUOUS_MAP_COMPOSE) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      MP_TAC(ISPECL
       [`prod_topology (prod_topology (prod_topology (general_linear_topology
         (finite_adele_ring(ring_of_integers (k:A ring)))
         (finite_adele_topology(ring_of_integers
         k)):(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)topology)
         (general_linear_topology (finite_adele_ring(ring_of_integers k))
         (finite_adele_topology(ring_of_integers
         k)):(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)topology))
         (finite_adele_topology(ring_of_integers k)))
         (finite_adele_topology(ring_of_integers k))`; `prod_topology
         (finite_adele_topology(ring_of_integers (k:A ring)))
         (finite_adele_topology(ring_of_integers k))`;
         `(finite_adele_topology(ring_of_integers (k:A ring)))`;
        `\x:((((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2#((A->
          bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)#((A->bool)->(num->
          A->bool)#(num->A->bool)->bool))#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool). SND(FST x),SND x`;
        `\z:((A->bool)->(num->A->bool)#(num->A->bool)->bool)#((A->bool)->
          (num->A->bool)#(num->A->bool)->bool). ring_add
          (finite_adele_ring(ring_of_integers (k:A ring))) (FST z) (SND z)`]
       CONTINUOUS_MAP_COMPOSE) THEN
      REWRITE_TAC[o_DEF; FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_SND];
      MP_TAC(ISPECL
       [`prod_topology (prod_topology (prod_topology (general_linear_topology
         (finite_adele_ring(ring_of_integers (k:A ring)))
         (finite_adele_topology(ring_of_integers
         k)):(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)topology)
         (general_linear_topology (finite_adele_ring(ring_of_integers k))
         (finite_adele_topology(ring_of_integers
         k)):(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)topology))
         (finite_adele_topology(ring_of_integers k)))
         (finite_adele_topology(ring_of_integers k))`;
         `(finite_adele_topology(ring_of_integers (k:A ring)))`;
         `(general_linear_topology (finite_adele_ring(ring_of_integers (k:A
         ring))) (finite_adele_topology(ring_of_integers
         k)):(((A->bool)->(num->A->bool)#(num->A->bool)->
         bool)^2^2)topology):((((A->bool)->(num->A->bool)#(num->A->bool)->
         bool)^2^2))topology`;
        `\x:((((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2#((A->
          bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)#((A->bool)->(num->
          A->bool)#(num->A->bool)->bool))#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool). SND(FST x)`;
        `\s:((A->bool)->(num->A->bool)#(num->A->bool)->bool). ring_mat2
          (ring_1(finite_adele_ring(ring_of_integers (k:A ring)))) s
          (ring_0(finite_adele_ring(ring_of_integers k)))
          (ring_1(finite_adele_ring(ring_of_integers k)))`]
          CONTINUOUS_MAP_COMPOSE) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `{q:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)#(((A->bool)->
     (num->A->bool)#(num->A->bool)->bool)^2^2) | FST q IN
     (group_carrier(general_linear_group(finite_adele_ring(ring_of_integers
     (k:A ring))))) /\ SND q IN
     (group_carrier(general_linear_group(finite_adele_ring(ring_of_integers
     k)))) /\
                     (fq:(((A->bool)->(num->A->bool)#(num->A->bool)->
                       bool)^2^2)->complex)(FST q) = fq(SND q)}` o
   MATCH_MP (REWRITE_RULE[IMP_CONJ] OPEN_IN_CONTINUOUS_MAP_PREIMAGE)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM; FST; SND] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`(prod_topology (prod_topology (general_linear_topology
     (finite_adele_ring(ring_of_integers (k:A ring)))
     (finite_adele_topology(ring_of_integers
     k)):(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)topology)
     (general_linear_topology (finite_adele_ring(ring_of_integers k))
     (finite_adele_topology(ring_of_integers
     k)):(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)topology))
     (finite_adele_topology(ring_of_integers k)))`;
     `(finite_adele_topology(ring_of_integers (k:A ring)))`;
     `((qf1:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)->bool) CROSS
     (qf2:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)->bool)) CROSS
     (ks1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)`;
    `(ring_0(finite_adele_ring(ring_of_integers (k:A ring))))`;
    `{x:((((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2#((A->bool)->
      (num->A->bool)#(num->A->bool)->bool)^2^2)#((A->bool)->(num->A->bool)#
      (num->A->bool)->bool))#((A->bool)->(num->A->bool)#(num->A->bool)->bool) |
       x IN topspace(prod_topology (prod_topology (prod_topology
         (general_linear_topology (finite_adele_ring(ring_of_integers (k:A
         ring))) (finite_adele_topology(ring_of_integers
         k)):(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)topology)
         (general_linear_topology (finite_adele_ring(ring_of_integers k))
         (finite_adele_topology(ring_of_integers
         k)):(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)topology))
         (finite_adele_topology(ring_of_integers k)))
         (finite_adele_topology(ring_of_integers k))) /\
       group_mul (general_linear_group(finite_adele_ring(ring_of_integers k)))
         (group_mul (general_linear_group(finite_adele_ring(ring_of_integers
         k))) (FST(FST(FST x))) (ring_mat2
         (ring_1(finite_adele_ring(ring_of_integers k))) (ring_add
         (finite_adele_ring(ring_of_integers k)) (SND(FST x)) (SND x))
         (ring_0(finite_adele_ring(ring_of_integers k)))
         (ring_1(finite_adele_ring(ring_of_integers k))))) (SND(FST(FST x))) IN
         (group_carrier(general_linear_group(finite_adele_ring(ring_of_integers
         k)))) /\
       group_mul (general_linear_group(finite_adele_ring(ring_of_integers k)))
         (group_mul (general_linear_group(finite_adele_ring(ring_of_integers
         k))) (FST(FST(FST x))) (ring_mat2
         (ring_1(finite_adele_ring(ring_of_integers k))) (SND(FST x))
         (ring_0(finite_adele_ring(ring_of_integers k)))
         (ring_1(finite_adele_ring(ring_of_integers k))))) (SND(FST(FST x))) IN
         (group_carrier(general_linear_group(finite_adele_ring(ring_of_integers
         k)))) /\
       (fq:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)->
         complex)(group_mul
         (general_linear_group(finite_adele_ring(ring_of_integers k)))
         (group_mul (general_linear_group(finite_adele_ring(ring_of_integers
         k))) (FST(FST(FST x))) (ring_mat2
         (ring_1(finite_adele_ring(ring_of_integers k))) (ring_add
         (finite_adele_ring(ring_of_integers k)) (SND(FST x)) (SND x))
         (ring_0(finite_adele_ring(ring_of_integers k)))
         (ring_1(finite_adele_ring(ring_of_integers k))))) (SND(FST(FST x)))) =
       fq(group_mul (general_linear_group(finite_adele_ring(ring_of_integers
         k))) (group_mul
         (general_linear_group(finite_adele_ring(ring_of_integers k)))
         (FST(FST(FST x))) (ring_mat2
         (ring_1(finite_adele_ring(ring_of_integers k))) (SND(FST x))
         (ring_0(finite_adele_ring(ring_of_integers k)))
         (ring_1(finite_adele_ring(ring_of_integers k))))) (SND(FST(FST
         x))))}`]
   TUBE_LEMMA_LEFT) THEN
  SUBGOAL_THEN `(ks1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)
    SUBSET ring_carrier (finite_adele_ring(ring_of_integers (k:A ring)))`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(finite_adele_topology(ring_of_integers (k:A ring)))`;
     `ks1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`]
     COMPACT_IN_SUBSET_TOPSPACE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p1 p2 s. p1 IN qf1 /\ p2 IN qf2 /\ s IN ring_carrier
     (finite_adele_ring(ring_of_integers (k:A ring)))
              ==> group_mul
                (general_linear_group(finite_adele_ring(ring_of_integers k)))
                (group_mul
                (general_linear_group(finite_adele_ring(ring_of_integers k)))
                (p1:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2))
                (ring_mat2 (ring_1(finite_adele_ring(ring_of_integers k))) s
                (ring_0(finite_adele_ring(ring_of_integers k)))
                (ring_1(finite_adele_ring(ring_of_integers k)))))
                (p2:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)) IN
                (group_carrier(general_linear_group(finite_adele_ring(ring_of_integers
                k))))`
  (LABEL_TAC "slg") THENL
   [REPEAT STRIP_TAC THEN
    REPEAT(MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[COMPACT_IN_CROSS]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_SING; IN_ELIM_THM;
                TOPSPACE_PROD_TOPOLOGY; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                FST; SND] THEN
    MAP_EVERY X_GEN_TAC
      [`p1:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)`;
      `p2:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)`;
      `v:((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC) THEN
    SUBGOAL_THEN `(v:((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
      ring_carrier (finite_adele_ring(ring_of_integers (k:A ring)))` ASSUME_TAC
      THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_ADD_RZERO; RING_0] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `um:((((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2#((A->bool)->
    (num->A->bool)#(num->A->bool)->bool)^2^2)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))->bool`
   (X_CHOOSE_THEN `nb:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`
     STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `nb:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool` THEN
  REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  MAP_EVERY X_GEN_TAC
    [`p1:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)`;
    `p2:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)`;
    `v:((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!s. s IN ring_carrier (finite_adele_ring(ring_of_integers (k:A ring))) /\
     ~(s IN ks)
        ==>
          (fq:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)->
          complex)(group_mul
          (general_linear_group(finite_adele_ring(ring_of_integers k)))
          (group_mul (general_linear_group(finite_adele_ring(ring_of_integers
          k))) (p1:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2))
          (ring_mat2 (ring_1(finite_adele_ring(ring_of_integers k))) s
          (ring_0(finite_adele_ring(ring_of_integers k)))
          (ring_1(finite_adele_ring(ring_of_integers k)))))
          (p2:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2))) =
          Cx(&0)`
  (LABEL_TAC "zero") THENL
   [X_GEN_TAC `s:((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
     STRIP_TAC THEN
    USE_THEN "supp" MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "slg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN
      USE_THEN "ks" (MP_TAC o SPECL
        [`p1:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)`;
        `p2:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)`;
        `s:((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_add (finite_adele_ring(ring_of_integers (k:A ring))) v y
    IN ring_carrier (finite_adele_ring(ring_of_integers k)) /\
    (y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN ring_carrier
    (finite_adele_ring(ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM SET_TAC[]; ASM_SIMP_TAC[RING_ADD]];
    ALL_TAC] THEN
  ASM_CASES_TAC `(v:((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN ks1`
    THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC
     `(((p1:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2),p2:(((A->
     bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)),(v:((A->bool)->(num->
     A->bool)#(num->A->bool)->bool))),(y:((A->bool)->(num->A->bool)#(num->A->
     bool)->bool)))` o
      GEN_REWRITE_RULE I [SUBSET] o check (fun th ->
        can (find_term (fun t -> is_var t && fst(dest_var t) = "um"))
            (concl th) && is_binary "SUBSET" (concl th) &&
        can (find_term (fun t -> is_var t && fst(dest_var t) = "nb"))
            (concl th))) THEN
    REWRITE_TAC[IN_CROSS; IN_ELIM_THM; FST; SND] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET] o check (fun th ->
        is_binary "SUBSET" (concl th) &&
        can (find_term (fun t -> is_var t && fst(dest_var t) = "um"))
            (concl th))) THEN
      ASM_REWRITE_TAC[IN_CROSS];
      SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_var(rhs(concl th)) &&
      fst(dest_var(rhs(concl th))) = "ks1")) THEN
  SUBGOAL_THEN `~((v:((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN ks)
    /\ ~(ring_add (finite_adele_ring(ring_of_integers (k:A ring))) v y IN ks)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; FST; SND] THENL
     [MAP_EVERY EXISTS_TAC
       [`v:((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
       `(ring_0(finite_adele_ring(ring_of_integers (k:A ring))))`] THEN
      ASM_SIMP_TAC[RING_SUB_RZERO];
      MAP_EVERY EXISTS_TAC [`ring_add (finite_adele_ring(ring_of_integers (k:A
        ring))) v y`; `y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
        THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_EQ_SUB_LADD]];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Ring identities.                                                          *)
(* ------------------------------------------------------------------------- *)

let GPS_RING_LEMMAS = prove
 (`!(r:B ring) v y y' d z z' q.
     v IN ring_carrier r /\ y IN ring_carrier r /\ y' IN ring_carrier r /\
     d IN ring_carrier r /\ z IN ring_carrier r /\ z' IN ring_carrier r /\
     q IN ring_carrier r
     ==> ring_add r (ring_add r v (ring_neg r y)) y = v /\
         ring_add r v (ring_add r y y') = ring_add r (ring_add r v y) y' /\
         (ring_mul r d z = ring_add r q (ring_mul r d z')
          ==> ring_0 r = ring_add r q (ring_mul r d (ring_sub r z' z))) /\
         (ring_0 r = ring_add r q (ring_mul r d z')
          ==> ring_mul r d z = ring_add r q (ring_mul r d (ring_add r z' z)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
  REPEAT(POP_ASSUM MP_TAC) THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Invariance of the finite slices under d * Ohat for one nonzero integer d. *)
(* ------------------------------------------------------------------------- *)

let GPS_FIN_SLICE_INVARIANT = prove
 (`!(k:A ring) fq qf1 qf2.
     number_field k /\ is_fin_test_factor k fq /\
     compact_in (general_linear_topology (finite_adele_ring(ring_of_integers
       k)) (finite_adele_topology(ring_of_integers
       k)):(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)topology) qf1
       /\ compact_in (general_linear_topology
       (finite_adele_ring(ring_of_integers k))
       (finite_adele_topology(ring_of_integers
       k)):(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)topology) qf2
     ==> ?d. d IN (ring_carrier(ring_of_integers k)) /\ ~(d = ring_0 k) /\
             !p1 p2 v z.
               p1 IN qf1 /\ p2 IN qf2 /\ v IN ring_carrier
                 (finite_adele_ring(ring_of_integers k)) /\ z IN
                 (integral_finite_adeles(ring_of_integers k))
               ==> fq(group_mul
                 (general_linear_group(finite_adele_ring(ring_of_integers k)))
                 (group_mul
                 (general_linear_group(finite_adele_ring(ring_of_integers k)))
                 p1 (ring_mat2 (ring_1(finite_adele_ring(ring_of_integers k)))
                 (ring_add (finite_adele_ring(ring_of_integers k)) v (ring_mul
                 (finite_adele_ring(ring_of_integers k)) (finite_adele_map
                 (ring_of_integers k,k) I d) z))
                 (ring_0(finite_adele_ring(ring_of_integers k)))
                 (ring_1(finite_adele_ring(ring_of_integers k))))) p2) =
                   fq(group_mul
                     (general_linear_group(finite_adele_ring(ring_of_integers
                     k))) (group_mul
                     (general_linear_group(finite_adele_ring(ring_of_integers
                     k))) p1 (ring_mat2
                     (ring_1(finite_adele_ring(ring_of_integers k))) v
                     (ring_0(finite_adele_ring(ring_of_integers k)))
                     (ring_1(finite_adele_ring(ring_of_integers k))))) p2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GPS_FIN_SLICE_NBHD) THEN
  DISCH_THEN(X_CHOOSE_THEN
    `nb:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nb")))) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `topological_ring (finite_adele_ring(ring_of_integers (k:A
    ring))) (finite_adele_topology(ring_of_integers k))` (LABEL_TAC "tr") THENL
   [ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING]; ALL_TAC] THEN
  USE_THEN "tr" (STRIP_ASSUME_TAC o
    REWRITE_RULE[TOPOLOGICAL_RING_ADDITIVE_GROUP]) THEN
  USE_THEN "tr" (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[topological_ring]) THEN
  MP_TAC(ISPEC `(ring_of_integers (k:A ring))` INTEGRAL_FINITE_ADELES_SUBRING)
    THEN
  REWRITE_TAC[subring_of] THEN STRIP_TAC THEN
  SUBGOAL_THEN `compact_in (finite_adele_topology(ring_of_integers (k:A ring)))
    (integral_finite_adeles(ring_of_integers k)) /\ open_in
    (finite_adele_topology(ring_of_integers k))
    (integral_finite_adeles(ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC COMPACT_IN_INTEGRAL_FINITE_ADELES THEN
      ASM_SIMP_TAC[RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS];
      MATCH_MP_TAC OPEN_IN_INTEGRAL_FINITE_ADELES THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  ABBREV_TAC
   `ts = {y:((A->bool)->(num->A->bool)#(num->A->bool)->bool) | y IN
     (integral_finite_adeles(ring_of_integers (k:A ring))) /\
                   !p1 p2 v. p1 IN qf1 /\ p2 IN qf2 /\ v IN ring_carrier
                     (finite_adele_ring(ring_of_integers k))
                             ==>
                               (fq:(((A->bool)->(num->A->bool)#(num->A->
                               bool)->bool)^2^2)->complex)(group_mul
                               (general_linear_group(finite_adele_ring(ring_of_integers
                               k))) (group_mul
                               (general_linear_group(finite_adele_ring(ring_of_integers
                               k))) p1 (ring_mat2
                               (ring_1(finite_adele_ring(ring_of_integers k)))
                               (ring_add (finite_adele_ring(ring_of_integers
                               k)) v y)
                               (ring_0(finite_adele_ring(ring_of_integers k)))
                               (ring_1(finite_adele_ring(ring_of_integers
                               k))))) p2) =
                                 fq(group_mul
                                   (general_linear_group(finite_adele_ring(ring_of_integers
                                   k))) (group_mul
                                   (general_linear_group(finite_adele_ring(ring_of_integers
                                   k))) p1 (ring_mat2
                                   (ring_1(finite_adele_ring(ring_of_integers
                                   k))) v
                                   (ring_0(finite_adele_ring(ring_of_integers
                                   k)))
                                   (ring_1(finite_adele_ring(ring_of_integers
                                   k))))) p2)}` THEN
  SUBGOAL_THEN `!y:((A->bool)->(num->A->bool)#(num->A->bool)->bool). y IN ts
    ==> y IN ring_carrier (finite_adele_ring(ring_of_integers (k:A ring)))`
    (LABEL_TAC "tsc")
  THENL
   [EXPAND_TAC "ts" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ts:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)
    subgroup_of ring_additive_group (finite_adele_ring(ring_of_integers (k:A
    ring)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP; SUBSET] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    EXPAND_TAC "ts" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD_RZERO];
      X_GEN_TAC `y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "h1")) THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC
        [`p1:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)`;
        `p2:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)`;
        `v:((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `(y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
        ring_carrier (finite_adele_ring(ring_of_integers (k:A ring)))`
        ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      USE_THEN "h1" (MP_TAC o SPECL
       [`p1:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)`;
         `p2:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)`; `ring_add
         (finite_adele_ring(ring_of_integers (k:A ring))) v (ring_neg
         (finite_adele_ring(ring_of_integers k)) y)`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_NEG]; ALL_TAC] THEN
      MP_TAC(ISPECL [`(finite_adele_ring(ring_of_integers (k:A ring)))`;
        `v:((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
                     `y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
                       `y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
                       `y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
                       GPS_RING_LEMMAS) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      DISCH_THEN(ACCEPT_TAC o SYM);
      MAP_EVERY X_GEN_TAC
        [`y1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `y2:((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "h1"))
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "h2"))) THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC
        [`p1:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)`;
        `p2:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)`;
        `v:((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `(y1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN ring_carrier
         (finite_adele_ring(ring_of_integers (k:A ring))) /\
         (y2:((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN ring_carrier
         (finite_adele_ring(ring_of_integers k))`
      STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`(finite_adele_ring(ring_of_integers (k:A ring)))`;
        `v:((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `y1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `y2:((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `y1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
                     `y1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
                       `y1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
                       `y1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
                       GPS_RING_LEMMAS) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
      USE_THEN "h2" (MP_TAC o SPECL
       [`p1:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)`;
         `p2:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)`; `ring_add
         (finite_adele_ring(ring_of_integers (k:A ring))) v y1`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN USE_THEN "h1" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `open_in (finite_adele_topology(ring_of_integers (k:A ring)))
    (ts:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)` ASSUME_TAC
    THENL
   [MATCH_MP_TAC OPEN_IN_SUBGROUP_NEIGHBOURHOOD THEN
    MAP_EVERY EXISTS_TAC
     [`ring_additive_group (finite_adele_ring(ring_of_integers (k:A ring)))`;
       `(nb:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool) INTER
       (integral_finite_adeles(ring_of_integers (k:A ring)))`] THEN
    ASM_SIMP_TAC[OPEN_IN_INTER; RING_ADDITIVE_GROUP; IN_INTER] THEN
    EXPAND_TAC "ts" THEN REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN USE_THEN "nb" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `closed_in (finite_adele_topology(ring_of_integers (k:A ring)))
    (ts:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)` ASSUME_TAC
    THENL
   [MATCH_MP_TAC CLOSED_IN_OPEN_SUBGROUP THEN
    EXISTS_TAC `ring_additive_group (finite_adele_ring(ring_of_integers (k:A
      ring)))` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `compact_in (finite_adele_topology(ring_of_integers (k:A ring)))
    (ts:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)` ASSUME_TAC
    THENL
   [MATCH_MP_TAC CLOSED_COMPACT_IN THEN EXISTS_TAC
     `(integral_finite_adeles(ring_of_integers (k:A ring)))` THEN
    ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "ts" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `schwartz_bruhat (finite_adele_topology(ring_of_integers (k:A ring)))
     (\x:((A->bool)->(num->A->bool)#(num->A->bool)->bool). if x IN ts then
     Cx(&1) else Cx(&0))`
  ASSUME_TAC THENL
   [REWRITE_TAC[schwartz_bruhat] THEN CONJ_TAC THENL
     [X_GEN_TAC `s:complex->bool` THEN
      ASM_CASES_TAC `Cx(&1) IN s` THEN ASM_CASES_TAC `Cx(&0) IN s` THENL
       [SUBGOAL_THEN
         `{x:((A->bool)->(num->A->bool)#(num->A->bool)->bool) | x IN topspace
           (finite_adele_topology(ring_of_integers (k:A ring))) /\
                    (if x IN ts then Cx(&1) else Cx(&0)) IN s} =
          topspace (finite_adele_topology(ring_of_integers k))`
        (fun th -> REWRITE_TAC[th; OPEN_IN_TOPSPACE]) THEN
        REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN GEN_TAC THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[];
        SUBGOAL_THEN
         `{x:((A->bool)->(num->A->bool)#(num->A->bool)->bool) | x IN topspace
           (finite_adele_topology(ring_of_integers (k:A ring))) /\
                    (if x IN ts then Cx(&1) else Cx(&0)) IN s} = ts`
        (fun th -> ASM_REWRITE_TAC[th]) THEN
        REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC
          `x:((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
        SUBGOAL_THEN
         `{x:((A->bool)->(num->A->bool)#(num->A->bool)->bool) | x IN topspace
           (finite_adele_topology(ring_of_integers (k:A ring))) /\
                    (if x IN ts then Cx(&1) else Cx(&0)) IN s} =
          topspace (finite_adele_topology(ring_of_integers k)) DIFF ts`
        (fun th -> REWRITE_TAC[th] THEN MATCH_MP_TAC OPEN_IN_DIFF THEN
                   ASM_REWRITE_TAC[OPEN_IN_TOPSPACE]) THEN
        REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DIFF] THEN GEN_TAC THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[];
        SUBGOAL_THEN
         `{x:((A->bool)->(num->A->bool)#(num->A->bool)->bool) | x IN topspace
           (finite_adele_topology(ring_of_integers (k:A ring))) /\
                    (if x IN ts then Cx(&1) else Cx(&0)) IN s} = {}`
        (fun th -> REWRITE_TAC[th; OPEN_IN_EMPTY]) THEN
        REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN GEN_TAC THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[]];
      SUBGOAL_THEN
       `{x:((A->bool)->(num->A->bool)#(num->A->bool)->bool) | x IN topspace
         (finite_adele_topology(ring_of_integers (k:A ring))) /\
                  ~((if x IN ts then Cx(&1) else Cx(&0)) = Cx(&0))} = ts`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC
         `x:((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
        COND_CASES_TAC THEN
        ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
        ASM_SMT_TAC[];
        ASM_SIMP_TAC[CLOSURE_OF_CLOSED_IN]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `\x:((A->bool)->(num->A->bool)#(num->A->bool)->bool). if x IN
     ts then Cx(&1) else Cx(&0)`]
   FINITE_ADELE_SCHWARTZ_BRUHAT_COSET_SUM) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` (X_CHOOSE_THEN `sq:A->bool`
   (X_CHOOSE_THEN `cq:A->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (LABEL_TAC "cs")))))))) THEN
  EXISTS_TAC `d:A` THEN
  REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  MAP_EVERY X_GEN_TAC
    [`p1:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)`;
    `p2:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)`;
    `v:((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `z:((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_mul (finite_adele_ring(ring_of_integers (k:A ring)))
    (finite_adele_map (ring_of_integers k,k) I d) z IN
    (ts:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)` MP_TAC THENL
   [ALL_TAC;
    EXPAND_TAC "ts" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC] THEN
  SUBGOAL_THEN
   `(d:A) IN ring_carrier k /\ finite_adele_map (ring_of_integers (k:A ring),k)
     I d IN ring_carrier (finite_adele_ring(ring_of_integers k)) /\
    (z:((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN ring_carrier
      (finite_adele_ring(ring_of_integers k)) /\
      (ring_0(finite_adele_ring(ring_of_integers k))) IN
      (ts:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ r /\ s ==> p /\ q /\ r /\ s`) THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN ASM SET_TAC[];
      DISCH_TAC THEN MATCH_MP_TAC FINITE_ADELE_MAP_IN_CARRIER THEN
      ASM_REWRITE_TAC[];
      ASM SET_TAC[];
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
      SIMP_TAC[RING_ADDITIVE_GROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN sq
        ==> (ring_mul (finite_adele_ring(ring_of_integers (k:A ring)))
          (finite_adele_map (ring_of_integers k,k) I d) z IN (IMAGE (\z.
          ring_add (finite_adele_ring (ring_of_integers k)) (finite_adele_map
          (ring_of_integers k,k) I (q:A)) (ring_mul (finite_adele_ring
          (ring_of_integers k)) (finite_adele_map (ring_of_integers k,k) I d)
          z)) (integral_finite_adeles (ring_of_integers k))) <=>
          (ring_0(finite_adele_ring(ring_of_integers k))) IN (IMAGE (\z.
          ring_add (finite_adele_ring (ring_of_integers k)) (finite_adele_map
          (ring_of_integers k,k) I (q:A)) (ring_mul (finite_adele_ring
          (ring_of_integers k)) (finite_adele_map (ring_of_integers k,k) I d)
          z)) (integral_finite_adeles (ring_of_integers k))))`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `finite_adele_map (ring_of_integers (k:A ring),k) I (q:A) IN
      ring_carrier (finite_adele_ring(ring_of_integers k))` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_ADELE_MAP_IN_CARRIER THEN ASM_REWRITE_TAC[] THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN
      `z1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    (SUBGOAL_THEN `(z1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
      ring_carrier (finite_adele_ring(ring_of_integers (k:A ring)))` ASSUME_TAC
      THENL
      [ASM SET_TAC[]; ALL_TAC]) THEN
    MP_TAC(ISPECL [`(finite_adele_ring(ring_of_integers (k:A ring)))`;
      `z:((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `z:((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `z:((A->bool)->(num->A->bool)#(num->A->bool)->bool)`; `finite_adele_map
      (ring_of_integers (k:A ring),k) I d`;
                   `z:((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
                     `z1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
                     `finite_adele_map (ring_of_integers (k:A ring),k) I
                     (q:A)`] GPS_RING_LEMMAS) THEN
    (ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC])
    THENL
     [DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
      EXISTS_TAC `ring_sub (finite_adele_ring(ring_of_integers (k:A ring))) z1
        z` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[ring_sub] THEN ASM_SIMP_TAC[];
      DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
      EXISTS_TAC `ring_add (finite_adele_ring(ring_of_integers (k:A ring))) z1
        z` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  USE_THEN "cs" (MP_TAC o SPEC `ring_mul (finite_adele_ring(ring_of_integers
    (k:A ring))) (finite_adele_map (ring_of_integers k,k) I d) z`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  USE_THEN "cs" (MP_TAC o SPEC `(ring_0(finite_adele_ring(ring_of_integers (k:A
    ring))))`) THEN
  ANTS_TAC THENL [REWRITE_TAC[RING_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum sq (\q:A. cq q *
                   (if ring_mul (finite_adele_ring(ring_of_integers (k:A
                     ring))) (finite_adele_map (ring_of_integers k,k) I d) z IN
                     (IMAGE (\z. ring_add (finite_adele_ring (ring_of_integers
                     k)) (finite_adele_map (ring_of_integers k,k) I q)
                     (ring_mul (finite_adele_ring (ring_of_integers k))
                     (finite_adele_map (ring_of_integers k,k) I d) z))
                     (integral_finite_adeles (ring_of_integers k)))
                    then Cx(&1) else Cx(&0))) =
    vsum sq (\q:A. (cq:A->complex) q *
                   (if (ring_0(finite_adele_ring(ring_of_integers k))) IN
                     (IMAGE (\z. ring_add (finite_adele_ring (ring_of_integers
                     k)) (finite_adele_map (ring_of_integers k,k) I q)
                     (ring_mul (finite_adele_ring (ring_of_integers k))
                     (finite_adele_map (ring_of_integers k,k) I d) z))
                     (integral_finite_adeles (ring_of_integers k))) then Cx(&1)
                     else Cx(&0)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `q:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  COND_CASES_TAC THEN REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Iterated differences and the Fourier integral on the adeles.              *)
(* ------------------------------------------------------------------------- *)

let GPS_ADELIC_DIFFERENCE_FOURIER = prove
 (`!(k:A ring) mA psi x0 w.
     number_field k /\ haar_measure (ring_additive_group(adele_ring k))
       (adele_topology k) mA /\ adelic_additive_character k psi /\
     x0 IN ring_carrier (adele_ring k) /\ w IN ring_carrier (adele_ring k) /\
     psi(ring_mul (adele_ring k) x0 w) = --Cx(&1)
     ==> !m ph.
           ph IN adelic_schwartz_bruhat k
           ==> ITER m (\u v. u v - u(ring_add (adele_ring k) v x0)) ph IN
               adelic_schwartz_bruhat k /\
               measure_integral mA
                (\v. psi(ring_neg (adele_ring k) (ring_mul (adele_ring k) v w))
                  *
                     ITER m (\u v. u v - u(ring_add (adele_ring k) v x0)) ph v)
                       =
               Cx(&2 pow m) *
               measure_integral mA (\v. psi(ring_neg (adele_ring k) (ring_mul
                 (adele_ring k) v w)) * ph v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[ITER; real_pow; COMPLEX_MUL_LID] THEN SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ITER] THEN
  X_GEN_TAC
    `ph:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))->complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `ph:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `gq:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))->complex = ITER m (\u v. u v - u(ring_add (adele_ring (k:A ring)) v
     x0)) ph` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(\v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)).
     (gq:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))->complex)(ring_add (adele_ring (k:A ring)) v x0)) IN
     adelic_schwartz_bruhat k`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ADELIC_SCHWARTZ_BRUHAT_TRANSLATE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[COMPLEX_RING `a - b = a + --Cx(&1) * b`] THEN
    MATCH_MP_TAC(el 2 (CONJUNCTS
      (ISPEC `k:A ring` ADELIC_SCHWARTZ_BRUHAT_RULES))) THEN
    ASM_REWRITE_TAC[ETA_AX] THEN
    MP_TAC(ISPECL [`--Cx(&1)`;
      `\v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)).
      (gq:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))->complex)(ring_add (adele_ring (k:A ring)) v x0)`]
      (el 3 (CONJUNCTS (ISPEC `k:A ring` ADELIC_SCHWARTZ_BRUHAT_RULES)))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_SUB_LDISTRIB] THEN
  MP_TAC(ISPECL
   [`mA:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)) measure_space`;
    `\v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)).
      (psi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))->complex)(ring_neg (adele_ring (k:A ring)) (ring_mul
      (adele_ring k) v w)) *
      (gq:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))->complex) v`;
    `\v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)).
      (psi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))->complex)(ring_neg (adele_ring (k:A ring)) (ring_mul
      (adele_ring k) v w)) *
              (gq:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                A->bool)->bool))->complex)(ring_add (adele_ring k) v x0)`]
                MEASURE_INTEGRAL_SUB) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC ADELIC_SCHWARTZ_BRUHAT_CHAR_INTEGRABLE THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`k:A ring`;
         `mA:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool)) measure_space`;
         `psi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))->complex`;
        `\v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool)).
          (gq:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))->complex)(ring_add (adele_ring (k:A ring)) v x0)`;
          `w:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))`]
       ADELIC_SCHWARTZ_BRUHAT_CHAR_INTEGRABLE) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
     `mA:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)) measure_space`;
     `psi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))->complex`;
    `gq:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))->complex`;
      `x0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))`;
      `w:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))`]
   ADELIC_FOURIER_INTEGRAL_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[real_pow; CX_MUL] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Components of adeles; the line through an archimedean direction; the      *)
(* standard character on it; the direction and the step of a frequency.      *)
(* ------------------------------------------------------------------------- *)

let GPS_ADELE_FST_SND = prove
 (`!(k:A ring) v.
     v IN ring_carrier (adele_ring k)
     ==> FST v IN ring_carrier (infinite_adele_ring k) /\ SND v IN ring_carrier
       (finite_adele_ring(ring_of_integers k))`,
  REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; IN_CROSS]);;

let GPS_ADELE_LINE = prove
 (`!(k:A ring) dv.
     dv IN ring_carrier (infinite_adele_ring k)
     ==> (!s. RESTRICTION (complex_embeddings k) (\e. Cx s * dv e) IN
       ring_carrier (infinite_adele_ring k)) /\
         (!s. (RESTRICTION (complex_embeddings k) (\e. Cx s * dv
           e),ring_0(finite_adele_ring(ring_of_integers k))) IN ring_carrier
           (adele_ring k)) /\
         (!s t. ring_add (adele_ring k) ((RESTRICTION (complex_embeddings k)
           (\e. Cx s * dv e),ring_0(finite_adele_ring(ring_of_integers k))))
           ((RESTRICTION (complex_embeddings k) (\e. Cx t * dv
           e),ring_0(finite_adele_ring(ring_of_integers k)))) = (RESTRICTION
           (complex_embeddings k) (\e. Cx (s + t) * dv
           e),ring_0(finite_adele_ring(ring_of_integers k)))) /\
         (RESTRICTION (complex_embeddings k) (\e. Cx (&0) * dv
           e),ring_0(finite_adele_ring(ring_of_integers k))) = ring_0
           (adele_ring k) /\
         (!v s. v IN ring_carrier (adele_ring k)
                ==> FST(ring_add (adele_ring k) v ((RESTRICTION
                  (complex_embeddings k) (\e. Cx s * dv
                  e),ring_0(finite_adele_ring(ring_of_integers k))))) =
                    RESTRICTION (complex_embeddings k) (\e. FST v e + Cx s * dv
                      e) /\
                    SND(ring_add (adele_ring k) v ((RESTRICTION
                      (complex_embeddings k) (\e. Cx s * dv
                      e),ring_0(finite_adele_ring(ring_of_integers k))))) = SND
                      v) /\
         (!v t j. v IN ring_carrier (adele_ring k)
                  ==> ITER j (\v. ring_add (adele_ring k) v ((RESTRICTION
                    (complex_embeddings k) (\e. Cx t * dv
                    e),ring_0(finite_adele_ring(ring_of_integers k))))) v =
                      ring_add (adele_ring k) v ((RESTRICTION
                        (complex_embeddings k) (\e. Cx (&j * t) * dv
                        e),ring_0(finite_adele_ring(ring_of_integers k)))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!s. RESTRICTION (complex_embeddings (k:A ring)) (\e. Cx s *
     (dv:((A->complex)->complex)) e) IN ring_carrier (infinite_adele_ring k)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[RESTRICTION_IN_INFINITE_ADELES] THEN
    X_GEN_TAC `em:A->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `dv:((A->complex)->complex)`; `em:A->complex`]
      INFINITE_ADELE_CNJ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[CNJ_MUL; CNJ_CX];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT
   `p0 /\ p1 /\ p2 /\ p3 /\ p4 /\ (p1 /\ p2 /\ p3 ==> p5)
    ==> p0 /\ p1 /\ p2 /\ p3 /\ p4 /\ p5`) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0];
    REWRITE_TAC[adele_ring; PROD_RING; PAIR_EQ] THEN
    SIMP_TAC[RING_ADD_RZERO; RING_0] THEN
    REWRITE_TAC[INFINITE_ADELE_RING; RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION; CX_ADD] THEN REPEAT STRIP_TAC THEN
    CONV_TAC COMPLEX_RING;
    REWRITE_TAC[adele_ring; PROD_RING; PAIR_EQ] THEN
    REWRITE_TAC[INFINITE_ADELE_RING; RESTRICTION_EXTENSION;
                COMPLEX_MUL_LZERO];
    REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; IN_CROSS] THEN
    SIMP_TAC[RING_ADD_RZERO] THEN
    REWRITE_TAC[INFINITE_ADELE_RING; RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  STRIP_TAC THEN X_GEN_TAC
    `v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))` THEN X_GEN_TAC `t:real` THEN
  INDUCT_TAC THENL
   [ASM_REWRITE_TAC[ITER; REAL_MUL_LZERO] THEN SIMP_TAC[RING_ADD_RZERO];
    ALL_TAC] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[ITER] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GSYM RING_ADD_ASSOC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_SUC; REAL_ADD_RDISTRIB; REAL_MUL_LID]);;

let GPS_STANDARD_CHARACTER_LINE = prove
 (`!(k:A ring) w dv s.
     number_field k /\ w IN ring_carrier (adele_ring k) /\ dv IN ring_carrier
       (infinite_adele_ring k)
     ==> (standard_adelic_character k)(ring_mul (adele_ring k) ((RESTRICTION
       (complex_embeddings k) (\e. Cx s * dv
       e),ring_0(finite_adele_ring(ring_of_integers k)))) w) =
         cexp(Cx(&2 * pi) * ii *
              Cx(s * sum (complex_embeddings k) (\e. Re(dv e * FST w e))))`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`w1:((A->complex)->complex)`;
    `w2:((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `dv:((A->complex)->complex)`; `s:real`] THEN
  REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MUL_LZERO] THEN
  MP_TAC(ISPECL [`k:A ring`; `dv:((A->complex)->complex)`] GPS_ADELE_LINE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o SPEC `s:real` o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `ring_mul (infinite_adele_ring (k:A ring)) (RESTRICTION (complex_embeddings
      k) (\e. Cx s * (dv:((A->complex)->complex)) e)) w1`]
   STANDARD_ADELIC_CHARACTER_INFINITE) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  REPEAT AP_TERM_TAC THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `em:A->complex` THEN DISCH_TAC THEN
  REWRITE_TAC[INFINITE_ADELE_RING] THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC; RE_MUL_CX]);;

let GPS_ADELE_DIRECTION = prove
 (`!(k:A ring) w.
     number_field k /\ w IN ring_carrier (adele_ring k) /\
     &1 <= sum (complex_embeddings k) (\e. norm(FST w e) pow 2)
     ==> ?dv t. dv IN ring_carrier (infinite_adele_ring k) /\
                (!e. e IN (complex_embeddings k) ==> norm(dv e) <= &1) /\
                &0 < t /\ t <= &1 /\
                (!e. e IN (complex_embeddings k) ==> (&1 + norm(FST w e)) * t
                  <= &1) /\
                (standard_adelic_character k)(ring_mul (adele_ring k)
                  ((RESTRICTION (complex_embeddings k) (\e. Cx t * dv
                  e),ring_0(finite_adele_ring(ring_of_integers k)))) w) =
                  --Cx(&1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GPS_ADELE_FST_SND) THEN
  ABBREV_TAC `ws = sqrt(sum (complex_embeddings (k:A ring)) (\e. norm(FST
    (w:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))) e) pow 2))` THEN
  SUBGOAL_THEN
   `&1 <= ws /\ ws pow 2 = sum (complex_embeddings (k:A ring)) (\e. norm(FST
     (w:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))) e) pow 2)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ws" THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RSQRT THEN ASM_REWRITE_TAC[REAL_POW_ONE];
      MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ws` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!e. e IN (complex_embeddings (k:A ring)) ==> norm(FST
    (w:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))) e) <= ws`
  ASSUME_TAC THENL
   [X_GEN_TAC `em:A->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; ARITH_EQ] THEN
    MP_TAC(ISPECL
     [`{em:A->complex}`; `(complex_embeddings (k:A ring))`; `\e. norm(FST
       (w:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))) e) pow 2`]
     SUM_SUBSET_SIMPLE) THEN
    REWRITE_TAC[SUM_SING; REAL_LE_POW_2] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS; SING_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION (complex_embeddings (k:A ring)) (\e. Cx(inv ws) * cnj(FST
     (w:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))) e)) IN
    ring_carrier (infinite_adele_ring k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RESTRICTION_IN_INFINITE_ADELES] THEN
    X_GEN_TAC `em:A->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
      `FST(w:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool)))`; `em:A->complex`]
      INFINITE_ADELE_CNJ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[CNJ_MUL; CNJ_CX];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`RESTRICTION (complex_embeddings (k:A ring)) (\e. Cx(inv ws) * cnj(FST
     (w:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))) e))`;
    `inv(&2 * ws)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `em:A->complex` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; COMPLEX_NORM_MUL; COMPLEX_NORM_CX;
                    COMPLEX_NORM_CNJ; REAL_ABS_INV] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM real_div] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID];
    MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `em:A->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM real_div] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&0 < x ==> &0 < &2 * x`] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `em:A->complex`) THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
     `w:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))`;
    `RESTRICTION (complex_embeddings (k:A ring)) (\e. Cx(inv ws) * cnj(FST
      (w:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))) e))`;
    `inv(&2 * ws)`] GPS_STANDARD_CHARACTER_LINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `sum (complex_embeddings (k:A ring)) (\e. Re(RESTRICTION (complex_embeddings
     k)
                      (\e. Cx(inv ws) * cnj(FST
                        (w:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                        (num->A->bool)->bool))) e)) e * FST w e)) =
    ws`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `sum (complex_embeddings (k:A ring)) (\e. inv ws * norm(FST
      (w:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))) e) pow 2)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `em:A->complex` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC; COMPLEX_MUL_CNJ; GSYM CX_POW;
                  RE_MUL_CX; RE_CX];
      REWRITE_TAC[SUM_LMUL] THEN
      UNDISCH_TAC
       `ws pow 2 = sum (complex_embeddings (k:A ring)) (\e. norm(FST
         (w:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))) e) pow 2)` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `&0 < ws` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `inv(&2 * ws) * ws = &1 / &2` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < ws` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `Cx(&2 * pi) * ii * Cx(&1 / &2) = ii * Cx pi`
  SUBST1_TAC THENL
   [REWRITE_TAC[CX_MUL; CX_DIV] THEN CONV_TAC COMPLEX_FIELD;
    REWRITE_TAC[CEXP_II_PI]]);;

(* ------------------------------------------------------------------------- *)
(* Compact support of a factorizable test function; the projections of a     *)
(* slice; the compact hull of the supports of the translated slices.         *)
(* ------------------------------------------------------------------------- *)

(* A factorizable test function vanishes off a compact set.               *)
let GPS_FACTORIZABLE_COMPACT_SUPPORT = prove
 (`!(k:A ring) f.
     number_field k /\ is_factorizable_test_fn k f
     ==> ?cs. compact_in (general_linear_topology (adele_ring k)
       (adele_topology
       k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)topology) cs /\ !x. ~(x IN cs) ==> f x = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_factorizable_test_fn] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `fa:(((A->complex)->complex)^2^2)->complex`
     (X_CHOOSE_THEN
       `fq:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)->complex`
       STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`;
    `fq:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)->complex`]
    GPS_FIN_TEST_FACTOR_PROPERTIES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [is_arch_test_factor]) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `d:((((A->complex)->complex)^2^2)->complex)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fam")))
   (X_CHOOSE_THEN `c:(((A->complex)->complex)^2^2)->bool` STRIP_ASSUME_TAC))
     THEN
  MP_TAC(ISPECL
   [`k:A ring`;
     `f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)->complex`; `fa:(((A->complex)->complex)^2^2)->complex`;
    `fq:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)->complex`]
      ADELE_GL2_FACTORIZABLE_CONTINUOUS_COMPACT_SUPPORT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [USE_THEN "fam" (MP_TAC o SPEC
       `fa:(((A->complex)->complex)^2^2)->complex`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      MP_TAC(ISPECL [`(general_linear_topology (infinite_adele_ring (k:A ring))
        (infinite_adele_topology
        k):(((A->complex)->complex)^2^2)topology):((((A->complex)->
        complex)^2^2))topology`; `fa:(((A->complex)->complex)^2^2)->complex`;
                     `c:(((A->complex)->complex)^2^2)->bool`]
                       GPS_COMPACT_SUPPORT_CLOSURE_OF) THEN
      REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[TOPSPACE_GENERAL_LINEAR_TOPOLOGY]) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC HAUSDORFF_SPACE_GENERAL_LINEAR_TOPOLOGY THEN
      REWRITE_TAC[HAUSDORFF_SPACE_INFINITE_ADELE_TOPOLOGY] THEN
      REWRITE_TAC[REWRITE_RULE[topological_ring]
        TOPOLOGICAL_RING_INFINITE_ADELE_RING];
      X_GEN_TAC
        `x:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[ring_matrix_map]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  EXISTS_TAC `(general_linear_topology (adele_ring (k:A ring)) (adele_topology
    k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)topology) closure_of
    {x:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2) | x IN (group_carrier(general_linear_group(adele_ring k))) /\
    ~(f x = Cx(&0))}` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC
    `x:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)` THEN DISCH_TAC THEN
  ASM_CASES_TAC
    `(x:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)) IN (group_carrier(general_linear_group(adele_ring (k:A
    ring))))` THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  MP_TAC(ISPECL [`(general_linear_topology (adele_ring (k:A ring))
    (adele_topology
    k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)topology):(((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))topology`;
                 `{x:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                   (num->A->bool)->bool))^2^2) | x IN
                   (group_carrier(general_linear_group(adele_ring (k:A ring))))
                   /\ ~(f x = Cx(&0))}`]
    CLOSURE_OF_SUBSET) THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET; IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

(* The slice g1 * n(v) * g2 and its two projections.                      *)
let GPS_SLICE_PROJECTIONS = prove
 (`!(k:A ring)
   (g1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
   bool))^2^2))
   (g2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
   bool))^2^2)) v.
     g1 IN (group_carrier(general_linear_group(adele_ring k))) /\ g2 IN
       (group_carrier(general_linear_group(adele_ring k))) /\ v IN ring_carrier
       (adele_ring k)
     ==> group_mul (general_linear_group(adele_ring k)) (group_mul
       (general_linear_group(adele_ring k)) g1 (ring_mat2 (ring_1(adele_ring
       k)) v (ring_0(adele_ring k)) (ring_1(adele_ring k)))) g2 IN
       (group_carrier(general_linear_group(adele_ring k))) /\
         (lambda i j. FST((group_mul (general_linear_group(adele_ring k))
           (group_mul (general_linear_group(adele_ring k)) g1 (ring_mat2
           (ring_1(adele_ring k)) v (ring_0(adele_ring k)) (ring_1(adele_ring
           k)))) g2)$i$j)) =
         ring_matrix_mul (infinite_adele_ring k) (ring_matrix_mul
           (infinite_adele_ring k) (ring_matrix_map FST g1) (ring_mat2
           (ring_1(infinite_adele_ring k)) (FST v) (ring_0(infinite_adele_ring
           k)) (ring_1(infinite_adele_ring k)))) (ring_matrix_map FST g2) /\
         (lambda i j. SND((group_mul (general_linear_group(adele_ring k))
           (group_mul (general_linear_group(adele_ring k)) g1 (ring_mat2
           (ring_1(adele_ring k)) v (ring_0(adele_ring k)) (ring_1(adele_ring
           k)))) g2)$i$j)) =
         ring_matrix_mul (finite_adele_ring(ring_of_integers k))
           (ring_matrix_mul (finite_adele_ring(ring_of_integers k))
           (ring_matrix_map SND g1) (ring_mat2
           (ring_1(finite_adele_ring(ring_of_integers k))) (SND v)
           (ring_0(finite_adele_ring(ring_of_integers k)))
           (ring_1(finite_adele_ring(ring_of_integers k))))) (ring_matrix_map
           SND g2) /\
         ring_matrix_mul (finite_adele_ring(ring_of_integers k))
           (ring_matrix_mul (finite_adele_ring(ring_of_integers k))
           (ring_matrix_map SND g1) (ring_mat2
           (ring_1(finite_adele_ring(ring_of_integers k))) (SND v)
           (ring_0(finite_adele_ring(ring_of_integers k)))
           (ring_1(finite_adele_ring(ring_of_integers k))))) (ring_matrix_map
           SND g2)
         IN
           (group_carrier(general_linear_group(finite_adele_ring(ring_of_integers
           k))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(ring_mat2 (ring_1(adele_ring (k:A ring))) v (ring_0(adele_ring
    k)) (ring_1(adele_ring
    k)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)) IN (group_carrier(general_linear_group(adele_ring k)))`
    ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `(group_mul (general_linear_group(adele_ring (k:A ring)))
    (group_mul (general_linear_group(adele_ring k)) g1 (ring_mat2
    (ring_1(adele_ring k)) v (ring_0(adele_ring k)) (ring_1(adele_ring k))))
    g2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)) IN (group_carrier(general_linear_group(adele_ring k)))`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_map SND (group_mul (general_linear_group(adele_ring
    (k:A ring))) (group_mul (general_linear_group(adele_ring k)) g1 (ring_mat2
    (ring_1(adele_ring k)) v (ring_0(adele_ring k)) (ring_1(adele_ring k))))
    g2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)) IN
    (group_carrier(general_linear_group(finite_adele_ring(ring_of_integers
    k))))`
  MP_TAC THENL
   [MP_TAC(ISPEC `k:A ring` GROUP_HOMOMORPHISM_GL2_ADELE_FINITE) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(infinite_adele_ring (k:A ring))`;
    `(finite_adele_ring(ring_of_integers (k:A ring)))`;
    `g1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)`;
    `g2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)`;
    `v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))`]
    GL2_PROD_RING_MUL_FST_SND) THEN
  REWRITE_TAC[GSYM adele_ring] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  ASM_REWRITE_TAC[GSYM ring_matrix_map]);;

(* One compact set of adeles that contains every v at which a slice,      *)
(* translated by an archimedean adele of bounded size, does not vanish.   *)
let GPS_SLICE_SUPPORT_HULL = prove
 (`!(k:A ring) f q1 q2 b.
     number_field k /\ is_factorizable_test_fn k f /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology
       k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)topology) q1 /\ compact_in (general_linear_topology
       (adele_ring k) (adele_topology
       k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)topology) q2
     ==> ?hu. compact_in (adele_topology k) hu /\
              !g1 g2 v z.
                g1 IN q1 /\ g2 IN q2 /\ v IN ring_carrier (adele_ring k) /\
                z IN ring_carrier (infinite_adele_ring k) /\
                (!e. e IN (complex_embeddings k) ==> norm(z e) <= b) /\
                ~(f(group_mul (general_linear_group(adele_ring k)) (group_mul
                  (general_linear_group(adele_ring k)) g1 (ring_mat2
                  (ring_1(adele_ring k)) (ring_add (adele_ring k) v
                  ((z,(ring_0(finite_adele_ring(ring_of_integers k))))))
                  (ring_0(adele_ring k)) (ring_1(adele_ring k)))) g2) = Cx(&0))
                ==> v IN hu`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
    `f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)->complex`]
    GPS_FACTORIZABLE_COMPACT_SUPPORT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `cs:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cs"))) THEN
  MP_TAC(ISPECL [`(adele_ring (k:A ring))`; `(adele_topology (k:A ring))`;
    `q1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)->bool`;
    `q2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)->bool`;
                 `cs:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                   (num->A->bool)->bool))^2^2)->bool`]
                   GL2_UNIPOTENT_SLICE_UNIFORM_COMPACT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[TOPOLOGICAL_RING_ADELE_RING]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `ks:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ks"))) THEN
  EXISTS_TAC
   `IMAGE
     (\p:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))#(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool)). ring_sub (adele_ring (k:A ring)) (FST p) (SND p))
          (ks CROSS
           ({z | z IN ring_carrier (infinite_adele_ring k) /\
                 !e. e IN (complex_embeddings k) ==> norm(z e) <= b} CROSS
                   {(ring_0(finite_adele_ring(ring_of_integers k)))}))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `prod_topology (adele_topology (k:A ring)) (adele_topology k)`
      THEN CONJ_TAC THENL
     [REWRITE_TAC[COMPACT_IN_CROSS] THEN REPEAT DISJ2_TAC THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[adele_topology; COMPACT_IN_CROSS] THEN
      REPEAT DISJ2_TAC THEN
      REWRITE_TAC[COMPACT_IN_INFINITE_ADELE_BOX; COMPACT_IN_SING] THEN
      ASM_SIMP_TAC[REWRITE_RULE[topological_ring]
        TOPOLOGICAL_RING_FINITE_ADELE_RING; DEDEKIND_RING_OF_INTEGERS;
        RING_0];
      MATCH_MP_TAC CONTINUOUS_MAP_RING_SUB THEN
      ASM_SIMP_TAC[TOPOLOGICAL_RING_ADELE_RING; ETA_AX; CONTINUOUS_MAP_FST;
                   CONTINUOUS_MAP_SND]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
    [`g1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)`;
    `g2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)`;
    `v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))`; `z:((A->complex)->complex)`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
    `(z:((A->complex)->complex),(ring_0(finite_adele_ring(ring_of_integers (k:A
    ring))))) IN ring_carrier (adele_ring k)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0]; ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `(ring_add (adele_ring (k:A ring)) v
    ((z:((A->complex)->complex),(ring_0(finite_adele_ring(ring_of_integers
    k))))),(z:((A->complex)->
    complex),(ring_0(finite_adele_ring(ring_of_integers k)))))` THEN
  REWRITE_TAC[IN_CROSS; IN_ELIM_THM; IN_SING] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_EQ_SUB_LADD; RING_ADD];
    USE_THEN "ks" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC
      [`g1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2)`;
      `g2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2)`] THEN
    ASM_SIMP_TAC[RING_ADD] THEN
    USE_THEN "cs" (MP_TAC o SPEC `group_mul (general_linear_group(adele_ring
      (k:A ring))) (group_mul (general_linear_group(adele_ring k)) g1
      (ring_mat2 (ring_1(adele_ring k)) (ring_add (adele_ring k) v
      ((z:((A->complex)->complex),(ring_0(finite_adele_ring(ring_of_integers
      k)))))) (ring_0(adele_ring k)) (ring_1(adele_ring k)))) g2`) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN CONV_TAC TAUT]);;

(* ------------------------------------------------------------------------- *)
(* The m-th difference of the adelic slice along an archimedean line:        *)
(* uniform bound and uniform compact support.                                *)
(* ------------------------------------------------------------------------- *)

let GPS_SLICE_DIFFERENCE_BOUND = prove
 (`!(k:A ring) f q1 q2 m.
     number_field k /\ is_factorizable_test_fn k f /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology
       k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)topology) q1 /\ compact_in (general_linear_topology
       (adele_ring k) (adele_topology
       k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)topology) q2
     ==> ?bd. &0 <= bd /\
             !g1 g2 dv t v.
               g1 IN q1 /\ g2 IN q2 /\ dv IN ring_carrier (infinite_adele_ring
                 k) /\
               (!e. e IN (complex_embeddings k) ==> norm(dv e) <= &1) /\
               v IN ring_carrier (adele_ring k)
               ==> norm(ITER m (\u v. u v - u(ring_add (adele_ring k) v
                 ((RESTRICTION (complex_embeddings k) (\e. Cx t * dv
                 e),ring_0(finite_adele_ring(ring_of_integers k))))))
                               (\v. f(group_mul
                                 (general_linear_group(adele_ring k))
                                 (group_mul (general_linear_group(adele_ring
                                 k)) g1 (ring_mat2 (ring_1(adele_ring k)) v
                                 (ring_0(adele_ring k)) (ring_1(adele_ring
                                 k)))) g2)) v)
                   <= bd * abs t pow m`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[is_factorizable_test_fn] THEN
  DISCH_THEN(X_CHOOSE_THEN `fa:(((A->complex)->complex)^2^2)->complex`
   (X_CHOOSE_THEN
     `fq:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "fprod")))))) THEN
  MP_TAC(ISPECL [`k:A ring`;
    `fq:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)->complex`]
    GPS_FIN_TEST_FACTOR_PROPERTIES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bq:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bq")) o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `fa:(((A->complex)->complex)^2^2)->complex`;
    `IMAGE (ring_matrix_map FST)
      (q1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2)->bool):(((A->complex)->complex)^2^2)->bool`;
    `IMAGE (ring_matrix_map FST)
      (q2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2)->bool):(((A->complex)->complex)^2^2)->bool`; `m:num`]
    GPS_ARCH_SLICE_DIFFERENCE_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `(general_linear_topology (adele_ring (k:A ring))
      (adele_topology
      k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)topology):(((((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))^2^2))topology` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_GL2_ADELE_ARCH];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bda:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bda"))) THEN
  EXISTS_TAC `bda * bq:real` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`g1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)`;
     `g2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)`; `dv:((A->complex)->complex)`; `t:real`;
     `v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
    `(g1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)) IN (group_carrier(general_linear_group(adele_ring (k:A
    ring)))) /\
    (g2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)) IN (group_carrier(general_linear_group(adele_ring k)))`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`(general_linear_topology (adele_ring (k:A ring))
       (adele_topology
       k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)topology):(((((A->complex)->complex)#((A->bool)->
       (num->A->bool)#(num->A->bool)->bool))^2^2))topology`;
       `q1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)->bool`]
        COMPACT_IN_SUBSET_TOPSPACE);
      MP_TAC(ISPECL [`(general_linear_topology (adele_ring (k:A ring))
        (adele_topology
        k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)topology):(((((A->complex)->complex)#((A->bool)->
        (num->A->bool)#(num->A->bool)->bool))^2^2))topology`;
        `q2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)->bool`]
        COMPACT_IN_SUBSET_TOPSPACE)] THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `dv:((A->complex)->complex)`] GPS_ADELE_LINE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "lc")
   (CONJUNCTS_THEN2 (LABEL_TAC "ladd") (CONJUNCTS_THEN2 (LABEL_TAC "l0")
     (CONJUNCTS_THEN2 (LABEL_TAC "lfs") (K ALL_TAC)))))) THEN
  MP_TAC(ISPECL [`k:A ring`;
    `v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))`] GPS_ADELE_FST_SND) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`\v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)). ring_add (adele_ring (k:A ring)) v ((RESTRICTION
     (complex_embeddings k) (\e. Cx t * dv
     e),ring_0(finite_adele_ring(ring_of_integers k))))`;
    `\(s:real^1)
      (v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))). ring_add (adele_ring (k:A ring)) v ((RESTRICTION
      (complex_embeddings k) (\e. Cx (drop s) * dv
      e),ring_0(finite_adele_ring(ring_of_integers k))))`;
    `lift t`; `ring_carrier (adele_ring (k:A ring))`]
   (INST_TYPE [`:2`,`:N`] GPS_ITER_DIFFERENCE_FLOW)) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`s:real^1`;
     `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))`] THEN DISCH_TAC THEN
    REWRITE_TAC[DROP_ADD; LIFT_DROP] THEN
    USE_THEN "ladd" (fun th -> REWRITE_TAC[GSYM th]) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_ADD_ASSOC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`m:num`;
     `\v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)).
     (f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)->complex)(group_mul (general_linear_group(adele_ring (k:A
     ring))) (group_mul (general_linear_group(adele_ring k)) g1 (ring_mat2
     (ring_1(adele_ring k)) v (ring_0(adele_ring k)) (ring_1(adele_ring k))))
     g2)`;
     `v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))`;
    `vec 0:real^1`]) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[DROP_VEC] THEN
  USE_THEN "l0" (fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[RING_ADD_RZERO] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(\s:real^1.
     (f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)->complex)(group_mul (general_linear_group(adele_ring (k:A
     ring))) (group_mul (general_linear_group(adele_ring k)) g1 (ring_mat2
     (ring_1(adele_ring k)) (ring_add (adele_ring k) v ((RESTRICTION
     (complex_embeddings k) (\e. Cx (drop s) * dv
     e),ring_0(finite_adele_ring(ring_of_integers k))))) (ring_0(adele_ring k))
     (ring_1(adele_ring k)))) g2)) =
    (\s. fa(ring_matrix_mul (infinite_adele_ring k) (ring_matrix_mul
      (infinite_adele_ring k) (ring_matrix_map FST
      (g1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))) (ring_mat2 (ring_1(infinite_adele_ring k))
      (RESTRICTION (complex_embeddings k) (\e. FST
      (v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))) e + Cx(drop s) * dv e)) (ring_0(infinite_adele_ring k))
      (ring_1(infinite_adele_ring k)))) (ring_matrix_map FST
      (g2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2)))) *
         fq(ring_matrix_mul (finite_adele_ring(ring_of_integers k))
           (ring_matrix_mul (finite_adele_ring(ring_of_integers k))
           (ring_matrix_map SND g1) (ring_mat2
           (ring_1(finite_adele_ring(ring_of_integers k))) (SND v)
           (ring_0(finite_adele_ring(ring_of_integers k)))
           (ring_1(finite_adele_ring(ring_of_integers k))))) (ring_matrix_map
           SND g2)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `s:real^1` THEN
    MP_TAC(ISPECL [`k:A ring`;
      `g1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2)`;
      `g2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2)`;
                   `ring_add (adele_ring (k:A ring)) v ((RESTRICTION
                     (complex_embeddings k) (\e. Cx (drop s) * dv
                     e),ring_0(finite_adele_ring(ring_of_integers k))))`]
                     GPS_SLICE_PROJECTIONS) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
    USE_THEN "lfs" (MP_TAC o SPECL
      [`v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))`; `drop s`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (SUBST1_TAC o SYM)
       (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (K ALL_TAC)))) THEN
    USE_THEN "fprod" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GPS_ITER_DIFFERENCE_COMPLEX_RMUL] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(bda * norm(lift t) pow m) * bq` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
    CONJ_TAC THENL
     [USE_THEN "bda" (MP_TAC o SPECL
       [`ring_matrix_map FST
         (g1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2)):(((A->complex)->complex)^2^2)`;
        `ring_matrix_map FST
          (g2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2)):(((A->complex)->complex)^2^2)`;
        `FST(v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool)))`; `dv:((A->complex)->complex)`; `lift t`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[FUN_IN_IMAGE]; DISCH_THEN ACCEPT_TAC];
      USE_THEN "bq" MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`;
        `g1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)`;
        `g2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)`;
        `v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))`]
        GPS_SLICE_PROJECTIONS) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    REWRITE_TAC[NORM_LIFT; REAL_MUL_AC; REAL_LE_REFL]]);;

let GPS_SLICE_DIFFERENCE_SUPPORT = prove
 (`!(k:A ring) f q1 q2 m.
     number_field k /\ is_factorizable_test_fn k f /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology
       k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)topology) q1 /\ compact_in (general_linear_topology
       (adele_ring k) (adele_topology
       k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)topology) q2
     ==> ?hu. compact_in (adele_topology k) hu /\
              !g1 g2 dv t v j.
                g1 IN q1 /\ g2 IN q2 /\ dv IN ring_carrier (infinite_adele_ring
                  k) /\
                (!e. e IN (complex_embeddings k) ==> norm(dv e) <= &1) /\ abs t
                  <= &1 /\
                v IN ring_carrier (adele_ring k) /\ j <= m /\
                ~(ITER j (\u v. u v - u(ring_add (adele_ring k) v ((RESTRICTION
                  (complex_embeddings k) (\e. Cx t * dv
                  e),ring_0(finite_adele_ring(ring_of_integers k))))))
                         (\v. f(group_mul (general_linear_group(adele_ring k))
                           (group_mul (general_linear_group(adele_ring k)) g1
                           (ring_mat2 (ring_1(adele_ring k)) v
                           (ring_0(adele_ring k)) (ring_1(adele_ring k)))) g2))
                           v = Cx(&0))
                ==> v IN hu`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
    `f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)->complex`;
    `q1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)->bool`;
                 `q2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                   (num->A->bool)->bool))^2^2)->bool`; `&m`]
                   GPS_SLICE_SUPPORT_HULL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC
    `hu:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hu")) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC
   [`g1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)`;
     `g2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)`; `dv:((A->complex)->complex)`; `t:real`;
     `v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))`; `j:num`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `dv:((A->complex)->complex)`] GPS_ADELE_LINE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lr") (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "liter")))))) THEN
  MP_TAC(ISPECL
   [`\v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)). ring_add (adele_ring (k:A ring)) v ((RESTRICTION
     (complex_embeddings k) (\e. Cx t * dv
     e),ring_0(finite_adele_ring(ring_of_integers k))))`; `j:num`;
    `\v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)).
      (f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)->complex)(group_mul (general_linear_group(adele_ring (k:A
      ring))) (group_mul (general_linear_group(adele_ring k)) g1 (ring_mat2
      (ring_1(adele_ring k)) v (ring_0(adele_ring k)) (ring_1(adele_ring k))))
      g2)`;
      `v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))`]
   GPS_ITER_DIFFERENCE_SUPPORT) THEN
  REWRITE_TAC[COMPLEX_VEC_0] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  USE_THEN "liter" (MP_TAC o SPECL
    [`v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))`; `t:real`; `i:num`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  USE_THEN "hu" MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`g1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)`;
     `g2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)`;
    `RESTRICTION (complex_embeddings (k:A ring)) (\e. Cx(&i * t) *
      (dv:((A->complex)->complex)) e)`] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `em:A->complex` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION; COMPLEX_NORM_MUL; COMPLEX_NORM_CX;
                  REAL_ABS_MUL; REAL_ABS_NUM] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&m * &1) * &1` THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[NORM_POS_LE] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS; REAL_ABS_POS];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_REWRITE_TAC[REAL_POS; REAL_ABS_POS; REAL_OF_NUM_LE] THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Decay of the Fourier transform of the slice, of any order, in every       *)
(* archimedean coordinate of the frequency, uniformly over compact families. *)
(* ------------------------------------------------------------------------- *)

let GPS_SLICE_FOURIER_DECAY = prove
 (`!(k:A ring) mA f q1 q2 m.
     number_field k /\ haar_measure (ring_additive_group(adele_ring k))
       (adele_topology k) mA /\ is_factorizable_test_fn k f /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology
       k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)topology) q1 /\ compact_in (general_linear_topology
       (adele_ring k) (adele_topology
       k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)topology) q2
     ==> ?bd. &0 <= bd /\
             !g1 g2 w e.
               g1 IN q1 /\ g2 IN q2 /\ w IN ring_carrier (adele_ring k) /\ e IN
                 (complex_embeddings k)
               ==> norm(measure_integral mA (\v. standard_adelic_character k
                 (ring_neg (adele_ring k) (ring_mul (adele_ring k) v w)) * f
                 (group_mul (general_linear_group(adele_ring k)) (group_mul
                 (general_linear_group(adele_ring k)) g1 (ring_mat2
                 (ring_1(adele_ring k)) v (ring_0(adele_ring k))
                 (ring_1(adele_ring k)))) g2))) *
                   (&1 + norm(FST w e)) pow m <= bd`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "haar") STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `measure_carrier
     (mA:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)))measure_space) = ring_carrier (adele_ring (k:A ring)) /\
    (!c. compact_in (adele_topology k) c ==> c IN measure_finite mA)`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cfin")) THENL
   [USE_THEN "haar" MP_TAC THEN REWRITE_TAC[haar_measure; radon_measure] THEN
    ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` ADELIC_ADDITIVE_CHARACTER_STANDARD) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`;
    `f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)->complex`;
    `q1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)->bool`;
                 `q2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                   (num->A->bool)->bool))^2^2)->bool`; `0`]
                   GPS_SLICE_DIFFERENCE_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b0:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "b0"))) THEN
  MP_TAC(ISPECL [`k:A ring`;
    `f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)->complex`;
    `q1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)->bool`;
                 `q2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                   (num->A->bool)->bool))^2^2)->bool`; `m:num`]
                   GPS_SLICE_DIFFERENCE_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bm:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bm"))) THEN
  MP_TAC(ISPECL [`k:A ring`;
    `f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)->complex`;
    `q1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)->bool`;
                 `q2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                   (num->A->bool)->bool))^2^2)->bool`; `m:num`]
                   GPS_SLICE_DIFFERENCE_SUPPORT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `hu:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hu"))) THEN
  SUBGOAL_THEN
    `(hu:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))->bool) IN measure_finite mA` ASSUME_TAC THENL
   [USE_THEN "cfin" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_0 (infinite_adele_ring (k:A ring)) IN ring_carrier
     (infinite_adele_ring k) /\
    (!e. e IN (complex_embeddings k) ==> norm(ring_0 (infinite_adele_ring k) e)
      <= &1)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_0] THEN REWRITE_TAC[INFINITE_ADELE_RING] THEN
    SIMP_TAC[RESTRICTION; COMPLEX_NORM_0; REAL_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g1 g2 v. g1 IN q1 /\ g2 IN q2 /\ v IN ring_carrier (adele_ring (k:A ring))
              ==>
                norm((f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                (num->A->bool)->bool))^2^2)->complex)(group_mul
                (general_linear_group(adele_ring k)) (group_mul
                (general_linear_group(adele_ring k)) g1 (ring_mat2
                (ring_1(adele_ring k)) v (ring_0(adele_ring k))
                (ring_1(adele_ring k)))) g2)) <= b0`
  (LABEL_TAC "bf") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "b0" (MP_TAC o SPECL
     [`g1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)`;
       `g2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)`; `ring_0 (infinite_adele_ring (k:A ring))`; `&0`;
       `v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; REWRITE_TAC[ITER; real_pow; REAL_MUL_RID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g1 g2 v. g1 IN q1 /\ g2 IN q2 /\ v IN ring_carrier (adele_ring (k:A ring))
     /\
              ~((f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                A->bool)->bool))^2^2)->complex)(group_mul
                (general_linear_group(adele_ring k)) (group_mul
                (general_linear_group(adele_ring k)) g1 (ring_mat2
                (ring_1(adele_ring k)) v (ring_0(adele_ring k))
                (ring_1(adele_ring k)))) g2) = Cx(&0))
              ==> v IN hu`
  (LABEL_TAC "supp0") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "hu" (MP_TAC o SPECL
     [`g1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)`;
       `g2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)`; `ring_0 (infinite_adele_ring (k:A ring))`; `&0`;
       `v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))`; `0`]) THEN
    REWRITE_TAC[ITER; LE_0; REAL_ABS_NUM; REAL_POS] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `mv = measure_value
    (mA:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool)))measure_space) hu` THEN
  SUBGOAL_THEN `&0 <= mv` ASSUME_TAC THENL
   [EXPAND_TAC "mv" THEN REWRITE_TAC[MEASURE_VALUE_POS]; ALL_TAC] THEN
  EXISTS_TAC `&2 pow m * (&2 * b0 * mv) + &2 * bm * mv` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_POS; REAL_POW_LE];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`g1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)`;
     `g2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)`;
     `w:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))`; `em:A->complex`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
    `(g1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)) IN (group_carrier(general_linear_group(adele_ring (k:A
    ring)))) /\
    (g2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)) IN (group_carrier(general_linear_group(adele_ring k)))`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`(general_linear_topology (adele_ring (k:A ring))
       (adele_topology
       k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)topology):(((((A->complex)->complex)#((A->bool)->
       (num->A->bool)#(num->A->bool)->bool))^2^2))topology`;
       `q1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)->bool`]
        COMPACT_IN_SUBSET_TOPSPACE);
      MP_TAC(ISPECL [`(general_linear_topology (adele_ring (k:A ring))
        (adele_topology
        k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)topology):(((((A->complex)->complex)#((A->bool)->
        (num->A->bool)#(num->A->bool)->bool))^2^2))topology`;
        `q2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)->bool`]
        COMPACT_IN_SUBSET_TOPSPACE)] THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)).
     (f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)->complex)(group_mul (general_linear_group(adele_ring (k:A
     ring))) (group_mul (general_linear_group(adele_ring k)) g1 (ring_mat2
     (ring_1(adele_ring k)) v (ring_0(adele_ring k)) (ring_1(adele_ring k))))
     g2)) IN adelic_schwartz_bruhat k`
  (LABEL_TAC "fsb") THENL
   [MATCH_MP_TAC(el 0 (CONJUNCTS
      (ISPEC `k:A ring` ADELIC_SCHWARTZ_BRUHAT_RULES))) THEN
    MATCH_MP_TAC COMP_MUL_UNIPOTENT_GL2_MUL_MEM_PURE_TENSOR_SET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier (adele_ring (k:A ring)) ==>
     norm((standard_adelic_character k)(ring_neg (adele_ring k) (ring_mul
     (adele_ring k) x w))) = &1`
  (LABEL_TAC "pn") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ADELIC_ADDITIVE_CHARACTER_NORM THEN
    EXISTS_TAC `k:A ring` THEN ASM_SIMP_TAC[RING_NEG; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= norm(FST
    (w:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))) em)` ASSUME_TAC THENL
   [REWRITE_TAC[NORM_POS_LE]; ALL_TAC] THEN
  ASM_CASES_TAC `&1 <= sum (complex_embeddings (k:A ring)) (\e. norm(FST
    (w:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))) e) pow 2)` THENL
   [MP_TAC(ISPECL [`k:A ring`;
     `w:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))`] GPS_ADELE_DIRECTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `dv:((A->complex)->complex)`
     (X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`k:A ring`; `dv:((A->complex)->complex)`] GPS_ADELE_LINE)
      THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o SPEC `t:real` o CONJUNCT1 o CONJUNCT2) THEN
    MP_TAC(ISPECL
     [`k:A ring`;
       `mA:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool)))measure_space`; `(standard_adelic_character (k:A ring))`;
       `(RESTRICTION (complex_embeddings (k:A ring)) (\e. Cx t * dv
       e),ring_0(finite_adele_ring(ring_of_integers k)))`;
       `w:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))`]
     GPS_ADELIC_DIFFERENCE_FOURIER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`m:num`;
       `\v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool)).
       (f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)->complex)(group_mul (general_linear_group(adele_ring
       (k:A ring))) (group_mul (general_linear_group(adele_ring k)) g1
       (ring_mat2 (ring_1(adele_ring k)) v (ring_0(adele_ring k))
       (ring_1(adele_ring k)))) g2)`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[] THEN
    ABBREV_TAC
     `gq = ITER m (\u v. u v - u(ring_add (adele_ring (k:A ring)) v
       ((RESTRICTION (complex_embeddings k) (\e. Cx t * dv
       e),ring_0(finite_adele_ring(ring_of_integers k))))))
                  (\v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool)).
                    (f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool))^2^2)->complex)(group_mul
                    (general_linear_group(adele_ring k)) (group_mul
                    (general_linear_group(adele_ring k)) g1 (ring_mat2
                    (ring_1(adele_ring k)) v (ring_0(adele_ring k))
                    (ring_1(adele_ring k)))) g2))` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "geq")) THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier (adele_ring (k:A ring))
          ==>
            norm((gq:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))->complex) x) <= bm * t pow m`
    (LABEL_TAC "gbd") THENL
     [X_GEN_TAC
       `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))` THEN DISCH_TAC THEN EXPAND_TAC "gq" THEN
      USE_THEN "bm" (MP_TAC o SPECL
       [`g1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2)`;
         `g2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2)`; `dv:((A->complex)->complex)`; `t:real`;
         `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `abs t = t` SUBST1_TAC THENL
       [ASM_REAL_ARITH_TAC; DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier (adele_ring (k:A ring)) /\ ~(x IN hu)
          ==>
            (gq:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))->complex) x = Cx(&0)`
    (LABEL_TAC "gsupp") THENL
     [X_GEN_TAC
       `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))` THEN STRIP_TAC THEN
      MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      UNDISCH_TAC
        `~((x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))) IN hu)` THEN REWRITE_TAC[] THEN
      USE_THEN "hu" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`g1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2)`;
         `g2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2)`; `dv:((A->complex)->complex)`; `t:real`; `m:num`]
         THEN
      ASM_REWRITE_TAC[LE_REFL] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`mA:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool)))measure_space`;
      `\v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)). (standard_adelic_character (k:A ring))(ring_neg (adele_ring k)
        (ring_mul (adele_ring k) v w)) *
        (gq:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))->complex) v`;
      `bm * t pow m`;
        `hu:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))->bool`]
     GPS_MEASURE_INTEGRAL_NORM_BOUND_SUPPORT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC ADELIC_SCHWARTZ_BRUHAT_CHAR_INTEGRABLE THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC
          `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))` THEN DISCH_TAC THEN
        REWRITE_TAC[COMPLEX_NORM_MUL] THEN
        USE_THEN "pn" (MP_TAC o SPEC
          `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_MUL_LID] THEN
        USE_THEN "gbd" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC
          `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))` THEN STRIP_TAC THEN
        USE_THEN "gsupp" (MP_TAC o SPEC
          `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))`) THEN
        ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO]];
      ALL_TAC] THEN
    USE_THEN "geq" SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_POW;
                REAL_ABS_NUM] THEN
    ABBREV_TAC `ig = norm(measure_integral mA (\v. standard_adelic_character
      (k:A ring) (ring_neg (adele_ring k) (ring_mul (adele_ring k) v w)) * f
      (group_mul (general_linear_group(adele_ring k)) (group_mul
      (general_linear_group(adele_ring k)) g1 (ring_mat2 (ring_1(adele_ring k))
      v (ring_0(adele_ring k)) (ring_1(adele_ring k)))) g2)))` THEN DISCH_TAC
      THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `(&2 * (bm * t pow m) * mv) * (&1 + norm(FST
       (w:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))) em)) pow m` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 pow m * ig` THEN
        CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
        GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_POW_LE_1 THEN REAL_ARITH_TAC;
          EXPAND_TAC "ig" THEN REWRITE_TAC[NORM_POS_LE]];
        MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(&2 * (bm * t pow m) * mv) * (&1 + norm(FST
       (w:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))) em)) pow m =
      (&2 * bm * mv) * ((&1 + norm(FST w em)) * t) pow m`
    SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW_MUL; REAL_MUL_AC]; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= p /\ x <= c * &1 ==> x <= p + c`) THEN
    CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[REAL_POS; REAL_POW_LE];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_REWRITE_TAC[REAL_POS];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_1_LE THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `norm(FST
      (w:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))) em) <= &1` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
      REWRITE_TAC[ARITH_EQ; REAL_POS; REAL_POW_ONE] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `sum (complex_embeddings (k:A ring)) (\e. norm(FST
        (w:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))) e) pow 2)` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      MP_TAC(ISPECL
       [`{em:A->complex}`; `(complex_embeddings (k:A ring))`; `\e. norm(FST
         (w:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))) e) pow 2`]
       SUM_SUBSET_SIMPLE) THEN
      REWRITE_TAC[SUM_SING; REAL_LE_POW_2] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS; SING_SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`mA:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool)))measure_space`;
      `\v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)). (standard_adelic_character (k:A ring))(ring_neg (adele_ring k)
        (ring_mul (adele_ring k) v w)) *
        (f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)->complex)(group_mul (general_linear_group(adele_ring
        k)) (group_mul (general_linear_group(adele_ring k)) g1 (ring_mat2
        (ring_1(adele_ring k)) v (ring_0(adele_ring k)) (ring_1(adele_ring
        k)))) g2)`;
      `b0:real`;
        `hu:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))->bool`]
     GPS_MEASURE_INTEGRAL_NORM_BOUND_SUPPORT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`k:A ring`;
           `mA:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool)))measure_space`; `(standard_adelic_character (k:A
           ring))`;
          `\v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool)).
            (f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)->complex)(group_mul
            (general_linear_group(adele_ring (k:A ring))) (group_mul
            (general_linear_group(adele_ring k)) g1 (ring_mat2
            (ring_1(adele_ring k)) v (ring_0(adele_ring k)) (ring_1(adele_ring
            k)))) g2)`;
            `w:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))`]
         ADELIC_SCHWARTZ_BRUHAT_CHAR_INTEGRABLE) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        X_GEN_TAC
          `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))` THEN DISCH_TAC THEN
        REWRITE_TAC[COMPLEX_NORM_MUL] THEN
        USE_THEN "pn" (MP_TAC o SPEC
          `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_MUL_LID] THEN
        USE_THEN "bf" MATCH_MP_TAC THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC
          `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))` THEN STRIP_TAC THEN
        ASM_CASES_TAC
          `(f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2)->complex)(group_mul
          (general_linear_group(adele_ring (k:A ring))) (group_mul
          (general_linear_group(adele_ring k)) g1 (ring_mat2 (ring_1(adele_ring
          k)) x (ring_0(adele_ring k)) (ring_1(adele_ring k)))) g2) = Cx(&0)`
          THENL
         [ASM_REWRITE_TAC[COMPLEX_MUL_RZERO]; ALL_TAC] THEN
        USE_THEN "supp0" (MP_TAC o SPECL
          [`g1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2)`;
          `g2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2)`;
          `x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))`]) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          DISCH_TAC THEN
          UNDISCH_TAC
            `~((x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
            A->bool)->bool))) IN hu)` THEN
          ASM_REWRITE_TAC[]]];
      ALL_TAC] THEN
    ABBREV_TAC `ig = norm(measure_integral mA (\v. standard_adelic_character
      (k:A ring) (ring_neg (adele_ring k) (ring_mul (adele_ring k) v w)) * f
      (group_mul (general_linear_group(adele_ring k)) (group_mul
      (general_linear_group(adele_ring k)) g1 (ring_mat2 (ring_1(adele_ring k))
      v (ring_0(adele_ring k)) (ring_1(adele_ring k)))) g2)))` THEN DISCH_TAC
      THEN
    MATCH_MP_TAC(REAL_ARITH
     `x <= q * p /\ &0 <= c ==> x <= p * q + c`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [EXPAND_TAC "ig" THEN REWRITE_TAC[NORM_POS_LE];
        MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_REWRITE_TAC[REAL_POS]]]);;

(* ------------------------------------------------------------------------- *)
(* The codifferent and the finite part of the standard character; the        *)
(* invariance of the slices of a factorizable function in the finite part.   *)
(* ------------------------------------------------------------------------- *)

let GPS_ADELE_COMPONENTS = prove
 (`!(k:A ring) x y.
     FST(ring_add (adele_ring k) x y) = ring_add (infinite_adele_ring k) (FST
       x) (FST y) /\
     SND(ring_add (adele_ring k) x y) = ring_add
       (finite_adele_ring(ring_of_integers k)) (SND x) (SND y) /\
     FST(ring_mul (adele_ring k) x y) = ring_mul (infinite_adele_ring k) (FST
       x) (FST y) /\
     SND(ring_mul (adele_ring k) x y) = ring_mul
       (finite_adele_ring(ring_of_integers k)) (SND x) (SND y)`,
  REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING]);;

let GPS_ADELE_FINITE_PART_MUL = prove
 (`!(k:A ring) y w.
     w IN ring_carrier (adele_ring k)
     ==> ring_mul (adele_ring k) (((ring_0(infinite_adele_ring k)),y)) w =
       ((ring_0(infinite_adele_ring k)),ring_mul
       (finite_adele_ring(ring_of_integers k)) y (SND w))`,
  REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; IN_CROSS; PAIR_EQ] THEN
  SIMP_TAC[RING_MUL_LZERO]);;

(* The finite part of the standard character is trivial on q * Ohat       *)
(* exactly for q in the codifferent.                                       *)
let GPS_STANDARD_CHARACTER_CODIFFERENT = prove
 (`!(k:A ring) q.
     number_field k /\ q IN ring_carrier k
     ==> ((!z. z IN (integral_finite_adeles(ring_of_integers k))
               ==> (standard_adelic_character k)((ring_0(infinite_adele_ring
                 k)),ring_mul (finite_adele_ring(ring_of_integers k))
                 (finite_adele_map (ring_of_integers k,k) I q) z) = Cx(&1)) <=>
          q IN number_field_codifferent (subfield_generated k {},k) I)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `(standard_adelic_character (k:A ring))`; `q:A`]
    ADELIC_CHARACTER_FINITE_PART_CODIFFERENT) THEN
  ASM_SIMP_TAC[ADELIC_ADDITIVE_CHARACTER_STANDARD;
               STANDARD_ADELIC_CHARACTER_INFINITE;
               MIXED_SPACE_TRACE_EMBEDDING_SUM]);;

(* A common denominator of the codifferent.                               *)
let GPS_CODIFFERENT_DENOMINATOR = prove
 (`!(k:A ring).
     number_field k
     ==> ?c. c IN (ring_carrier(ring_of_integers k)) /\ ~(c = ring_0 k) /\
             !x. x IN number_field_codifferent (subfield_generated k {},k) I
                 ==> ring_mul k c x IN (ring_carrier(ring_of_integers k))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`]
    NUMBER_FIELD_CODIFFERENT_FRACTIONAL) THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
               RING_HOMOMORPHISM_SUBFIELD_INCLUSION] THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED); I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE])))) THEN
  EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`]
    RING_HOMOMORPHISM_RING_OF_INTEGERS) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION] THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; I_THM] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]);;

(* The slices of a factorizable test function, with the two matrices in   *)
(* compact sets, are invariant under the translations by d * Ohat in the   *)
(* finite part, for one nonzero integer d.                                 *)
let GPS_SLICE_FINITE_INVARIANT = prove
 (`!(k:A ring) f q1 q2.
     number_field k /\ is_factorizable_test_fn k f /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology
       k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)topology) q1 /\ compact_in (general_linear_topology
       (adele_ring k) (adele_topology
       k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)topology) q2
     ==> ?d. d IN (ring_carrier(ring_of_integers k)) /\ ~(d = ring_0 k) /\
             !g1 g2 v z.
               g1 IN q1 /\ g2 IN q2 /\ v IN ring_carrier (adele_ring k) /\ z IN
                 (integral_finite_adeles(ring_of_integers k))
               ==> f(group_mul (general_linear_group(adele_ring k)) (group_mul
                 (general_linear_group(adele_ring k)) g1 (ring_mat2
                 (ring_1(adele_ring k)) (ring_add (adele_ring k) v
                 (((ring_0(infinite_adele_ring k)),ring_mul
                 (finite_adele_ring(ring_of_integers k)) (finite_adele_map
                 (ring_of_integers k,k) I d) z))) (ring_0(adele_ring k))
                 (ring_1(adele_ring k)))) g2) =
                   f(group_mul (general_linear_group(adele_ring k)) (group_mul
                     (general_linear_group(adele_ring k)) g1 (ring_mat2
                     (ring_1(adele_ring k)) v (ring_0(adele_ring k))
                     (ring_1(adele_ring k)))) g2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[is_factorizable_test_fn] THEN
  DISCH_THEN(X_CHOOSE_THEN `fa:(((A->complex)->complex)^2^2)->complex`
   (X_CHOOSE_THEN
     `fq:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "fprod")))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
     `fq:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)->complex`;
    `IMAGE (ring_matrix_map SND)
      (q1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2)->bool):(((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)^2^2)->bool`;
    `IMAGE (ring_matrix_map SND)
      (q2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2)->bool):(((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)^2^2)->bool`]
   GPS_FIN_SLICE_INVARIANT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `(general_linear_topology (adele_ring (k:A ring))
      (adele_topology
      k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)topology):(((((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))^2^2))topology` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_GL2_ADELE_FINITE];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[GENERAL_LINEAR_GROUP]) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inv"))) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC
    [`g1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)`;
    `g2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)`;
    `v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))`; `z:((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
    `(g1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)) IN (group_carrier(general_linear_group(adele_ring (k:A
    ring)))) /\
    (g2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)) IN (group_carrier(general_linear_group(adele_ring k)))`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`(general_linear_topology (adele_ring (k:A ring))
       (adele_topology
       k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)topology):(((((A->complex)->complex)#((A->bool)->
       (num->A->bool)#(num->A->bool)->bool))^2^2))topology`;
       `q1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)->bool`]
        COMPACT_IN_SUBSET_TOPSPACE);
      MP_TAC(ISPECL [`(general_linear_topology (adele_ring (k:A ring))
        (adele_topology
        k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)topology):(((((A->complex)->complex)#((A->bool)->
        (num->A->bool)#(num->A->bool)->bool))^2^2))topology`;
        `q2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)->bool`]
        COMPACT_IN_SUBSET_TOPSPACE)] THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))`] GPS_ADELE_FST_SND) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_mul (finite_adele_ring(ring_of_integers (k:A ring)))
    (finite_adele_map (ring_of_integers k,k) I d) z IN ring_carrier
    (finite_adele_ring(ring_of_integers k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_ADELE_MAP_IN_CARRIER THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN ASM SET_TAC[];
      MP_TAC(ISPEC `(ring_of_integers (k:A ring))`
        INTEGRAL_FINITE_ADELES_SUBRING) THEN
      REWRITE_TAC[subring_of] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `((ring_0(infinite_adele_ring (k:A ring))),ring_mul
    (finite_adele_ring(ring_of_integers k)) (finite_adele_map (ring_of_integers
    k,k) I d) z) IN ring_carrier (adele_ring k)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `g1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)`;
    `g2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)`;
    `v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))`]
    GPS_SLICE_PROJECTIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`;
    `g1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)`;
    `g2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)`;
                 `ring_add (adele_ring (k:A ring)) v
                   (((ring_0(infinite_adele_ring k)),ring_mul
                   (finite_adele_ring(ring_of_integers k)) (finite_adele_map
                   (ring_of_integers k,k) I d) z))`]
    GPS_SLICE_PROJECTIONS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
  REWRITE_TAC[GPS_ADELE_COMPONENTS] THEN
  ASM_SIMP_TAC[RING_ADD_RZERO] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  USE_THEN "fprod" (fun th -> ASM_SIMP_TAC[th]) THEN
  AP_TERM_TAC THEN
  USE_THEN "inv" MATCH_MP_TAC THEN ASM_SIMP_TAC[FUN_IN_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* The support of the Fourier transform of the slice on the lattice.         *)
(* ------------------------------------------------------------------------- *)

let GPS_SLICE_FOURIER_SUPPORT = prove
 (`!(k:A ring) mA f q1 q2.
     number_field k /\ haar_measure (ring_additive_group(adele_ring k))
       (adele_topology k) mA /\ is_factorizable_test_fn k f /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology
       k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)topology) q1 /\ compact_in (general_linear_topology
       (adele_ring k) (adele_topology
       k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)topology) q2
     ==> ?s0. s0 IN (ring_carrier(ring_of_integers k)) /\ ~(s0 = ring_0 k) /\
              !g1 g2 r b.
                g1 IN q1 /\ g2 IN q2 /\
                ring_unit (adele_ring k) r /\ SND r =
                  (ring_1(finite_adele_ring(ring_of_integers k))) /\ b IN
                  ring_carrier k /\
                ~(measure_integral mA (\v. standard_adelic_character k
                  (ring_neg (adele_ring k) (ring_mul (adele_ring k) v (ring_mul
                  (adele_ring k) r (adele_map k b)))) * f (group_mul
                  (general_linear_group(adele_ring k)) (group_mul
                  (general_linear_group(adele_ring k)) g1 (ring_mat2
                  (ring_1(adele_ring k)) v (ring_0(adele_ring k))
                  (ring_1(adele_ring k)))) g2)) = Cx(&0))
                ==> ring_mul k s0 b IN (ring_carrier(ring_of_integers k))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "haar") STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN(LABEL_TAC "ok") THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`(ring_of_integers (k:A ring))`; `k:A ring`; `I:A->A`]
    RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "fhom")] THEN
  SUBGOAL_THEN
   `measure_carrier
     (mA:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)))measure_space) = ring_carrier (adele_ring (k:A ring))`
  ASSUME_TAC THENL
   [USE_THEN "haar" MP_TAC THEN REWRITE_TAC[haar_measure; radon_measure] THEN
    ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` ADELIC_ADDITIVE_CHARACTER_STANDARD) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`;
    `f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)->complex`;
    `q1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)->bool`;
                 `q2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                   (num->A->bool)->bool))^2^2)->bool`]
                   GPS_SLICE_FINITE_INVARIANT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inv")))) THEN
  MP_TAC(ISPEC `k:A ring` GPS_CODIFFERENT_DENOMINATOR) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "den")))) THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k /\ (d:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "ok" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `ring_mul k c d:A` THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`(ring_of_integers (k:A ring))`; `c:A`; `d:A`] RING_MUL)
     THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ASM_SIMP_TAC[FIELD_MUL_EQ_0];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
    [`g1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)`;
    `g2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)`;
    `r:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))`; `b:A`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
    `(g1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)) IN (group_carrier(general_linear_group(adele_ring (k:A
    ring)))) /\
    (g2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)) IN (group_carrier(general_linear_group(adele_ring k)))`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`(general_linear_topology (adele_ring (k:A ring))
       (adele_topology
       k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)topology):(((((A->complex)->complex)#((A->bool)->
       (num->A->bool)#(num->A->bool)->bool))^2^2))topology`;
       `q1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)->bool`]
        COMPACT_IN_SUBSET_TOPSPACE);
      MP_TAC(ISPECL [`(general_linear_topology (adele_ring (k:A ring))
        (adele_topology
        k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)topology):(((((A->complex)->complex)#((A->bool)->
        (num->A->bool)#(num->A->bool)->bool))^2^2))topology`;
        `q2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)->bool`]
        COMPACT_IN_SUBSET_TOPSPACE)] THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN `adele_map k (b:A) IN ring_carrier (adele_ring (k:A ring))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC APSB_ADELE_MAP_CARRIER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_adele_map (ring_of_integers (k:A ring),k) I d IN ring_carrier
     (finite_adele_ring(ring_of_integers k)) /\ finite_adele_map
     (ring_of_integers k,k) I (b:A) IN ring_carrier
     (finite_adele_ring(ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FINITE_ADELE_MAP_IN_CARRIER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring (k:A ring)) r (adele_map k (b:A)) IN ring_carrier
     (adele_ring k) /\
    SND(ring_mul (adele_ring k) r (adele_map k (b:A))) = finite_adele_map
      (ring_of_integers k,k) I (b:A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL] THEN
    REWRITE_TAC[GPS_ADELE_COMPONENTS] THEN ASM_REWRITE_TAC[adele_map] THEN
    MATCH_MP_TAC RING_MUL_LID THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `w = ring_mul (adele_ring (k:A ring)) r (adele_map k (b:A))` THEN
  SUBGOAL_THEN
   `ring_mul k d (b:A) IN
    number_field_codifferent (subfield_generated k {},k) I`
  ASSUME_TAC THENL
   [ALL_TAC;
    SUBGOAL_THEN
     `ring_mul k (ring_mul k c d) b = ring_mul k c (ring_mul k d (b:A))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
      ASM_REWRITE_TAC[];
      USE_THEN "den" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_mul k d (b:A)`]
    GPS_STANDARD_CHARACTER_CODIFFERENT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  X_GEN_TAC `z:((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN DISCH_TAC
    THEN
  SUBGOAL_THEN `(z:((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
    ring_carrier (finite_adele_ring(ring_of_integers (k:A ring)))` ASSUME_TAC
    THENL
   [MP_TAC(ISPEC `(ring_of_integers (k:A ring))`
     INTEGRAL_FINITE_ADELES_SUBRING) THEN
    REWRITE_TAC[subring_of] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `((ring_0(infinite_adele_ring (k:A ring))),ring_mul
    (finite_adele_ring(ring_of_integers k)) (finite_adele_map (ring_of_integers
    k,k) I d) z) IN ring_carrier (adele_ring k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0; RING_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
     `mA:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)))measure_space`; `(standard_adelic_character (k:A ring))`;
    `\v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)).
      (f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)->complex)(group_mul (general_linear_group(adele_ring (k:A
      ring))) (group_mul (general_linear_group(adele_ring k)) g1 (ring_mat2
      (ring_1(adele_ring k)) v (ring_0(adele_ring k)) (ring_1(adele_ring k))))
      g2)`;
    `((ring_0(infinite_adele_ring (k:A ring))),ring_mul
      (finite_adele_ring(ring_of_integers k)) (finite_adele_map
      (ring_of_integers k,k) I d) z)`;
      `w:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))`]
   ADELIC_FOURIER_INTEGRAL_TRANSLATE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(el 0 (CONJUNCTS
      (ISPEC `k:A ring` ADELIC_SCHWARTZ_BRUHAT_RULES))) THEN
    MATCH_MP_TAC COMP_MUL_UNIPOTENT_GL2_MUL_MEM_PURE_TENSOR_SET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integral mA
     (\v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)). (standard_adelic_character (k:A ring))(ring_neg (adele_ring k)
       (ring_mul (adele_ring k) v w)) *
               (f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                 A->bool)->bool))^2^2)->complex)(group_mul
                 (general_linear_group(adele_ring k)) (group_mul
                 (general_linear_group(adele_ring k)) g1 (ring_mat2
                 (ring_1(adele_ring k)) (ring_add (adele_ring k) v
                 (((ring_0(infinite_adele_ring k)),ring_mul
                 (finite_adele_ring(ring_of_integers k)) (finite_adele_map
                 (ring_of_integers k,k) I d) z))) (ring_0(adele_ring k))
                 (ring_1(adele_ring k)))) g2)) =
    measure_integral mA (\v. standard_adelic_character k (ring_neg (adele_ring
      k) (ring_mul (adele_ring k) v w)) * f (group_mul
      (general_linear_group(adele_ring k)) (group_mul
      (general_linear_group(adele_ring k)) g1 (ring_mat2 (ring_1(adele_ring k))
      v (ring_0(adele_ring k)) (ring_1(adele_ring k)))) g2))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC APSB_INTEQ THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC
      `v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))` THEN DISCH_TAC THEN AP_TERM_TAC THEN
    USE_THEN "inv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring (k:A ring)) (((ring_0(infinite_adele_ring k)),ring_mul
     (finite_adele_ring(ring_of_integers k)) (finite_adele_map
     (ring_of_integers k,k) I d) z)) w =
    ((ring_0(infinite_adele_ring k)),ring_mul
      (finite_adele_ring(ring_of_integers k)) (finite_adele_map
      (ring_of_integers k,k) I (ring_mul k d (b:A))) z)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_mul (finite_adele_ring(ring_of_integers
     (k:A ring))) (finite_adele_map (ring_of_integers k,k) I d) z`;
     `w:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))`]
      GPS_ADELE_FINITE_PART_MUL) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN
    USE_THEN "fhom" (MP_TAC o SPECL [`d:A`; `b:A`] o
      MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`(finite_adele_ring(ring_of_integers (k:A ring)))`;
      `finite_adele_map (ring_of_integers (k:A ring),k) I d`;
      `z:((A->bool)->(num->A->bool)#(num->A->bool)->bool)`; `finite_adele_map
      (ring_of_integers (k:A ring),k) I (b:A)`]
     (prove
       (`!(r:B ring) a z c.
           a IN ring_carrier r /\ z IN ring_carrier r /\ c IN ring_carrier r
           ==> ring_mul r (ring_mul r a z) c =
               ring_mul r (ring_mul r a c) z`,
        REPEAT GEN_TAC THEN RING_TAC))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `ig = measure_integral mA (\v. standard_adelic_character (k:A
    ring) (ring_neg (adele_ring k) (ring_mul (adele_ring k) v w)) * f
    (group_mul (general_linear_group(adele_ring k)) (group_mul
    (general_linear_group(adele_ring k)) g1 (ring_mat2 (ring_1(adele_ring k)) v
    (ring_0(adele_ring k)) (ring_1(adele_ring k)))) g2))` THEN
  UNDISCH_TAC `~(ig = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Real lemmas and lemmas on the infinite places for the lattice sum.        *)
(* ------------------------------------------------------------------------- *)

(* A real function on a finite nonempty set attains its maximum.          *)
let FINITE_REAL_ARGMAX = prove
 (`!(s:P->bool) (f:P->real).
     FINITE s /\ ~(s = {}) ==> ?a. a IN s /\ !x. x IN s ==> f x <= f a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `IMAGE (f:P->real) s` SUP_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY] THEN
  REWRITE_TAC[IN_IMAGE; FORALL_IN_IMAGE] THEN MESON_TAC[]);;

(* From decay in the largest coordinate to a product of decays in all     *)
(* coordinates (rescaled by 0 < c0 <= 1).                                  *)
let GPS_PRODUCT_INV_LOWER = prove
 (`!(s:P->bool) (y:P->real) (u:P->real) c0 m x.
     FINITE s /\ &0 < c0 /\ c0 <= &1 /\ &0 <= x /\
     (!v. v IN s ==> &0 <= y v * u v /\ c0 * y v * u v <= x)
     ==> inv((&1 + x) pow (m * CARD s))
         <= inv(c0 pow (m * CARD s)) *
            product s (\v. inv((&1 + y v * u v) pow m))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `inv(c0 pow (m * CARD(s:P->bool))) *
    product s (\v:P. (c0 / (&1 + x)) pow m)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[PRODUCT_CONST; REAL_POW_POW; REAL_POW_DIV] THEN
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    SUBGOAL_THEN `~(c0 pow (m * CARD(s:P->bool)) = &0)` MP_TAC THENL
     [REWRITE_TAC[REAL_POW_EQ_0] THEN ASM_REAL_ARITH_TAC;
      CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_LE_INV_EQ] THEN MATCH_MP_TAC REAL_POW_LE THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC PRODUCT_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `v:P` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:P`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SPEC_TAC(`(y:P->real) v * (u:P->real) v`,`q:real`) THEN
  X_GEN_TAC `q:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= c0 / (&1 + x)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_POW_INV] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `inv(z:real) = &1 / z`] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH `&0 <= q ==> &0 < &1 + q`] THEN
  SUBGOAL_THEN
   `c0 / (&1 + x) * (&1 + q) = (c0 + c0 * q) / (&1 + x)`
  SUBST1_TAC THENL [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&0 <= x ==> &0 < &1 + x`] THEN
  ASM_REAL_ARITH_TAC);;

let GPS_INV_POW_SHIFT = prove
 (`!p x n.
     &1 <= p /\ &0 <= x /\ x <= p
     ==> inv(p pow n) <= &2 pow n * inv((&1 + x) pow n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `inv(p pow n) = &2 pow n * inv((&2 * p) pow n)`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_MUL; REAL_INV_MUL; REAL_MUL_ASSOC] THEN
    SIMP_TAC[REAL_MUL_RINV; REAL_POW_EQ_0; REAL_OF_NUM_EQ; ARITH_EQ;
             REAL_MUL_LID];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC]);;

(* The number of embeddings over an infinite place.                       *)
let GPS_CARD_PLACE_EMBEDDINGS = prove
 (`!(k:A ring) v.
     v IN infinite_places k
     ==> CARD {em | em IN complex_embeddings k /\ (\x. norm(em x)) = v} =
         (if v IN real_infinite_places k then 1 else 2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP INFINITE_PLACE_EMBEDDING) THEN
  MP_TAC(ISPECL [`k:A ring`; `infinite_place_embedding (k:A ring) v`]
    CARD_INFINITE_PLACE_EMBEDDINGS) THEN
  MP_TAC(ISPECL [`k:A ring`; `infinite_place_embedding (k:A ring) v`]
    IN_REAL_INFINITE_PLACES_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN ACCEPT_TAC);;

(* The archimedean components of r * b for an adele r and b in k.         *)
let GPS_ADELE_MAP_SCALE_COMPONENT = prove
 (`!(k:A ring) r b e.
     e IN complex_embeddings k
     ==> FST(ring_mul (adele_ring k) r (adele_map k b)) e = FST r e * e b`,
  REWRITE_TAC[GPS_ADELE_COMPONENTS; adele_map; INFINITE_ADELE_RING;
              infinite_adele_map] THEN
  SIMP_TAC[RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* The lattice sum of the Fourier transforms of the slice.                   *)
(* ------------------------------------------------------------------------- *)

let GPS_SLICE_LATTICE_SUM = prove
 (`!(k:A ring) mA f q1 q2 c n.
     number_field k /\ haar_measure (ring_additive_group(adele_ring k))
       (adele_topology k) mA /\ is_factorizable_test_fn k f /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology
       k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)topology) q1 /\ compact_in (general_linear_topology
       (adele_ring k) (adele_topology
       k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)topology) q2 /\ &0 < c
     ==> ?bd. &0 <= bd /\
             !g1 g2 r t.
               g1 IN q1 /\ g2 IN q2 /\
               ring_unit (adele_ring k) r /\ SND r =
                 (ring_1(finite_adele_ring(ring_of_integers k))) /\
               (!e. e IN (complex_embeddings k) ==> real(FST r e) /\ c <=
                 Re(FST r e)) /\
               FINITE t /\
               (!b. b IN t ==> b IN ring_carrier k /\ ~(b = ring_0 k))
               ==> sum t (\b. norm(measure_integral mA (\v.
                 standard_adelic_character k (ring_neg (adele_ring k) (ring_mul
                 (adele_ring k) v (ring_mul (adele_ring k) r (adele_map k b))))
                 * f (group_mul (general_linear_group(adele_ring k)) (group_mul
                 (general_linear_group(adele_ring k)) g1 (ring_mat2
                 (ring_1(adele_ring k)) v (ring_0(adele_ring k))
                 (ring_1(adele_ring k)))) g2))))
                   <= bd * inv((&1 + idele_norm k r) pow n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "haar") STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`;
    `mA:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool)))measure_space`;
    `f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)->complex`;
                 `q1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                   (num->A->bool)->bool))^2^2)->bool`;
                   `q2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                   (num->A->bool)->bool))^2^2)->bool`]
    GPS_SLICE_FOURIER_SUPPORT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:A`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "supp")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `s0:A`; `n:num`]
    EXISTS_SUM_PROD_INV_ONE_ADD_MUL_POW_LE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `mexp:num` (X_CHOOSE_THEN `clat:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lat")))) THEN
  MP_TAC(ISPECL [`k:A ring`;
    `mA:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool)))measure_space`;
    `f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)->complex`;
                 `q1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                   (num->A->bool)->bool))^2^2)->bool`;
                   `q2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                   (num->A->bool)->bool))^2^2)->bool`; `mexp * CARD
                   (infinite_places (k:A ring))`]
    GPS_SLICE_FOURIER_DECAY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bk:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dec"))) THEN
  ABBREV_TAC `c0 = min c (&1)` THEN
  SUBGOAL_THEN `&0 < c0 /\ c0 <= &1 /\ c0 <= c` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c0" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `np = CARD (infinite_places (k:A ring))` THEN
  EXISTS_TAC `(bk * inv(c0 pow (mexp * np))) * (clat * &2 pow n)` THEN
  CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; REAL_LT_IMP_LE; REAL_POS];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
    [`g1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)`;
    `g2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)`;
    `r:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))`; `t:A->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "rre")
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tnz"))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN `FINITE (infinite_places (k:A ring)) /\ ~((infinite_places k) =
    {})` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_INFINITE_PLACES] THEN
    REWRITE_TAC[infinite_places; IMAGE_EQ_EMPTY] THEN
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_NONEMPTY];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` INFINITE_PLACE_EMBEDDING) THEN
  DISCH_THEN(LABEL_TAC "pl") THEN
  SUBGOAL_THEN `!v (b:A). v IN (infinite_places (k:A ring)) ==>
    norm(infinite_place_embedding k v b) = v b`
  (LABEL_TAC "vn") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "pl" (MP_TAC o SPEC `v:A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o C AP_THM `b:A` o CONJUNCT2) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN (infinite_places (k:A ring))
        ==> c <= Re(FST
          (r:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool)) (infinite_place_embedding k v)) /\ norm(FST
          (r:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))) (infinite_place_embedding k v)) = Re(FST
          (r:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool)) (infinite_place_embedding k v))`
  (LABEL_TAC "rho") THENL
   [X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    USE_THEN "pl" (MP_TAC o SPEC `v:A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    USE_THEN "rre" (MP_TAC o SPEC `infinite_place_embedding (k:A ring)
      (v:A->real)`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[REAL_NORM] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. b IN ring_carrier k /\ ~(b = ring_0 k)
        ==> norm(measure_integral mA (\v. standard_adelic_character (k:A ring)
          (ring_neg (adele_ring k) (ring_mul (adele_ring k) v (ring_mul
          (adele_ring k) r (adele_map k b)))) * f (group_mul
          (general_linear_group(adele_ring k)) (group_mul
          (general_linear_group(adele_ring k)) g1 (ring_mat2 (ring_1(adele_ring
          k)) v (ring_0(adele_ring k)) (ring_1(adele_ring k)))) g2)))
            <= (bk * inv(c0 pow (mexp * np))) *
               product (infinite_places k) (\w. inv((&1 + Re(FST
                 (r:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                 A->bool)->bool)) (infinite_place_embedding k w)) / c0 * w b)
                 pow mexp))`
  (LABEL_TAC "term") THENL
   [X_GEN_TAC `b:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`(infinite_places (k:A ring))`; `\v:A->real. Re(FST
      (r:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)) (infinite_place_embedding (k:A ring) v)) * v (b:A)`]
      FINITE_REAL_ARGMAX) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v0:A->real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "vmax"))) THEN
    USE_THEN "pl" (MP_TAC o SPEC `v0:A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    USE_THEN "rho" (MP_TAC o SPEC `v0:A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    USE_THEN "vn" (MP_TAC o SPECL [`v0:A->real`; `b:A`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    USE_THEN "dec" (MP_TAC o SPECL
     [`g1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)`;
       `g2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)`; `ring_mul (adele_ring (k:A ring)) r (adele_map k
       (b:A))`;
      `infinite_place_embedding (k:A ring) (v0:A->real)`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; APSB_ADELE_MAP_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[GPS_ADELE_MAP_SCALE_COMPONENT] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `xm = Re(FST
      (r:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)) (infinite_place_embedding (k:A ring) v0)) * (v0:A->real) (b:A)`
      THEN
    SUBGOAL_THEN `&0 <= xm` ASSUME_TAC THENL
     [EXPAND_TAC "xm" THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check
         (fun th -> is_eq(concl th) &&
                    can (find_term (fun t -> is_const t &&
                      fst(dest_const t) = "vector_norm")) (lhs(concl th)) &&
                    is_comb(rhs(concl th)) && is_var(rator(rhs(concl th))))) THEN
        REWRITE_TAC[NORM_POS_LE]];
      ALL_TAC] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `bk * inv((&1 + xm) pow (mexp * np))` THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM real_div] THEN
      SUBGOAL_THEN `&0 < (&1 + xm) pow (mexp * np)` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`(infinite_places (k:A ring))`; `\w:A->real. Re(FST
       (r:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)) (infinite_place_embedding (k:A ring) w)) / c0`; `\w:A->real. w
       (b:A)`;
      `c0:real`; `mexp:num`; `xm:real`] GPS_PRODUCT_INV_LOWER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    USE_THEN "rho" (MP_TAC o SPEC `v:A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    USE_THEN "vn" (MP_TAC o SPECL [`v:A->real`; `b:A`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN `&0 <= (v:A->real) (b:A)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[NORM_POS_LE];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      SUBGOAL_THEN
       `c0 * Re(FST
         (r:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool)) (infinite_place_embedding (k:A ring) v)) / c0 *
         (v:A->real) (b:A) = Re(FST
         (r:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool)) (infinite_place_embedding k v)) * v b`
      SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < c0` THEN CONV_TAC REAL_FIELD;
        USE_THEN "vmax" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {b:A | b IN t /\
                  ~(measure_integral mA (\v. standard_adelic_character (k:A
                    ring) (ring_neg (adele_ring k) (ring_mul (adele_ring k) v
                    (ring_mul (adele_ring k) r (adele_map k b)))) * f
                    (group_mul (general_linear_group(adele_ring k)) (group_mul
                    (general_linear_group(adele_ring k)) g1 (ring_mat2
                    (ring_1(adele_ring k)) v (ring_0(adele_ring k))
                    (ring_1(adele_ring k)))) g2)) = Cx(&0))} /\
    {b:A | b IN t /\
           ~(measure_integral mA (\v. standard_adelic_character k (ring_neg
             (adele_ring k) (ring_mul (adele_ring k) v (ring_mul (adele_ring k)
             r (adele_map k b)))) * f (group_mul
             (general_linear_group(adele_ring k)) (group_mul
             (general_linear_group(adele_ring k)) g1 (ring_mat2
             (ring_1(adele_ring k)) v (ring_0(adele_ring k)) (ring_1(adele_ring
             k)))) g2)) = Cx(&0))} SUBSET t`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_RESTRICT THEN FIRST_ASSUM ACCEPT_TAC; SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum t (\b:A. norm(measure_integral mA (\v. standard_adelic_character (k:A
     ring) (ring_neg (adele_ring k) (ring_mul (adele_ring k) v (ring_mul
     (adele_ring k) r (adele_map k b)))) * f (group_mul
     (general_linear_group(adele_ring k)) (group_mul
     (general_linear_group(adele_ring k)) g1 (ring_mat2 (ring_1(adele_ring k))
     v (ring_0(adele_ring k)) (ring_1(adele_ring k)))) g2)))) =
    sum {b:A | b IN t /\
               ~(measure_integral mA (\v. standard_adelic_character k (ring_neg
                 (adele_ring k) (ring_mul (adele_ring k) v (ring_mul
                 (adele_ring k) r (adele_map k b)))) * f (group_mul
                 (general_linear_group(adele_ring k)) (group_mul
                 (general_linear_group(adele_ring k)) g1 (ring_mat2
                 (ring_1(adele_ring k)) v (ring_0(adele_ring k))
                 (ring_1(adele_ring k)))) g2)) = Cx(&0))}
        (\b. norm(measure_integral mA (\v. standard_adelic_character k
          (ring_neg (adele_ring k) (ring_mul (adele_ring k) v (ring_mul
          (adele_ring k) r (adele_map k b)))) * f (group_mul
          (general_linear_group(adele_ring k)) (group_mul
          (general_linear_group(adele_ring k)) g1 (ring_mat2 (ring_1(adele_ring
          k)) v (ring_0(adele_ring k)) (ring_1(adele_ring k)))) g2))))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_SUPERSET THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `b:A` THEN REWRITE_TAC[IN_ELIM_THM; COMPLEX_NORM_ZERO] THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b:A. b IN {b:A | b IN t /\
                      ~(measure_integral mA (\v. standard_adelic_character (k:A
                        ring) (ring_neg (adele_ring k) (ring_mul (adele_ring k)
                        v (ring_mul (adele_ring k) r (adele_map k b)))) * f
                        (group_mul (general_linear_group(adele_ring k))
                        (group_mul (general_linear_group(adele_ring k)) g1
                        (ring_mat2 (ring_1(adele_ring k)) v (ring_0(adele_ring
                        k)) (ring_1(adele_ring k)))) g2)) = Cx(&0))}
          ==> b IN ring_carrier k /\ ~(b = ring_0 k) /\
              ring_mul k s0 b IN (ring_carrier(ring_of_integers k))`
  (LABEL_TAC "tyf") THENL
   [X_GEN_TAC `b:A` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "tnz" (MP_TAC o SPEC `b:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "supp" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC
      [`g1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2)`;
      `g2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2)`;
      `r:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `ty = {b:A | b IN t /\
                ~(measure_integral mA (\v. standard_adelic_character (k:A ring)
                  (ring_neg (adele_ring k) (ring_mul (adele_ring k) v (ring_mul
                  (adele_ring k) r (adele_map k b)))) * f (group_mul
                  (general_linear_group(adele_ring k)) (group_mul
                  (general_linear_group(adele_ring k)) g1 (ring_mat2
                  (ring_1(adele_ring k)) v (ring_0(adele_ring k))
                  (ring_1(adele_ring k)))) g2)) = Cx(&0))}` THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum (ty:A->bool)
        (\b. (bk * inv(c0 pow (mexp * np))) *
             product (infinite_places (k:A ring)) (\w. inv((&1 + Re(FST
               (r:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
               bool)->bool)) (infinite_place_embedding k w)) / c0 * w b) pow
               mexp)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `b:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "term" MATCH_MP_TAC THEN
    USE_THEN "tyf" (MP_TAC o SPEC `b:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_LMUL; GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_LE_INV_EQ] THEN MATCH_MP_TAC REAL_POW_LE THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!v. v IN (infinite_places (k:A ring)) ==> &0 < Re(FST
    (r:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool)) (infinite_place_embedding k v)) /\ &1 <= Re(FST
    (r:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool)) (infinite_place_embedding k v)) / c0`
  (LABEL_TAC "rpos") THENL
   [X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    USE_THEN "rho" (MP_TAC o SPEC `v:A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_MUL_LID] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `py = product (infinite_places (k:A ring)) (\w. (Re(FST
    (r:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool)) (infinite_place_embedding k w)) / c0) pow CARD {em | em IN
    complex_embeddings k /\ (\x. norm(em x)) = w})` THEN
  SUBGOAL_THEN `&1 <= py` ASSUME_TAC THENL
   [EXPAND_TAC "py" THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `product (infinite_places (k:A ring)) (\w:A->real. &1)` THEN
      CONJ_TAC THENL
     [REWRITE_TAC[PRODUCT_ONE; REAL_LE_REFL];
      MATCH_MP_TAC PRODUCT_LE THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_POW_LE_1 THEN
      USE_THEN "rpos" (MP_TAC o SPEC `v:A->real`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= idele_norm k
    (r:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))) /\ idele_norm k r <= py`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC IDELE_NORM_POS THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
      `r:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))`] IDELE_NORM_FINITE_ONE_PLACES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    EXPAND_TAC "py" THEN MATCH_MP_TAC PRODUCT_LE THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->real`] GPS_CARD_PLACE_EMBEDDINGS) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "rho" (MP_TAC o SPEC `v:A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    USE_THEN "rpos" (MP_TAC o SPEC `v:A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE2 THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  USE_THEN "lat" (MP_TAC o SPEC `\w:A->real. Re(FST
    (r:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool)) (infinite_place_embedding (k:A ring) w)) / c0`) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
      USE_THEN "rpos" (MP_TAC o SPEC `v:A->real`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `ty:A->bool`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "tyf" ACCEPT_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `clat * inv(py pow n)` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC GPS_INV_POW_SHIFT THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Unipotent and Borel matrices; the conjugation identity of the slice; the  *)
(* quotient of two real ideles.                                              *)
(* ------------------------------------------------------------------------- *)

let GPS_UNIPOTENT_MUL = prove
 (`!(r:B ring) x y.
     x IN ring_carrier r /\ y IN ring_carrier r
     ==> ring_matrix_mul r
          (ring_mat2 (ring_1 r) x (ring_0 r) (ring_1 r))
          (ring_mat2 (ring_1 r) y (ring_0 r) (ring_1 r)) =
         ring_mat2 (ring_1 r) (ring_add r x y) (ring_0 r) (ring_1 r)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1] THEN
  MATCH_MP_TAC(MESON[]
   `a = a' /\ b = b' /\ c = c' /\ d = d'
    ==> ring_mat2 (a:B) b c d = ring_mat2 a' b' c' d'`) THEN
  REPEAT CONJ_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN RING_TAC);;

let GPS_BOREL_UNIPOTENT_COMMUTE = prove
 (`!(r:B ring) s a1 a2 i1 v.
     s IN ring_carrier r /\ a1 IN ring_carrier r /\ a2 IN ring_carrier r /\
     i1 IN ring_carrier r /\ v IN ring_carrier r /\
     ring_mul r a1 i1 = ring_1 r
     ==> ring_matrix_mul r
          (ring_mat2 (ring_1 r) v (ring_0 r) (ring_1 r))
          (ring_matrix_mul r
            (ring_mat2 (ring_1 r) s (ring_0 r) (ring_1 r))
            (ring_mat2 a1 (ring_0 r) (ring_0 r) a2)) =
         ring_matrix_mul r
          (ring_matrix_mul r
            (ring_mat2 (ring_1 r) s (ring_0 r) (ring_1 r))
            (ring_mat2 a1 (ring_0 r) (ring_0 r) a2))
          (ring_mat2 (ring_1 r) (ring_mul r (ring_mul r a2 i1) v)
                     (ring_0 r) (ring_1 r))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL; RING_ADD] THEN
  MATCH_MP_TAC(MESON[]
   `a = a' /\ b = b' /\ c = c' /\ d = d'
    ==> ring_mat2 (a:B) b c d = ring_mat2 a' b' c' d'`) THEN
  REPEAT CONJ_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN RING_TAC);;

let GPS_GROUP_CONJ_LEMMA = prove
 (`!(gr:Q group) b kq nv nt1 y.
     b IN group_carrier gr /\ kq IN group_carrier gr /\
     nv IN group_carrier gr /\ nt1 IN group_carrier gr /\
     y IN group_carrier gr
     ==> group_mul gr
          (group_mul gr (group_inv gr (group_mul gr b kq))
                        (group_mul gr nv nt1)) y =
         group_mul gr
          (group_mul gr (group_inv gr kq)
             (group_mul gr (group_inv gr b) (group_mul gr nv b)))
          (group_mul gr kq
             (group_mul gr
               (group_mul gr (group_inv gr (group_mul gr b kq)) nt1) y))`,
  REPEAT GEN_TAC THEN GROUP_TAC);;

(* The slice at x = n(s) diag(a1,a2) kap is a dilated translate of a      *)
(* slice at kap.                                                           *)
let GPS_SLICE_CONJUGATION = prove
 (`!(k:A ring) s a1 a2
   (kap:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
   bool))^2^2))
   (y:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
   bool))^2^2)) t t1.
     s IN ring_carrier (adele_ring k) /\ ring_unit (adele_ring k) a1 /\
       ring_unit (adele_ring k) a2 /\
     kap IN (group_carrier(general_linear_group(adele_ring k))) /\ y IN
       (group_carrier(general_linear_group(adele_ring k))) /\
     t IN ring_carrier (adele_ring k) /\ t1 IN ring_carrier (adele_ring k)
     ==> group_mul (general_linear_group(adele_ring k)) (group_mul
       (general_linear_group(adele_ring k)) (group_inv
       (general_linear_group(adele_ring k)) (group_mul
       (general_linear_group(adele_ring k)) (group_mul
       (general_linear_group(adele_ring k)) (ring_mat2 (ring_1(adele_ring k)) s
       (ring_0(adele_ring k)) (ring_1(adele_ring k))) (ring_mat2 a1
       (ring_0(adele_ring k)) (ring_0(adele_ring k)) a2)) kap)) (ring_mat2
       (ring_1(adele_ring k)) t (ring_0(adele_ring k)) (ring_1(adele_ring k))))
       y =
         group_mul (general_linear_group(adele_ring k)) (group_mul
           (general_linear_group(adele_ring k)) (group_inv
           (general_linear_group(adele_ring k)) kap) (ring_mat2
           (ring_1(adele_ring k)) (ring_mul (adele_ring k) (ring_mul
           (adele_ring k) a2 (ring_inv (adele_ring k) a1)) (ring_sub
           (adele_ring k) t t1)) (ring_0(adele_ring k)) (ring_1(adele_ring
           k)))) (group_mul (general_linear_group(adele_ring k)) kap (group_mul
           (general_linear_group(adele_ring k)) (group_mul
           (general_linear_group(adele_ring k)) (group_inv
           (general_linear_group(adele_ring k)) (group_mul
           (general_linear_group(adele_ring k)) (group_mul
           (general_linear_group(adele_ring k)) (ring_mat2 (ring_1(adele_ring
           k)) s (ring_0(adele_ring k)) (ring_1(adele_ring k))) (ring_mat2 a1
           (ring_0(adele_ring k)) (ring_0(adele_ring k)) a2)) kap)) (ring_mat2
           (ring_1(adele_ring k)) t1 (ring_0(adele_ring k)) (ring_1(adele_ring
           k)))) y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `a1 IN ring_carrier (adele_ring (k:A ring)) /\ a2 IN ring_carrier
     (adele_ring k) /\
    ring_inv (adele_ring k) a1 IN ring_carrier (adele_ring k) /\
    ring_mul (adele_ring k) a1 (ring_inv (adele_ring k) a1) = ring_1
      (adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV; RING_MUL_RINV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (adele_ring (k:A ring)) t t1 IN ring_carrier (adele_ring k) /\
    ring_mul (adele_ring k) (ring_mul (adele_ring k) a2 (ring_inv (adele_ring
      k) a1)) (ring_sub (adele_ring k) t t1) IN ring_carrier (adele_ring k)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_mat2 (ring_1(adele_ring (k:A ring))) s (ring_0(adele_ring k))
     (ring_1(adele_ring
     k)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)) IN (group_carrier(general_linear_group(adele_ring k))) /\
     (ring_mat2 a1 (ring_0(adele_ring k)) (ring_0(adele_ring k))
     a2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)) IN (group_carrier(general_linear_group(adele_ring k))) /\
    (ring_mat2 (ring_1(adele_ring k)) t1 (ring_0(adele_ring k))
      (ring_1(adele_ring
      k)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2)) IN (group_carrier(general_linear_group(adele_ring
      k))) /\ (ring_mat2 (ring_1(adele_ring k)) (ring_sub (adele_ring k) t t1)
      (ring_0(adele_ring k)) (ring_1(adele_ring
      k)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2)) IN (group_carrier(general_linear_group(adele_ring
      k))) /\
    (ring_mat2 (ring_1(adele_ring k)) (ring_mul (adele_ring k) (ring_mul
      (adele_ring k) a2 (ring_inv (adele_ring k) a1)) (ring_sub (adele_ring k)
      t t1)) (ring_0(adele_ring k)) (ring_1(adele_ring
      k)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2)) IN (group_carrier(general_linear_group(adele_ring
      k)))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(group_mul (general_linear_group(adele_ring (k:A ring)))
    (ring_mat2 (ring_1(adele_ring k)) s (ring_0(adele_ring k))
    (ring_1(adele_ring k))) (ring_mat2 a1 (ring_0(adele_ring k))
    (ring_0(adele_ring k))
    a2):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)) IN (group_carrier(general_linear_group(adele_ring k)))`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_mat2 (ring_1(adele_ring (k:A ring))) t (ring_0(adele_ring k))
     (ring_1(adele_ring
     k)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)) = group_mul (general_linear_group(adele_ring k)) (ring_mat2
     (ring_1(adele_ring k)) (ring_sub (adele_ring k) t t1) (ring_0(adele_ring
     k)) (ring_1(adele_ring k))) (ring_mat2 (ring_1(adele_ring k)) t1
     (ring_0(adele_ring k)) (ring_1(adele_ring k)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
    ASM_SIMP_TAC[GPS_UNIPOTENT_MUL] THEN
    AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`(adele_ring (k:A ring))`;
      `t:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))`;
      `t1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))`]
     (prove
       (`!(r:B ring) x y.
           x IN ring_carrier r /\ y IN ring_carrier r
           ==> ring_add r (ring_sub r x y) y = x`,
        REPEAT GEN_TAC THEN RING_TAC))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(general_linear_group(adele_ring (k:A
     ring)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2)group)`; `group_mul (general_linear_group(adele_ring
     (k:A ring))) (ring_mat2 (ring_1(adele_ring k)) s (ring_0(adele_ring k))
     (ring_1(adele_ring k))) (ring_mat2 a1 (ring_0(adele_ring k))
     (ring_0(adele_ring k))
     a2):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)`;
     `kap:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2)`;
    `ring_mat2 (ring_1(adele_ring (k:A ring))) (ring_sub (adele_ring k) t t1)
      (ring_0(adele_ring k)) (ring_1(adele_ring
      k)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2)`; `ring_mat2 (ring_1(adele_ring (k:A ring))) t1
      (ring_0(adele_ring k)) (ring_1(adele_ring
      k)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2)`;
      `y:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)`]
   GPS_GROUP_CONJ_LEMMA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`(adele_ring (k:A ring))`;
     `s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))`;
     `a1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))`;
     `a2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))`; `ring_inv (adele_ring (k:A ring)) a1`; `ring_sub (adele_ring (k:A
     ring)) t t1`]
   GPS_BOREL_UNIPOTENT_COMMUTE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID]);;

let GPS_COMPLEX_REAL_QUOTIENT = prove
 (`!z p q. real p /\ real q /\ &0 < Re q /\ p = z * q
           ==> real z /\ Re z = Re p / Re q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REAL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `z = Cx(Re p / Re q)` SUBST1_TAC THENL
   [ALL_TAC; REWRITE_TAC[RE_CX]] THEN
  REWRITE_TAC[CX_DIV] THEN
  SUBGOAL_THEN `~(q = Cx(&0))` MP_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `&0 < Re(Cx(&0))` THEN REWRITE_TAC[RE_CX; REAL_LT_REFL];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`(p:complex) = z * q`; `Cx(Re q) = q`; `Cx(Re p) = p`] THEN
  CONV_TAC COMPLEX_FIELD);;

(* The quotient of two ideles with finite part 1 and real positive        *)
(* archimedean components.                                                 *)
let GPS_REAL_IDELE_RATIO = prove
 (`!(k:A ring) a1 a2.
     number_field k /\ ring_unit (adele_ring k) a1 /\ ring_unit (adele_ring k)
       a2 /\
     SND a1 = (ring_1(finite_adele_ring(ring_of_integers k))) /\ SND a2 =
       (ring_1(finite_adele_ring(ring_of_integers k))) /\
     (!e. e IN (complex_embeddings k)
          ==> real(FST a1 e) /\ &0 < Re(FST a1 e) /\
              real(FST a2 e) /\ &0 < Re(FST a2 e))
     ==> ring_unit (adele_ring k) (ring_mul (adele_ring k) a1 (ring_inv
       (adele_ring k) a2)) /\
         SND(ring_mul (adele_ring k) a1 (ring_inv (adele_ring k) a2)) =
           (ring_1(finite_adele_ring(ring_of_integers k))) /\
         (!e. e IN (complex_embeddings k)
              ==> real(FST(ring_mul (adele_ring k) a1 (ring_inv (adele_ring k)
                a2)) e) /\
                  Re(FST(ring_mul (adele_ring k) a1 (ring_inv (adele_ring k)
                    a2)) e) =
                  Re(FST a1 e) / Re(FST a2 e)) /\
         ring_inv (adele_ring k) (ring_mul (adele_ring k) a2 (ring_inv
           (adele_ring k) a1)) = ring_mul (adele_ring k) a1 (ring_inv
           (adele_ring k) a2) /\
         idele_norm k (ring_mul (adele_ring k) a1 (ring_inv (adele_ring k) a2))
           =
         idele_norm k a1 / idele_norm k a2 /\
         inv(idele_norm k (ring_mul (adele_ring k) a2 (ring_inv (adele_ring k)
           a1))) =
         idele_norm k a1 / idele_norm k a2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "re")))))) THEN
  SUBGOAL_THEN
   `a1 IN ring_carrier (adele_ring (k:A ring)) /\ a2 IN ring_carrier
     (adele_ring k) /\
    ring_unit (adele_ring k) (ring_inv (adele_ring k) a1) /\ ring_unit
      (adele_ring k) (ring_inv (adele_ring k) a2) /\
    ring_inv (adele_ring k) a1 IN ring_carrier (adele_ring k) /\ ring_inv
      (adele_ring k) a2 IN ring_carrier (adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV; RING_UNIT_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (k:A ring)) (ring_mul (adele_ring k) a1 (ring_inv
     (adele_ring k) a2)) /\
    ring_unit (adele_ring k) (ring_mul (adele_ring k) a2 (ring_inv (adele_ring
      k) a1))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring (k:A ring)) (ring_mul (adele_ring k) a1 (ring_inv
     (adele_ring k) a2)) a2 = a1 /\
    ring_mul (adele_ring k) (ring_mul (adele_ring k) a2 (ring_inv (adele_ring
      k) a1)) a1 = a2`
  (CONJUNCTS_THEN2 (LABEL_TAC "e1") (LABEL_TAC "e2")) THENL
   [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL_LINV; RING_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `a1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))`] IDELE_NORM_POS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "p1")] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `a2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))`] IDELE_NORM_POS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "p2")] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_mul (adele_ring (k:A ring)) a1 (ring_inv
    (adele_ring k) a2)`;
    `a2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))`]
    IDELE_NORM_MUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "e1" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "m1" o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_mul (adele_ring (k:A ring)) a2 (ring_inv
    (adele_ring k) a1)`;
    `a1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))`]
    IDELE_NORM_MUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "e2" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "m2" o SYM) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_mul (adele_ring (k:A ring)) a1 (ring_inv
     (adele_ring k) a2)`] GPS_ADELE_FST_SND) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(el 3 (CONJUNCTS(ISPECL
     [`k:A ring`; `ring_mul (adele_ring (k:A ring)) a1 (ring_inv (adele_ring k)
       a2)`;
       `a2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))`]
     GPS_ADELE_COMPONENTS))) THEN
    ASM_SIMP_TAC[RING_MUL_RID] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    USE_THEN "re" (MP_TAC o SPEC `e:A->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MATCH_MP_TAC GPS_COMPLEX_REAL_QUOTIENT THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(el 2 (CONJUNCTS(ISPECL
     [`k:A ring`; `ring_mul (adele_ring (k:A ring)) a1 (ring_inv (adele_ring k)
       a2)`;
       `a2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))`]
     GPS_ADELE_COMPONENTS))) THEN
    DISCH_THEN(MP_TAC o C AP_THM `e:A->complex`) THEN
    ASM_REWRITE_TAC[INFINITE_ADELE_RING; RESTRICTION];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_INV_MUL_INV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "m1" MP_TAC THEN USE_THEN "p2" MP_TAC THEN
    CONV_TAC REAL_FIELD;
    USE_THEN "m2" MP_TAC THEN USE_THEN "p1" MP_TAC THEN
    USE_THEN "p2" MP_TAC THEN CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Compact sets in a topological group; the Fourier transform of a dilated   *)
(* translate.                                                                *)
(* ------------------------------------------------------------------------- *)

let GPS_COMPACT_GROUP_MUL = prove
 (`!(gr:Q group) top s1 s2.
     topological_group gr top /\ compact_in top s1 /\ compact_in top s2
     ==> ?q. compact_in top q /\
             !a b. a IN s1 /\ b IN s2 ==> group_mul gr a b IN q`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `IMAGE (\p:Q#Q. group_mul gr (FST p) (SND p)) (s1 CROSS s2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `prod_topology (top:Q topology) top` THEN
    ASM_REWRITE_TAC[COMPACT_IN_CROSS] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND];
    REPEAT STRIP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `(a:Q,b:Q)` THEN ASM_REWRITE_TAC[IN_CROSS]]);;

let GPS_COMPACT_GROUP_INV = prove
 (`!(gr:Q group) top s.
     topological_group gr top /\ compact_in top s
     ==> ?q. compact_in top q /\ !a. a IN s ==> group_inv gr a IN q`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `IMAGE (\a:Q. group_inv gr a) s` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:Q topology` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_ID];
    REPEAT STRIP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `a:Q` THEN ASM_REWRITE_TAC[]]);;

(* The Fourier transform of v |-> ph(r1 * (v - t1)) at w, in norm.        *)
let GPS_FOURIER_AFFINE = prove
 (`!(k:A ring) mA ph r1 t1 w.
     number_field k /\ haar_measure (ring_additive_group(adele_ring k))
       (adele_topology k) mA /\ ph IN adelic_schwartz_bruhat k /\
     ring_unit (adele_ring k) r1 /\ t1 IN ring_carrier (adele_ring k) /\ w IN
       ring_carrier (adele_ring k)
     ==> norm(measure_integral mA
               (\v. (standard_adelic_character k)(ring_neg (adele_ring k)
                 (ring_mul (adele_ring k) v w)) *
                    ph(ring_mul (adele_ring k) r1 (ring_sub (adele_ring k) v
                      t1)))) =
         inv(idele_norm k r1) *
         norm(measure_integral mA
               (\v. (standard_adelic_character k)(ring_neg (adele_ring k)
                 (ring_mul (adele_ring k) v (ring_mul (adele_ring k) (ring_inv
                 (adele_ring k) r1) w))) * ph v))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "haar") STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `measure_carrier
     (mA:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)))measure_space) = ring_carrier (adele_ring (k:A ring))`
  ASSUME_TAC THENL
   [USE_THEN "haar" MP_TAC THEN REWRITE_TAC[haar_measure; radon_measure] THEN
    ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` ADELIC_ADDITIVE_CHARACTER_STANDARD) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN
   `ring_neg (adele_ring (k:A ring)) (ring_mul (adele_ring k) r1 t1) IN
     ring_carrier (adele_ring k) /\
    ring_mul (adele_ring k) (ring_inv (adele_ring k) r1) w IN ring_carrier
      (adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_NEG; RING_MUL; RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integral mA
     (\v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)). (standard_adelic_character (k:A ring))(ring_neg (adele_ring k)
       (ring_mul (adele_ring k) v w)) *
               (ph:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                 A->bool)->bool))->complex)(ring_mul (adele_ring k) r1
                 (ring_sub (adele_ring k) v t1))) =
    measure_integral mA
     (\v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)). (standard_adelic_character k)(ring_neg (adele_ring k) (ring_mul
       (adele_ring k) v w)) *
               (\u. ph(ring_add (adele_ring k) u (ring_neg (adele_ring k)
                 (ring_mul (adele_ring k) r1 t1)))) (ring_mul (adele_ring k) r1
                 v))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC APSB_INTEQ THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC
      `v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))` THEN DISCH_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`(adele_ring (k:A ring))`;
      `r1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))`;
      `v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))`;
      `t1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))`]
     (prove
       (`!(r:B ring) a x y.
           a IN ring_carrier r /\ x IN ring_carrier r /\ y IN ring_carrier r
           ==> ring_mul r a (ring_sub r x y) =
               ring_add r (ring_mul r a x) (ring_neg r (ring_mul r a y))`,
        REPEAT GEN_TAC THEN RING_TAC))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
     `mA:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)))measure_space`; `(standard_adelic_character (k:A ring))`;
    `\u:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)).
      (ph:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))->complex)(ring_add (adele_ring (k:A ring)) u (ring_neg (adele_ring
      k) (ring_mul (adele_ring k) r1 t1)))`;
    `r1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))`;
      `w:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))`] ADELIC_FOURIER_INTEGRAL_COMP_MUL_LEFT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `r1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))`] HAAR_MODULUS_ADELE_MUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
     `mA:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)))measure_space`; `(standard_adelic_character (k:A ring))`;
     `ph:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))->complex`;
    `ring_neg (adele_ring (k:A ring)) (ring_mul (adele_ring k) r1 t1)`;
      `ring_mul (adele_ring (k:A ring)) (ring_inv (adele_ring k) r1) w`]
   ADELIC_FOURIER_INTEGRAL_TRANSLATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_INV] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `r1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))`] IDELE_NORM_POS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `(standard_adelic_character (k:A ring))`;
    `ring_mul (adele_ring (k:A ring)) (ring_neg (adele_ring k) (ring_mul
      (adele_ring k) r1 t1)) (ring_mul (adele_ring k) (ring_inv (adele_ring k)
      r1) w)`]
   ADELIC_ADDITIVE_CHARACTER_NORM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[REAL_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The transform of the slice at x = n(s) diag(a1,a2) kq.                    *)
(* ------------------------------------------------------------------------- *)

(* membership of a word in elements of a group that are assumptions      *)
let GPS_GROUP_MEMBER_TAC =
  REPEAT(FIRST_ASSUM ACCEPT_TAC ORELSE MATCH_MP_TAC GROUP_INV ORELSE
         (MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC));;

let GPS_SLICE_TRANSFORM_IWASAWA = prove
 (`!(k:A ring) mA f s a1 a2
   (kq:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
   bool))^2^2))
   (y:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
   bool))^2^2)) t1 w.
     number_field k /\ haar_measure (ring_additive_group(adele_ring k))
       (adele_topology k) mA /\ is_factorizable_test_fn k f /\
     s IN ring_carrier (adele_ring k) /\ ring_unit (adele_ring k) a1 /\
       ring_unit (adele_ring k) a2 /\
     kq IN (group_carrier(general_linear_group(adele_ring k))) /\ y IN
       (group_carrier(general_linear_group(adele_ring k))) /\
     t1 IN ring_carrier (adele_ring k) /\ w IN ring_carrier (adele_ring k)
     ==> norm(measure_integral mA (\v. standard_adelic_character k (ring_neg
       (adele_ring k) (ring_mul (adele_ring k) v w)) * f (group_mul
       (general_linear_group(adele_ring k)) (group_mul
       (general_linear_group(adele_ring k)) (group_inv
       (general_linear_group(adele_ring k)) (group_mul
       (general_linear_group(adele_ring k)) (group_mul
       (general_linear_group(adele_ring k)) (ring_mat2 (ring_1(adele_ring k)) s
       (ring_0(adele_ring k)) (ring_1(adele_ring k))) (ring_mat2 a1
       (ring_0(adele_ring k)) (ring_0(adele_ring k)) a2)) kq)) (ring_mat2
       (ring_1(adele_ring k)) v (ring_0(adele_ring k)) (ring_1(adele_ring k))))
       y))) =
         inv(idele_norm k (ring_mul (adele_ring k) a2 (ring_inv (adele_ring k)
           a1))) *
         norm(measure_integral mA (\v. standard_adelic_character k (ring_neg
           (adele_ring k) (ring_mul (adele_ring k) v (ring_mul (adele_ring k)
           (ring_inv (adele_ring k) (ring_mul (adele_ring k) a2 (ring_inv
           (adele_ring k) a1))) w))) * f (group_mul
           (general_linear_group(adele_ring k)) (group_mul
           (general_linear_group(adele_ring k)) (group_inv
           (general_linear_group(adele_ring k)) kq) (ring_mat2
           (ring_1(adele_ring k)) v (ring_0(adele_ring k)) (ring_1(adele_ring
           k)))) (group_mul (general_linear_group(adele_ring k)) kq (group_mul
           (general_linear_group(adele_ring k)) (group_mul
           (general_linear_group(adele_ring k)) (group_inv
           (general_linear_group(adele_ring k)) (group_mul
           (general_linear_group(adele_ring k)) (group_mul
           (general_linear_group(adele_ring k)) (ring_mat2 (ring_1(adele_ring
           k)) s (ring_0(adele_ring k)) (ring_1(adele_ring k))) (ring_mat2 a1
           (ring_0(adele_ring k)) (ring_0(adele_ring k)) a2)) kq)) (ring_mat2
           (ring_1(adele_ring k)) t1 (ring_0(adele_ring k)) (ring_1(adele_ring
           k)))) y)))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "haar") STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `measure_carrier
     (mA:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)))measure_space) = ring_carrier (adele_ring (k:A ring))`
  ASSUME_TAC THENL
   [USE_THEN "haar" MP_TAC THEN REWRITE_TAC[haar_measure; radon_measure] THEN
    ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_mat2 (ring_1(adele_ring (k:A ring))) s (ring_0(adele_ring k))
     (ring_1(adele_ring
     k)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)) IN (group_carrier(general_linear_group(adele_ring k))) /\
     (ring_mat2 a1 (ring_0(adele_ring k)) (ring_0(adele_ring k))
     a2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)) IN (group_carrier(general_linear_group(adele_ring k))) /\
    (ring_mat2 (ring_1(adele_ring k)) t1 (ring_0(adele_ring k))
      (ring_1(adele_ring
      k)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2)) IN (group_carrier(general_linear_group(adele_ring
      k)))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(group_inv (general_linear_group(adele_ring (k:A ring)))
     kq:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)) IN (group_carrier(general_linear_group(adele_ring k))) /\
    (group_mul (general_linear_group(adele_ring k)) kq (group_mul
      (general_linear_group(adele_ring k)) (group_mul
      (general_linear_group(adele_ring k)) (group_inv
      (general_linear_group(adele_ring k)) (group_mul
      (general_linear_group(adele_ring k)) (group_mul
      (general_linear_group(adele_ring k)) (ring_mat2 (ring_1(adele_ring k)) s
      (ring_0(adele_ring k)) (ring_1(adele_ring k))) (ring_mat2 a1
      (ring_0(adele_ring k)) (ring_0(adele_ring k)) a2)) kq)) (ring_mat2
      (ring_1(adele_ring k)) t1 (ring_0(adele_ring k)) (ring_1(adele_ring k))))
      y):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)) IN (group_carrier(general_linear_group(adele_ring k)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN GPS_GROUP_MEMBER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) (ring_mul (adele_ring k) a2
    (ring_inv (adele_ring k) a1))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
     `mA:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)))measure_space`;
    `\v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)).
      (f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)->complex)(group_mul (general_linear_group(adele_ring (k:A
      ring))) (group_mul (general_linear_group(adele_ring k)) (group_inv
      (general_linear_group(adele_ring k)) kq) (ring_mat2 (ring_1(adele_ring
      k)) v (ring_0(adele_ring k)) (ring_1(adele_ring k)))) (group_mul
      (general_linear_group(adele_ring k)) kq (group_mul
      (general_linear_group(adele_ring k)) (group_mul
      (general_linear_group(adele_ring k)) (group_inv
      (general_linear_group(adele_ring k)) (group_mul
      (general_linear_group(adele_ring k)) (group_mul
      (general_linear_group(adele_ring k)) (ring_mat2 (ring_1(adele_ring k)) s
      (ring_0(adele_ring k)) (ring_1(adele_ring k))) (ring_mat2 a1
      (ring_0(adele_ring k)) (ring_0(adele_ring k)) a2)) kq)) (ring_mat2
      (ring_1(adele_ring k)) t1 (ring_0(adele_ring k)) (ring_1(adele_ring k))))
      y)))`;
    `ring_mul (adele_ring (k:A ring)) a2 (ring_inv (adele_ring k) a1)`;
      `t1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))`;
      `w:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))`] GPS_FOURIER_AFFINE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(el 0 (CONJUNCTS
      (ISPEC `k:A ring` ADELIC_SCHWARTZ_BRUHAT_RULES))) THEN
    MATCH_MP_TAC COMP_MUL_UNIPOTENT_GL2_MUL_MEM_PURE_TENSOR_SET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN MATCH_MP_TAC APSB_INTEQ THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC
    `v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))` THEN DISCH_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC GPS_SLICE_CONJUGATION THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The last real inequality of the decay estimate.                           *)
(* ------------------------------------------------------------------------- *)

let GPS_DECAY_ARITH = prove
 (`!nr bk bh n.
     &0 < nr /\ &0 <= bk /\ &0 < bh
     ==> (nr * bk * inv((&1 + nr) pow (n + 1))) * (&1 + bh * nr) pow n
         <= bk * (&1 + bh) pow n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (&1 + nr) pow n /\ &0 <= (&1 + bh) pow n`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT; MATCH_MP_TAC REAL_POW_LE] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `(nr * bk * inv((&1 + nr) pow (n + 1))) *
    ((&1 + bh) * (&1 + nr)) pow n` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REWRITE_TAC[REAL_LE_INV_EQ] THEN
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_POS] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_ARITH
         `(&1 + b) * (&1 + x) = (&1 + b * x) + (b + x)`] THEN
        MATCH_MP_TAC(REAL_ARITH `&0 <= y ==> x <= x + y`) THEN
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_MUL; REAL_POW_ADD; REAL_POW_1; REAL_INV_MUL] THEN
  ABBREV_TAC `pw1 = (&1 + nr) pow n` THEN
  ABBREV_TAC `qw1 = (&1 + bh) pow n` THEN
  SUBGOAL_THEN
   `(nr * bk * inv pw1 * inv(&1 + nr)) * qw1 * pw1 =
    (bk * qw1) * (nr * inv(&1 + nr))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < pw1` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM real_div] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&0 < x ==> &0 < &1 + x`] THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The decay of the periodized slice in Iwasawa coordinates.                 *)
(* ------------------------------------------------------------------------- *)

let GPS_SLICE_DECAY_IWASAWA = prove
 (`!(k:A ring) mA (w0:num->A) f t c m.
     number_field k /\ haar_measure (ring_additive_group(adele_ring k))
       (adele_topology k) mA /\ free_basis (integer_ring,ring_of_integers k)
       (ring_of_int k) (extension_degree (subfield_generated k {},k) I) w0 /\
     is_factorizable_test_fn k f /\
     FINITE t /\ t SUBSET (group_carrier(general_linear_group(adele_ring k)))
       /\ &0 < c
     ==> ?bd. !x y s a1 a2 ku x0.
           x0 IN t /\ ku IN adelic_maximal_compact k /\
           s IN ring_carrier (adele_ring k) /\
           ring_unit (adele_ring k) a1 /\ ring_unit (adele_ring k) a2 /\
           SND a1 = (ring_1(finite_adele_ring(ring_of_integers k))) /\ SND a2 =
             (ring_1(finite_adele_ring(ring_of_integers k))) /\
           (!e. e IN (complex_embeddings k)
                ==> real(FST a1 e) /\ &0 < Re(FST a1 e) /\
                    real(FST a2 e) /\ &0 < Re(FST a2 e) /\
                    c <= Re(FST a1 e) / Re(FST a2 e)) /\
           x = ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k)
             (ring_matrix_mul (adele_ring k) (ring_mat2 (ring_1(adele_ring k))
             s (ring_0(adele_ring k)) (ring_1(adele_ring k))) (ring_mat2 a1
             (ring_0(adele_ring k)) (ring_0(adele_ring k)) a2)) ku) x0 /\
           adelic_height k (ring_matrix_mul (adele_ring k) (ring_matrix_mul
             (adele_ring k) (ring_mat2 (ring_1(adele_ring k)) s
             (ring_0(adele_ring k)) (ring_1(adele_ring k))) (ring_mat2 a1
             (ring_0(adele_ring k)) (ring_0(adele_ring k)) a2)) ku) =
           idele_norm k a1 / idele_norm k a2 /\
           y IN (group_carrier(general_linear_group(adele_ring k)))
           ==> norm(family_sum (ring_carrier k)
                     (\b. f(group_mul (general_linear_group(adele_ring k))
                       (group_mul (general_linear_group(adele_ring k))
                       (group_inv (general_linear_group(adele_ring k)) x)
                       (ring_mat2 (ring_1(adele_ring k)) (adele_map k b)
                       (ring_0(adele_ring k)) (ring_1(adele_ring k)))) y)) -
                    Cx(inv(measure_value mA (adelic_box k w0))) *
                    measure_integral mA (\s. f(group_mul
                      (general_linear_group(adele_ring k)) (group_mul
                      (general_linear_group(adele_ring k)) (group_inv
                      (general_linear_group(adele_ring k)) x) (ring_mat2
                      (ring_1(adele_ring k)) s (ring_0(adele_ring k))
                      (ring_1(adele_ring k)))) y))) *
               (&1 + adelic_height k x) rpow m <= bd`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "haar")
   (CONJUNCTS_THEN2 (LABEL_TAC "fb") STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `topological_group (general_linear_group(adele_ring (k:A
    ring)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2)group) (general_linear_topology (adele_ring k)
    (adele_topology
    k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)topology)` ASSUME_TAC THENL
   [MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN
    MP_TAC(ISPEC `k:A ring` TOPOLOGICAL_RING_ADELE_RING) THEN
    ASM_REWRITE_TAC[topological_ring] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` COMPACT_IN_ADELIC_MAXIMAL_COMPACT) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `compact_in (general_linear_topology (adele_ring (k:A ring))
    (adele_topology
    k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)topology)
    (t:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_IMP_COMPACT_IN THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2). z IN adelic_maximal_compact k ==> z IN
     (group_carrier(general_linear_group(adele_ring (k:A ring))))`
  (LABEL_TAC "kg") THENL
   [MP_TAC(ISPECL [`(general_linear_topology (adele_ring (k:A ring))
     (adele_topology
     k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)topology):(((((A->complex)->complex)#((A->bool)->(num->A->
     bool)#(num->A->bool)->bool))^2^2))topology`;
                   `adelic_maximal_compact (k:A
                     ring):((((A->complex)->complex)#((A->bool)->(num->A->
                     bool)#(num->A->bool)->bool))^2^2)->bool`]
      COMPACT_IN_SUBSET_TOPSPACE) THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(general_linear_group(adele_ring (k:A
     ring)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2)group)`; `(general_linear_topology (adele_ring (k:A
     ring)) (adele_topology
     k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)topology)`; `adelic_maximal_compact (k:A
     ring):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2)->bool`;
    `t:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)->bool`] GPS_COMPACT_GROUP_MUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `qk:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "qk"))) THEN
  MP_TAC(ISPECL [`(general_linear_group(adele_ring (k:A
    ring)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2)group)`; `(general_linear_topology (adele_ring (k:A
    ring)) (adele_topology
    k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)topology)`;
    `qk:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)->bool`] GPS_COMPACT_GROUP_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `q1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q1"))) THEN
  MP_TAC(ISPECL [`k:A ring`;
    `f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)->complex`]
    GPS_FACTORIZABLE_COMPACT_SUPPORT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `cs:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cs"))) THEN
  MP_TAC(ISPECL [`(general_linear_group(adele_ring (k:A
    ring)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2)group)`; `(general_linear_topology (adele_ring (k:A
    ring)) (adele_topology
    k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)topology)`;
    `qk:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)->bool`;
    `cs:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)->bool`]
    GPS_COMPACT_GROUP_MUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `q2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q2"))) THEN
  MP_TAC(ISPECL [`k:A ring`;
    `t:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)->bool`]
    ADELIC_HEIGHT_MUL_COMPACT_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `kl:real` (X_CHOOSE_THEN `bh:real`
   (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hb"))))) THEN
  X_CHOOSE_TAC `nexp:num` (SPEC `m:real` REAL_ARCH_SIMPLE) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
     `mA:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)))measure_space`;
     `f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)->complex`;
    `q1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)->bool`;
      `q2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2)->bool`; `c:real`; `nexp + 1`]
   GPS_SLICE_LATTICE_SUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bk:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "key"))) THEN
  ABBREV_TAC
   `vol = measure_value
     (mA:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)))measure_space)
                        (adelic_box k (w0:num->A))` THEN
  SUBGOAL_THEN `&0 <= vol` ASSUME_TAC THENL
   [EXPAND_TAC "vol" THEN REWRITE_TAC[MEASURE_VALUE_POS]; ALL_TAC] THEN
  EXISTS_TAC `inv vol * bk * (&1 + bh) pow nexp` THEN
  MAP_EVERY X_GEN_TAC
   [`x:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)`;
     `y:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)`;
     `s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))`;
     `a1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))`;
     `a2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))`;
     `ku:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)`;
    `x0:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "re")
         (CONJUNCTS_THEN2 (LABEL_TAC "xeq")
           (CONJUNCTS_THEN2 (LABEL_TAC "heq") ASSUME_TAC)))))))))) THEN
  SUBGOAL_THEN
    `(ku:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)) IN (group_carrier(general_linear_group(adele_ring (k:A
    ring)))) /\
    (x0:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)) IN (group_carrier(general_linear_group(adele_ring k)))`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "kg" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC
        `(t:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)->bool) SUBSET
        (group_carrier(general_linear_group(adele_ring (k:A ring))))` THEN
        REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ring_mat2 (ring_1(adele_ring (k:A ring))) s (ring_0(adele_ring
    k)) (ring_1(adele_ring
    k)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)) IN (group_carrier(general_linear_group(adele_ring k))) /\
    (ring_mat2 a1 (ring_0(adele_ring k)) (ring_0(adele_ring k))
    a2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)) IN (group_carrier(general_linear_group(adele_ring k)))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(group_mul (general_linear_group(adele_ring (k:A ring))) ku
     x0:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)) IN (group_carrier(general_linear_group(adele_ring k))) /\
     (group_mul (general_linear_group(adele_ring k)) ku
     x0:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)) IN qk /\
    (group_mul (general_linear_group(adele_ring k)) (group_mul
      (general_linear_group(adele_ring k)) (ring_mat2 (ring_1(adele_ring k)) s
      (ring_0(adele_ring k)) (ring_1(adele_ring k))) (ring_mat2 a1
      (ring_0(adele_ring k)) (ring_0(adele_ring k)) a2))
      ku:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)) IN (group_carrier(general_linear_group(adele_ring k))) /\
      ((group_mul (general_linear_group(adele_ring k)) (group_mul
      (general_linear_group(adele_ring k)) (ring_mat2 (ring_1(adele_ring k)) s
      (ring_0(adele_ring k)) (ring_1(adele_ring k))) (ring_mat2 a1
      (ring_0(adele_ring k)) (ring_0(adele_ring k)) a2)) (group_mul
      (general_linear_group(adele_ring k)) ku
      x0)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2)) IN (group_carrier(general_linear_group(adele_ring
      k))) /\
    (group_inv (general_linear_group(adele_ring k)) ((group_mul
      (general_linear_group(adele_ring k)) (group_mul
      (general_linear_group(adele_ring k)) (ring_mat2 (ring_1(adele_ring k)) s
      (ring_0(adele_ring k)) (ring_1(adele_ring k))) (ring_mat2 a1
      (ring_0(adele_ring k)) (ring_0(adele_ring k)) a2)) (group_mul
      (general_linear_group(adele_ring k)) ku
      x0))):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2)) IN (group_carrier(general_linear_group(adele_ring
      k)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY GPS_GROUP_MEMBER_TAC THEN
    USE_THEN "qk" MATCH_MP_TAC THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring)) (ring_matrix_mul (adele_ring k)
     (ring_matrix_mul (adele_ring k) (ring_mat2 (ring_1(adele_ring k)) s
     (ring_0(adele_ring k)) (ring_1(adele_ring k))) (ring_mat2 a1
     (ring_0(adele_ring k)) (ring_0(adele_ring k)) a2)) ku) x0 = ((group_mul
     (general_linear_group(adele_ring k)) (group_mul
     (general_linear_group(adele_ring k)) (ring_mat2 (ring_1(adele_ring k)) s
     (ring_0(adele_ring k)) (ring_1(adele_ring k))) (ring_mat2 a1
     (ring_0(adele_ring k)) (ring_0(adele_ring k)) a2)) (group_mul
     (general_linear_group(adele_ring k)) ku
     x0)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2))`
  (LABEL_TAC "xmm") THENL
   [REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL];
    ALL_TAC] THEN
  ABBREV_TAC `nr = idele_norm k
    (a1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))) / idele_norm k
    (a2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool)))` THEN
  SUBGOAL_THEN
   `&0 < adelic_height k
     (x:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)) /\ adelic_height k x <= bh * nr`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "xeq" SUBST1_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC ADELIC_HEIGHT_POS THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "xmm" SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "hb" (MP_TAC o SPECL
       [`ring_matrix_mul (adele_ring (k:A ring)) (ring_matrix_mul (adele_ring
         k) (ring_mat2 (ring_1(adele_ring k)) s (ring_0(adele_ring k))
         (ring_1(adele_ring k))) (ring_mat2 a1 (ring_0(adele_ring k))
         (ring_0(adele_ring k)) a2))
         ku:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2)`;
         `x0:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2)`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
        REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      USE_THEN "heq" SUBST1_TAC THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `a1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))`;
    `a2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))`] GPS_REAL_IDELE_RATIO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    USE_THEN "re" (MP_TAC o SPEC `e:A->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "rhre") (CONJUNCTS_THEN2 (LABEL_TAC "rinv")
     (CONJUNCTS_THEN2 (LABEL_TAC "nrh") (LABEL_TAC "nr1")))))) THEN
  SUBGOAL_THEN `&0 < nr` ASSUME_TAC THENL
   [USE_THEN "nrh" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC IDELE_NORM_POS THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "xeq" (fun th ->
    USE_THEN "xmm" (fun th2 -> SUBST_ALL_TAC(TRANS th th2))) THEN
  SUBGOAL_THEN
   `measure_carrier
     (mA:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)))measure_space) = ring_carrier (adele_ring (k:A ring))`
  ASSUME_TAC THENL
   [USE_THEN "haar" MP_TAC THEN REWRITE_TAC[haar_measure; radon_measure] THEN
    ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)).
     (f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)->complex)(group_mul (general_linear_group(adele_ring (k:A
     ring))) (group_mul (general_linear_group(adele_ring k)) (group_inv
     (general_linear_group(adele_ring k)) ((group_mul
     (general_linear_group(adele_ring k)) (group_mul
     (general_linear_group(adele_ring k)) (ring_mat2 (ring_1(adele_ring k)) s
     (ring_0(adele_ring k)) (ring_1(adele_ring k))) (ring_mat2 a1
     (ring_0(adele_ring k)) (ring_0(adele_ring k)) a2)) (group_mul
     (general_linear_group(adele_ring k)) ku x0)))) (ring_mat2
     (ring_1(adele_ring k)) v (ring_0(adele_ring k)) (ring_1(adele_ring k))))
     y)) IN
    adelic_schwartz_bruhat k`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(el 0 (CONJUNCTS
      (ISPEC `k:A ring` ADELIC_SCHWARTZ_BRUHAT_RULES))) THEN
    MATCH_MP_TAC COMP_MUL_UNIPOTENT_GL2_MUL_MEM_PURE_TENSOR_SET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` ADELIC_ADDITIVE_CHARACTER_STANDARD) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nontriv")) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w0:num->A`;
     `mA:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)))measure_space`; `(standard_adelic_character (k:A ring))`;
    `\v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)).
      (f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)->complex)(group_mul (general_linear_group(adele_ring (k:A
      ring))) (group_mul (general_linear_group(adele_ring k)) (group_inv
      (general_linear_group(adele_ring k)) ((group_mul
      (general_linear_group(adele_ring k)) (group_mul
      (general_linear_group(adele_ring k)) (ring_mat2 (ring_1(adele_ring k)) s
      (ring_0(adele_ring k)) (ring_1(adele_ring k))) (ring_mat2 a1
      (ring_0(adele_ring k)) (ring_0(adele_ring k)) a2)) (group_mul
      (general_linear_group(adele_ring k)) ku x0)))) (ring_mat2
      (ring_1(adele_ring k)) v (ring_0(adele_ring k)) (ring_1(adele_ring k))))
      y)`]
   ADELIC_SCHWARTZ_BRUHAT_POISSON_SUMMATION_NONZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "nontriv" MP_TAC THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[GSYM CX_INV] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "usm") SUBST1_TAC) THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_INV] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= v ==> abs v = v`] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[REAL_LE_INV_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!ts. FINITE ts /\ ts SUBSET (ring_carrier k DELETE ring_0 k)
         ==> sum ts (\a:A. norm(measure_integral mA (\v.
           standard_adelic_character (k:A ring) (ring_neg (adele_ring k)
           (ring_mul (adele_ring k) v (adele_map k a))) * f (group_mul
           (general_linear_group(adele_ring k)) (group_mul
           (general_linear_group(adele_ring k)) (group_inv
           (general_linear_group(adele_ring k)) ((group_mul
           (general_linear_group(adele_ring k)) (group_mul
           (general_linear_group(adele_ring k)) (ring_mat2 (ring_1(adele_ring
           k)) s (ring_0(adele_ring k)) (ring_1(adele_ring k))) (ring_mat2 a1
           (ring_0(adele_ring k)) (ring_0(adele_ring k)) a2)) (group_mul
           (general_linear_group(adele_ring k)) ku x0)))) (ring_mat2
           (ring_1(adele_ring k)) v (ring_0(adele_ring k)) (ring_1(adele_ring
           k)))) y))))
             <= nr * bk * inv((&1 + nr) pow (nexp + 1))`
  (LABEL_TAC "tb") THENL
   [X_GEN_TAC `ts:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!a:A. a IN ts ==> a IN ring_carrier k /\ ~(a = ring_0 k)`
    (LABEL_TAC "tsf") THENL
     [UNDISCH_TAC `(ts:A->bool) SUBSET (ring_carrier k DELETE ring_0 k)` THEN
      SET_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC
     `?t1. t1 IN ring_carrier (adele_ring (k:A ring)) /\
           ~((f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
             bool)->bool))^2^2)->complex)(group_mul
             (general_linear_group(adele_ring k)) (group_mul
             (general_linear_group(adele_ring k)) (group_inv
             (general_linear_group(adele_ring k)) ((group_mul
             (general_linear_group(adele_ring k)) (group_mul
             (general_linear_group(adele_ring k)) (ring_mat2 (ring_1(adele_ring
             k)) s (ring_0(adele_ring k)) (ring_1(adele_ring k))) (ring_mat2 a1
             (ring_0(adele_ring k)) (ring_0(adele_ring k)) a2)) (group_mul
             (general_linear_group(adele_ring k)) ku x0)))) (ring_mat2
             (ring_1(adele_ring k)) t1 (ring_0(adele_ring k))
             (ring_1(adele_ring k)))) y) = Cx(&0))`;
    ALL_TAC] THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN
     `t1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(group_mul (general_linear_group(adele_ring (k:A ring)))
    (group_mul (general_linear_group(adele_ring k)) (group_inv
    (general_linear_group(adele_ring k)) ((group_mul
    (general_linear_group(adele_ring k)) (group_mul
    (general_linear_group(adele_ring k)) (ring_mat2 (ring_1(adele_ring k)) s
    (ring_0(adele_ring k)) (ring_1(adele_ring k))) (ring_mat2 a1
    (ring_0(adele_ring k)) (ring_0(adele_ring k)) a2)) (group_mul
    (general_linear_group(adele_ring k)) ku x0)))) (ring_mat2
    (ring_1(adele_ring k)) t1 (ring_0(adele_ring k)) (ring_1(adele_ring k))))
    y:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)) IN cs` ASSUME_TAC THENL
   [USE_THEN "cs" (MP_TAC o SPEC `group_mul (general_linear_group(adele_ring
     (k:A ring))) (group_mul (general_linear_group(adele_ring k)) (group_inv
     (general_linear_group(adele_ring k)) ((group_mul
     (general_linear_group(adele_ring k)) (group_mul
     (general_linear_group(adele_ring k)) (ring_mat2 (ring_1(adele_ring k)) s
     (ring_0(adele_ring k)) (ring_1(adele_ring k))) (ring_mat2 a1
     (ring_0(adele_ring k)) (ring_0(adele_ring k)) a2)) (group_mul
     (general_linear_group(adele_ring k)) ku x0)))) (ring_mat2
     (ring_1(adele_ring k)) t1 (ring_0(adele_ring k)) (ring_1(adele_ring k))))
     y:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)`) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN `((group_inv (general_linear_group(adele_ring (k:A ring)))
    (group_mul (general_linear_group(adele_ring k)) ku
    x0)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)) IN q1 /\ ((group_mul (general_linear_group(adele_ring k))
    (group_mul (general_linear_group(adele_ring k)) ku x0) (group_mul
    (general_linear_group(adele_ring k)) (group_mul
    (general_linear_group(adele_ring k)) (group_inv
    (general_linear_group(adele_ring k)) ((group_mul
    (general_linear_group(adele_ring k)) (group_mul
    (general_linear_group(adele_ring k)) (ring_mat2 (ring_1(adele_ring k)) s
    (ring_0(adele_ring k)) (ring_1(adele_ring k))) (ring_mat2 a1
    (ring_0(adele_ring k)) (ring_0(adele_ring k)) a2)) (group_mul
    (general_linear_group(adele_ring k)) ku x0)))) (ring_mat2
    (ring_1(adele_ring k)) t1 (ring_0(adele_ring k)) (ring_1(adele_ring k))))
    y)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)) IN q2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "q1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "q2" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum ts (\a:A. nr * norm(measure_integral mA (\v. standard_adelic_character
     (k:A ring) (ring_neg (adele_ring k) (ring_mul (adele_ring k) v (ring_mul
     (adele_ring k) ((ring_mul (adele_ring k) a1 (ring_inv (adele_ring k) a2)))
     (adele_map k a)))) * f (group_mul (general_linear_group(adele_ring k))
     (group_mul (general_linear_group(adele_ring k)) ((group_inv
     (general_linear_group(adele_ring k)) (group_mul
     (general_linear_group(adele_ring k)) ku x0))) (ring_mat2
     (ring_1(adele_ring k)) v (ring_0(adele_ring k)) (ring_1(adele_ring k))))
     ((group_mul (general_linear_group(adele_ring k)) (group_mul
     (general_linear_group(adele_ring k)) ku x0) (group_mul
     (general_linear_group(adele_ring k)) (group_mul
     (general_linear_group(adele_ring k)) (group_inv
     (general_linear_group(adele_ring k)) ((group_mul
     (general_linear_group(adele_ring k)) (group_mul
     (general_linear_group(adele_ring k)) (ring_mat2 (ring_1(adele_ring k)) s
     (ring_0(adele_ring k)) (ring_1(adele_ring k))) (ring_mat2 a1
     (ring_0(adele_ring k)) (ring_0(adele_ring k)) a2)) (group_mul
     (general_linear_group(adele_ring k)) ku x0)))) (ring_mat2
     (ring_1(adele_ring k)) t1 (ring_0(adele_ring k)) (ring_1(adele_ring k))))
     y)))))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "tsf" (MP_TAC o SPEC `a:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`;
       `mA:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool)))measure_space`;
       `f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)->complex`;
       `s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))`;
      `a1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))`;
        `a2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))`; `group_mul (general_linear_group(adele_ring (k:A
        ring))) ku
        x0:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)`;
        `y:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)`;
        `t1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))`;
      `adele_map k (a:A)`] GPS_SLICE_TRANSFORM_IWASAWA) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "nr1" SUBST1_TAC THEN USE_THEN "rinv" SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  USE_THEN "key" (MP_TAC o SPECL
   [`(group_inv (general_linear_group(adele_ring (k:A ring))) (group_mul
     (general_linear_group(adele_ring k)) ku
     x0)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2)`; `(group_mul (general_linear_group(adele_ring (k:A
     ring))) (group_mul (general_linear_group(adele_ring k)) ku x0) (group_mul
     (general_linear_group(adele_ring k)) (group_mul
     (general_linear_group(adele_ring k)) (group_inv
     (general_linear_group(adele_ring k)) ((group_mul
     (general_linear_group(adele_ring k)) (group_mul
     (general_linear_group(adele_ring k)) (ring_mat2 (ring_1(adele_ring k)) s
     (ring_0(adele_ring k)) (ring_1(adele_ring k))) (ring_mat2 a1
     (ring_0(adele_ring k)) (ring_0(adele_ring k)) a2)) (group_mul
     (general_linear_group(adele_ring k)) ku x0)))) (ring_mat2
     (ring_1(adele_ring k)) t1 (ring_0(adele_ring k)) (ring_1(adele_ring k))))
     y)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)`; `(ring_mul (adele_ring (k:A ring)) a1 (ring_inv (adele_ring
     k) a2))`; `ts:A->bool`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    USE_THEN "rhre" (MP_TAC o SPEC `e:A->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "re" (MP_TAC o SPEC `e:A->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    USE_THEN "nrh" SUBST1_TAC THEN DISCH_THEN ACCEPT_TAC];
    FIRST_X_ASSUM(ASSUME_TAC o
    REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`] o
    check (is_neg o concl)) THEN
  SUBGOAL_THEN
   `!a:A. measure_integral mA (\v. standard_adelic_character (k:A ring)
     (ring_neg (adele_ring k) (ring_mul (adele_ring k) v (adele_map k a))) * f
     (group_mul (general_linear_group(adele_ring k)) (group_mul
     (general_linear_group(adele_ring k)) (group_inv
     (general_linear_group(adele_ring k)) ((group_mul
     (general_linear_group(adele_ring k)) (group_mul
     (general_linear_group(adele_ring k)) (ring_mat2 (ring_1(adele_ring k)) s
     (ring_0(adele_ring k)) (ring_1(adele_ring k))) (ring_mat2 a1
     (ring_0(adele_ring k)) (ring_0(adele_ring k)) a2)) (group_mul
     (general_linear_group(adele_ring k)) ku x0)))) (ring_mat2
     (ring_1(adele_ring k)) v (ring_0(adele_ring k)) (ring_1(adele_ring k))))
     y)) = Cx(&0)`
  (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `a:A` THEN
    MP_TAC(ISPECL
     [`mA:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool)))measure_space`;
      `\v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)). (standard_adelic_character (k:A ring))(ring_neg (adele_ring k)
        (ring_mul (adele_ring k) v (adele_map k (a:A)))) *
                (f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                  A->bool)->bool))^2^2)->complex)(group_mul
                  (general_linear_group(adele_ring k)) (group_mul
                  (general_linear_group(adele_ring k)) (group_inv
                  (general_linear_group(adele_ring k)) ((group_mul
                  (general_linear_group(adele_ring k)) (group_mul
                  (general_linear_group(adele_ring k)) (ring_mat2
                  (ring_1(adele_ring k)) s (ring_0(adele_ring k))
                  (ring_1(adele_ring k))) (ring_mat2 a1 (ring_0(adele_ring k))
                  (ring_0(adele_ring k)) a2)) (group_mul
                  (general_linear_group(adele_ring k)) ku x0)))) (ring_mat2
                  (ring_1(adele_ring k)) v (ring_0(adele_ring k))
                  (ring_1(adele_ring k)))) y)`]
     MEASURE_INTEGRAL_ZERO_ON) THEN
    REWRITE_TAC[COMPLEX_VEC_0] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC
       `v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[COMPLEX_MUL_RZERO];
      SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_0; SUM_0] THEN
  REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REWRITE_TAC[REAL_LE_INV_EQ] THEN
  MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    MP_TAC(ISPECL
   [`ring_carrier k DELETE ring_0 (k:A ring)`;
    `\a:A. measure_integral mA (\v. standard_adelic_character (k:A ring)
      (ring_neg (adele_ring k) (ring_mul (adele_ring k) v (adele_map k a))) * f
      (group_mul (general_linear_group(adele_ring k)) (group_mul
      (general_linear_group(adele_ring k)) (group_inv
      (general_linear_group(adele_ring k)) ((group_mul
      (general_linear_group(adele_ring k)) (group_mul
      (general_linear_group(adele_ring k)) (ring_mat2 (ring_1(adele_ring k)) s
      (ring_0(adele_ring k)) (ring_1(adele_ring k))) (ring_mat2 a1
      (ring_0(adele_ring k)) (ring_0(adele_ring k)) a2)) (group_mul
      (general_linear_group(adele_ring k)) ku x0)))) (ring_mat2
      (ring_1(adele_ring k)) v (ring_0(adele_ring k)) (ring_1(adele_ring k))))
      y))`;
    `nr * bk * inv((&1 + nr) pow (nexp + 1))`] USUM_NORM_LE) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "usm" ACCEPT_TAC; USE_THEN "tb" ACCEPT_TAC];
    DISCH_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `(nr * bk * inv((&1 + nr) pow (nexp + 1))) * (&1 + bh * nr) pow nexp` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(&1 + adelic_height k ((group_mul
      (general_linear_group(adele_ring (k:A ring))) (group_mul
      (general_linear_group(adele_ring k)) (ring_mat2 (ring_1(adele_ring k)) s
      (ring_0(adele_ring k)) (ring_1(adele_ring k))) (ring_mat2 a1
      (ring_0(adele_ring k)) (ring_0(adele_ring k)) a2)) (group_mul
      (general_linear_group(adele_ring k)) ku
      x0)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))) rpow &nexp` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[RPOW_POW] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
      ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC GPS_DECAY_ARITH THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Equality of adeles by components; the Iwasawa form at one embedding.      *)
(* ------------------------------------------------------------------------- *)

let GPS_ADELE_EQ = prove
 (`!(k:A ring) x y.
     x IN ring_carrier (adele_ring k) /\ y IN ring_carrier (adele_ring k) /\
     (!e. e IN (complex_embeddings k) ==> FST x e = FST y e) /\ SND x = SND y
     ==> x = y`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; IN_CROSS; PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INFINITE_ADELE_EQ THEN EXISTS_TAC `k:A ring` THEN
  ASM_REWRITE_TAC[]);;

let GPS_COMPLEX_IWASAWA_POINT = prove
 (`!a b p q.
     ~(a * q - b * p = Cx(&0))
     ==> &0 < sqrt(norm p pow 2 + norm q pow 2) /\
         sqrt(norm p pow 2 + norm q pow 2) pow 2 =
         norm p pow 2 + norm q pow 2 /\
         &0 < norm(a * q - b * p) /\
         ~(Cx(sqrt(norm p pow 2 + norm q pow 2)) = Cx(&0)) /\
         Cx(sqrt(norm p pow 2 + norm q pow 2)) *
         Cx(sqrt(norm p pow 2 + norm q pow 2)) = p * cnj p + q * cnj q /\
         ~(Cx(norm(a * q - b * p)) = Cx(&0)) /\
         complex_row_isometry
          (ring_mat2
            ((a * q - b * p) / Cx(norm(a * q - b * p)) *
             cnj q / Cx(sqrt(norm p pow 2 + norm q pow 2)))
            (--((a * q - b * p) / Cx(norm(a * q - b * p))) *
             cnj p / Cx(sqrt(norm p pow 2 + norm q pow 2)))
            (p / Cx(sqrt(norm p pow 2 + norm q pow 2)))
            (q / Cx(sqrt(norm p pow 2 + norm q pow 2))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~((p:complex) = Cx(&0) /\ (q:complex) = Cx(&0))`
  ASSUME_TAC THENL
   [STRIP_TAC THEN UNDISCH_TAC `~((a:complex) * q - b * p = Cx(&0))` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP COMPLEX_SQRT_NORM_SUMSQ) THEN
  ABBREV_TAC `nn = sqrt(norm(p:complex) pow 2 + norm(q:complex) pow 2)` THEN
  ABBREV_TAC `dt = (a:complex) * q - b * p` THEN
  SUBGOAL_THEN `&0 < norm(dt:complex)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_NORM_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx(norm(dt:complex)) = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `ep = (dt:complex) / Cx(norm dt)` THEN
  SUBGOAL_THEN `norm(ep:complex) = &1` ASSUME_TAC THENL
   [EXPAND_TAC "ep" THEN
    REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX; REAL_ABS_NORM] THEN
    MATCH_MP_TAC REAL_DIV_REFL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_ROW_ISOMETRY_MAT2] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(ep * cnj q / Cx nn) * q / Cx nn -
      (--ep * cnj p / Cx nn) * p / Cx nn = ep`
    SUBST1_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`Cx nn * Cx nn = p * cnj p + q * cnj q`; `~(Cx nn = Cx(&0))`] THEN
      CONV_TAC COMPLEX_FIELD;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:complex`; `y:complex`] THEN
  MP_TAC(ISPECL [`p:complex`; `q:complex`; `nn:real`; `--((x:complex) * ep)`;
                 `y:complex`] COMPLEX_ROW_ISOMETRY_ALG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[NORM_NEG; COMPLEX_NORM_MUL; REAL_MUL_RID] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  BINOP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING);;

let GPS_IWASAWA_WINDOW = prove
 (`!a b p q.
     ~(p = Cx(&0) /\ q = Cx(&0))
     ==> norm((a * cnj p + b * cnj q) /
              (Cx(sqrt(norm p pow 2 + norm q pow 2)) *
               Cx(sqrt(norm p pow 2 + norm q pow 2)))) pow 2 =
         (norm a pow 2 + norm b pow 2) / (norm p pow 2 + norm q pow 2) -
         (norm(a * q - b * p) / (norm p pow 2 + norm q pow 2)) pow 2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP COMPLEX_SQRT_NORM_SUMSQ) THEN
  REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`; GSYM REAL_POW_2] THEN
  SUBGOAL_THEN `&0 < norm(p:complex) pow 2 + norm(q:complex) pow 2`
  MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check
     (fun th -> is_eq(concl th) && type_of(lhs(concl th)) = `:real`)) THEN
    MATCH_MP_TAC REAL_POW_LT THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:complex`; `b:complex`; `p:complex`; `cnj q`]
    COMPLEX_ROW_ISOMETRY_POLY) THEN
  REWRITE_TAC[CNJ_CNJ; COMPLEX_NORM_CNJ] THEN
  SUBGOAL_THEN `(a:complex) * --q + b * p = --(a * q - b * p)`
  SUBST1_TAC THENL
   [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  REWRITE_TAC[NORM_NEG] THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Matrix lemmas for the Iwasawa form.                                       *)
(* ------------------------------------------------------------------------- *)

let GPS_NORM_CNJ_DET = prove
 (`!a b p q. norm(cnj a * cnj q - cnj b * cnj p) = norm(a * q - b * p)`,
  REWRITE_TAC[GSYM CNJ_MUL; GSYM CNJ_SUB; COMPLEX_NORM_CNJ]);;

let GPS_UNIPOTENT_DIAG_MUL = prove
 (`!(r:B ring) s a1 a2.
     s IN ring_carrier r /\ a1 IN ring_carrier r /\ a2 IN ring_carrier r
     ==> ring_matrix_mul r
          (ring_mat2 (ring_1 r) s (ring_0 r) (ring_1 r))
          (ring_mat2 a1 (ring_0 r) (ring_0 r) a2) =
         ring_mat2 a1 (ring_mul r s a2) (ring_0 r) a2`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1] THEN
  MATCH_MP_TAC(MESON[]
   `a = a' /\ b = b' /\ c = c' /\ d = d'
    ==> ring_mat2 (a:B) b c d = ring_mat2 a' b' c' d'`) THEN
  REPEAT CONJ_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN RING_TAC);;

let GPS_BOREL_MAT2_MUL = prove
 (`!(r:B ring) s a1 a2 c11 c12 c21 c22.
     s IN ring_carrier r /\ a1 IN ring_carrier r /\ a2 IN ring_carrier r /\
     c11 IN ring_carrier r /\ c12 IN ring_carrier r /\
     c21 IN ring_carrier r /\ c22 IN ring_carrier r
     ==> ring_matrix_mul r
          (ring_matrix_mul r
            (ring_mat2 (ring_1 r) s (ring_0 r) (ring_1 r))
            (ring_mat2 a1 (ring_0 r) (ring_0 r) a2))
          (ring_mat2 c11 c12 c21 c22) =
         ring_mat2
          (ring_add r (ring_mul r a1 c11) (ring_mul r (ring_mul r s a2) c21))
          (ring_add r (ring_mul r a1 c12) (ring_mul r (ring_mul r s a2) c22))
          (ring_mul r a2 c21) (ring_mul r a2 c22)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL; RING_ADD] THEN
  MATCH_MP_TAC(MESON[]
   `a = a' /\ b = b' /\ c = c' /\ d = d'
    ==> ring_mat2 (a:B) b c d = ring_mat2 a' b' c' d'`) THEN
  REPEAT CONJ_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN RING_TAC);;

(* membership of a ring expression in the carrier                        *)
let GPS_RING_MEMBER_TAC =
  REPEAT(FIRST_ASSUM ACCEPT_TAC ORELSE MATCH_ACCEPT_TAC RING_0 ORELSE
         MATCH_ACCEPT_TAC RING_1 ORELSE
         (MATCH_MP_TAC RING_ADD THEN CONJ_TAC) ORELSE
         (MATCH_MP_TAC RING_MUL THEN CONJ_TAC));;

(* ------------------------------------------------------------------------- *)
(* The Iwasawa form of an element of a centre-cut Siegel set.                *)
(* ------------------------------------------------------------------------- *)

let GPS_CENTRE_CUT_IWASAWA = prove
 (`!(k:A ring) c u d1 d2
   (h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
   bool))^2^2)).
     number_field k /\ &0 < d1 /\
     h IN centre_cut_siegel_set k c u d1 d2
     ==> ?s a1 a2
       (ku:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)).
           ku IN adelic_maximal_compact k /\
           s IN ring_carrier (adele_ring k) /\ SND s =
             (ring_0(finite_adele_ring(ring_of_integers k))) /\
           (!e. e IN (complex_embeddings k) ==> norm(FST s e) <= abs u) /\
           ring_unit (adele_ring k) a1 /\ ring_unit (adele_ring k) a2 /\
           SND a1 = (ring_1(finite_adele_ring(ring_of_integers k))) /\ SND a2 =
             (ring_1(finite_adele_ring(ring_of_integers k))) /\
           (!e. e IN (complex_embeddings k)
                ==> real(FST a1 e) /\ &0 < Re(FST a1 e) /\
                    real(FST a2 e) /\ &0 < Re(FST a2 e) /\
                    c <= Re(FST a1 e) / Re(FST a2 e) /\
                    d1 <= Re(FST a1 e) * Re(FST a2 e) /\
                    Re(FST a1 e) * Re(FST a2 e) <= d2) /\
           h = ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k)
             (ring_mat2 (ring_1(adele_ring k)) s (ring_0(adele_ring k))
             (ring_1(adele_ring k))) (ring_mat2 a1 (ring_0(adele_ring k))
             (ring_0(adele_ring k)) a2)) ku /\
           adelic_height k h = idele_norm k a1 / idele_norm k a2`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[centre_cut_siegel_set; IN_ELIM_THM] THEN
  REWRITE_TAC[MATRIX_LAMBDA_FST_MAT2; ARCH_LOCAL_HEIGHT_MAT2; arch_window_sq;
              RING_MAT2_COMPONENT; COMPLEX_RING_MATRIX_DET_MAT2] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "lz") (LABEL_TAC "sg")))) THEN
  USE_THEN "lz" (STRIP_ASSUME_TAC o
    REWRITE_RULE[adelic_level_zero; IN_ELIM_THM]) THEN
  SUBGOAL_THEN
   `(h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2))$1$1 IN ring_carrier (adele_ring (k:A ring)) /\ h$1$2 IN
     ring_carrier (adele_ring k) /\
    h$2$1 IN ring_carrier (adele_ring k) /\ h$2$2 IN ring_carrier (adele_ring
      k) /\
    ring_mat2 (SND(h$1$1)) (SND(h$1$2)) (SND(h$2$1)) (SND(h$2$2)) IN
      (group_carrier(general_linear_group(finite_adele_ring(ring_of_integers
      k))))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)) IN (group_carrier(general_linear_group(adele_ring (k:A
     ring))))` THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [RING_MAT2_EXPAND] THEN
    MATCH_MP_TAC(TAUT
     `(p ==> q1 /\ q2 /\ q3 /\ q4) /\ (p ==> q5)
      ==> p ==> q1 /\ q2 /\ q3 /\ q4 /\ q5`) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN SIMP_TAC[];
      REWRITE_TAC[adele_ring; GENERAL_LINEAR_GROUP_PROD_RING;
                  RING_MATRIX_MAP_MAT2] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL [`k:A ring`; t] GPS_ADELE_FST_SND))
   [`(h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2))$1$1`;
     `(h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2))$1$2`;
     `(h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2))$2$1`;
     `(h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2))$2$2`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!e. e IN (complex_embeddings (k:A ring)) ==>
    ~(((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$1)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)) e -
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$2)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) e) = Cx(&0))`
  (LABEL_TAC "dnz") THENL
   [X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    USE_THEN "sg" (MP_TAC o SPEC `e:A->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM COMPLEX_NORM_NZ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "dnz" (fun th ->
    LABEL_TAC "pt" (GEN `e:A->complex`
     (DISCH `(e:A->complex) IN (complex_embeddings (k:A ring))`
       (MATCH_MP GPS_COMPLEX_IWASAWA_POINT
         (UNDISCH (SPEC `e:A->complex` th)))))) THEN
  SUBGOAL_THEN
   `FST (RESTRICTION (complex_embeddings (k:A ring)) (\e.
     ((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2))$1$1)) e *
     cnj((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))^2^2))$2$1)) e) +
     (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2))$1$2)) e *
     cnj((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))^2^2))$2$2)) e)) /
     (Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->
     bool)#(num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
     norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))^2^2))$2$2)) e) pow 2)) *
     Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
     norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))^2^2))$2$2)) e) pow
     2)))),(ring_0(finite_adele_ring(ring_of_integers k)))) IN ring_carrier
     (infinite_adele_ring k) /\ FST (RESTRICTION (complex_embeddings k) (\e.
     Cx(norm(((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))^2^2))$1$1)) e *
     (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2))$2$2)) e -
     (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2))$1$2)) e *
     (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2))$2$1)) e)) /
     sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
     norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))^2^2))$2$2)) e) pow
     2))),(ring_1(finite_adele_ring(ring_of_integers k)))) IN ring_carrier
     (infinite_adele_ring k) /\
    FST (RESTRICTION (complex_embeddings k) (\e.
      Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
      norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$2$2)) e) pow
      2))),(ring_1(finite_adele_ring(ring_of_integers k)))) IN ring_carrier
      (infinite_adele_ring k) /\ FST (RESTRICTION (complex_embeddings k) (\e.
      ((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$1$1)) e *
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$2$2)) e -
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$1$2)) e *
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$2$1)) e) /
      Cx(norm(((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
      (num->A->bool)->bool))^2^2))$1$1)) e *
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$2$2)) e -
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$1$2)) e *
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$2$1)) e))) *
      cnj((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$2$2)) e) /
      Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
      norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$2$2)) e) pow
      2))),SND((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$1$1)) IN ring_carrier (infinite_adele_ring k) /\
    FST (RESTRICTION (complex_embeddings k) (\e.
      --(((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$1$1)) e *
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$2$2)) e -
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$1$2)) e *
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$2$1)) e) /
      Cx(norm(((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
      (num->A->bool)->bool))^2^2))$1$1)) e *
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$2$2)) e -
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$1$2)) e *
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$2$1)) e)))) *
      cnj((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$2$1)) e) /
      Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
      norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$2$2)) e) pow
      2))),SND((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$1$2)) IN ring_carrier (infinite_adele_ring k) /\
      FST (RESTRICTION (complex_embeddings k) (\e.
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$2$1)) e /
      Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
      norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$2$2)) e) pow
      2))),SND((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$2$1)) IN ring_carrier (infinite_adele_ring k) /\
    FST (RESTRICTION (complex_embeddings k) (\e.
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$2$2)) e /
      Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
      norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$2$2)) e) pow
      2))),SND((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$2$2)) IN ring_carrier (infinite_adele_ring k)`
  MP_TAC THENL
   [REWRITE_TAC[RESTRICTION_IN_INFINITE_ADELES] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[INFINITE_ADELE_CNJ; COMPLEX_NORM_CNJ; CNJ_CNJ; CNJ_DIV;
                 CNJ_NEG; CNJ_CX; CNJ_MUL; CNJ_ADD; CNJ_SUB;
                 GPS_NORM_CNJ_DET];
    REWRITE_TAC[] THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `(RESTRICTION (complex_embeddings (k:A ring)) (\e.
     ((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2))$1$1)) e *
     cnj((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))^2^2))$2$1)) e) +
     (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2))$1$2)) e *
     cnj((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))^2^2))$2$2)) e)) /
     (Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->
     bool)#(num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
     norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))^2^2))$2$2)) e) pow 2)) *
     Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
     norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))^2^2))$2$2)) e) pow
     2)))),(ring_0(finite_adele_ring(ring_of_integers k)))) IN ring_carrier
     (adele_ring k) /\ (RESTRICTION (complex_embeddings k) (\e.
     Cx(norm(((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))^2^2))$1$1)) e *
     (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2))$2$2)) e -
     (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2))$1$2)) e *
     (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2))$2$1)) e)) /
     sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
     norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))^2^2))$2$2)) e) pow
     2))),(ring_1(finite_adele_ring(ring_of_integers k)))) IN ring_carrier
     (adele_ring k) /\
    (RESTRICTION (complex_embeddings k) (\e.
      Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
      norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$2$2)) e) pow
      2))),(ring_1(finite_adele_ring(ring_of_integers k)))) IN ring_carrier
      (adele_ring k) /\ (RESTRICTION (complex_embeddings k) (\e.
      ((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$1$1)) e *
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$2$2)) e -
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$1$2)) e *
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$2$1)) e) /
      Cx(norm(((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
      (num->A->bool)->bool))^2^2))$1$1)) e *
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$2$2)) e -
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$1$2)) e *
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$2$1)) e))) *
      cnj((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$2$2)) e) /
      Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
      norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$2$2)) e) pow
      2))),SND((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$1$1)) IN ring_carrier (adele_ring k) /\
    (RESTRICTION (complex_embeddings k) (\e.
      --(((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$1$1)) e *
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$2$2)) e -
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$1$2)) e *
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$2$1)) e) /
      Cx(norm(((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
      (num->A->bool)->bool))^2^2))$1$1)) e *
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$2$2)) e -
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$1$2)) e *
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$2$1)) e)))) *
      cnj((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$2$1)) e) /
      Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
      norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$2$2)) e) pow
      2))),SND((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$1$2)) IN ring_carrier (adele_ring k) /\
      (RESTRICTION (complex_embeddings k) (\e.
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$2$1)) e /
      Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
      norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$2$2)) e) pow
      2))),SND((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$2$1)) IN ring_carrier (adele_ring k) /\
    (RESTRICTION (complex_embeddings k) (\e.
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$2$2)) e /
      Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
      norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$2$2)) e) pow
      2))),SND((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$2$2)) IN ring_carrier (adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) (RESTRICTION
    (complex_embeddings k) (\e.
    Cx(norm(((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$1$1)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)) e -
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$2)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) e)) /
    sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow
    2))),(ring_1(finite_adele_ring(ring_of_integers k)))) /\ ring_unit
    (adele_ring k) (RESTRICTION (complex_embeddings k) (\e.
    Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow
    2))),(ring_1(finite_adele_ring(ring_of_integers k))))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1;
                RING_UNIT_INFINITE_ADELE_RING] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    USE_THEN "pt" (MP_TAC o SPEC `e:A->complex`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC]) THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED; CX_INJ; REAL_LT_IMP_NZ; REAL_LT_DIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ring_mat2 (RESTRICTION (complex_embeddings (k:A ring)) (\e.
    ((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$1)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)) e -
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$2)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) e) /
    Cx(norm(((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$1$1)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)) e -
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$2)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) e))) *
    cnj((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)) e) /
    Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow
    2))),SND((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$1)) (RESTRICTION (complex_embeddings k) (\e.
    --(((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$1)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)) e -
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$2)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) e) /
    Cx(norm(((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$1$1)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)) e -
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$2)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) e)))) *
    cnj((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) e) /
    Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow
    2))),SND((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$2)) (RESTRICTION (complex_embeddings k) (\e.
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) e /
    Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow
    2))),SND((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) (RESTRICTION (complex_embeddings k) (\e.
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)) e /
    Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow
    2))),SND((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)):((((A->complex)->complex)#((A->bool)->(num->A->
    bool)#(num->A->bool)->bool))^2^2)) IN adelic_maximal_compact k` ASSUME_TAC
    THENL
   [REWRITE_TAC[adelic_maximal_compact; adelic_level_zero; IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `((lambda i j. SND((ring_mat2 (RESTRICTION (complex_embeddings (k:A ring))
       (\e.
       ((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2))$1$1)) e *
       (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2))$2$2)) e -
       (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2))$1$2)) e *
       (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2))$2$1)) e) /
       Cx(norm(((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
       (num->A->bool)->bool))^2^2))$1$1)) e *
       (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2))$2$2)) e -
       (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2))$1$2)) e *
       (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2))$2$1)) e))) *
       cnj((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
       A->bool)->bool))^2^2))$2$2)) e) /
       Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
       norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
       (num->A->bool)->bool))^2^2))$2$2)) e) pow
       2))),SND((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
       A->bool)->bool))^2^2))$1$1)) (RESTRICTION (complex_embeddings k) (\e.
       --(((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
       A->bool)->bool))^2^2))$1$1)) e *
       (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2))$2$2)) e -
       (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2))$1$2)) e *
       (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2))$2$1)) e) /
       Cx(norm(((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
       (num->A->bool)->bool))^2^2))$1$1)) e *
       (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2))$2$2)) e -
       (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2))$1$2)) e *
       (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2))$2$1)) e)))) *
       cnj((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
       A->bool)->bool))^2^2))$2$1)) e) /
       Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
       norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
       (num->A->bool)->bool))^2^2))$2$2)) e) pow
       2))),SND((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
       A->bool)->bool))^2^2))$1$2)) (RESTRICTION (complex_embeddings k) (\e.
       (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2))$2$1)) e /
       Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
       norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
       (num->A->bool)->bool))^2^2))$2$2)) e) pow
       2))),SND((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
       A->bool)->bool))^2^2))$2$1)) (RESTRICTION (complex_embeddings k) (\e.
       (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2))$2$2)) e /
       Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
       norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
       (num->A->bool)->bool))^2^2))$2$2)) e) pow
       2))),SND((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
       A->bool)->bool))^2^2))$2$2)):((((A->complex)->complex)#((A->bool)->
       (num->A->bool)#(num->A->bool)->bool))^2^2))$i$j)):(((A->bool)->(num->
       A->bool)#(num->A->bool)->bool))^2^2) =
      (lambda i j.
        SND((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2))$i$j))`
    SUBST1_TAC THENL
     [SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH;
               RING_MAT2_COMPONENT];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[adele_ring; GENERAL_LINEAR_GROUP_PROD_RING;
                  RING_MATRIX_MAP_MAT2] THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE; RING_MATRIX_MAT2;
                  RING_MATRIX_MAP_MAT2; COMPLEX_RING_MATRIX_DET_MAT2] THEN
      CONJ_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION_DEFINED] THEN
      USE_THEN "pt" (MP_TAC o SPEC `e:A->complex`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_ROW_ISOMETRY_MAT2] THEN
      DISCH_THEN(MP_TAC o el 6 o CONJUNCTS) THEN
      SMT_TAC[COMPLEX_NORM_0; REAL_ARITH `~(&0 = &1)`];
      X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
      REWRITE_TAC[MATRIX_LAMBDA_FST_MAT2; RING_MAT2_COMPONENT] THEN
      ASM_SIMP_TAC[RESTRICTION_DEFINED] THEN
      USE_THEN "pt" (MP_TAC o SPEC `e:A->complex`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(ACCEPT_TAC o last o CONJUNCTS)];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_mul (adele_ring (k:A ring)) (ring_matrix_mul
    (adele_ring k) (ring_mat2 (ring_1(adele_ring k)) ((RESTRICTION
    (complex_embeddings k) (\e.
    ((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$1)) e *
    cnj((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) e) +
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$2)) e *
    cnj((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)) e)) /
    (Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow 2)) *
    Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow
    2)))),(ring_0(finite_adele_ring(ring_of_integers k))))) (ring_0(adele_ring
    k)) (ring_1(adele_ring k))) (ring_mat2 ((RESTRICTION (complex_embeddings k)
    (\e.
    Cx(norm(((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$1$1)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)) e -
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$2)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) e)) /
    sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow
    2))),(ring_1(finite_adele_ring(ring_of_integers k))))) (ring_0(adele_ring
    k)) (ring_0(adele_ring k)) ((RESTRICTION (complex_embeddings k) (\e.
    Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow
    2))),(ring_1(finite_adele_ring(ring_of_integers k))))))) ((ring_mat2
    (RESTRICTION (complex_embeddings k) (\e.
    ((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$1)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)) e -
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$2)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) e) /
    Cx(norm(((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$1$1)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)) e -
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$2)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) e))) *
    cnj((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)) e) /
    Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow
    2))),SND((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$1)) (RESTRICTION (complex_embeddings k) (\e.
    --(((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$1)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)) e -
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$2)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) e) /
    Cx(norm(((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$1$1)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)) e -
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$2)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) e)))) *
    cnj((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) e) /
    Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow
    2))),SND((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$2)) (RESTRICTION (complex_embeddings k) (\e.
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) e /
    Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow
    2))),SND((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) (RESTRICTION (complex_embeddings k) (\e.
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)) e /
    Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow
    2))),SND((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)):((((A->complex)->complex)#((A->bool)->(num->A->
    bool)#(num->A->bool)->bool))^2^2))) =
    (h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2))`
  (LABEL_TAC "hmm") THENL
   [CONV_TAC SYM_CONV THEN
    GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN
    MP_TAC(ISPECL [`(adele_ring (k:A ring))`; `(RESTRICTION (complex_embeddings
      (k:A ring)) (\e.
      ((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$1$1)) e *
      cnj((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$2$1)) e) +
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$1$2)) e *
      cnj((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$2$2)) e)) /
      (Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
      norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$2$2)) e) pow 2)) *
      Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
      norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$2$2)) e) pow
      2)))),(ring_0(finite_adele_ring(ring_of_integers k))))`; `(RESTRICTION
      (complex_embeddings (k:A ring)) (\e.
      Cx(norm(((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
      (num->A->bool)->bool))^2^2))$1$1)) e *
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$2$2)) e -
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$1$2)) e *
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$2$1)) e)) /
      sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
      (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
      norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$2$2)) e) pow
      2))),(ring_1(finite_adele_ring(ring_of_integers k))))`; `(RESTRICTION
      (complex_embeddings (k:A ring)) (\e.
      Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
      norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$2$2)) e) pow
      2))),(ring_1(finite_adele_ring(ring_of_integers k))))`; `(RESTRICTION
      (complex_embeddings (k:A ring)) (\e.
      ((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$1$1)) e *
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$2$2)) e -
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$1$2)) e *
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$2$1)) e) /
      Cx(norm(((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
      (num->A->bool)->bool))^2^2))$1$1)) e *
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$2$2)) e -
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$1$2)) e *
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$2$1)) e))) *
      cnj((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$2$2)) e) /
      Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
      norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$2$2)) e) pow
      2))),SND((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$1$1))`; `(RESTRICTION (complex_embeddings (k:A
      ring)) (\e.
      --(((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$1$1)) e *
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$2$2)) e -
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$1$2)) e *
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$2$1)) e) /
      Cx(norm(((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
      (num->A->bool)->bool))^2^2))$1$1)) e *
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$2$2)) e -
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$1$2)) e *
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$2$1)) e)))) *
      cnj((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$2$1)) e) /
      Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
      norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$2$2)) e) pow
      2))),SND((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$1$2))`; `(RESTRICTION (complex_embeddings (k:A
      ring)) (\e.
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$2$1)) e /
      Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
      norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$2$2)) e) pow
      2))),SND((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$2$1))`;
                   `(RESTRICTION (complex_embeddings (k:A ring)) (\e.
                     (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->
                     bool)#(num->A->bool)->bool))^2^2))$2$2)) e /
                     Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->
                     bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))$2$1))
                     e) pow 2 +
                     norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->
                     A->bool)#(num->A->bool)->bool))^2^2))$2$2)) e) pow
                     2))),SND((h:((((A->complex)->complex)#((A->bool)->(num->
                     A->bool)#(num->A->bool)->bool))^2^2))$2$2))`]
                     GPS_BOREL_MAT2_MUL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC GPS_ADELE_EQ THEN EXISTS_TAC `k:A ring` THEN
    (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    (CONJ_TAC THENL [GPS_RING_MEMBER_TAC; ALL_TAC]) THEN
    (CONJ_TAC THENL
      [X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
       ASM_SIMP_TAC[ADELE_RING_FST_COMPONENTS] THEN
       ASM_SIMP_TAC[RESTRICTION_DEFINED] THEN
       USE_THEN "pt" (MP_TAC o SPEC `e:A->complex`) THEN
       (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
       DISCH_THEN(fun th ->
         MP_TAC(el 3 (CONJUNCTS th)) THEN MP_TAC(el 4 (CONJUNCTS th)) THEN
         MP_TAC(el 5 (CONJUNCTS th))) THEN
       REWRITE_TAC[CX_DIV] THEN CONV_TAC COMPLEX_FIELD;
       REWRITE_TAC[GPS_ADELE_COMPONENTS] THEN
       ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_ADD_RZERO; RING_1;
                    RING_0; RING_MUL]]);
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`(RESTRICTION (complex_embeddings (k:A ring)) (\e.
    ((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$1)) e *
    cnj((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) e) +
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$2)) e *
    cnj((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)) e)) /
    (Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow 2)) *
    Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow
    2)))),(ring_0(finite_adele_ring(ring_of_integers k))))`; `(RESTRICTION
    (complex_embeddings (k:A ring)) (\e.
    Cx(norm(((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$1$1)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)) e -
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$2)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) e)) /
    sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow
    2))),(ring_1(finite_adele_ring(ring_of_integers k))))`; `(RESTRICTION
    (complex_embeddings (k:A ring)) (\e.
    Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow
    2))),(ring_1(finite_adele_ring(ring_of_integers k))))`; `(ring_mat2
    (RESTRICTION (complex_embeddings (k:A ring)) (\e.
    ((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$1)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)) e -
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$2)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) e) /
    Cx(norm(((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$1$1)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)) e -
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$2)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) e))) *
    cnj((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)) e) /
    Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow
    2))),SND((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$1)) (RESTRICTION (complex_embeddings k) (\e.
    --(((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$1)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)) e -
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$2)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) e) /
    Cx(norm(((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$1$1)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)) e -
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$2)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) e)))) *
    cnj((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) e) /
    Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow
    2))),SND((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$2)) (RESTRICTION (complex_embeddings k) (\e.
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) e /
    Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow
    2))),SND((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) (RESTRICTION (complex_embeddings k) (\e.
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)) e /
    Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow
    2))),SND((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)):((((A->complex)->complex)#((A->bool)->(num->A->
    bool)#(num->A->bool)->bool))^2^2))`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(p1 /\ p2) /\ p3 ==> p1 /\ p2 /\ p3`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[AND_FORALL_THM; TAUT
     `(p ==> q) /\ (p ==> r) <=> p ==> q /\ r`] THEN
    X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RESTRICTION_DEFINED th]) THEN
    REWRITE_TAC[REAL_CX; RE_CX] THEN
    USE_THEN "pt" (MP_TAC o SPEC `e:A->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      ASSUME_TAC(el 0 (CONJUNCTS th)) THEN ASSUME_TAC(el 1 (CONJUNCTS th)) THEN
      ASSUME_TAC(el 2 (CONJUNCTS th))) THEN
    SUBGOAL_THEN
      `~((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$2$1)) e = Cx(&0) /\
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$2$2)) e = Cx(&0))` ASSUME_TAC THENL
     [STRIP_TAC THEN USE_THEN "dnz" (MP_TAC o SPEC `e:A->complex`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL];
      ALL_TAC] THEN
    MP_TAC(ISPECL
      [`(FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$1$1)) e`;
      `(FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$1$2)) e`;
      `(FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$2$1)) e`;
      `(FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$2$2)) e`]
      GPS_IWASAWA_WINDOW) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "sg" (MP_TAC o SPEC `e:A->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ABBREV_TAC `nn =
      sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
      (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
      norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$2$2)) e) pow 2)` THEN
    ABBREV_TAC `dn =
      norm(((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
      (num->A->bool)->bool))^2^2))$1$1)) e *
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$2$2)) e -
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$1$2)) e *
      (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2))$2$1)) e))` THEN
    ABBREV_TAC `sq =
      norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$2$1)) e) pow 2 +
      norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2))$2$2)) e) pow 2` THEN
    STRIP_TAC THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[SYM th])) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH
       `abs x <= abs y /\ &0 <= x ==> x <= abs y`) THEN
      REWRITE_TAC[REAL_LE_SQUARE_ABS; NORM_POS_LE] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `dn / nn / nn = dn / sq /\ dn / nn * nn = dn`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [MAP_EVERY UNDISCH_TAC [`nn pow 2 = sq`; `&0 < nn`] THEN
      CONV_TAC REAL_FIELD;
      ASM_SIMP_TAC[REAL_LT_DIV]];
    USE_THEN "hmm" (fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
  SUBGOAL_THEN
   `(ring_mat2 (ring_1(adele_ring (k:A ring))) ((RESTRICTION
     (complex_embeddings k) (\e.
     ((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2))$1$1)) e *
     cnj((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))^2^2))$2$1)) e) +
     (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2))$1$2)) e *
     cnj((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))^2^2))$2$2)) e)) /
     (Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->
     bool)#(num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
     norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))^2^2))$2$2)) e) pow 2)) *
     Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
     norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))^2^2))$2$2)) e) pow
     2)))),(ring_0(finite_adele_ring(ring_of_integers k))))) (ring_0(adele_ring
     k)) (ring_1(adele_ring
     k)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)) IN (group_carrier(general_linear_group(adele_ring k))) /\
     (ring_mat2 ((RESTRICTION (complex_embeddings k) (\e.
     Cx(norm(((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))^2^2))$1$1)) e *
     (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2))$2$2)) e -
     (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2))$1$2)) e *
     (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2))$2$1)) e)) /
     sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
     norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))^2^2))$2$2)) e) pow
     2))),(ring_1(finite_adele_ring(ring_of_integers k))))) (ring_0(adele_ring
     k)) (ring_0(adele_ring k)) ((RESTRICTION (complex_embeddings k) (\e.
     Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
     norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))^2^2))$2$2)) e) pow
     2))),(ring_1(finite_adele_ring(ring_of_integers
     k))))):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2)) IN (group_carrier(general_linear_group(adele_ring
     k)))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ring_matrix_mul (adele_ring (k:A ring)) (ring_mat2
    (ring_1(adele_ring k)) ((RESTRICTION (complex_embeddings k) (\e.
    ((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$1)) e *
    cnj((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) e) +
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$2)) e *
    cnj((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)) e)) /
    (Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow 2)) *
    Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow
    2)))),(ring_0(finite_adele_ring(ring_of_integers k))))) (ring_0(adele_ring
    k)) (ring_1(adele_ring k))) (ring_mat2 ((RESTRICTION (complex_embeddings k)
    (\e.
    Cx(norm(((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$1$1)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)) e -
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$2)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) e)) /
    sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow
    2))),(ring_1(finite_adele_ring(ring_of_integers k))))) (ring_0(adele_ring
    k)) (ring_0(adele_ring k)) ((RESTRICTION (complex_embeddings k) (\e.
    Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow
    2))),(ring_1(finite_adele_ring(ring_of_integers
    k)))))):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2)) IN (group_carrier(general_linear_group(adele_ring k)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
    GPS_GROUP_MEMBER_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_matrix_mul (adele_ring (k:A ring))
    (ring_mat2 (ring_1(adele_ring k)) ((RESTRICTION (complex_embeddings k) (\e.
    ((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$1)) e *
    cnj((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) e) +
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$2)) e *
    cnj((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)) e)) /
    (Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow 2)) *
    Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow
    2)))),(ring_0(finite_adele_ring(ring_of_integers k))))) (ring_0(adele_ring
    k)) (ring_1(adele_ring k))) (ring_mat2 ((RESTRICTION (complex_embeddings k)
    (\e.
    Cx(norm(((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$1$1)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)) e -
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$2)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) e)) /
    sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow
    2))),(ring_1(finite_adele_ring(ring_of_integers k))))) (ring_0(adele_ring
    k)) (ring_0(adele_ring k)) ((RESTRICTION (complex_embeddings k) (\e.
    Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow
    2))),(ring_1(finite_adele_ring(ring_of_integers
    k)))))):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2)`; `(ring_mat2 (RESTRICTION (complex_embeddings (k:A
    ring)) (\e.
    ((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$1)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)) e -
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$2)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) e) /
    Cx(norm(((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$1$1)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)) e -
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$2)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) e))) *
    cnj((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)) e) /
    Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow
    2))),SND((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$1)) (RESTRICTION (complex_embeddings k) (\e.
    --(((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$1)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)) e -
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$2)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) e) /
    Cx(norm(((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$1$1)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)) e -
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$2)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) e)))) *
    cnj((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) e) /
    Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow
    2))),SND((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$2)) (RESTRICTION (complex_embeddings k) (\e.
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) e /
    Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow
    2))),SND((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) (RESTRICTION (complex_embeddings k) (\e.
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)) e /
    Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow
    2))),SND((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)):((((A->complex)->complex)#((A->bool)->(num->A->
    bool)#(num->A->bool)->bool))^2^2))`]
    ADELIC_HEIGHT_MUL_MAXIMAL_COMPACT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_matrix_mul (adele_ring (k:A ring)) (ring_mat2
     (ring_1(adele_ring k)) ((RESTRICTION (complex_embeddings k) (\e.
     ((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2))$1$1)) e *
     cnj((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))^2^2))$2$1)) e) +
     (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2))$1$2)) e *
     cnj((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))^2^2))$2$2)) e)) /
     (Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->
     bool)#(num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
     norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))^2^2))$2$2)) e) pow 2)) *
     Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
     norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))^2^2))$2$2)) e) pow
     2)))),(ring_0(finite_adele_ring(ring_of_integers k))))) (ring_0(adele_ring
     k)) (ring_1(adele_ring k))) (ring_mat2 ((RESTRICTION (complex_embeddings
     k) (\e.
     Cx(norm(((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))^2^2))$1$1)) e *
     (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2))$2$2)) e -
     (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2))$1$2)) e *
     (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2))$2$1)) e)) /
     sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
     norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))^2^2))$2$2)) e) pow
     2))),(ring_1(finite_adele_ring(ring_of_integers k))))) (ring_0(adele_ring
     k)) (ring_0(adele_ring k)) ((RESTRICTION (complex_embeddings k) (\e.
     Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
     norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))^2^2))$2$2)) e) pow
     2))),(ring_1(finite_adele_ring(ring_of_integers
     k)))))):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2)`;
    `ring_matrix_1 (adele_ring (k:A
      ring)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2)`] ADELIC_HEIGHT_UPPER_TRIANGULAR_MUL) THEN
  MP_TAC(ISPECL [`(general_linear_group(adele_ring (k:A
    ring)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2)group)`; `ring_matrix_mul (adele_ring (k:A ring))
    (ring_mat2 (ring_1(adele_ring k)) ((RESTRICTION (complex_embeddings k) (\e.
    ((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$1)) e *
    cnj((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) e) +
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$2)) e *
    cnj((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)) e)) /
    (Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow 2)) *
    Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow
    2)))),(ring_0(finite_adele_ring(ring_of_integers k))))) (ring_0(adele_ring
    k)) (ring_1(adele_ring k))) (ring_mat2 ((RESTRICTION (complex_embeddings k)
    (\e.
    Cx(norm(((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$1$1)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)) e -
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$2)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) e)) /
    sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow
    2))),(ring_1(finite_adele_ring(ring_of_integers k))))) (ring_0(adele_ring
    k)) (ring_0(adele_ring k)) ((RESTRICTION (complex_embeddings k) (\e.
    Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow
    2))),(ring_1(finite_adele_ring(ring_of_integers
    k)))))):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2)`]
    GROUP_MUL_RID) THEN
  ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[ADELIC_HEIGHT_RING_MATRIX_1; REAL_MUL_RID] THEN
  MP_TAC(ISPECL [`(adele_ring (k:A ring))`; `(RESTRICTION (complex_embeddings
    (k:A ring)) (\e.
    ((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$1)) e *
    cnj((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) e) +
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$2)) e *
    cnj((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)) e)) /
    (Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow 2)) *
    Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow
    2)))),(ring_0(finite_adele_ring(ring_of_integers k))))`; `(RESTRICTION
    (complex_embeddings (k:A ring)) (\e.
    Cx(norm(((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$1$1)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$2)) e -
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$1$2)) e *
    (FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool))^2^2))$2$1)) e)) /
    sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow
    2))),(ring_1(finite_adele_ring(ring_of_integers k))))`; `(RESTRICTION
    (complex_embeddings (k:A ring)) (\e.
    Cx(sqrt(norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
    (num->A->bool)->bool))^2^2))$2$1)) e) pow 2 +
    norm((FST((h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
    A->bool)->bool))^2^2))$2$2)) e) pow
    2))),(ring_1(finite_adele_ring(ring_of_integers k))))`]
    GPS_UNIPOTENT_DIAG_MUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPEC `(general_linear_group(adele_ring (k:A
     ring)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2)group)` GROUP_ID) THEN
     REWRITE_TAC[GENERAL_LINEAR_GROUP];
    DISCH_THEN ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The Iwasawa form on a Siegel union; the decay of the periodized slice     *)
(* on Siegel sets.                                                           *)
(* ------------------------------------------------------------------------- *)

let GPS_SIEGEL_IWASAWA = prove
 (`!(k:A ring) t c u d1 d2
   (x:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
   bool))^2^2)).
     number_field k /\ &0 < d1 /\
     x IN siegel_union k t c u d1 d2
     ==> ?s a1 a2
       (ku:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)) x0.
           x0 IN t /\ ku IN adelic_maximal_compact k /\
           s IN ring_carrier (adele_ring k) /\ SND s =
             (ring_0(finite_adele_ring(ring_of_integers k))) /\
           (!e. e IN (complex_embeddings k) ==> norm(FST s e) <= abs u) /\
           ring_unit (adele_ring k) a1 /\ ring_unit (adele_ring k) a2 /\
           SND a1 = (ring_1(finite_adele_ring(ring_of_integers k))) /\ SND a2 =
             (ring_1(finite_adele_ring(ring_of_integers k))) /\
           (!e. e IN (complex_embeddings k)
                ==> real(FST a1 e) /\ &0 < Re(FST a1 e) /\
                    real(FST a2 e) /\ &0 < Re(FST a2 e) /\
                    c <= Re(FST a1 e) / Re(FST a2 e) /\
                    d1 <= Re(FST a1 e) * Re(FST a2 e) /\
                    Re(FST a1 e) * Re(FST a2 e) <= d2) /\
           x = ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k)
             (ring_matrix_mul (adele_ring k) (ring_mat2 (ring_1(adele_ring k))
             s (ring_0(adele_ring k)) (ring_1(adele_ring k))) (ring_mat2 a1
             (ring_0(adele_ring k)) (ring_0(adele_ring k)) a2)) ku) x0 /\
           adelic_height k (ring_matrix_mul (adele_ring k) (ring_matrix_mul
             (adele_ring k) (ring_mat2 (ring_1(adele_ring k)) s
             (ring_0(adele_ring k)) (ring_1(adele_ring k))) (ring_mat2 a1
             (ring_0(adele_ring k)) (ring_0(adele_ring k)) a2)) ku) =
           idele_norm k a1 / idele_norm k a2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[siegel_union; IN_UNIONS; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN
    `sx:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)->bool`
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN
       `x0:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))
     MP_TAC)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check
   (fun th -> is_eq(concl th) && is_var(lhs(concl th)))) THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)`
   (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:real`; `u:real`; `d1:real`; `d2:real`;
                 `h:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                   (num->A->bool)->bool))^2^2)`] GPS_CENTRE_CUT_IWASAWA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))` (X_CHOOSE_THEN
    `a1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))`
   (X_CHOOSE_THEN
     `a2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))` (X_CHOOSE_THEN
     `ku:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC
   [`s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))`;
     `a1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))`;
     `a2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))`;
     `ku:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)`;
     `x0:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)`] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check
   (fun th -> is_eq(concl th) && is_var(lhs(concl th)))) THEN
  ASM_REWRITE_TAC[]);;

let GPS_SLICE_DECAY = prove
 (`!(k:A ring) mA (w0:num->A) f t c u d1 d2 m.
     number_field k /\ haar_measure (ring_additive_group(adele_ring k))
       (adele_topology k) mA /\ free_basis (integer_ring,ring_of_integers k)
       (ring_of_int k) (extension_degree (subfield_generated k {},k) I) w0 /\
     is_factorizable_test_fn k f /\
     FINITE t /\ t SUBSET (group_carrier(general_linear_group(adele_ring k)))
       /\ &0 < c /\ &0 < d1
     ==> ?bd. !x y.
           x IN siegel_union k t c u d1 d2 /\ y IN
             (group_carrier(general_linear_group(adele_ring k)))
           ==> norm(family_sum (ring_carrier k)
                     (\b. f(group_mul (general_linear_group(adele_ring k))
                       (group_mul (general_linear_group(adele_ring k))
                       (group_inv (general_linear_group(adele_ring k)) x)
                       (ring_mat2 (ring_1(adele_ring k)) (adele_map k b)
                       (ring_0(adele_ring k)) (ring_1(adele_ring k)))) y)) -
                    Cx(inv(measure_value mA (adelic_box k w0))) *
                    measure_integral mA (\s. f(group_mul
                      (general_linear_group(adele_ring k)) (group_mul
                      (general_linear_group(adele_ring k)) (group_inv
                      (general_linear_group(adele_ring k)) x) (ring_mat2
                      (ring_1(adele_ring k)) s (ring_0(adele_ring k))
                      (ring_1(adele_ring k)))) y))) *
               (&1 + adelic_height k x) rpow m <= bd`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
     `mA:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)))measure_space`; `w0:num->A`;
     `f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)->complex`;
    `t:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)->bool`; `c:real`; `m:real`] GPS_SLICE_DECAY_IWASAWA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `bd:real` THEN
  DISCH_THEN(LABEL_TAC "main") THEN
  MAP_EVERY X_GEN_TAC
    [`x:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)`;
    `y:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
    `t:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))^2^2)->bool`; `c:real`; `u:real`; `d1:real`;
                 `d2:real`;
                   `x:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
                   (num->A->bool)->bool))^2^2)`] GPS_SIEGEL_IWASAWA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))` (X_CHOOSE_THEN
    `a1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
    bool))`
   (X_CHOOSE_THEN
     `a2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))` (X_CHOOSE_THEN
     `ku:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)`
     (X_CHOOSE_THEN
       `x0:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
           (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
             (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
               (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "re7")
                 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))))))))))))) THEN
  USE_THEN "main" MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`s:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))`;
     `a1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))`;
     `a2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))`;
     `ku:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)`;
     `x0:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2)`] THEN
  REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    USE_THEN "re7" (MP_TAC o SPEC `e:A->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

the_interface := cbd_gps_slice_saved_interface;;
