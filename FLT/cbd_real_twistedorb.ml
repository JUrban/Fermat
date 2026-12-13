(* ========================================================================= *)
(* Twisted centralizers and twisted orbital integrals on GL2(C) at the place *)
(* C over R (Langlands-Tunnell).                                             *)
(*                                                                           *)
(* Main theorems:                                                            *)
(*   CR_TWISTED_CENTRALIZER_DIAG, CR_TWISTED_CENTRALIZER_ROT  the twisted    *)
(*       centralizers (for complex conjugation) of diag(sqrt a1, sqrt a2)    *)
(*       and of sqrt r rot(th/2) are the images of the centralizers in       *)
(*       GL2(R) of their norms diag(a1,a2) and r rot th;                     *)
(*   GL2_COMPLEX_TWISTED_ORBITAL_INTEGRAL_SPLIT, .._ELLIPTIC  for a          *)
(*       continuous bi-U(2)-invariant function ph with compact support and   *)
(*       Haar measures mu of GL2(C) and nu of the twisted centralizer, the   *)
(*       twisted orbital integral of ph at these elements is                 *)
(*       mu(cbd_real_box_c) / nu(box of the centralizer) times the twisted   *)
(*       split transform over 4 |a1 - a2|, resp. the twisted elliptic        *)
(*       transform over 8 sin(th)^2.                                         *)
(*                                                                           *)
(* Method. A twisted orbital integral does not depend on the section         *)
(* function (IS_TWISTED_ORBITAL_INTEGRAL_ON_UNIQUE of twistedorbital.ml), so *)
(* one explicit section function suffices: a constant on a compact set z     *)
(* whose fibres {t | t x IN z} are translates of one box of the twisted      *)
(* centralizer (TWISTED_SECTION_FN_ON_INDICATOR; no coordinates on the       *)
(* centralizer are needed, only the invariance of nu). The integrand is      *)
(* right invariant under U(2), so the integral over GL2(C) is an integral    *)
(* over real^4 by CR_GL2C_HAAR_IWASAWA_EXP (cbd_real_iwasawa.ml), which is   *)
(* evaluated by elementary changes of variables and Fubini. In the elliptic  *)
(* case the element sqrt r rot(th/2) is carried to the element of the        *)
(* tree's twisted_elliptic_transform by a unitary matrix (CR_ELL_UNITARY),   *)
(* and the two summands of that transform agree because ph takes the same    *)
(* value at a matrix and at its conjugate transpose (CR_U2_BI_INVARIANT_     *)
(* ADJOINT, by an explicit polar decomposition).                             *)
(*                                                                           *)
(* The theorems on orbital integrals use CR_SU2_AVERAGE_U2 of                *)
(* cbd_real_twisted.ml (the mean over U(2) of a bi-U(2)-invariant function). *)
(*                                                                           *)
(* Part I (sections A to C) consists of general lemmas.                      *)
(* ========================================================================= *)

let cbd_real_twistedorb_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_real_defs.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_iwasawa.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_twisted.ml";;
type_invention_error := cbd_real_twistedorb_saved_tie;;

let cbd_real_twistedorb_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Part I. General lemmas.                                                   *)
(*                                                                           *)
(* A. More on complex 2 x 2 matrices, U(2) and the topological group GL2(C). *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_ROW_ISOMETRY_OF_ROWS = prove
 (`!(a:complex) (b:complex) (c:complex) (d:complex).
     a * cnj a + b * cnj b = Cx(&1) /\
     c * cnj c + d * cnj d = Cx(&1) /\
     a * cnj c + b * cnj d = Cx(&0)
     ==> complex_row_isometry (ring_mat2 a b c d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[COMPLEX_ROW_ISOMETRY_MAT2] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`norm(a * d - b * c:complex)`; `2`] REAL_POW_EQ_1_IMP) THEN
    REWRITE_TAC[REAL_ABS_NORM; ARITH_EQ] THEN DISCH_THEN MATCH_MP_TAC;
    REPEAT GEN_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  REWRITE_TAC[COMPLEX_EQ; COMPLEX_SQNORM; complex_mul; complex_add;
              complex_sub; complex_neg; cnj; CX_DEF; RE; IM] THEN
  CONV_TAC REAL_RING);;

let COMPLEX_RING_MATRIX_DET_MUL_2 = prove
 (`!(x:complex^2^2) (y:complex^2^2).
     ring_matrix_det complex_ring (ring_matrix_mul complex_ring x y) =
     ring_matrix_det complex_ring x * ring_matrix_det complex_ring y`,
  REWRITE_TAC[FORALL_RING_MAT2; COMPLEX_RING_MATRIX_MUL_MAT2;
              COMPLEX_RING_MATRIX_DET_MAT2] THEN
  REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING);;

let COMPLEX_ROW_ISOMETRY_NORM_DET = prove
 (`!k:complex^2^2.
     complex_row_isometry k ==> norm(ring_matrix_det complex_ring k) = &1`,
  SIMP_TAC[complex_row_isometry]);;

let CR_MATRIX_DET_2 = prove
 (`!m:complex^2^2.
     ring_matrix_det complex_ring m = m$1$1 * m$2$2 - m$1$2 * m$2$1`,
  REWRITE_TAC[FORALL_RING_MAT2; COMPLEX_RING_MATRIX_DET_MAT2;
              RING_MAT2_COMPONENT]);;

let CR_GL2C_DET_NZ = prove
 (`!x:complex^2^2.
     x IN group_carrier(general_linear_group complex_ring)
     ==> ~(ring_matrix_det complex_ring x = Cx(&0))`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2;
              COMPLEX_RING_MATRIX_DET_MAT2]);;

let CR_GL2C_CNJ_IN = prove
 (`!x:complex^2^2.
     x IN group_carrier(general_linear_group complex_ring)
     ==> ring_matrix_map cnj x IN
         group_carrier(general_linear_group complex_ring)`,
  REWRITE_TAC[FORALL_RING_MAT2; RING_MATRIX_MAP_MAT2;
              IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2] THEN
  REWRITE_TAC[GSYM CNJ_MUL; GSYM CNJ_SUB; CNJ_EQ_0]);;

let CR_GL2C_CNJ_MUL = prove
 (`!(x:complex^2^2) (y:complex^2^2).
     ring_matrix_map cnj (ring_matrix_mul complex_ring x y) =
     ring_matrix_mul complex_ring (ring_matrix_map cnj x)
                                  (ring_matrix_map cnj y)`,
  REWRITE_TAC[FORALL_RING_MAT2; RING_MATRIX_MAP_MAT2;
              COMPLEX_RING_MATRIX_MUL_MAT2; CNJ_ADD; CNJ_MUL]);;

let CR_GL2C_MUL_RCANCEL_INV = prove
 (`!(u:complex^2^2) (w:complex^2^2) (z:complex^2^2).
     z IN group_carrier(general_linear_group complex_ring)
     ==> (ring_matrix_mul complex_ring u (ring_matrix_inv complex_ring z) = w
       <=>
          u = ring_matrix_mul complex_ring w z)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(SUBST1_TAC o SYM); DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM COMPLEX_RING_MATRIX_MUL_ASSOC_2] THEN
  ASM_SIMP_TAC[CR_GL2C_MUL_LINV; CR_GL2C_MUL_LID]);;

let CR_GL2C_MUL_LCANCEL_INV = prove
 (`!(u:complex^2^2) (v:complex^2^2) (w:complex^2^2) (z:complex^2^2).
     z IN group_carrier(general_linear_group complex_ring)
     ==> (ring_matrix_mul complex_ring
            (ring_matrix_mul complex_ring (ring_matrix_inv complex_ring z) u) v
              =
          w <=>
          ring_matrix_mul complex_ring u v = ring_matrix_mul complex_ring z
            w)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(SUBST1_TAC o SYM);
    DISCH_TAC THEN REWRITE_TAC[GSYM COMPLEX_RING_MATRIX_MUL_ASSOC_2] THEN
    ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[COMPLEX_RING_MATRIX_MUL_ASSOC_2] THEN
  ASM_SIMP_TAC[CR_GL2C_MUL_LINV; CR_GL2C_MUL_LID]);;

let CR_GL2C_INV_MUL = prove
 (`!(x:complex^2^2) (y:complex^2^2).
     x IN group_carrier(general_linear_group complex_ring) /\
     y IN group_carrier(general_linear_group complex_ring)
     ==> ring_matrix_inv complex_ring (ring_matrix_mul complex_ring x y) =
         ring_matrix_mul complex_ring (ring_matrix_inv complex_ring y)
                                      (ring_matrix_inv complex_ring x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`general_linear_group complex_ring:(complex^2^2)group`;
                 `x:complex^2^2`; `y:complex^2^2`] GROUP_INV_MUL) THEN
  ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP]);;

let CR_GL2C_CNJ_HOMOMORPHISM = prove
 (`group_homomorphism (general_linear_group complex_ring,general_linear_group
   complex_ring) (ring_matrix_map cnj:complex^2^2->complex^2^2)`,
  MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
  REWRITE_TAC[RING_HOMOMORPHISM_CNJ]);;

let CR_GL2C_CNJ_CONTINUOUS = prove
 (`continuous_map (general_linear_topology complex_ring
   euclidean,general_linear_topology complex_ring euclidean) (ring_matrix_map
   cnj:complex^2^2->complex^2^2)`,
  SUBGOAL_THEN
   `(ring_matrix_map cnj:complex^2^2->complex^2^2) =
    \x. ring_mat2 (cnj(x$1$1)) (cnj(x$1$2)) (cnj(x$2$1)) (cnj(x$2$2))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; FORALL_RING_MAT2; RING_MATRIX_MAP_MAT2;
                RING_MAT2_COMPONENT];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_INTO_GENERAL_LINEAR_COMPLEX_MAT2 THEN
  STRIP_ASSUME_TAC CR_GL2C_ENTRY_CONTINUOUS THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_CNJ] THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; FORALL_RING_MAT2;
              IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2; RING_MAT2_COMPONENT;
              GSYM CNJ_MUL; GSYM CNJ_SUB; CNJ_EQ_0]);;

let CR_GL2C_LEFT_TRANSLATE_COMPACT = prove
 (`!(a:complex^2^2) k.
     a IN group_carrier(general_linear_group complex_ring) /\ compact_in
       (general_linear_topology complex_ring euclidean) k
     ==> compact_in (general_linear_topology complex_ring euclidean)
           (IMAGE (\y. ring_matrix_mul complex_ring a y) k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
  EXISTS_TAC `general_linear_topology complex_ring
    euclidean:(complex^2^2)topology` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
  ASM_REWRITE_TAC[CR_GL2C_TOPOLOGICAL_GROUP; CONTINUOUS_MAP_ID;
                  CONTINUOUS_MAP_CONST; TOPSPACE_GENERAL_LINEAR_TOPOLOGY]);;

(* Bounds for the entries of the elements of a compact subset of GL2(C),    *)
(* and of the points where a function with compact support does not vanish.  *)
let CR_COMPACT_ENTRY_BOUND = prove
 (`!s:complex^2^2->bool.
     compact_in (general_linear_topology complex_ring euclidean) s
     ==> ?B. &0 < B /\
             !x. x IN s
                 ==> norm(x$1$1) <= B /\ norm(x$1$2) <= B /\
                     norm(x$2$1) <= B /\ norm(x$2$2) <= B`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!f:complex^2^2->complex.
       continuous_map
        (general_linear_topology complex_ring euclidean,euclidean) f
       ==> ?b. &0 < b /\ !x. x IN s ==> norm(f x) <= b`
  (LABEL_TAC "bd") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`general_linear_topology complex_ring euclidean:(complex^2^2)topology`;
      `euclidean:(complex)topology`; `f:complex^2^2->complex`;
      `s:complex^2^2->bool`] IMAGE_COMPACT_IN) THEN
    ASM_REWRITE_TAC[COMPACT_IN_EUCLIDEAN] THEN
    DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  STRIP_ASSUME_TAC CR_GL2C_ENTRY_CONTINUOUS THEN
  USE_THEN "bd" (MP_TAC o SPEC `\x:complex^2^2. x$1$1`) THEN
  USE_THEN "bd" (MP_TAC o SPEC `\x:complex^2^2. x$1$2`) THEN
  USE_THEN "bd" (MP_TAC o SPEC `\x:complex^2^2. x$2$1`) THEN
  REMOVE_THEN "bd" (MP_TAC o SPEC `\x:complex^2^2. x$2$2`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b4:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `b3:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `b2:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b1 + b2 + b3 + b4:real` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `x:complex^2^2` THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `x:complex^2^2` o
    check (is_forall o concl))) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let CR_COMPACT_SUPPORT_ENTRY_BOUND = prove
 (`!ph:complex^2^2->real^N.
     compact_in (general_linear_topology complex_ring euclidean)
       (general_linear_topology complex_ring euclidean closure_of
        {x | ~(ph x = vec 0)})
     ==> ?B. &0 < B /\
             !x. x IN group_carrier(general_linear_group complex_ring) /\
                 ~(ph x = vec 0)
                 ==> norm(x$1$1) <= B /\ norm(x$1$2) <= B /\
                     norm(x$2$1) <= B /\ norm(x$2$2) <= B`,
  GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC o
    MATCH_MP CR_COMPACT_ENTRY_BOUND) THEN
  EXISTS_TAC `B:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:complex^2^2` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[SUBSET] CLOSURE_OF_SUBSET_INTER) THEN
  ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM; TOPSPACE_GENERAL_LINEAR_TOPOLOGY]);;

let CR_OPEN_IN_SUBTOPOLOGY_GL2C_INTERVAL = prove
 (`!(h:complex^2^2->bool) (c:complex^2^2->real) a b.
     h SUBSET group_carrier(general_linear_group complex_ring) /\
     continuous_map
       (general_linear_topology complex_ring euclidean,euclideanreal) c
     ==> open_in (subtopology (general_linear_topology complex_ring euclidean)
       h)
                 {t | t IN h /\ a < c t /\ c t < b}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
  EXISTS_TAC
   `{t | t IN topspace(general_linear_topology complex_ring euclidean) /\
         (c:complex^2^2->real) t IN real_interval(a,b)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `euclideanreal` THEN
    ASM_REWRITE_TAC[GSYM REAL_OPEN_IN; REAL_OPEN_REAL_INTERVAL];
    REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_REAL_INTERVAL;
                TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    ASM SET_TAC[]]);;

(* Entries of k1 g k2 for unitary k1, k2.                                    *)
let CR_U2_CONJ_ENTRY_BOUND =
  let lem1 = prove
   (`!p v c. norm p <= &1 /\ norm v <= c ==> norm(p * v:complex) <= c`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[NORM_POS_LE]) in
  let lem2 = prove
   (`!p q v1 v2 e B.
       norm p <= &1 /\ norm q <= &1 /\ norm e <= &1 /\
       norm v1 <= B /\ norm v2 <= B
       ==> norm((p * v1 + q * v2) * e:complex) <= &2 * B`,
    REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
    MATCH_MP_TAC lem1 THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NORM_TRIANGLE_LE THEN
    MATCH_MP_TAC(REAL_ARITH `u <= B /\ v <= B ==> u + v <= &2 * B`) THEN
    CONJ_TAC THEN MATCH_MP_TAC lem1 THEN ASM_REWRITE_TAC[]) in
  let lem4 = prove
   (`!a b e f x y z w B.
       norm a <= &1 /\ norm b <= &1 /\ norm e <= &1 /\ norm f <= &1 /\
       norm x <= B /\ norm y <= B /\ norm z <= B /\ norm w <= B
       ==> norm((a * x + b * y) * e + (a * z + b * w) * f:complex) <= &4 * B`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NORM_TRIANGLE_LE THEN
    MATCH_MP_TAC(REAL_ARITH
     `u <= &2 * B /\ v <= &2 * B ==> u + v <= &4 * B`) THEN
    CONJ_TAC THEN MATCH_MP_TAC lem2 THEN ASM_REWRITE_TAC[]) in
  prove
   (`!(k1:complex^2^2) (k2:complex^2^2) (g:complex^2^2) B.
       complex_row_isometry k1 /\ complex_row_isometry k2 /\
       norm(g$1$1) <= B /\ norm(g$1$2) <= B /\
       norm(g$2$1) <= B /\ norm(g$2$2) <= B
       ==> norm((ring_matrix_mul complex_ring
                   (ring_matrix_mul complex_ring k1 g) k2)$1$2) <= &4 * B /\
           norm((ring_matrix_mul complex_ring
                   (ring_matrix_mul complex_ring k1 g) k2)$2$1) <= &4 * B /\
           norm((ring_matrix_mul complex_ring
                   (ring_matrix_mul complex_ring k1 g) k2)$2$2) <= &4 * B`,
    REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT;
                COMPLEX_RING_MATRIX_MUL_MAT2] THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (STRIP_ASSUME_TAC o MATCH_MP COMPLEX_ROW_ISOMETRY_ENTRY_BOUNDS)
     (CONJUNCTS_THEN2
       (STRIP_ASSUME_TAC o MATCH_MP COMPLEX_ROW_ISOMETRY_ENTRY_BOUNDS)
       STRIP_ASSUME_TAC)) THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC lem4 THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* B. Measurable indicator functions, functions with compact support, Haar   *)
(* measures of closed subgroups, twisted section functions.                  *)
(* ------------------------------------------------------------------------- *)

(* ASM_REAL_ARITH_TAC without the assumptions that contain a bound         *)
(* variable (abbreviations of functions and sets, quantified facts), on      *)
(* which REAL_ARITH can fail.                                                *)
let CR_ASM_ARITH_TAC =
  REPEAT(FIRST_X_ASSUM(MP_TAC o check
   (fun th -> not(can (find_term is_abs) (concl th))))) THEN
  REAL_ARITH_TAC;;

let BOREL_MEASURABLE_MAP_INDICATOR_REAL =
  let cin = prove
   (`!p (a:real) b u.
       (if p then a else b) IN u <=> p /\ a IN u \/ ~p /\ b IN u`,
    REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]) in
  prove
 (`!top (s:A->bool) (a:real) b.
     borel_in top s
     ==> borel_measurable_map (top,euclideanreal)
           (\x. if x IN s then a else b)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[borel_measurable_map; TOPSPACE_EUCLIDEANREAL; IN_UNIV] THEN
  X_GEN_TAC `u:real->bool` THEN DISCH_TAC THEN REWRITE_TAC[cin] THEN
  MAP_EVERY ASM_CASES_TAC [`(a:real) IN u`; `(b:real) IN u`] THEN
  ASM_REWRITE_TAC[TAUT `p \/ ~p <=> T`] THEN
  REWRITE_TAC[SET_RULE `{x:A | x IN t /\ x IN s} = t INTER s`;
              SET_RULE `{x:A | x IN t /\ ~(x IN s)} = t DIFF s`;
              SET_RULE `{x:A | x IN t} = t`; EMPTY_GSPEC] THEN
  ASM_SIMP_TAC[BOREL_IN_INTER; BOREL_IN_DIFF; BOREL_IN_TOPSPACE;
               BOREL_IN_EMPTY]);;

let CONTINUOUS_MAP_COMPACT_SUPPORT_BOUNDED = prove
 (`!(top:A topology) (psi:A->real^N).
      continuous_map (top,euclidean) psi /\
      compact_in top (top closure_of {x | ~(psi x = vec 0)})
      ==> ?C. !x. x IN topspace top ==> norm(psi x) <= C`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `compact(IMAGE (psi:A->real^N) (top closure_of {x:A | ~(psi x = vec 0)}))`
  MP_TAC THENL
   [REWRITE_TAC[GSYM COMPACT_IN_EUCLIDEAN] THEN
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `B:real` THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(psi:A->real^N) x = vec 0` THENL
   [ASM_REWRITE_TAC[NORM_0] THEN ASM_REAL_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`top:A topology`; `{x:A | ~(psi x = vec 0:real^N)}`]
      CLOSURE_OF_SUBSET_INTER) THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN ASM_MESON_TAC[]]);;

(* A twisted section function that is a constant on a compact set z: the     *)
(* fibres {t | t x IN z} are translates of one box of the twisted            *)
(* centralizer.                                                              *)
let TWISTED_SECTION_FN_ON_INDICATOR = prove
 (`!(G:A group) top (s:A->A) (d:A) (h:A->bool) nu (psi:A->real^N)
    (z:A->bool) (kb:A->bool).
     hausdorff_space top /\ h subgroup_of G /\
     haar_measure (subgroup_generated G h) (subtopology top h) nu /\
     compact_in top z /\
     kb SUBSET h /\ kb IN measure_finite nu /\ &0 < measure_value nu kb /\
     (!x. x IN group_carrier G /\
          ~(psi(group_mul G (group_inv G x) (group_mul G d (s x))) = vec 0)
          ==> ?a. a IN h /\
                  !t. t IN h
                      ==> (group_mul G t x IN z <=> group_mul G a t IN kb))
     ==> twisted_section_fn_on G top s d nu psi
           (\x. if x IN z then inv(measure_value nu kb) else &0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[twisted_section_fn_on] THEN
  SUBGOAL_THEN `closed_in top (z:A->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE; REAL_LE_REFL];
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_INDICATOR_REAL THEN
    ASM_SIMP_TAC[CLOSED_IMP_BOREL_IN];
    MATCH_MP_TAC CLOSED_COMPACT_IN THEN EXISTS_TAC `z:A->bool` THEN
    ASM_REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN
    MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `left_invariant_measure (subgroup_generated (G:A group) h) nu`
    MP_TAC THENL
     [UNDISCH_TAC
       `haar_measure (subgroup_generated (G:A group) h)
                     (subtopology top h) nu` THEN
      SIMP_TAC[haar_measure];
      ALL_TAC] THEN
    REWRITE_TAC[LEFT_INVARIANT_MEASURE_PREIMAGE] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (MP_TAC o SPECL [`a:A`; `kb:A->bool`])) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`nu:A measure_space`;
      `\t:A. if group_mul G t x IN z
             then inv(measure_value nu (kb:A->bool)) else &0`;
      `\t:A. if t IN {t | t IN h /\ group_mul G a t IN kb}
             then inv(measure_value nu (kb:A->bool)) else &0`]
     MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `t:A` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    MP_TAC(ISPECL
     [`nu:A measure_space`; `{t:A | t IN h /\ group_mul G a t IN kb}`;
      `inv(measure_value nu (kb:A->bool))`]
     MEASURE_REAL_INTEGRAL_INDICATOR_CONST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_MUL_LINV THEN
    ASM_REAL_ARITH_TAC]);;

(* A compact subset of a closed subgroup with nonempty interior has finite   *)
(* positive Haar measure.                                                    *)
let HAAR_MEASURE_SUBGROUP_COMPACT_FINITE_POS = prove
 (`!(G:A group) top (h:A->bool) nu kb u.
     haar_measure (subgroup_generated G h) (subtopology top h) nu /\
     compact_in top kb /\ kb SUBSET h /\
     open_in (subtopology top h) u /\ ~(u = {}) /\ u SUBSET kb
     ==> kb IN measure_finite nu /\ &0 < measure_value nu kb`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[radon_measure] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "bor")
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "cpt")
       (K ALL_TAC))))) THEN
  SUBGOAL_THEN `(kb:A->bool) IN measure_finite nu` ASSUME_TAC THENL
   [REMOVE_THEN "cpt" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(u:A->bool) IN measure_sets nu` ASSUME_TAC THENL
   [REMOVE_THEN "bor" MATCH_MP_TAC THEN ASM_SIMP_TAC[OPEN_IMP_BOREL_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:A->bool) IN measure_finite nu` ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN EXISTS_TAC `kb:A->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subgroup_generated (G:A group) h`;
                 `subtopology (top:A topology) h`; `nu:A measure_space`;
                 `u:A->bool`] HAAR_MEASURE_OPEN_POS) THEN
  ASM_REWRITE_TAC[measure_null] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`nu:A measure_space`; `u:A->bool`; `kb:A->bool`]
    MEASURE_VALUE_MONO) THEN
  MP_TAC(ISPECL [`nu:A measure_space`; `u:A->bool`] MEASURE_VALUE_POS) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* The integral of a function over a left translate.                         *)
let HAAR_MEASURE_INTEGRAL_LEFT_TRANSLATE = prove
 (`!(G:A group) top mu (f:A->real^N) a.
     haar_measure G top mu /\ a IN group_carrier G
     ==> measure_integral mu (\x. f(group_mul G a x)) = measure_integral mu f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
             CONJUNCT2) THEN
  REWRITE_TAC[left_invariant_measure] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`group_mul (G:A group) a`; `group_carrier (G:A group)`;
                 `mu:A measure_space`; `f:A->real^N`]
    MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ASM_SIMP_TAC[GROUP_MUL; o_DEF] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN REFL_TAC);;

(* Doubling: a set of finite measure and a disjoint translate of it.         *)
let HAAR_MEASURE_DISJOINT_TRANSLATE_UNION = prove
 (`!(G:A group) top (h:A->bool) nu a s.
     h subgroup_of G /\
     haar_measure (subgroup_generated G h) (subtopology top h) nu /\
     a IN h /\ s SUBSET h /\ s IN measure_finite nu /\
     DISJOINT s {t | t IN h /\ group_mul G a t IN s}
     ==> (s UNION {t | t IN h /\ group_mul G a t IN s}) IN measure_finite nu /\
         measure_value nu (s UNION {t | t IN h /\ group_mul G a t IN s}) =
         &2 * measure_value nu s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `left_invariant_measure (subgroup_generated (G:A group) h) nu`
  MP_TAC THENL
   [UNDISCH_TAC
     `haar_measure (subgroup_generated (G:A group) h)
                   (subtopology top h) nu` THEN
    SIMP_TAC[haar_measure];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_INVARIANT_MEASURE_PREIMAGE] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED] THEN
  DISCH_THEN(MP_TAC o SPECL [`a:A`; `s:A->bool`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MEASURE_FINITE_UNION; MEASURE_VALUE_DISJOINT_UNION] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* C. Integrals over real^N and elementary real and complex facts.           *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTELY_INTEGRABLE_COMPACT_SUPPORT_INTERVAL = prove
 (`!(f:real^M->real^N) a b.
      f continuous_on interval[a,b] /\
      (!x. ~(x IN interval[a,b]) ==> f x = vec 0)
      ==> f absolutely_integrable_on (:real^M) /\
          integral (:real^M) f = integral (interval[a,b]) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x. if x IN interval[a,b] then (f:real^M->real^N) x else vec 0) = f`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:real^M->real^N`; `interval[a:real^M,b]`]
    ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV) THEN
  MP_TAC(ISPECL [`f:real^M->real^N`; `interval[a:real^M,b]`]
    INTEGRAL_RESTRICT_UNIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_CONTINUOUS]);;

let REAL4_HAS_INTEGRAL_PRODUCT_1_3 =
  let pc = prove
   (`!(x:real^1) (y:real^3).
       (lambda i. (pastecart x y)$I i):real^4 =
       vector[drop x; y$1; y$2; y$3]`,
    REPEAT GEN_TAC THEN
    SIMP_TAC[CART_EQ; DIMINDEX_4; FORALL_4; LAMBDA_BETA; VECTOR_4; ARITH;
             I_THM; pastecart; DIMINDEX_FINITE_SUM; DIMINDEX_1; DIMINDEX_3;
             drop] THEN
    CONV_TAC NUM_REDUCE_CONV) in
  let dimeq = prove
   (`dimindex(:(1,3)finite_sum) = dimindex(:4)`,
    REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_1; DIMINDEX_3; DIMINDEX_4] THEN
    ARITH_TAC) in
  let im = prove
   (`IMAGE (\x:real^(1,3)finite_sum. (lambda i. x$I i):real^4) UNIV = UNIV`,
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV; I_THM] THEN
    X_GEN_TAC `y:real^4` THEN
    EXISTS_TAC `(lambda i. (y:real^4)$i):real^(1,3)finite_sum` THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_FINITE_SUM; DIMINDEX_1;
             DIMINDEX_3; DIMINDEX_4; ARITH]) in
  let v3 = prove
   (`!y:real^3. vector[y$1; y$2; y$3] = y`,
    SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3]) in
  prove
   (`!(g:real^1->real) (h:real^3->real^P).
       (\x. lift(g x)) absolutely_integrable_on (:real^1) /\
       h absolutely_integrable_on (:real^3)
       ==> ((\p:real^4. g(lift(p$1)) % h(vector[p$2; p$3; p$4]))
            has_integral
            (drop(integral (:real^1) (\x. lift(g x))) % integral (:real^3) h))
           (:real^4)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\p:real^4. (g:real^1->real)(lift(p$1)) %
                  (h:real^3->real^P)(vector[p$2; p$3; p$4])`;
      `(:real^(1,3)finite_sum)`;
      `drop(integral (:real^1) (\x. lift((g:real^1->real) x))) %
       integral (:real^3) (h:real^3->real^P)`;
      `I:num->num`] HAS_INTEGRAL_TWIZZLE_EQ) THEN
    REWRITE_TAC[dimeq; PERMUTES_I; im] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`\u:real^1 v:real^P. drop u % v`;
      `\x:real^1. lift((g:real^1->real) x)`; `h:real^3->real^P`;
      `(:real^1)`; `(:real^3)`] HAS_DOUBLE_INTEGRAL_PCROSS) THEN
    ASM_REWRITE_TAC[UNIV_PCROSS_UNIV; LIFT_DROP] THEN ANTS_TAC THENL
     [REWRITE_TAC[bilinear; linear; DROP_ADD; DROP_CMUL] THEN
      REPEAT STRIP_TAC THEN VECTOR_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; FORALL_PASTECART; FSTCART_PASTECART;
                SNDCART_PASTECART; pc; VECTOR_4; LIFT_DROP; v3]);;

let REAL3_FUBINI_ABSOLUTELY_INTEGRABLE_1_2 =
  let pc = prove
   (`!(x:real^1) (y:real^2).
       (lambda i. (pastecart x y)$I i):real^3 = vector[drop x; y$1; y$2]`,
    REPEAT GEN_TAC THEN
    SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; LAMBDA_BETA; VECTOR_3; ARITH;
             I_THM; pastecart; DIMINDEX_FINITE_SUM; DIMINDEX_1; DIMINDEX_2;
             drop] THEN
    CONV_TAC NUM_REDUCE_CONV) in
  let dimeq = prove
   (`dimindex(:(1,2)finite_sum) = dimindex(:3)`,
    REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_1; DIMINDEX_2; DIMINDEX_3] THEN
    ARITH_TAC) in
  let im = prove
   (`IMAGE (\x:real^(1,2)finite_sum. (lambda i. x$I i):real^3) UNIV = UNIV`,
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV; I_THM] THEN
    X_GEN_TAC `y:real^3` THEN
    EXISTS_TAC `(lambda i. (y:real^3)$i):real^(1,2)finite_sum` THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_FINITE_SUM; DIMINDEX_1;
             DIMINDEX_2; DIMINDEX_3; ARITH]) in
  prove
   (`!f:real^3->real^P.
       f absolutely_integrable_on (:real^3)
       ==> ((\p:real^1. integral (:real^2)
                 (\u:real^2. f(vector[drop p; u$1; u$2])))
            has_integral integral (:real^3) f) (:real^1)`,
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:real^3->real^P`; `(:real^(1,2)finite_sum)`;
                   `I:num->num`] ABSOLUTELY_INTEGRABLE_TWIZZLE_EQ) THEN
    MP_TAC(ISPECL [`f:real^3->real^P`; `(:real^(1,2)finite_sum)`;
                   `I:num->num`] INTEGRAL_TWIZZLE_EQ) THEN
    REWRITE_TAC[dimeq; PERMUTES_I; im] THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP FUBINI_ABSOLUTELY_INTEGRABLE) THEN
    ASM_REWRITE_TAC[pc] THEN SIMP_TAC[]);;

let CR_REAL_EXP_GE_1 = prove
 (`!s. &1 <= exp s <=> &0 <= s`,
  GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM REAL_EXP_0] THEN
  REWRITE_TAC[REAL_EXP_MONO_LE]);;

let CR_SIN_HALF_NZ = prove
 (`!th. ~(sin th = &0) ==> ~(sin(th / &2) = &0)`,
  GEN_TAC THEN REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
  MP_TAC(SPEC `th / &2` SIN_DOUBLE) THEN
  ASM_REWRITE_TAC[REAL_ARITH `&2 * th / &2 = th`; REAL_MUL_LZERO;
                  REAL_MUL_RZERO]);;

let CR_CEXP_HALF_ANGLE = prove
 (`!x. cexp(Cx x * ii) = Cx(cos x) + ii * Cx(sin x) /\
       cexp(--(Cx x * ii)) = Cx(cos x) - ii * Cx(sin x)`,
  GEN_TAC THEN
  REWRITE_TAC[COMPLEX_RING `Cx x * ii = ii * Cx x`;
              COMPLEX_RING `--(ii * Cx x) = ii * --Cx x`] THEN
  REWRITE_TAC[CEXP_EULER; CCOS_NEG; CSIN_NEG; GSYM CX_COS; GSYM CX_SIN] THEN
  CONV_TAC COMPLEX_RING);;

let CR_NORM2_ANNULUS = prove
 (`!x:real^2.
     x IN cball(vec 0,exp(&1)) DIFF ball(vec 0,&1) <=>
     &1 <= x$1 pow 2 + x$2 pow 2 /\ x$1 pow 2 + x$2 pow 2 <= exp(&2)`,
  GEN_TAC THEN REWRITE_TAC[IN_DIFF; IN_CBALL_0; IN_BALL_0; REAL_NOT_LT] THEN
  SUBGOAL_THEN `(x:real^2)$1 pow 2 + x$2 pow 2 = norm x pow 2` SUBST1_TAC THENL
   [REWRITE_TAC[NORM_POW_2; DOT_2] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `exp(&2) = exp(&1) pow 2` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_N] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&1`; `norm(x:real^2)`] REAL_LE_SQUARE_ABS) THEN
  MP_TAC(SPECL [`norm(x:real^2)`; `exp(&1)`] REAL_LE_SQUARE_ABS) THEN
  MP_TAC(SPEC `&1` REAL_EXP_POS_LT) THEN
  MP_TAC(ISPEC `x:real^2` NORM_POS_LE) THEN
  REWRITE_TAC[REAL_POW_ONE] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Part II. Twisted centralizers and twisted orbital integrals on GL2(C).    *)
(*                                                                           *)
(* D. Twisted conjugation x |-> x^-1 d cnj(x) on GL2(C); uniqueness of the   *)
(* twisted orbital integral; bi-U(2)-invariant functions and the adjoint.    *)
(* ------------------------------------------------------------------------- *)

(* The twisted centralizer in the form of are_matching_on and in the form    *)
(* of IS_TWISTED_ORBITAL_INTEGRAL_ON_UNIQUE.                                 *)
let CR_TWISTED_CENTRALIZER_FORMS = prove
 (`!d:complex^2^2.
     {x | x IN group_carrier(general_linear_group complex_ring) /\
          group_mul (general_linear_group complex_ring)
            (group_mul (general_linear_group complex_ring)
               (group_inv (general_linear_group complex_ring) x) d)
            (ring_matrix_map cnj x) = d} =
     {t | t IN group_carrier(general_linear_group complex_ring) /\
          group_mul (general_linear_group complex_ring)
            (group_mul (general_linear_group complex_ring) t d)
            (group_inv (general_linear_group complex_ring)
               (ring_matrix_map cnj t)) = d}`,
  GEN_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  X_GEN_TAC `x:complex^2^2` THEN
  ASM_CASES_TAC
   `(x:complex^2^2) IN group_carrier(general_linear_group complex_ring)` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CR_GL2C_CNJ_IN) THEN
  ASM_SIMP_TAC[CR_GL2C_MUL_LCANCEL_INV; CR_GL2C_MUL_RCANCEL_INV] THEN
  MATCH_ACCEPT_TAC EQ_SYM_EQ);;

let CR_TWISTED_CONJ_RMUL = prove
 (`!(d:complex^2^2) (x:complex^2^2) (k:complex^2^2).
     x IN group_carrier(general_linear_group complex_ring) /\
     k IN group_carrier(general_linear_group complex_ring)
     ==> ring_matrix_mul complex_ring
           (ring_matrix_inv complex_ring (ring_matrix_mul complex_ring x k))
           (ring_matrix_mul complex_ring d
              (ring_matrix_map cnj (ring_matrix_mul complex_ring x k))) =
         ring_matrix_mul complex_ring
           (ring_matrix_mul complex_ring (ring_matrix_inv complex_ring k)
              (ring_matrix_mul complex_ring (ring_matrix_inv complex_ring x)
                 (ring_matrix_mul complex_ring d (ring_matrix_map cnj x))))
           (ring_matrix_map cnj k)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CR_GL2C_INV_MUL; CR_GL2C_CNJ_MUL] THEN
  REWRITE_TAC[COMPLEX_RING_MATRIX_MUL_ASSOC_2]);;

(* A twisted conjugate does not change when x is multiplied on the left by   *)
(* an element of the twisted centralizer.                                    *)
let CR_TWISTED_CONJ_LMUL_CENTRALIZER = prove
 (`!(d:complex^2^2) (t:complex^2^2) (x:complex^2^2).
     t IN group_carrier(general_linear_group complex_ring) /\
     x IN group_carrier(general_linear_group complex_ring) /\
     ring_matrix_mul complex_ring
       (ring_matrix_mul complex_ring (ring_matrix_inv complex_ring t) d)
       (ring_matrix_map cnj t) = d
     ==> ring_matrix_mul complex_ring
           (ring_matrix_inv complex_ring (ring_matrix_mul complex_ring t x))
           (ring_matrix_mul complex_ring d
              (ring_matrix_map cnj (ring_matrix_mul complex_ring t x))) =
         ring_matrix_mul complex_ring (ring_matrix_inv complex_ring x)
           (ring_matrix_mul complex_ring d (ring_matrix_map cnj x))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CR_GL2C_INV_MUL; CR_GL2C_CNJ_MUL] THEN
  FIRST_X_ASSUM(fun th ->
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o LAND_CONV) [SYM th]) THEN
  REWRITE_TAC[COMPLEX_RING_MATRIX_MUL_ASSOC_2]);;

let CR_TWISTED_CONJ_RIGHT_U2 = prove
 (`!(ph:complex^2^2->complex) d x k.
     cbd_real_u2_bi_invariant ph /\
     x IN group_carrier(general_linear_group complex_ring) /\
     complex_row_isometry k
     ==> ph(ring_matrix_mul complex_ring
              (ring_matrix_inv complex_ring (ring_matrix_mul complex_ring x k))
              (ring_matrix_mul complex_ring d
                 (ring_matrix_map cnj (ring_matrix_mul complex_ring x k)))) =
         ph(ring_matrix_mul complex_ring (ring_matrix_inv complex_ring x)
              (ring_matrix_mul complex_ring d (ring_matrix_map cnj x)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP COMPLEX_ROW_ISOMETRY_IN_GENERAL_LINEAR_GROUP) THEN
  ASM_SIMP_TAC[CR_GL2C_INV_MUL; CR_GL2C_CNJ_MUL] THEN
  SUBGOAL_THEN
   `ring_matrix_mul complex_ring
      (ring_matrix_mul complex_ring (ring_matrix_inv complex_ring k)
                                    (ring_matrix_inv complex_ring x))
      (ring_matrix_mul complex_ring d
         (ring_matrix_mul complex_ring (ring_matrix_map cnj x)
                                       (ring_matrix_map cnj k))) =
    ring_matrix_mul complex_ring
      (ring_matrix_mul complex_ring (ring_matrix_inv complex_ring k)
         (ring_matrix_mul complex_ring (ring_matrix_inv complex_ring x)
            (ring_matrix_mul complex_ring d (ring_matrix_map cnj x))))
      (ring_matrix_map cnj (k:complex^2^2))`
  SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_RING_MATRIX_MUL_ASSOC_2]; ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o
    GEN_REWRITE_RULE I [cbd_real_u2_bi_invariant]) THEN
  ASM_SIMP_TAC[COMPLEX_ROW_ISOMETRY_INV; COMPLEX_ROW_ISOMETRY_CNJ]);;

(* The value of the integrand at x depends only on the coordinates of x.     *)
let CR_TWISTED_CONJ_COORDS = prove
 (`!(ph:complex^2^2->complex) d x.
     cbd_real_u2_bi_invariant ph /\
     x IN group_carrier(general_linear_group complex_ring)
     ==> ph(ring_matrix_mul complex_ring (ring_matrix_inv complex_ring x)
              (ring_matrix_mul complex_ring d (ring_matrix_map cnj x))) =
         ph(ring_matrix_mul complex_ring
              (ring_matrix_inv complex_ring
                 (cbd_real_iwasawa_chart(cbd_real_iwasawa_coords x)))
              (ring_matrix_mul complex_ring d
                 (ring_matrix_map cnj
                    (cbd_real_iwasawa_chart(cbd_real_iwasawa_coords x)))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `k:complex^2^2` STRIP_ASSUME_TAC o
    MATCH_MP CR_IWASAWA_DECOMPOSITION) THEN
  ABBREV_TAC `q = cbd_real_iwasawa_coords x` THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhand o concl)) THEN
  MATCH_MP_TAC CR_TWISTED_CONJ_RIGHT_U2 THEN
  ASM_REWRITE_TAC[CR_IWASAWA_CHART_IN_GL]);;

let CR_TWISTED_CONJ_IN_GL = prove
 (`!(d:complex^2^2) (x:complex^2^2).
     d IN group_carrier(general_linear_group complex_ring) /\ x IN
       group_carrier(general_linear_group complex_ring)
     ==> ring_matrix_mul complex_ring (ring_matrix_inv complex_ring x)
           (ring_matrix_mul complex_ring d (ring_matrix_map cnj x)) IN
             group_carrier(general_linear_group complex_ring)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CR_GL2C_MUL_IN THEN ASM_SIMP_TAC[CR_GL2C_INV_IN] THEN
  MATCH_MP_TAC CR_GL2C_MUL_IN THEN ASM_SIMP_TAC[CR_GL2C_CNJ_IN]);;

(* Continuity of the twisted conjugation x |-> x^-1 d cnj x and of the      *)
(* integrand x |-> ph(x^-1 d cnj x).                                         *)
let CR_TWISTED_CONJ_MAP_CONTINUOUS = prove
 (`!d:complex^2^2.
     d IN group_carrier(general_linear_group complex_ring)
     ==> continuous_map (general_linear_topology complex_ring
       euclidean,general_linear_topology complex_ring euclidean)
           (\x. ring_matrix_mul complex_ring (ring_matrix_inv complex_ring x)
                  (ring_matrix_mul complex_ring d (ring_matrix_map cnj x)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:complex^2^2.
        ring_matrix_mul complex_ring (ring_matrix_inv complex_ring x)
          (ring_matrix_mul complex_ring d (ring_matrix_map cnj x))) =
    (\x. group_mul (general_linear_group complex_ring) (group_inv
      (general_linear_group complex_ring) x)
           (group_mul (general_linear_group complex_ring) d (ring_matrix_map
             cnj x)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
  REWRITE_TAC[CR_GL2C_TOPOLOGICAL_GROUP] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
    REWRITE_TAC[CR_GL2C_TOPOLOGICAL_GROUP; CONTINUOUS_MAP_ID];
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CR_GL2C_TOPOLOGICAL_GROUP; CONTINUOUS_MAP_CONST;
                    TOPSPACE_GENERAL_LINEAR_TOPOLOGY; ETA_AX;
                    CR_GL2C_CNJ_CONTINUOUS]]);;

let CR_TWISTED_CONJ_CONTINUOUS = prove
 (`!(ph:complex^2^2->complex) d.
     continuous_map (general_linear_topology complex_ring euclidean,euclidean)
       ph /\ d IN group_carrier(general_linear_group complex_ring)
     ==> continuous_map (general_linear_topology complex_ring
       euclidean,euclidean)
           (\x. ph(ring_matrix_mul complex_ring (ring_matrix_inv complex_ring
             x)
                     (ring_matrix_mul complex_ring d (ring_matrix_map cnj
                       x))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x. (ph:complex^2^2->complex)
           (ring_matrix_mul complex_ring (ring_matrix_inv complex_ring x)
              (ring_matrix_mul complex_ring d (ring_matrix_map cnj x)))) =
    ph o (\x. ring_matrix_mul complex_ring (ring_matrix_inv complex_ring x)
                (ring_matrix_mul complex_ring d (ring_matrix_map cnj x)))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `general_linear_topology complex_ring
    euclidean:(complex^2^2)topology` THEN
  ASM_SIMP_TAC[CR_TWISTED_CONJ_MAP_CONTINUOUS]);;

let CR_SUPPORT_IN_CLOSURE = prove
 (`!(ph:complex^2^2->complex) x.
     x IN group_carrier(general_linear_group complex_ring) /\ ~(ph x = vec 0)
     ==> x IN general_linear_topology complex_ring euclidean closure_of {x |
       ~(ph x = vec 0)}`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[SUBSET] CLOSURE_OF_SUBSET_INTER) THEN
  ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM; TOPSPACE_GENERAL_LINEAR_TOPOLOGY]);;

(* The general facts needed by IS_TWISTED_ORBITAL_INTEGRAL_ON_UNIQUE.        *)
let CR_TWISTED_UNIQUE = prove
 (`!(ph:complex^2^2->complex) mu nu d v1 v2.
     continuous_map (general_linear_topology complex_ring euclidean,euclidean)
       ph /\ compact_in (general_linear_topology complex_ring euclidean)
       (general_linear_topology complex_ring euclidean closure_of {x | ~(ph x =
       vec 0)}) /\ haar_measure (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean) mu /\
     d IN group_carrier(general_linear_group complex_ring) /\
     (!x y. x IN {x | x IN group_carrier(general_linear_group complex_ring) /\
                      group_mul (general_linear_group complex_ring)
                        (group_mul (general_linear_group complex_ring)
                          (group_inv (general_linear_group complex_ring) x) d)
                          (ring_matrix_map cnj x) = d} /\
            y IN {x | x IN group_carrier(general_linear_group complex_ring) /\
                      group_mul (general_linear_group complex_ring)
                        (group_mul (general_linear_group complex_ring)
                          (group_inv (general_linear_group complex_ring) x) d)
                          (ring_matrix_map cnj x) = d}
            ==> ring_matrix_mul complex_ring x y =
                ring_matrix_mul complex_ring y x) /\
     haar_measure
      (subgroup_generated (general_linear_group complex_ring)
        {x | x IN group_carrier(general_linear_group complex_ring) /\
             group_mul (general_linear_group complex_ring)
               (group_mul (general_linear_group complex_ring) (group_inv
                 (general_linear_group complex_ring) x) d) (ring_matrix_map cnj
                 x) = d})
      (subtopology (general_linear_topology complex_ring euclidean)
        {x | x IN group_carrier(general_linear_group complex_ring) /\
             group_mul (general_linear_group complex_ring)
               (group_mul (general_linear_group complex_ring) (group_inv
                 (general_linear_group complex_ring) x) d) (ring_matrix_map cnj
                 x) = d}) nu /\
     is_twisted_orbital_integral_on (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean) (ring_matrix_map cnj) d
       mu nu ph v1 /\
     is_twisted_orbital_integral_on (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean) (ring_matrix_map cnj) d
       mu nu ph v2
     ==> v1 = v2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group complex_ring:(complex^2^2)group`;
     `general_linear_topology complex_ring euclidean:(complex^2^2)topology`;
    `ring_matrix_map cnj:complex^2^2->complex^2^2`; `d:complex^2^2`;
    `mu:(complex^2^2)measure_space`; `nu:(complex^2^2)measure_space`;
    `ph:complex^2^2->complex`; `v1:complex`; `v2:complex`]
   IS_TWISTED_ORBITAL_INTEGRAL_ON_UNIQUE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[CR_GL2C_TOPOLOGICAL_GROUP; CR_GL2C_HAUSDORFF;
                  CR_GL2C_LOCALLY_COMPACT; CR_GL2C_SECOND_COUNTABLE;
                  CR_GL2C_CNJ_HOMOMORPHISM; CR_GL2C_CNJ_CONTINUOUS] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`general_linear_topology complex_ring
      euclidean:(complex^2^2)topology`; `ph:complex^2^2->complex`]
      CONTINUOUS_MAP_COMPACT_SUPPORT_BOUNDED) THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY]]);;

let CR_U2_BI_INVARIANT_ADJOINT = prove
 (`!ph:complex^2^2->complex.
     cbd_real_u2_bi_invariant ph
     ==> !a b c d. ~(a * d - b * c = Cx(&0))
                   ==> ph(ring_mat2 (cnj a) (cnj c) (cnj b) (cnj d)) =
                       ph(ring_mat2 a b c d)`,
  GEN_TAC THEN REWRITE_TAC[cbd_real_u2_bi_invariant] THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `D = a * d - b * c:complex` THEN
  SUBGOAL_THEN `cnj D = cnj a * cnj d - cnj b * cnj c` ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN REWRITE_TAC[CNJ_SUB; CNJ_MUL]; ALL_TAC] THEN
  ABBREV_TAC `N = Cx(norm(D:complex))` THEN
  SUBGOAL_THEN `~(N = Cx(&0)) /\ N * N = D * cnj D`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN
    ASM_REWRITE_TAC[CX_INJ; COMPLEX_NORM_ZERO; CNJ_CX; COMPLEX_MUL_CNJ;
                    COMPLEX_POW_2];
    ALL_TAC] THEN
  ABBREV_TAC
   `tt = norm(a:complex) pow 2 + norm(b:complex) pow 2 +
         norm(c:complex) pow 2 + norm(d:complex) pow 2 +
         &2 * norm(D:complex)` THEN
  SUBGOAL_THEN `&0 < tt` ASSUME_TAC THENL
   [EXPAND_TAC "tt" THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= x /\ &0 <= y /\ &0 <= z /\ &0 <= w /\ &0 < n
      ==> &0 < x + y + z + w + &2 * n`) THEN
    ASM_REWRITE_TAC[REAL_LE_POW_2; COMPLEX_NORM_NZ];
    ALL_TAC] THEN
  ABBREV_TAC `tc = Cx(sqrt tt)` THEN
  SUBGOAL_THEN
   `~(tc = Cx(&0)) /\ cnj tc = tc /\
    tc * tc = a * cnj a + b * cnj b + c * cnj c + d * cnj d + Cx(&2) * N`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["tc"; "N"] THEN
    REWRITE_TAC[CX_INJ; CNJ_CX; SQRT_EQ_0; COMPLEX_MUL_CNJ; GSYM CX_POW;
                GSYM CX_ADD; GSYM CX_MUL] THEN
    MP_TAC(SPEC `tt:real` SQRT_POW_2) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_POW_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `u = D / N:complex` THEN
  SUBGOAL_THEN
   `u * N = D /\ u * cnj D = N /\ cnj u * D = N /\ u * cnj u = Cx(&1)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `u:complex`)) THEN
    SUBGOAL_THEN `cnj N = N` (fun th -> REWRITE_TAC[CNJ_DIV; th]) THENL
     [EXPAND_TAC "N" THEN REWRITE_TAC[CNJ_CX]; ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`N * N = D * cnj D`; `~(N = Cx(&0))`] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ABBREV_TAC
   `k = ring_mat2 ((a + u * cnj d) / tc) ((b - u * cnj c) / tc)
                  ((c - u * cnj b) / tc) ((d + u * cnj a) / tc):complex^2^2`
                    THEN
  SUBGOAL_THEN `complex_row_isometry (k:complex^2^2)` ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN MATCH_MP_TAC COMPLEX_ROW_ISOMETRY_OF_ROWS THEN
    ASM_REWRITE_TAC[CNJ_DIV; CNJ_ADD; CNJ_SUB; CNJ_MUL; CNJ_CNJ] THEN
    MAP_EVERY UNDISCH_TAC
     [`tc * tc = a * cnj a + b * cnj b + c * cnj c + d * cnj d + Cx(&2) * N`;
      `~(tc = Cx(&0))`; `u * cnj u = Cx(&1)`; `cnj u * D = N`;
      `u * cnj D = N`; `cnj D = cnj a * cnj d - cnj b * cnj c`;
      `a * d - b * c = D:complex`] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 a b c d =
    ring_matrix_mul complex_ring
     (ring_matrix_mul complex_ring k
        (ring_mat2 (cnj a) (cnj c) (cnj b) (cnj d))) k`
  SUBST1_TAC THENL
   [EXPAND_TAC "k" THEN
    REWRITE_TAC[COMPLEX_RING_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
    MAP_EVERY UNDISCH_TAC
     [`tc * tc = a * cnj a + b * cnj b + c * cnj c + d * cnj d + Cx(&2) * N`;
      `~(tc = Cx(&0))`; `u * N = D:complex`; `u * cnj D = N`;
      `cnj D = cnj a * cnj d - cnj b * cnj c`;
      `a * d - b * c = D:complex`] THEN
    CONV_TAC COMPLEX_FIELD;
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* E. The twisted centralizers of the two standard elements.                 *)
(* ------------------------------------------------------------------------- *)

let CR_TWISTED_CENTRALIZER_DIAG_EXPLICIT = prove
 (`!(a1:real) (a2:real).
     &0 < a1 /\ &0 < a2 /\ ~(a1 = a2)
     ==> {t | t IN group_carrier (general_linear_group complex_ring) /\
              group_mul (general_linear_group complex_ring)
                (group_mul (general_linear_group complex_ring) t
                   (ring_mat2 (Cx(sqrt a1)) (Cx(&0)) (Cx(&0)) (Cx(sqrt a2))))
                (group_inv (general_linear_group complex_ring)
                   (ring_matrix_map cnj t)) =
              ring_mat2 (Cx(sqrt a1)) (Cx(&0)) (Cx(&0)) (Cx(sqrt a2))} =
         IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(&0)) (Cx(&0)) (Cx(x$2)))
               {x:real^2 | ~(x$1 * x$2 = &0)}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < sqrt a1 /\ &0 < sqrt a2 /\ ~(sqrt a1 = sqrt a2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; SQRT_INJ]; ALL_TAC] THEN
  ABBREV_TAC `d1 = sqrt a1` THEN ABBREV_TAC `d2 = sqrt a2` THEN
  REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE; FORALL_RING_MAT2] THEN
    MAP_EVERY X_GEN_TAC [`p:complex`; `q:complex`; `r:complex`; `s:complex`]
      THEN
    STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP CR_GL2C_CNJ_IN) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[CR_GL2C_MUL_RCANCEL_INV] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      free_in `p:complex` (concl th) &&
      not(free_in `cnj:complex->complex` (concl th)))) THEN
    REWRITE_TAC[RING_MATRIX_MAP_MAT2; COMPLEX_RING_MATRIX_MUL_MAT2;
                RING_MAT2_EQ; IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2] THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID;
                COMPLEX_ADD_LID] THEN
    DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_EQ; RE_MUL_CX; IM_MUL_CX; RE_CNJ; IM_CNJ] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `Im p = &0 /\ Im s = &0 /\ Re q = &0 /\ Im q = &0 /\
      Re r = &0 /\ Im r = &0`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `~(d1 = &0) /\ ~(d2 = &0) /\ ~(d1 + d2 = &0)` MP_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `~(d1:real = d2)` THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) &&
        (free_in `d1:real` (concl th) || free_in `d2:real` (concl th)) &&
        not(free_in `a1:real` (concl th)) &&
        not(free_in `a2:real` (concl th))))) THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    EXISTS_TAC `vector[Re p; Re s]:real^2` THEN
    REWRITE_TAC[VECTOR_2; RING_MAT2_EQ; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[COMPLEX_EQ; RE_CX; IM_CX] THEN
    UNDISCH_TAC `~(p * s - q * r = Cx(&0))` THEN
    REWRITE_TAC[COMPLEX_EQ; RE_CX; IM_CX; RE_SUB; IM_SUB; complex_mul; RE;
                IM] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING;
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:real^2` THEN REWRITE_TAC[REAL_ENTIRE; DE_MORGAN_THM] THEN
    STRIP_TAC THEN
    REWRITE_TAC[RING_MATRIX_MAP_MAT2; IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2;
                COMPLEX_RING_MATRIX_MUL_MAT2; COMPLEX_RING_MATRIX_INV_MAT2;
                RING_MAT2_EQ; CNJ_CX] THEN
    SUBGOAL_THEN `~(Cx((x:real^2)$1) = Cx(&0)) /\ ~(Cx(x$2) = Cx(&0))`
    MP_TAC THENL [ASM_REWRITE_TAC[CX_INJ]; CONV_TAC COMPLEX_FIELD]]);;

let CR_TWISTED_CENTRALIZER_DIAG = prove
 (`!(a1:real) (a2:real).
     &0 < a1 /\ &0 < a2 /\ ~(a1 = a2)
     ==> {t | t IN group_carrier (general_linear_group complex_ring) /\
              group_mul (general_linear_group complex_ring)
                (group_mul (general_linear_group complex_ring) t
                   (ring_mat2 (Cx(sqrt a1)) (Cx(&0)) (Cx(&0)) (Cx(sqrt a2))))
                (group_inv (general_linear_group complex_ring)
                   (ring_matrix_map cnj t)) =
              (ring_mat2 (Cx(sqrt a1)) (Cx(&0)) (Cx(&0)) (Cx(sqrt a2)))} =
         IMAGE (ring_matrix_map Cx)
           (group_centralizer (general_linear_group real_ring)
              {(vector[vector[a1; &0]; vector[&0; a2]]:real^2^2)})`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`] CENTRALIZER_DIAG_GL2_REAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_ENTIRE] THEN ASM_REAL_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[CR_TWISTED_CENTRALIZER_DIAG_EXPLICIT] THEN
  REWRITE_TAC[GSYM IMAGE_o; o_DEF; GSYM RING_MAT2_REAL_VECTOR;
              RING_MATRIX_MAP_MAT2]);;

let CR_TWISTED_CENTRALIZER_ROT_EXPLICIT = prove
 (`!(r:real) (th:real).
     &0 < r /\ ~(sin th = &0)
     ==> {t | t IN group_carrier (general_linear_group complex_ring) /\
              group_mul (general_linear_group complex_ring)
                (group_mul (general_linear_group complex_ring) t
                   (ring_mat2 (Cx(sqrt r * cos(th / &2)))
                              (Cx(sqrt r * sin(th / &2)))
                              (Cx(--(sqrt r * sin(th / &2))))
                              (Cx(sqrt r * cos(th / &2)))))
                (group_inv (general_linear_group complex_ring)
                   (ring_matrix_map cnj t)) =
              ring_mat2 (Cx(sqrt r * cos(th / &2)))
                        (Cx(sqrt r * sin(th / &2)))
                        (Cx(--(sqrt r * sin(th / &2))))
                        (Cx(sqrt r * cos(th / &2)))} =
         IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(x$2))
                                     (Cx(--(x$2))) (Cx(x$1)))
               {x:real^2 | ~(x$1 pow 2 + x$2 pow 2 = &0)}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `~(sqrt r * cos(th / &2) = &0) /\ ~(sqrt r * sin(th / &2) = &0)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `th / &2` SIN_DOUBLE) THEN
    REWRITE_TAC[REAL_ARITH `&2 * th / &2 = th`] THEN
    MP_TAC(SPEC `r:real` SQRT_POS_LT) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_ENTIRE] THEN
    UNDISCH_TAC `~(sin th = &0)` THEN
    SPEC_TAC(`sqrt r`,`z:real`) THEN GEN_TAC THEN
    ASM_CASES_TAC `sin(th / &2) = &0` THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO] THEN
    ASM_CASES_TAC `cos(th / &2) = &0` THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `al = sqrt r * cos(th / &2)` THEN
  ABBREV_TAC `be = sqrt r * sin(th / &2)` THEN
  REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE; FORALL_RING_MAT2] THEN
    MAP_EVERY X_GEN_TAC [`p:complex`; `q:complex`; `r':complex`; `s:complex`]
      THEN
    STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP CR_GL2C_CNJ_IN) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[CR_GL2C_MUL_RCANCEL_INV] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      free_in `p:complex` (concl th) &&
      not(free_in `cnj:complex->complex` (concl th)))) THEN
    REWRITE_TAC[RING_MATRIX_MAP_MAT2; COMPLEX_RING_MATRIX_MUL_MAT2;
                RING_MAT2_EQ; IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2] THEN
    DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_MUL_CX; IM_MUL_CX; RE_CNJ;
                IM_CNJ] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `Im p = &0 /\ Im q = &0 /\ Im r' = &0 /\ Im s = &0 /\
      Re r' = --(Re q) /\ Re s = Re p`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `~(al pow 2 + be pow 2 = &0)` MP_TAC THENL
       [ASM_REWRITE_TAC[REAL_SOS_EQ_0]; ALL_TAC] THEN
      MAP_EVERY UNDISCH_TAC [`~(al = &0)`; `~(be = &0)`] THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) &&
        (free_in `al:real` (concl th) || free_in `be:real` (concl th)) &&
        not(free_in `th:real` (concl th))))) THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    EXISTS_TAC `vector[Re p; Re q]:real^2` THEN
    REWRITE_TAC[VECTOR_2; RING_MAT2_EQ; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[COMPLEX_EQ; RE_CX; IM_CX; REAL_NEG_0] THEN
    UNDISCH_TAC `~(p * s - q * r' = Cx(&0))` THEN
    REWRITE_TAC[COMPLEX_EQ; RE_CX; IM_CX; RE_SUB; IM_SUB; complex_mul; RE;
                IM] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING;
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN
    REWRITE_TAC[RING_MATRIX_MAP_MAT2; IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2;
                COMPLEX_RING_MATRIX_MUL_MAT2; COMPLEX_RING_MATRIX_INV_MAT2;
                RING_MAT2_EQ; CNJ_CX] THEN
    SUBGOAL_THEN
     `~(Cx((x:real^2)$1) * Cx(x$1) - Cx(x$2) * Cx(--(x$2)) = Cx(&0))`
    MP_TAC THENL
     [REWRITE_TAC[GSYM CX_MUL; GSYM CX_SUB; CX_INJ] THEN
      UNDISCH_TAC `~((x:real^2)$1 pow 2 + x$2 pow 2 = &0)` THEN
      CONV_TAC REAL_RING;
      REWRITE_TAC[CX_NEG] THEN CONV_TAC COMPLEX_FIELD]]);;

let CR_TWISTED_CENTRALIZER_ROT = prove
 (`!(r:real) (th:real).
     &0 < r /\ ~(sin th = &0)
     ==> {t | t IN group_carrier (general_linear_group complex_ring) /\
              group_mul (general_linear_group complex_ring)
                (group_mul (general_linear_group complex_ring) t
                   (ring_mat2 (Cx(sqrt r * cos(th / &2)))
                              (Cx(sqrt r * sin(th / &2)))
                              (Cx(--(sqrt r * sin(th / &2))))
                              (Cx(sqrt r * cos(th / &2)))))
                (group_inv (general_linear_group complex_ring)
                   (ring_matrix_map cnj t)) =
              (ring_mat2 (Cx(sqrt r * cos(th / &2)))
                         (Cx(sqrt r * sin(th / &2)))
                         (Cx(--(sqrt r * sin(th / &2))))
                         (Cx(sqrt r * cos(th / &2))))} =
         IMAGE (ring_matrix_map Cx)
           (group_centralizer (general_linear_group real_ring)
              {(vector[vector[r * cos th; r * sin th];
                       vector[--(r * sin th); r * cos th]]:real^2^2)})`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`r:real`; `th:real`] CENTRALIZER_ELLIPTIC_GL2_REAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[CR_TWISTED_CENTRALIZER_ROT_EXPLICIT] THEN
  REWRITE_TAC[GSYM IMAGE_o; o_DEF; GSYM RING_MAT2_REAL_VECTOR;
              RING_MATRIX_MAP_MAT2]);;

(* ------------------------------------------------------------------------- *)
(* F. The split case: the torus of real diagonal matrices, its boxes, the    *)
(* section function.                                                         *)
(* ------------------------------------------------------------------------- *)

let CR_TWISTED_CONJ_CHART_DIAG = prove
 (`!(d1:real) (d2:real) (q:real^4).
     group_mul (general_linear_group complex_ring)
       (group_inv (general_linear_group complex_ring)
          (cbd_real_iwasawa_chart q))
       (group_mul (general_linear_group complex_ring)
          (ring_mat2 (Cx d1) (Cx(&0)) (Cx(&0)) (Cx d2))
          (ring_matrix_map cnj (cbd_real_iwasawa_chart q))) =
     ring_mat2 (Cx d1)
               (Cx d1 * cnj(complex(q$3,q$4)) - Cx d2 * complex(q$3,q$4))
               (Cx(&0)) (Cx d2)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP; cbd_real_iwasawa_chart;
              RING_MATRIX_MAP_MAT2; COMPLEX_RING_MATRIX_INV_MAT2;
              COMPLEX_RING_MATRIX_MUL_MAT2; RING_MAT2_EQ; CNJ_MUL; CNJ_CX] THEN
  MP_TAC(SPEC `(q:real^4)$1` REAL_EXP_NZ) THEN
  MP_TAC(SPEC `(q:real^4)$2` REAL_EXP_NZ) THEN
  REWRITE_TAC[GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD);;

let CR_TWISTED_CONJ_CHART_DIAG_RING =
  REWRITE_RULE[CONJUNCT2 GENERAL_LINEAR_GROUP] CR_TWISTED_CONJ_CHART_DIAG;;

let CR_TORUS_SUBGROUP = prove
 (`IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(&0)) (Cx(&0)) (Cx(x$2)))
         {x:real^2 | ~(x$1 * x$2 = &0)}
   subgroup_of general_linear_group complex_ring`,
  REWRITE_TAC[subgroup_of; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
              CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE;
              IN_ELIM_THM] THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2;
              COMPLEX_RING_MATRIX_MUL_MAT2; COMPLEX_RING_MATRIX_INV_MAT2;
              COMPLEX_RING_MATRIX_1_MAT2; IN_IMAGE; IN_ELIM_THM] THEN
  REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID;
              COMPLEX_ADD_LID; COMPLEX_SUB_RZERO; COMPLEX_NEG_0;
              GSYM CX_MUL; CX_INJ] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `vector[&1; &1]:real^2` THEN
    REWRITE_TAC[VECTOR_2] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN
    EXISTS_TAC `vector[inv((x:real^2)$1); inv(x$2)]:real^2` THEN
    REWRITE_TAC[VECTOR_2; RING_MAT2_EQ; GSYM CX_INV; GSYM CX_MUL; CX_INJ;
                REAL_ENTIRE; REAL_INV_EQ_0] THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[REAL_ENTIRE] THEN
    CONV_TAC REAL_FIELD;
    X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN
    X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN
    EXISTS_TAC `vector[(x:real^2)$1 * (y:real^2)$1; x$2 * y$2]:real^2` THEN
    REWRITE_TAC[VECTOR_2; RING_MAT2_EQ; CX_INJ; REAL_MUL_RZERO] THEN
    MAP_EVERY UNDISCH_TAC
     [`~((x:real^2)$1 * x$2 = &0)`; `~((y:real^2)$1 * y$2 = &0)`] THEN
    CONV_TAC REAL_RING]);;

let CR_TORUS_MEMBER = prove
 (`!t:complex^2^2.
     t IN IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(&0)) (Cx(&0)) (Cx(x$2)))
       {x:real^2 | ~(x$1 * x$2 = &0)} <=>
     ?x1 x2. ~(x1 = &0) /\ ~(x2 = &0) /\
             t = ring_mat2 (Cx x1) (Cx(&0)) (Cx(&0)) (Cx x2)`,
  GEN_TAC THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; REAL_ENTIRE; DE_MORGAN_THM]
    THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:real^2` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`(x:real^2)$1`; `(x:real^2)$2`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `x1:real` (X_CHOOSE_THEN `x2:real`
      STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `vector[x1; x2]:real^2` THEN ASM_REWRITE_TAC[VECTOR_2]]);;

let CR_TORUS_MUL = prove
 (`!x1 x2 y1 y2.
     ring_matrix_mul complex_ring
       (ring_mat2 (Cx x1) (Cx(&0)) (Cx(&0)) (Cx x2))
       (ring_mat2 (Cx y1) (Cx(&0)) (Cx(&0)) (Cx y2)) =
     ring_mat2 (Cx(x1 * y1)) (Cx(&0)) (Cx(&0)) (Cx(x2 * y2))`,
  REWRITE_TAC[COMPLEX_RING_MATRIX_MUL_MAT2; RING_MAT2_EQ; CX_MUL] THEN
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC COMPLEX_RING);;

(* The box of the torus has finite positive measure, and the union of its    *)
(* four translates by the sign matrices has four times its measure.          *)
let CR_TORUS_BOX = prove
 (`!nu. haar_measure
          (subgroup_generated (general_linear_group complex_ring)
             (IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(&0)) (Cx(&0))
               (Cx(x$2)))
                    {x:real^2 | ~(x$1 * x$2 = &0)}))
          (subtopology (general_linear_topology complex_ring euclidean)
             (IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(&0)) (Cx(&0))
               (Cx(x$2)))
                    {x:real^2 | ~(x$1 * x$2 = &0)})) nu
        ==> {t | t IN IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(&0)) (Cx(&0))
                                                  (Cx(x$2)))
                            {x:real^2 | ~(x$1 * x$2 = &0)} /\
                 Re(t$1$1) IN real_interval[&1,exp(&1)] /\
                 Re(t$2$2) IN real_interval[&1,exp(&1)]} IN measure_finite nu
                   /\
            &0 < measure_value nu
                  {t | t IN IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(&0))
                                                (Cx(&0)) (Cx(x$2)))
                                  {x:real^2 | ~(x$1 * x$2 = &0)} /\
                       Re(t$1$1) IN real_interval[&1,exp(&1)] /\
                       Re(t$2$2) IN real_interval[&1,exp(&1)]}`,
  GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC
   `ts = IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(&0)) (Cx(&0)) (Cx(x$2)))
               {x:real^2 | ~(x$1 * x$2 = &0)}` THEN
  MATCH_MP_TAC HAAR_MEASURE_SUBGROUP_COMPACT_FINITE_POS THEN
  MAP_EVERY EXISTS_TAC
   [`general_linear_group complex_ring:(complex^2^2)group`;
    `general_linear_topology complex_ring euclidean:(complex^2^2)topology`;
    `ts:complex^2^2->bool`;
    `{t | t IN (ts:complex^2^2->bool) /\ &1 < Re(t$1$1) /\
          Re(t$1$1) < exp(&1)} INTER
     {t | t IN (ts:complex^2^2->bool) /\ &1 < Re(t$2$2) /\
          Re(t$2$2) < exp(&1)}`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(ts:complex^2^2->bool) SUBSET
    group_carrier(general_linear_group complex_ring)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ts" THEN
    MESON_TAC[CR_TORUS_SUBGROUP; subgroup_of];
    ALL_TAC] THEN
  STRIP_ASSUME_TAC CR_GL2C_ENTRY_CONTINUOUS THEN
  SUBGOAL_THEN `&2 <= exp(&1)` ASSUME_TAC THENL
   [MP_TAC(SPEC `&1` REAL_EXP_LE_X) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* compactness: the image of a compact interval *)
    SUBGOAL_THEN
     `{t | t IN (ts:complex^2^2->bool) /\
           Re(t$1$1) IN real_interval[&1,exp(&1)] /\
           Re(t$2$2) IN real_interval[&1,exp(&1)]} =
      IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(&0)) (Cx(&0)) (Cx(x$2)))
            (interval[vector[&1; &1],vector[exp(&1); exp(&1)]])`
    SUBST1_TAC THENL
     [EXPAND_TAC "ts" THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_INTERVAL; DIMINDEX_2;
                  FORALL_2; VECTOR_2; IN_REAL_INTERVAL] THEN
      X_GEN_TAC `t:complex^2^2` THEN EQ_TAC THENL
       [DISCH_THEN(CONJUNCTS_THEN2
         (X_CHOOSE_THEN `x:real^2` STRIP_ASSUME_TAC) MP_TAC) THEN
        ASM_REWRITE_TAC[RING_MAT2_COMPONENT; RE_CX] THEN STRIP_TAC THEN
        EXISTS_TAC `x:real^2` THEN ASM_REWRITE_TAC[];
        DISCH_THEN(X_CHOOSE_THEN `x:real^2` STRIP_ASSUME_TAC) THEN
        ASM_REWRITE_TAC[RING_MAT2_COMPONENT; RE_CX] THEN
        EXISTS_TAC `x:real^2` THEN REWRITE_TAC[REAL_ENTIRE] THEN
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC
     `subtopology euclidean
        (interval[vector[&1; &1]:real^2,vector[exp(&1); exp(&1)]])` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; SUBSET_REFL; COMPACT_IN_EUCLIDEAN;
                  COMPACT_INTERVAL];
      MATCH_MP_TAC CONTINUOUS_MAP_INTO_GENERAL_LINEAR_COMPLEX_MAT2 THEN
      REWRITE_TAC[CONTINUOUS_MAP_VECTOR_CONST;
                  TOPSPACE_EUCLIDEAN_SUBTOPOLOGY] THEN
      REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO; GSYM CX_MUL;
                GSYM CX_SUB; REAL_MUL_RZERO; REAL_SUB_RZERO; CX_INJ;
                  IN_INTERVAL; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_CX THEN
        MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT THEN
        MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
        REWRITE_TAC[CONTINUOUS_MAP_ID];
        MATCH_MP_TAC CONTINUOUS_MAP_CX THEN
        MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT THEN
        MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
        REWRITE_TAC[CONTINUOUS_MAP_ID];
        REWRITE_TAC[REAL_ENTIRE] THEN REAL_ARITH_TAC]];
    SET_TAC[];
    MATCH_MP_TAC OPEN_IN_INTER THEN CONJ_TAC THEN
    MATCH_MP_TAC CR_OPEN_IN_SUBTOPOLOGY_GL2C_INTERVAL THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[RE_DEF] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_INTER; IN_ELIM_THM] THEN
    EXISTS_TAC
     `ring_mat2 (Cx(&3 / &2)) (Cx(&0)) (Cx(&0)) (Cx(&3 / &2)):complex^2^2` THEN
    REWRITE_TAC[RING_MAT2_COMPONENT; RE_CX] THEN
    SUBGOAL_THEN
     `ring_mat2 (Cx(&3 / &2)) (Cx(&0)) (Cx(&0)) (Cx(&3 / &2)) IN
      (ts:complex^2^2->bool)`
     (fun th -> REWRITE_TAC[th]) THENL
     [EXPAND_TAC "ts" THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      EXISTS_TAC `vector[&3 / &2; &3 / &2]:real^2` THEN
      REWRITE_TAC[VECTOR_2] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
      ASM_REAL_ARITH_TAC];
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; IN_REAL_INTERVAL] THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

(* The union of the four translates of the box by the sign matrices.         *)
let CR_TORUS_BOX4 = prove
 (`!nu. haar_measure (subgroup_generated (general_linear_group complex_ring)
   (IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(&0)) (Cx(&0)) (Cx(x$2)))
   {x:real^2 | ~(x$1 * x$2 = &0)}))
                     (subtopology (general_linear_topology complex_ring
                       euclidean) (IMAGE (\x:real^2. ring_mat2 (Cx(x$1))
                       (Cx(&0)) (Cx(&0)) (Cx(x$2))) {x:real^2 | ~(x$1 * x$2 =
                       &0)})) nu
        ==> {t | t IN IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(&0)) (Cx(&0))
          (Cx(x$2))) {x:real^2 | ~(x$1 * x$2 = &0)} /\ abs(Re(t$1$1)) IN
          real_interval[&1,exp(&1)] /\ abs(Re(t$2$2)) IN
          real_interval[&1,exp(&1)]} IN measure_finite nu /\
            measure_value nu {t | t IN IMAGE (\x:real^2. ring_mat2 (Cx(x$1))
              (Cx(&0)) (Cx(&0)) (Cx(x$2))) {x:real^2 | ~(x$1 * x$2 = &0)} /\
              abs(Re(t$1$1)) IN real_interval[&1,exp(&1)] /\ abs(Re(t$2$2)) IN
              real_interval[&1,exp(&1)]} = &4 * measure_value nu {t | t IN
              IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(&0)) (Cx(&0))
              (Cx(x$2))) {x:real^2 | ~(x$1 * x$2 = &0)} /\ Re(t$1$1) IN
              real_interval[&1,exp(&1)] /\ Re(t$2$2) IN
              real_interval[&1,exp(&1)]}`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CR_TORUS_BOX) THEN
  ASSUME_TAC CR_TORUS_SUBGROUP THEN
  MP_TAC CR_TORUS_MEMBER THEN
  ABBREV_TAC `ts:complex^2^2->bool = IMAGE (\x:real^2. ring_mat2 (Cx(x$1))
    (Cx(&0)) (Cx(&0)) (Cx(x$2))) {x:real^2 | ~(x$1 * x$2 = &0)}` THEN
  DISCH_THEN(fun mem ->
    let sign_tac =
      X_GEN_TAC `t:complex^2^2` THEN
      ASM_CASES_TAC `(t:complex^2^2) IN ts` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [mem]) THEN
      STRIP_TAC THEN
      ASM_REWRITE_TAC[CR_TORUS_MUL; RING_MAT2_COMPONENT; RE_CX] in
    let in_tac l =
      REWRITE_TAC[mem] THEN MAP_EVERY EXISTS_TAC l THEN
      REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC in
    ABBREV_TAC
     `b1 = {t:complex^2^2 | t IN ts /\
                            Re(t$1$1) IN real_interval[&1,exp(&1)] /\
                            Re(t$2$2) IN real_interval[&1,exp(&1)]}` THEN
    ABBREV_TAC
     `b2 = {t:complex^2^2 | t IN ts /\
                            abs(Re(t$1$1)) IN real_interval[&1,exp(&1)] /\
                            Re(t$2$2) IN real_interval[&1,exp(&1)]}` THEN
    ABBREV_TAC
     `b4 = {t:complex^2^2 | t IN ts /\
                            abs(Re(t$1$1)) IN real_interval[&1,exp(&1)] /\
                            abs(Re(t$2$2)) IN real_interval[&1,exp(&1)]}` THEN
    (* first doubling: the sign of the first entry *)
    MP_TAC(ISPECL
     [`general_linear_group complex_ring:(complex^2^2)group`;
       `general_linear_topology complex_ring euclidean:(complex^2^2)topology`;
      `ts:complex^2^2->bool`; `nu:(complex^2^2)measure_space`;
      `ring_mat2 (Cx(-- &1)) (Cx(&0)) (Cx(&0)) (Cx(&1)):complex^2^2`;
      `b1:complex^2^2->bool`] HAAR_MEASURE_DISJOINT_TRANSLATE_UNION) THEN
    ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
    SUBGOAL_THEN
     `(b1:complex^2^2->bool) UNION
      {t | t IN ts /\
           ring_matrix_mul complex_ring
             (ring_mat2 (Cx(-- &1)) (Cx(&0)) (Cx(&0)) (Cx(&1))) t IN b1} = b2`
    SUBST1_TAC THENL
     [MAP_EVERY EXPAND_TAC ["b1"; "b2"] THEN
      REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM; IN_REAL_INTERVAL] THEN
      sign_tac THEN
      SUBGOAL_THEN
       `ring_mat2 (Cx(-- &1 * x1)) (Cx(&0)) (Cx(&0)) (Cx(&1 * x2)) IN
        (ts:complex^2^2->bool)`
       (fun th -> REWRITE_TAC[th]) THENL
       [in_tac [`-- &1 * x1:real`; `&1 * x2:real`]; REAL_ARITH_TAC];
      ALL_TAC] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [in_tac [`-- &1:real`; `&1:real`];
        EXPAND_TAC "b1" THEN SET_TAC[];
        EXPAND_TAC "b1" THEN
        REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_ELIM_THM;
                    IN_REAL_INTERVAL] THEN
        sign_tac THEN STRIP_TAC THEN ASM_REAL_ARITH_TAC];
      STRIP_TAC] THEN
    (* second doubling: the sign of the second entry *)
    MP_TAC(ISPECL
     [`general_linear_group complex_ring:(complex^2^2)group`;
       `general_linear_topology complex_ring euclidean:(complex^2^2)topology`;
      `ts:complex^2^2->bool`; `nu:(complex^2^2)measure_space`;
      `ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(-- &1)):complex^2^2`;
      `b2:complex^2^2->bool`] HAAR_MEASURE_DISJOINT_TRANSLATE_UNION) THEN
    ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
    SUBGOAL_THEN
     `(b2:complex^2^2->bool) UNION
      {t | t IN ts /\
           ring_matrix_mul complex_ring
             (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(-- &1))) t IN b2} = b4`
    SUBST1_TAC THENL
     [MAP_EVERY EXPAND_TAC ["b2"; "b4"] THEN
      REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM; IN_REAL_INTERVAL] THEN
      sign_tac THEN
      SUBGOAL_THEN
       `ring_mat2 (Cx(&1 * x1)) (Cx(&0)) (Cx(&0)) (Cx(-- &1 * x2)) IN
        (ts:complex^2^2->bool)`
       (fun th -> REWRITE_TAC[th]) THENL
       [in_tac [`&1 * x1:real`; `-- &1 * x2:real`]; REAL_ARITH_TAC];
      ALL_TAC] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [in_tac [`&1:real`; `-- &1:real`];
        EXPAND_TAC "b2" THEN SET_TAC[];
        EXPAND_TAC "b2" THEN
        REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_ELIM_THM;
                    IN_REAL_INTERVAL] THEN
        sign_tac THEN STRIP_TAC THEN ASM_REAL_ARITH_TAC];
      STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC));;

(* The Iwasawa coordinates of diag(t1,t2) x for real t1, t2.                 *)
let CR_IWASAWA_COORDS_DIAG_LMUL = prove
 (`!(t1:real) (t2:real) (x:complex^2^2).
     ~(t1 = &0) /\ ~(t2 = &0) /\
     x IN group_carrier(general_linear_group complex_ring)
     ==> cbd_real_iwasawa_coords
           (ring_matrix_mul complex_ring
              (ring_mat2 (Cx t1) (Cx(&0)) (Cx(&0)) (Cx t2)) x) =
         vector[log(abs t1) + (cbd_real_iwasawa_coords x)$1;
                log(abs t2) + (cbd_real_iwasawa_coords x)$2;
                (t1 * t2) / (abs t1 * abs t2) * (cbd_real_iwasawa_coords x)$3;
                (t1 * t2) / (abs t1 * abs t2) * (cbd_real_iwasawa_coords
                  x)$4]`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:complex`; `b:complex`; `c:complex`; `d:complex`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(c = Cx(&0) /\ d = Cx(&0))` ASSUME_TAC THENL
   [STRIP_TAC THEN UNDISCH_TAC `~(a * d - b * c = Cx(&0))` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP COMPLEX_SQRT_NORM_SUMSQ) THEN
  REWRITE_TAC[COMPLEX_RING_MATRIX_MUL_MAT2; COMPLEX_MUL_LZERO;
              COMPLEX_ADD_RID; COMPLEX_ADD_LID] THEN
  REWRITE_TAC[cbd_real_iwasawa_coords; RING_MAT2_COMPONENT; VECTOR_4] THEN
  ABBREV_TAC `D = a * d - b * c:complex` THEN
  ABBREV_TAC `n = sqrt(norm(c:complex) pow 2 + norm(d:complex) pow 2)` THEN
  ABBREV_TAC `N = a * cnj c + b * cnj d:complex` THEN
  SUBGOAL_THEN
   `(Cx t1 * a) * (Cx t2 * d) - (Cx t1 * b) * (Cx t2 * c) =
    Cx(t1 * t2) * D`
  SUBST1_TAC THENL
   [EXPAND_TAC "D" THEN REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Cx t1 * a) * cnj(Cx t2 * c) + (Cx t1 * b) * cnj(Cx t2 * d) =
    Cx(t1 * t2) * N`
  SUBST1_TAC THENL
   [EXPAND_TAC "N" THEN REWRITE_TAC[CNJ_MUL; CNJ_CX; CX_MUL] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sqrt(norm(Cx t2 * c) pow 2 + norm(Cx t2 * d) pow 2) = abs t2 * n`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SQRT_UNIQUE THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_ABS_POS; REAL_LT_IMP_LE] THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_POW_MUL] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_MUL] THEN
  SUBGOAL_THEN `&0 < abs t1 /\ &0 < abs t2 /\ &0 < norm(D:complex)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM REAL_ABS_NZ; COMPLEX_NORM_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(Cx(t1 * t2) * N) / Cx((abs t1 * abs t2) * norm(D:complex)) =
    Cx((t1 * t2) / (abs t1 * abs t2)) * (N / Cx(norm D))`
  SUBST1_TAC THENL
   [REWRITE_TAC[CX_MUL; CX_DIV] THEN
    SUBGOAL_THEN
     `~(Cx(abs t1) = Cx(&0)) /\ ~(Cx(abs t2) = Cx(&0)) /\
      ~(Cx(norm(D:complex)) = Cx(&0))`
    MP_TAC THENL
     [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC; CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_MUL; REAL_LT_MUL; RE_MUL_CX; IM_MUL_CX] THEN
  SIMP_TAC[CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4] THEN REAL_ARITH_TAC);;

(* The twisted centralizer of diag(sqrt a1, sqrt a2) in the form of the      *)
(* uniqueness theorem.                                                       *)
let CR_SPLIT_TCENT = prove
 (`!(a1:real) (a2:real).
     &0 < a1 /\ &0 < a2 /\ ~(a1 = a2)
     ==> {x | x IN group_carrier(general_linear_group complex_ring) /\
              group_mul (general_linear_group complex_ring)
                (group_mul (general_linear_group complex_ring) (group_inv
                  (general_linear_group complex_ring) x) (ring_mat2 (Cx(sqrt
                  a1)) (Cx(&0)) (Cx(&0)) (Cx(sqrt a2)))) (ring_matrix_map cnj
                  x) = (ring_mat2 (Cx(sqrt a1)) (Cx(&0)) (Cx(&0)) (Cx(sqrt
                  a2)))} =
         IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(&0)) (Cx(&0)) (Cx(x$2)))
           {x:real^2 | ~(x$1 * x$2 = &0)}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CR_TWISTED_CENTRALIZER_FORMS] THEN
  ASM_SIMP_TAC[CR_TWISTED_CENTRALIZER_DIAG_EXPLICIT]);;

(* The fibres of the coordinate box over the points of the twisted orbit.    *)
let CR_SPLIT_FIBRE = prove
 (`!(ph:complex^2^2->complex) a1 a2 B R.
     cbd_real_u2_bi_invariant ph /\ &0 < a1 /\ &0 < a2 /\ ~(a1 = a2) /\
     (!x. x IN group_carrier(general_linear_group complex_ring) /\ ~(ph x = vec
       0) ==> norm(x$1$2) <= B) /\
     B / abs(sqrt a1 - sqrt a2) <= R /\ B / (sqrt a1 + sqrt a2) <= R
     ==> !x. x IN group_carrier(general_linear_group complex_ring) /\
             ~(ph(ring_matrix_mul complex_ring (ring_matrix_inv complex_ring x)
                    (ring_matrix_mul complex_ring (ring_mat2 (Cx(sqrt a1))
                      (Cx(&0)) (Cx(&0)) (Cx(sqrt a2))) (ring_matrix_map cnj
                      x))) = vec 0)
             ==> ?a. a IN IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(&0))
               (Cx(&0)) (Cx(x$2))) {x:real^2 | ~(x$1 * x$2 = &0)} /\
                     !t. t IN IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(&0))
                       (Cx(&0)) (Cx(x$2))) {x:real^2 | ~(x$1 * x$2 = &0)}
                         ==> (ring_matrix_mul complex_ring t x IN
                              {x | x IN group_carrier(general_linear_group
                                complex_ring) /\
                                   cbd_real_iwasawa_coords x IN
                                   interval[vector[&0; &0; --R; --R],
                                            vector[&1; &1; R; R]]} <=>
                              ring_matrix_mul complex_ring a t IN {t | t IN
                                IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(&0))
                                (Cx(&0)) (Cx(x$2))) {x:real^2 | ~(x$1 * x$2 =
                                &0)} /\ abs(Re(t$1$1)) IN
                                real_interval[&1,exp(&1)] /\ abs(Re(t$2$2)) IN
                                real_interval[&1,exp(&1)]})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:complex^2^2` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 < sqrt a1 /\ &0 < sqrt a2 /\ ~(sqrt a1 = sqrt a2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; SQRT_INJ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ph:complex^2^2->complex`; `(ring_mat2 (Cx(sqrt a1)) (Cx(&0))
    (Cx(&0)) (Cx(sqrt a2))):complex^2^2`;
                 `x:complex^2^2`] CR_TWISTED_CONJ_COORDS) THEN
  ASM_REWRITE_TAC[CR_TWISTED_CONJ_CHART_DIAG_RING] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  ABBREV_TAC `d1 = sqrt a1` THEN ABBREV_TAC `d2 = sqrt a2` THEN
  ABBREV_TAC `q = cbd_real_iwasawa_coords x` THEN
  SUBGOAL_THEN `abs((q:real^4)$3) <= R /\ abs(q$4) <= R`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC
     `ring_mat2 (Cx d1)
        (Cx d1 * cnj(complex((q:real^4)$3,q$4)) - Cx d2 * complex(q$3,q$4))
        (Cx(&0)) (Cx d2):complex^2^2` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2; RING_MAT2_COMPONENT;
                    COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO; GSYM CX_MUL;
                GSYM CX_SUB; REAL_MUL_RZERO; REAL_SUB_RZERO; CX_INJ;
                    REAL_ENTIRE] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC
     `Cx d1 * cnj(complex((q:real^4)$3,q$4)) - Cx d2 * complex(q$3,q$4)`
     COMPLEX_NORM_GE_RE_IM) THEN
    REWRITE_TAC[RE_SUB; IM_SUB; RE_MUL_CX; IM_MUL_CX; RE_CNJ; IM_CNJ; RE;
                IM] THEN
    SUBGOAL_THEN `&0 < abs(d1 - d2) /\ &0 < d1 + d2` STRIP_ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THENL
     [EXISTS_TAC `B / abs(d1 - d2)`; EXISTS_TAC `B / (d1 + d2)`] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THENL
     [SUBGOAL_THEN
       `abs((q:real^4)$3) * abs(d1 - d2) = abs(d1 * q$3 - d2 * q$3)`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM REAL_ABS_MUL] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      SUBGOAL_THEN
       `abs((q:real^4)$4) * (d1 + d2) = abs(d1 * --(q$4) - d2 * q$4)`
      SUBST1_TAC THENL
       [SUBGOAL_THEN `d1 + d2 = abs(d1 + d2)` SUBST1_TAC THENL
         [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[GSYM REAL_ABS_MUL] THEN
        MATCH_MP_TAC(REAL_ARITH `x = --y ==> abs x = abs y`) THEN
        REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  EXISTS_TAC
   `ring_mat2 (Cx(exp((q:real^4)$1))) (Cx(&0)) (Cx(&0))
              (Cx(exp(q$2))):complex^2^2` THEN
  REWRITE_TAC[CR_TORUS_MEMBER] THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`exp((q:real^4)$1)`; `exp((q:real^4)$2)`] THEN
    REWRITE_TAC[REAL_EXP_NZ];
    ALL_TAC] THEN
  X_GEN_TAC `t:complex^2^2` THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:real` (X_CHOOSE_THEN `t2:real`
    STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[CR_TORUS_MUL; IN_ELIM_THM; RING_MAT2_COMPONENT; RE_CX] THEN
  SUBGOAL_THEN
   `ring_matrix_mul complex_ring
      (ring_mat2 (Cx t1) (Cx(&0)) (Cx(&0)) (Cx t2)) x IN
    group_carrier(general_linear_group complex_ring)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CR_GL2C_MUL_IN THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2; COMPLEX_MUL_RZERO;
      COMPLEX_SUB_RZERO; GSYM CX_MUL;
                GSYM CX_SUB; REAL_MUL_RZERO; REAL_SUB_RZERO; CX_INJ;
                  REAL_ENTIRE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CR_IWASAWA_COORDS_DIAG_LMUL] THEN
  REWRITE_TAC[IN_INTERVAL; DIMINDEX_4; FORALL_4; VECTOR_4;
              IN_REAL_INTERVAL] THEN
  SUBGOAL_THEN
   `?x1 x2. ~(x1 = &0) /\ ~(x2 = &0) /\
            ring_mat2 (Cx(exp((q:real^4)$1) * t1)) (Cx(&0)) (Cx(&0))
                      (Cx(exp(q$2) * t2)) =
            ring_mat2 (Cx x1) (Cx(&0)) (Cx(&0)) (Cx x2)`
   (fun th -> REWRITE_TAC[th]) THENL
   [MAP_EVERY EXISTS_TAC
     [`exp((q:real^4)$1) * t1`; `exp((q:real^4)$2) * t2`] THEN
    ASM_REWRITE_TAC[REAL_ENTIRE; REAL_EXP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs(exp((q:real^4)$1) * t1) = exp(log(abs t1) + q$1) /\
    abs(exp(q$2) * t2) = exp(log(abs t2) + q$2)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_EXP; REAL_EXP_ADD] THEN
    ASM_SIMP_TAC[EXP_LOG; GSYM REAL_ABS_NZ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((t1 * t2) / (abs t1 * abs t2)) = &1` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_DIV; REAL_ABS_MUL; REAL_ABS_ABS] THEN
    MATCH_MP_TAC REAL_DIV_REFL THEN
    ASM_REWRITE_TAC[REAL_ENTIRE; REAL_ABS_ZERO];
    ALL_TAC] THEN
  REWRITE_TAC[CR_REAL_EXP_GE_1; REAL_EXP_MONO_LE; REAL_BOUNDS_LE;
              REAL_ABS_MUL] THEN
  ASM_REWRITE_TAC[REAL_MUL_LID]);;

(* The section function of the split case.                                   *)
let CR_SPLIT_SECTION = prove
 (`!(ph:complex^2^2->complex) a1 a2 nu B R.
     cbd_real_u2_bi_invariant ph /\ &0 < a1 /\ &0 < a2 /\ ~(a1 = a2) /\
     haar_measure (subgroup_generated (general_linear_group complex_ring)
       (IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(&0)) (Cx(&0)) (Cx(x$2)))
       {x:real^2 | ~(x$1 * x$2 = &0)}))
                  (subtopology (general_linear_topology complex_ring euclidean)
                    (IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(&0)) (Cx(&0))
                    (Cx(x$2))) {x:real^2 | ~(x$1 * x$2 = &0)})) nu /\
     (!x. x IN group_carrier(general_linear_group complex_ring) /\ ~(ph x = vec
       0) ==> norm(x$1$2) <= B) /\
     B / abs(sqrt a1 - sqrt a2) <= R /\ B / (sqrt a1 + sqrt a2) <= R
     ==> twisted_section_fn_on (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean) (ring_matrix_map cnj)
       (ring_mat2 (Cx(sqrt a1)) (Cx(&0)) (Cx(&0)) (Cx(sqrt a2))) nu ph
           (\x. if x IN {x | x IN group_carrier(general_linear_group
             complex_ring) /\
                             cbd_real_iwasawa_coords x IN
                             interval[vector[&0; &0; --R; --R],
                                      vector[&1; &1; R; R]]}
                then inv(measure_value nu {t | t IN IMAGE (\x:real^2. ring_mat2
                  (Cx(x$1)) (Cx(&0)) (Cx(&0)) (Cx(x$2))) {x:real^2 | ~(x$1 *
                  x$2 = &0)} /\ abs(Re(t$1$1)) IN real_interval[&1,exp(&1)] /\
                  abs(Re(t$2$2)) IN real_interval[&1,exp(&1)]}) else &0)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TWISTED_SECTION_FN_ON_INDICATOR THEN
  EXISTS_TAC `IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(&0)) (Cx(&0))
    (Cx(x$2))) {x:real^2 | ~(x$1 * x$2 = &0)}` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CR_TORUS_BOX) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CR_TORUS_BOX4) THEN
  ASM_REWRITE_TAC[CR_GL2C_HAUSDORFF; CR_TORUS_SUBGROUP;
                  CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CR_IWASAWA_COORDS_PROPER THEN REWRITE_TAC[COMPACT_INTERVAL];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC CR_SPLIT_FIBRE THEN
    MAP_EVERY EXISTS_TAC [`B:real`] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* G. The split case: the value of the integral and the theorem.             *)
(* ------------------------------------------------------------------------- *)

(* For fph continuous on C and vanishing off a bounded set in the variable   *)
(* u -> d1 cnj u - d2 u: the integral over the Iwasawa coordinates of        *)
(* [q1, q2 in [0,1], |q3|, |q4| <= R] kap fph(d1 cnj u - d2 u), u = q3 + i   *)
(* q4, is kap / |d1^2 - d2^2| times the integral of fph over C.              *)
let CR_SPLIT_INTEGRAL_REAL4 = prove
 (`!(fph:complex->complex) d1 d2 kap R.
      ~(d1 = d2) /\ ~(d1 + d2 = &0) /\
      fph continuous_on (:complex) /\
      (!u. ~(fph(Cx d1 * cnj u - Cx d2 * u) = Cx(&0))
           ==> abs(Re u) <= R /\ abs(Im u) <= R)
      ==> (\q:real^4. (if q IN interval[vector[&0; &0; --R; --R],
                                         vector[&1; &1; R; R]]
                       then kap else &0) %
                      fph(Cx d1 * cnj(complex(q$3,q$4)) -
                          Cx d2 * complex(q$3,q$4)))
          absolutely_integrable_on (:real^4) /\
          integral (:real^4)
            (\q:real^4. (if q IN interval[vector[&0; &0; --R; --R],
                                           vector[&1; &1; R; R]]
                         then kap else &0) %
                        fph(Cx d1 * cnj(complex(q$3,q$4)) -
                            Cx d2 * complex(q$3,q$4))) =
          (kap / abs(d1 pow 2 - d2 pow 2)) % integral (:complex) fph`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `A = vector[vector[d1 - d2; &0]; vector[&0; --(d1 + d2)]]:real^2^2` THEN
  SUBGOAL_THEN
   `!y:complex. Cx d1 * cnj y - Cx d2 * y = (A:real^2^2) ** y`
  ASSUME_TAC THENL
   [EXPAND_TAC "A" THEN GEN_TAC THEN
    SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; matrix_vector_mul; LAMBDA_BETA;
             SUM_2; VECTOR_2; ARITH] THEN
    REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; RE_SUB; IM_SUB; RE_MUL_CX;
                IM_MUL_CX; RE_CNJ; IM_CNJ] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `det(A:real^2^2) = --((d1 - d2) * (d1 + d2))` ASSUME_TAC THENL
   [EXPAND_TAC "A" THEN REWRITE_TAC[DET_2; VECTOR_2] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (\y:complex. (A:real^2^2) ** y) (:complex) = (:complex)`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN X_GEN_TAC `z:complex` THEN
    EXISTS_TAC `vector[(z:complex)$1 / (d1 - d2);
                       z$2 / --(d1 + d2)]:complex` THEN
    EXPAND_TAC "A" THEN
    SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; matrix_vector_mul; LAMBDA_BETA;
             SUM_2; VECTOR_2; ARITH] THEN
    MAP_EVERY UNDISCH_TAC [`~(d1:real = d2)`; `~(d1 + d2 = &0)`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `hfun = \y:complex. (fph:complex->complex)((A:real^2^2) ** y)`
    THEN
  SUBGOAL_THEN `(hfun:complex->complex) continuous_on (:complex)`
  ASSUME_TAC THENL
   [EXPAND_TAC "hfun" THEN
    SUBGOAL_THEN
     `(\y:complex. (fph:complex->complex)((A:real^2^2) ** y)) =
      fph o (\y:complex. (A:real^2^2) ** y)`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
    ASM_SIMP_TAC[LINEAR_CONTINUOUS_ON; MATRIX_VECTOR_MUL_LINEAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:complex. ~(y IN interval[vector[--R; --R],vector[R; R]])
                ==> (hfun:complex->complex) y = Cx(&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:complex` THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN
    EXPAND_TAC "hfun" THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:complex` o check (fun th ->
      is_forall(concl th) && free_in `R:real` (concl th))) THEN
    ASM_REWRITE_TAC[IN_INTERVAL; DIMINDEX_2; FORALL_2; VECTOR_2; RE_DEF;
                    IM_DEF] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`hfun:complex->complex`; `vector[--R; --R]:complex`;
                 `vector[R; R]:complex`]
    ABSOLUTELY_INTEGRABLE_COMPACT_SUPPORT_INTERVAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN
    ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
    STRIP_TAC] THEN
  (* the linear change of variables *)
  MP_TAC(ISPECL [`fph:complex->complex`; `\y:complex. (A:real^2^2) ** y`;
                 `(:complex)`] INTEGRAL_CHANGE_OF_VARIABLES_LINEAR) THEN
  ASM_REWRITE_TAC[MATRIX_VECTOR_MUL_LINEAR; MATRIX_OF_MATRIX_VECTOR_MUL;
                  o_DEF] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `integral (:complex) (hfun:complex->complex) =
    inv(abs(d1 pow 2 - d2 pow 2)) % integral (:complex) (fph:complex->complex)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THEN
    REWRITE_TAC[VECTOR_MUL_ASSOC] THEN
    SUBGOAL_THEN
     `inv(abs(d1 pow 2 - d2 pow 2)) * abs(--((d1 - d2) * (d1 + d2))) = &1`
     (fun th -> ASM_REWRITE_TAC[th; VECTOR_MUL_LID]) THEN
    REWRITE_TAC[REAL_ABS_NEG;
                REAL_ARITH `(d1 - d2) * (d1 + d2) = d1 pow 2 - d2 pow 2`] THEN
    MATCH_MP_TAC REAL_MUL_LINV THEN REWRITE_TAC[REAL_ABS_ZERO] THEN
    MAP_EVERY UNDISCH_TAC [`~(d1:real = d2)`; `~(d1 + d2 = &0)`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  (* the product over real^2 x real^2 *)
  ABBREV_TAC
   `ff = \q:real^4. (if q IN interval[vector[&0; &0; --R; --R],
                                      vector[&1; &1; R; R]]
                     then kap else &0) %
                    (hfun:complex->complex)(complex(q$3,q$4))` THEN
  SUBGOAL_THEN
   `(\q:real^4. (if q IN interval[vector[&0; &0; --R; --R],
                                  vector[&1; &1; R; R]]
                 then kap else &0) %
                (fph:complex->complex)((A:real^2^2) ** complex(q$3,q$4))) = ff`
  SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ff"; "hfun"] THEN REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\x:real^2. if x IN interval[vector[&0; &0],vector[&1; &1]]
                then &1 else &0`;
    `\y:real^2. kap % (hfun:complex->complex) y`]
   REAL4_HAS_INTEGRAL_PRODUCT) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[COND_RAND; LIFT_NUM] THEN
      REWRITE_TAC[ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV;
                  ABSOLUTELY_INTEGRABLE_CONST];
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CMUL THEN ASM_REWRITE_TAC[]];
    BETA_TAC] THEN
  SUBGOAL_THEN
   `integral (:real^2)
      (\x:real^2. lift(if x IN interval[vector[&0; &0],vector[&1; &1]]
                       then &1 else &0)) = lift(&1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[COND_RAND; LIFT_NUM; INTEGRAL_RESTRICT_UNIV;
                INTEGRAL_CONST] THEN
    SUBGOAL_THEN `vector[&0; &0]:real^2 = vec 0 /\ vector[&1; &1]:real^2 = vec
      1`
     (fun th -> REWRITE_TAC[th; CONTENT_UNIT; VECTOR_MUL_LID]) THEN
    SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VEC_COMPONENT];
    ALL_TAC] THEN
  REWRITE_TAC[LIFT_DROP; VECTOR_MUL_LID] THEN
  SUBGOAL_THEN
   `(\p:real^4. (if (vector[p$1; p$2]:real^2) IN
                     interval[vector[&0; &0],vector[&1; &1]]
                 then &1 else &0) %
                kap % (hfun:complex->complex) (vector[p$3; p$4])) = ff`
  SUBST1_TAC THENL
   [EXPAND_TAC "ff" THEN REWRITE_TAC[FUN_EQ_THM; complex] THEN
    X_GEN_TAC `p:real^4` THEN
    REWRITE_TAC[IN_INTERVAL; DIMINDEX_2; DIMINDEX_4; FORALL_2; FORALL_4;
                VECTOR_2; VECTOR_4] THEN
    ASM_CASES_TAC
     `(--R <= (p:real^4)$3 /\ p$3 <= R) /\ --R <= p$4 /\ p$4 <= R` THENL
     [ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
      REWRITE_TAC[VECTOR_MUL_LID; VECTOR_MUL_LZERO];
      SUBGOAL_THEN
       `(hfun:complex->complex) (vector[(p:real^4)$3; p$4]) = Cx(&0)`
       (fun th -> REWRITE_TAC[th; COMPLEX_CMUL; COMPLEX_MUL_RZERO]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_INTERVAL; DIMINDEX_2; FORALL_2; VECTOR_2]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(ff:real^4->complex) absolutely_integrable_on (:real^4)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`ff:real^4->complex`; `vector[&0; &0; --R; --R]:real^4`;
      `vector[&1; &1; R; R]:real^4`]
     ABSOLUTELY_INTEGRABLE_COMPACT_SUPPORT_INTERVAL) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
      EXISTS_TAC
       `\q:real^4. kap % (hfun:complex->complex)(complex(q$3,q$4))` THEN
      CONJ_TAC THENL [EXPAND_TAC "ff" THEN SIMP_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN
      SUBGOAL_THEN
       `(\q:real^4. (hfun:complex->complex)(complex(q$3,q$4))) =
        hfun o (\q:real^4. complex(q$3,q$4))`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
       [MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN
        SIMP_TAC[linear; complex; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
                 VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT];
        ASM_SMT_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]];
      EXPAND_TAC "ff" THEN SIMP_TAC[VECTOR_MUL_LZERO]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
  ASM_SIMP_TAC[INTEGRAL_CMUL; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
  REWRITE_TAC[VECTOR_MUL_ASSOC; real_div] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[REAL_ABS_NEG;
              REAL_ARITH `(d1 - d2) * (d1 + d2) = d1 pow 2 - d2 pow 2`] THEN
  SUBGOAL_THEN `~(abs(d1 pow 2 - d2 pow 2) = &0)` MP_TAC THENL
   [REWRITE_TAC[REAL_ABS_ZERO] THEN
    MAP_EVERY UNDISCH_TAC [`~(d1:real = d2)`; `~(d1 + d2 = &0)`] THEN
    CONV_TAC REAL_RING;
    CONV_TAC REAL_FIELD]);;

let CR_SPLIT_SUPPORT = prove
 (`!(ph:complex^2^2->complex) d1 d2 B R u.
     &0 < d1 /\ &0 < d2 /\ ~(d1 = d2) /\
     (!x. x IN group_carrier(general_linear_group complex_ring) /\ ~(ph x = vec
       0) ==> norm(x$1$2) <= B) /\
     B / abs(d1 - d2) <= R /\ B / (d1 + d2) <= R /\
     ~(ph(ring_mat2 (Cx d1) (Cx d1 * cnj u - Cx d2 * u) (Cx(&0)) (Cx d2)) =
       Cx(&0))
     ==> abs(Re u) <= R /\ abs(Im u) <= R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `ring_mat2 (Cx d1) (Cx d1 * cnj u - Cx d2 * u) (Cx(&0)) (Cx d2):complex^2^2`
     o
   check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2; RING_MAT2_COMPONENT;
                  COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO; GSYM CX_MUL;
                GSYM CX_SUB; REAL_MUL_RZERO; REAL_SUB_RZERO; CX_INJ;
                  REAL_ENTIRE; COMPLEX_VEC_0] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `Cx d1 * cnj u - Cx d2 * u` COMPLEX_NORM_GE_RE_IM) THEN
  REWRITE_TAC[RE_SUB; IM_SUB; RE_MUL_CX; IM_MUL_CX; RE_CNJ; IM_CNJ] THEN
  SUBGOAL_THEN `&0 < abs(d1 - d2) /\ &0 < d1 + d2` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THENL
   [EXISTS_TAC `B / abs(d1 - d2)`; EXISTS_TAC `B / (d1 + d2)`] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THENL
   [SUBGOAL_THEN
     `abs(Re u) * abs(d1 - d2) = abs(d1 * Re u - d2 * Re u)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_ABS_MUL] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    SUBGOAL_THEN
     `abs(Im u) * (d1 + d2) = abs(d1 * --(Im u) - d2 * Im u)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `d1 + d2 = abs(d1 + d2)` SUBST1_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[GSYM REAL_ABS_MUL] THEN
      MATCH_MP_TAC(REAL_ARITH `x = --y ==> abs x = abs y`) THEN
      REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC]]);;

(* The value of the integral of the explicit section function.               *)
let CR_SPLIT_VALUE = prove
 (`!(ph:complex^2^2->complex) mu a1 a2 kap B R.
     continuous_map (general_linear_topology complex_ring euclidean,euclidean)
       ph /\ compact_in (general_linear_topology complex_ring euclidean)
       (general_linear_topology complex_ring euclidean closure_of {x | ~(ph x =
       vec 0)}) /\ cbd_real_u2_bi_invariant ph /\
     haar_measure (general_linear_group complex_ring) (general_linear_topology
       complex_ring euclidean) mu /\
     &0 < a1 /\ &0 < a2 /\ ~(a1 = a2) /\
     (!x. x IN group_carrier(general_linear_group complex_ring) /\ ~(ph x = vec
       0) ==> norm(x$1$2) <= B) /\
     B / abs(sqrt a1 - sqrt a2) <= R /\ B / (sqrt a1 + sqrt a2) <= R
     ==> measure_integral mu
           (\x. (if x IN {x | x IN group_carrier(general_linear_group
             complex_ring) /\
                              cbd_real_iwasawa_coords x IN
                              interval[vector[&0; &0; --R; --R],
                                       vector[&1; &1; R; R]]}
                 then kap else &0) %
                ph(ring_matrix_mul complex_ring (ring_matrix_inv complex_ring
                  x)
                     (ring_matrix_mul complex_ring (ring_mat2 (Cx(sqrt a1))
                       (Cx(&0)) (Cx(&0)) (Cx(sqrt a2))) (ring_matrix_map cnj
                       x)))) =
         Cx(measure_value mu cbd_real_box_c * kap / abs(a1 - a2)) *
         twisted_split_transform ph a1 a2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < sqrt a1 /\ &0 < sqrt a2 /\ ~(sqrt a1 = sqrt a2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; SQRT_INJ]; ALL_TAC] THEN
  SUBGOAL_THEN `(ring_mat2 (Cx(sqrt a1)) (Cx(&0)) (Cx(&0)) (Cx(sqrt a2))) IN
    group_carrier(general_linear_group complex_ring)` ASSUME_TAC THENL
   [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2; COMPLEX_MUL_RZERO;
     COMPLEX_SUB_RZERO; GSYM CX_MUL;
                GSYM CX_SUB; REAL_MUL_RZERO; REAL_SUB_RZERO; CX_INJ;
                  REAL_ENTIRE] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o ISPEC
   `\x:complex^2^2.
       (if x IN {x | x IN group_carrier(general_linear_group complex_ring) /\
                     cbd_real_iwasawa_coords x IN
                     interval[vector[&0; &0; --R; --R],
                              vector[&1; &1; R; R]]}
        then kap else &0) %
       (ph:complex^2^2->complex)
         (ring_matrix_mul complex_ring (ring_matrix_inv complex_ring x)
            (ring_matrix_mul complex_ring (ring_mat2 (Cx(sqrt a1)) (Cx(&0))
              (Cx(&0)) (Cx(sqrt a2))) (ring_matrix_map cnj x)))` o
   CONJUNCT2 o MATCH_MP CR_GL2C_HAAR_IWASAWA_EXP) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC BOREL_MEASURABLE_MAP_VECTOR_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC BOREL_MEASURABLE_MAP_INDICATOR_REAL THEN
        MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
        MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN
        REWRITE_TAC[CR_GL2C_HAUSDORFF] THEN
        MATCH_MP_TAC CR_IWASAWA_COORDS_PROPER THEN
        REWRITE_TAC[COMPACT_INTERVAL];
        MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
        MATCH_MP_TAC CR_TWISTED_CONJ_CONTINUOUS THEN ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`x:complex^2^2`; `k:complex^2^2`] THEN
      STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SIMP_TAC[CR_TWISTED_CONJ_RIGHT_U2; CR_IWASAWA_COORDS_RMUL;
                   CR_GL2C_MUL_IN;
                   COMPLEX_ROW_ISOMETRY_IN_GENERAL_LINEAR_GROUP]];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  REWRITE_TAC[IN_ELIM_THM; CR_IWASAWA_CHART_IN_GL; CR_IWASAWA_COORDS_CHART;
              CR_TWISTED_CONJ_CHART_DIAG_RING] THEN
  MP_TAC(ISPECL
   [`\z:complex. (ph:complex^2^2->complex)
                   (ring_mat2 (Cx(sqrt a1)) z (Cx(&0)) (Cx(sqrt a2)))`;
    `sqrt a1`; `sqrt a2`; `kap:real`; `R:real`] CR_SPLIT_INTEGRAL_REAL4) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      REWRITE_TAC[GSYM CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM o_DEF] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `general_linear_topology complex_ring
        euclidean:(complex^2^2)topology` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_INTO_GENERAL_LINEAR_COMPLEX_MAT2 THEN
      REWRITE_TAC[CONTINUOUS_MAP_VECTOR_CONST; CONTINUOUS_MAP_ID;
                  COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO; GSYM CX_MUL;
                GSYM CX_SUB; REAL_MUL_RZERO; REAL_SUB_RZERO; CX_INJ;
                  REAL_ENTIRE] THEN
      ASM_SIMP_TAC[REAL_LT_IMP_NZ];
      X_GEN_TAC `u:complex` THEN
      DISCH_TAC THEN MATCH_MP_TAC CR_SPLIT_SUPPORT THEN
      MAP_EVERY EXISTS_TAC
       [`ph:complex^2^2->complex`; `sqrt a1`; `sqrt a2`; `B:real`] THEN
      ASM_REWRITE_TAC[]];
    STRIP_TAC] THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_LEBESGUE; MEASURE_INTEGRABLE_LEBESGUE] THEN
  ASM_REWRITE_TAC[twisted_split_transform] THEN
  ASM_SIMP_TAC[CR_SU2_AVERAGE_U2; SQRT_POW_2; REAL_LT_IMP_LE] THEN
  REWRITE_TAC[COMPLEX_CMUL; COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[real_div; REAL_MUL_ASSOC]);;

let CR_TWISTED_ORBITAL_INTEGRAL_SPLIT_CORE = prove
 (`!(ph:complex^2^2->complex) mu a1 a2 nu v.
     continuous_map (general_linear_topology complex_ring euclidean,euclidean)
       ph /\ compact_in (general_linear_topology complex_ring euclidean)
       (general_linear_topology complex_ring euclidean closure_of {x | ~(ph x =
       vec 0)}) /\ cbd_real_u2_bi_invariant ph /\
     haar_measure (general_linear_group complex_ring) (general_linear_topology
       complex_ring euclidean) mu /\
     &0 < a1 /\ &0 < a2 /\ ~(a1 = a2) /\
     haar_measure (subgroup_generated (general_linear_group complex_ring)
       (IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(&0)) (Cx(&0)) (Cx(x$2)))
       {x:real^2 | ~(x$1 * x$2 = &0)}))
                  (subtopology (general_linear_topology complex_ring euclidean)
                    (IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(&0)) (Cx(&0))
                    (Cx(x$2))) {x:real^2 | ~(x$1 * x$2 = &0)})) nu /\
     is_twisted_orbital_integral_on (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean) (ring_matrix_map cnj)
       (ring_mat2 (Cx(sqrt a1)) (Cx(&0)) (Cx(&0)) (Cx(sqrt a2))) mu nu ph v
     ==> v = Cx(measure_value mu cbd_real_box_c / measure_value nu {t | t IN
       IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(&0)) (Cx(&0)) (Cx(x$2)))
       {x:real^2 | ~(x$1 * x$2 = &0)} /\ Re(t$1$1) IN real_interval[&1,exp(&1)]
       /\ Re(t$2$2) IN real_interval[&1,exp(&1)]}) *
             twisted_split_transform ph a1 a2 / Cx(&4 * abs(a1 - a2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < sqrt a1 /\ &0 < sqrt a2 /\ ~(sqrt a1 = sqrt a2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; SQRT_INJ]; ALL_TAC] THEN
  SUBGOAL_THEN `(ring_mat2 (Cx(sqrt a1)) (Cx(&0)) (Cx(&0)) (Cx(sqrt a2))) IN
    group_carrier(general_linear_group complex_ring)` ASSUME_TAC THENL
   [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2; COMPLEX_MUL_RZERO;
     COMPLEX_SUB_RZERO; GSYM CX_MUL;
                GSYM CX_SUB; REAL_MUL_RZERO; REAL_SUB_RZERO; CX_INJ;
                  REAL_ENTIRE] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `ph:complex^2^2->complex` CR_COMPACT_SUPPORT_ENTRY_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!x:complex^2^2.
       x IN group_carrier(general_linear_group complex_ring) /\
         ~((ph:complex^2^2->complex) x = vec 0)
       ==> norm(x$1$2) <= B`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `R = max (B / abs(sqrt a1 - sqrt a2)) (B / (sqrt a1 + sqrt a2))` THEN
  SUBGOAL_THEN
   `B / abs(sqrt a1 - sqrt a2) <= R /\ B / (sqrt a1 + sqrt a2) <= R`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CR_TORUS_BOX4) THEN
  MP_TAC(ISPECL
   [`ph:complex^2^2->complex`; `a1:real`; `a2:real`;
    `nu:(complex^2^2)measure_space`; `B:real`; `R:real`]
   CR_SPLIT_SECTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ph:complex^2^2->complex`; `mu:(complex^2^2)measure_space`;
    `a1:real`; `a2:real`; `inv(measure_value nu {t | t IN IMAGE (\x:real^2.
      ring_mat2 (Cx(x$1)) (Cx(&0)) (Cx(&0)) (Cx(x$2))) {x:real^2 | ~(x$1 * x$2
      = &0)} /\ abs(Re(t$1$1)) IN real_interval[&1,exp(&1)] /\ abs(Re(t$2$2))
      IN real_interval[&1,exp(&1)]})`;
    `B:real`; `R:real`] CR_SPLIT_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `measure_integral mu
     (\x:complex^2^2.
        (if x IN {x | x IN group_carrier(general_linear_group complex_ring) /\
                      cbd_real_iwasawa_coords x IN
                      interval[vector[&0; &0; --R; --R],
                               vector[&1; &1; R; R]]}
         then inv(&4 * measure_value nu {t | t IN IMAGE (\x:real^2. ring_mat2
           (Cx(x$1)) (Cx(&0)) (Cx(&0)) (Cx(x$2))) {x:real^2 | ~(x$1 * x$2 =
           &0)} /\ Re(t$1$1) IN real_interval[&1,exp(&1)] /\ Re(t$2$2) IN
           real_interval[&1,exp(&1)]}) else &0) %
        (ph:complex^2^2->complex)
          (ring_matrix_mul complex_ring (ring_matrix_inv complex_ring x)
             (ring_matrix_mul complex_ring (ring_mat2 (Cx(sqrt a1)) (Cx(&0))
               (Cx(&0)) (Cx(sqrt a2))) (ring_matrix_map cnj x))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CR_TWISTED_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`ph:complex^2^2->complex`; `mu:(complex^2^2)measure_space`;
      `nu:(complex^2^2)measure_space`; `(ring_mat2 (Cx(sqrt a1)) (Cx(&0))
        (Cx(&0)) (Cx(sqrt a2))):complex^2^2`] THEN
    ASM_SIMP_TAC[CR_SPLIT_TCENT] THEN CONJ_TAC THENL
     [REWRITE_TAC[CR_TORUS_MEMBER] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[CR_TORUS_MUL; RING_MAT2_EQ; CX_INJ] THEN
      REAL_ARITH_TAC;
      REWRITE_TAC[is_twisted_orbital_integral_on] THEN
      EXISTS_TAC
       `\x:complex^2^2.
          if x IN {x | x IN group_carrier(general_linear_group complex_ring) /\
                       cbd_real_iwasawa_coords x IN
                       interval[vector[&0; &0; --R; --R],
                                vector[&1; &1; R; R]]}
          then inv(&4 * measure_value nu {t | t IN IMAGE (\x:real^2. ring_mat2
            (Cx(x$1)) (Cx(&0)) (Cx(&0)) (Cx(x$2))) {x:real^2 | ~(x$1 * x$2 =
            &0)} /\ Re(t$1$1) IN real_interval[&1,exp(&1)] /\ Re(t$2$2) IN
            real_interval[&1,exp(&1)]}) else &0` THEN
      ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP]];
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[complex_div; real_div; CX_MUL; CX_INV; REAL_INV_MUL;
                COMPLEX_INV_MUL] THEN
    REWRITE_TAC[COMPLEX_MUL_AC]]);;

let GL2_COMPLEX_TWISTED_ORBITAL_INTEGRAL_SPLIT = prove
 (`!(ph:complex^2^2->complex) mu.
     continuous_map (general_linear_topology complex_ring euclidean,euclidean)
       ph /\ compact_in (general_linear_topology complex_ring euclidean)
       (general_linear_topology complex_ring euclidean closure_of {x | ~(ph x =
       vec 0)}) /\ cbd_real_u2_bi_invariant ph /\ haar_measure
       (general_linear_group complex_ring) (general_linear_topology
       complex_ring euclidean) mu
     ==> !a1 a2 nu v.
           &0 < a1 /\ &0 < a2 /\ ~(a1 = a2) /\
           haar_measure
            (subgroup_generated (general_linear_group complex_ring)
              {t | t IN group_carrier (general_linear_group complex_ring) /\
                   group_mul (general_linear_group complex_ring) (group_mul
                     (general_linear_group complex_ring) t (ring_mat2 (Cx(sqrt
                     a1)) (Cx(&0)) (Cx(&0)) (Cx(sqrt a2))))
                             (group_inv (general_linear_group complex_ring)
                               (ring_matrix_map cnj t)) = (ring_mat2 (Cx(sqrt
                               a1)) (Cx(&0)) (Cx(&0)) (Cx(sqrt a2)))})
            (subtopology (general_linear_topology complex_ring euclidean)
              {t | t IN group_carrier (general_linear_group complex_ring) /\
                   group_mul (general_linear_group complex_ring) (group_mul
                     (general_linear_group complex_ring) t (ring_mat2 (Cx(sqrt
                     a1)) (Cx(&0)) (Cx(&0)) (Cx(sqrt a2))))
                             (group_inv (general_linear_group complex_ring)
                               (ring_matrix_map cnj t)) = (ring_mat2 (Cx(sqrt
                               a1)) (Cx(&0)) (Cx(&0)) (Cx(sqrt a2)))}) nu /\
           is_twisted_orbital_integral_on (general_linear_group complex_ring)
             (general_linear_topology complex_ring euclidean) (ring_matrix_map
             cnj) (ring_mat2 (Cx(sqrt a1)) (Cx(&0)) (Cx(&0)) (Cx(sqrt a2)))
             mu nu ph v
           ==> v = Cx(measure_value mu cbd_real_box_c /
                      measure_value nu
                       {t | t IN {t | t IN group_carrier (general_linear_group
                         complex_ring) /\
                                      group_mul (general_linear_group
                                        complex_ring)
                                        (group_mul (general_linear_group
                                        complex_ring) t (ring_mat2 (Cx(sqrt
                                        a1)) (Cx(&0)) (Cx(&0)) (Cx(sqrt a2))))
                                        (group_inv (general_linear_group
                                        complex_ring) (ring_matrix_map cnj t))
                                        = (ring_mat2 (Cx(sqrt a1)) (Cx(&0))
                                        (Cx(&0)) (Cx(sqrt a2)))} /\
                            Re(t$1$1) IN real_interval[&1,exp(&1)] /\
                            Re(t$2$2) IN real_interval[&1,exp(&1)]}) *
                   twisted_split_transform ph a1 a2 / Cx(&4 * abs(a1 - a2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  ASM_SIMP_TAC[CR_TWISTED_CENTRALIZER_DIAG_EXPLICIT] THEN STRIP_TAC THEN
  MATCH_MP_TAC CR_TWISTED_ORBITAL_INTEGRAL_SPLIT_CORE THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* H. The elliptic case: the base points sqrt r rot(th/2) and the element of *)
(* the tree's transform, the torus of the real rotation-dilations, its box.  *)
(* ------------------------------------------------------------------------- *)

let CR_ELL_UNITARY = prove
 (`complex_row_isometry
     (ring_mat2 (Cx(inv(sqrt(&2)))) (--ii * Cx(inv(sqrt(&2))))
                (Cx(inv(sqrt(&2)))) (ii * Cx(inv(sqrt(&2))))) /\
   !r th.
     ring_matrix_mul complex_ring
       (ring_mat2 (Cx(inv(sqrt(&2)))) (--ii * Cx(inv(sqrt(&2))))
                  (Cx(inv(sqrt(&2)))) (ii * Cx(inv(sqrt(&2)))))
       (ring_mat2 (Cx(sqrt r * cos(th / &2))) (Cx(sqrt r * sin(th / &2)))
                  (Cx(--(sqrt r * sin(th / &2)))) (Cx(sqrt r * cos(th / &2))))
                    =
     ring_matrix_mul complex_ring
       (ring_mat2 (Cx(&0)) (Cx(sqrt r) * cexp(Cx(th / &2) * ii))
                  (Cx(sqrt r) * cexp(--(Cx(th / &2) * ii))) (Cx(&0)))
       (ring_matrix_map cnj
         (ring_mat2 (Cx(inv(sqrt(&2)))) (--ii * Cx(inv(sqrt(&2))))
                    (Cx(inv(sqrt(&2)))) (ii * Cx(inv(sqrt(&2))))))`,
  ABBREV_TAC `h = Cx(inv(sqrt(&2)))` THEN
  SUBGOAL_THEN `h * h = Cx(&1) / Cx(&2) /\ cnj h = h` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN REWRITE_TAC[CNJ_CX; GSYM CX_MUL; GSYM CX_DIV; CX_INJ]
     THEN
    REWRITE_TAC[GSYM REAL_INV_MUL; GSYM REAL_POW_2] THEN
    SIMP_TAC[SQRT_POW_2; REAL_POS] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC COMPLEX_ROW_ISOMETRY_OF_ROWS THEN
    ASM_REWRITE_TAC[CNJ_MUL; CNJ_NEG; CNJ_II] THEN
    MP_TAC COMPLEX_POW_II_2 THEN
    UNDISCH_TAC `h * h = Cx(&1) / Cx(&2)` THEN
    CONV_TAC COMPLEX_FIELD;
    REPEAT GEN_TAC THEN
    REWRITE_TAC[RING_MATRIX_MAP_MAT2; COMPLEX_RING_MATRIX_MUL_MAT2;
                RING_MAT2_EQ; CR_CEXP_HALF_ANGLE] THEN
    ASM_REWRITE_TAC[CNJ_MUL; CNJ_NEG; CNJ_II; CX_MUL; CX_NEG] THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING]);;

(* The twisted conjugate of sqrt r rot(th/2) by x is the twisted conjugate   *)
(* of the element of the tree's elliptic transform by m x.                   *)
let CR_ELL_CONJ = prove
 (`!(r:real) (th:real) (x:complex^2^2).
     x IN group_carrier(general_linear_group complex_ring)
     ==> ring_matrix_mul complex_ring (ring_matrix_inv complex_ring x)
           (ring_matrix_mul complex_ring (ring_mat2 (Cx(sqrt r * cos(th / &2)))
             (Cx(sqrt r * sin(th / &2))) (Cx(--(sqrt r * sin(th / &2))))
             (Cx(sqrt r * cos(th / &2)))) (ring_matrix_map cnj x)) =
         ring_matrix_mul complex_ring
           (ring_matrix_inv complex_ring (ring_matrix_mul complex_ring
             (ring_mat2 (Cx(inv(sqrt(&2)))) (--ii * Cx(inv(sqrt(&2))))
             (Cx(inv(sqrt(&2)))) (ii * Cx(inv(sqrt(&2))))) x))
           (ring_matrix_mul complex_ring (ring_mat2 (Cx(&0)) (Cx(sqrt r) *
             cexp(Cx(th / &2) * ii)) (Cx(sqrt r) * cexp(--(Cx(th / &2) * ii)))
             (Cx(&0)))
              (ring_matrix_map cnj (ring_matrix_mul complex_ring (ring_mat2
                (Cx(inv(sqrt(&2)))) (--ii * Cx(inv(sqrt(&2))))
                (Cx(inv(sqrt(&2)))) (ii * Cx(inv(sqrt(&2))))) x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(CONJUNCT1 CR_ELL_UNITARY) THEN
  MP_TAC(SPECL [`r:real`; `th:real`] (CONJUNCT2 CR_ELL_UNITARY)) THEN
  ABBREV_TAC `m:complex^2^2 = (ring_mat2 (Cx(inv(sqrt(&2)))) (--ii *
    Cx(inv(sqrt(&2)))) (Cx(inv(sqrt(&2)))) (ii * Cx(inv(sqrt(&2)))))` THEN
  ABBREV_TAC `dp:complex^2^2 = (ring_mat2 (Cx(&0)) (Cx(sqrt r) * cexp(Cx(th /
    &2) * ii)) (Cx(sqrt r) * cexp(--(Cx(th / &2) * ii))) (Cx(&0)))` THEN
  ABBREV_TAC `de:complex^2^2 = (ring_mat2 (Cx(sqrt r * cos(th / &2))) (Cx(sqrt
    r * sin(th / &2))) (Cx(--(sqrt r * sin(th / &2)))) (Cx(sqrt r * cos(th /
    &2))))` THEN
  DISCH_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP COMPLEX_ROW_ISOMETRY_IN_GENERAL_LINEAR_GROUP) THEN
  SUBGOAL_THEN
   `!y:complex^2^2.
      ring_matrix_mul complex_ring (ring_matrix_inv complex_ring m)
        (ring_matrix_mul complex_ring dp
           (ring_matrix_mul complex_ring (ring_matrix_map cnj m) y)) =
      ring_matrix_mul complex_ring de y`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_matrix_mul complex_ring (ring_matrix_inv complex_ring m)
        (ring_matrix_mul complex_ring
           (ring_matrix_mul complex_ring dp (ring_matrix_map cnj m))
             (y:complex^2^2))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_RING_MATRIX_MUL_ASSOC_2]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    REWRITE_TAC[COMPLEX_RING_MATRIX_MUL_ASSOC_2] THEN
    ASM_SIMP_TAC[CR_GL2C_MUL_LINV; CR_GL2C_MUL_LID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CR_GL2C_INV_MUL; CR_GL2C_CNJ_MUL] THEN
  REWRITE_TAC[GSYM COMPLEX_RING_MATRIX_MUL_ASSOC_2] THEN
  ASM_REWRITE_TAC[]);;

let CR_TWISTED_CONJ_CHART_ELL = prove
 (`!(r:real) (t:real) (q:real^4).
     group_mul (general_linear_group complex_ring)
       (group_inv (general_linear_group complex_ring)
          (cbd_real_iwasawa_chart q))
       (group_mul (general_linear_group complex_ring)
          (ring_mat2 (Cx(&0)) (Cx(sqrt r) * cexp(Cx(t / &2) * ii))
                     (Cx(sqrt r) * cexp(--(Cx(t / &2) * ii))) (Cx(&0)))
          (ring_matrix_map cnj (cbd_real_iwasawa_chart q))) =
     ring_mat2
      (Cx(sqrt r) * --(complex(q$3,q$4) * Cx(exp(q$1 - q$2)) *
                       cexp(--(Cx(t / &2) * ii))))
      (Cx(sqrt r) *
       (inv(Cx(exp(q$1 - q$2))) * cexp(Cx(t / &2) * ii) -
        Cx(norm(complex(q$3,q$4)) pow 2) * Cx(exp(q$1 - q$2)) *
        cexp(--(Cx(t / &2) * ii))))
      (Cx(sqrt r) * (Cx(exp(q$1 - q$2)) * cexp(--(Cx(t / &2) * ii))))
      (Cx(sqrt r) * (cnj(complex(q$3,q$4)) * Cx(exp(q$1 - q$2)) *
                     cexp(--(Cx(t / &2) * ii))))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `Cx(norm(complex((q:real^4)$3,q$4)) pow 2) =
    cnj(complex(q$3,q$4)) * complex(q$3,q$4)`
  SUBST1_TAC THENL [REWRITE_TAC[COMPLEX_MUL_CNJ; CX_POW]; ALL_TAC] THEN
  REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP; cbd_real_iwasawa_chart;
              RING_MATRIX_MAP_MAT2; COMPLEX_RING_MATRIX_INV_MAT2;
              COMPLEX_RING_MATRIX_MUL_MAT2; RING_MAT2_EQ; CNJ_MUL; CNJ_CX;
              REAL_EXP_SUB; CX_DIV] THEN
  MP_TAC(SPEC `(q:real^4)$1` REAL_EXP_NZ) THEN
  MP_TAC(SPEC `(q:real^4)$2` REAL_EXP_NZ) THEN
  REWRITE_TAC[GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD);;

let CR_TWISTED_CONJ_CHART_ELL_RING =
  REWRITE_RULE[CONJUNCT2 GENERAL_LINEAR_GROUP] CR_TWISTED_CONJ_CHART_ELL;;

let CR_TWISTED_ELL_SYMMETRY = prove
 (`!(ph:complex^2^2->complex) (r:real) (p:real) (u:complex) (t:real).
     cbd_real_u2_bi_invariant ph /\ &0 < r /\ &0 < p
     ==> ph(ring_mat2
             (Cx(sqrt r) * --(u * Cx p * cexp(--(Cx(--t / &2) * ii))))
             (Cx(sqrt r) *
              (inv(Cx p) * cexp(Cx(--t / &2) * ii) -
               Cx(norm u pow 2) * Cx p * cexp(--(Cx(--t / &2) * ii))))
             (Cx(sqrt r) * (Cx p * cexp(--(Cx(--t / &2) * ii))))
             (Cx(sqrt r) * (cnj u * Cx p * cexp(--(Cx(--t / &2) * ii))))) =
         ph(ring_mat2
             (Cx(sqrt r) * --(u * Cx p * cexp(--(Cx(t / &2) * ii))))
             (Cx(sqrt r) *
              (inv(Cx p) * cexp(Cx(t / &2) * ii) -
               Cx(norm u pow 2) * Cx p * cexp(--(Cx(t / &2) * ii))))
             (Cx(sqrt r) * (Cx p * cexp(--(Cx(t / &2) * ii))))
             (Cx(sqrt r) * (cnj u * Cx p * cexp(--(Cx(t / &2) * ii)))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `--(Cx(--t / &2) * ii) = Cx(t / &2) * ii /\
    Cx(--t / &2) * ii = --(Cx(t / &2) * ii)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[REAL_ARITH `--t / &2 = --(t / &2)`; CX_NEG] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ABBREV_TAC `w1 = cexp(Cx(t / &2) * ii)` THEN
  ABBREV_TAC `w2 = cexp(--(Cx(t / &2) * ii))` THEN
  SUBGOAL_THEN `cnj w1 = w2 /\ cnj w2 = w1 /\ w1 * w2 = Cx(&1)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["w1"; "w2"] THEN
    REWRITE_TAC[CNJ_CEXP; CNJ_NEG; CNJ_MUL; CNJ_CX; CNJ_II; GSYM CEXP_ADD] THEN
    REWRITE_TAC[COMPLEX_RING `Cx x * --ii = --(Cx x * ii)`;
                COMPLEX_NEG_NEG; COMPLEX_ADD_RINV; CEXP_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `Cx(norm(u:complex) pow 2) = cnj u * u` SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_MUL_CNJ; CX_POW]; ALL_TAC] THEN
  ABBREV_TAC `sr = Cx(sqrt r)` THEN ABBREV_TAC `pp = Cx p` THEN
  SUBGOAL_THEN
   `cnj sr = sr /\ cnj pp = pp /\ ~(pp = Cx(&0)) /\ ~(sr = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["sr"; "pp"] THEN
    ASM_SIMP_TAC[CNJ_CX; CX_INJ; SQRT_EQ_0; REAL_LT_IMP_LE; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`sr * --(u * pp * w2):complex`;
    `sr * (inv pp * w1 - (cnj u * u) * pp * w2):complex`;
    `sr * pp * w2:complex`; `sr * cnj u * pp * w2:complex`] o
   MATCH_MP CR_U2_BI_INVARIANT_ADJOINT) THEN
  ANTS_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`w1 * w2 = Cx(&1)`; `~(pp = Cx(&0))`; `~(sr = Cx(&0))`] THEN
    CONV_TAC COMPLEX_FIELD;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_REWRITE_TAC[CNJ_MUL; CNJ_NEG; CNJ_SUB; CNJ_INV; CNJ_CNJ] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`ring_mat2 (Cx(&0)) (--Cx(&1)) (Cx(&1)) (Cx(&0)):complex^2^2`;
    `ring_mat2 (Cx(&0)) (--Cx(&1)) (Cx(&1)) (Cx(&0)):complex^2^2`;
    `ring_mat2 (sr * --(cnj u * pp * w1)) (sr * pp * w1)
               (sr * (inv pp * w2 - (u * cnj u) * pp * w1))
               (sr * u * pp * w1):complex^2^2`] o
   GEN_REWRITE_RULE I [cbd_real_u2_bi_invariant]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[COMPLEX_ROW_ISOMETRY_MAT2] THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_MUL_RID; COMPLEX_ADD_LID;
                COMPLEX_ADD_RID; COMPLEX_MUL_RNEG; NORM_NEG;
                COMPLEX_MUL_LZERO; COMPLEX_SUB_LZERO; COMPLEX_NEG_NEG;
                COMPLEX_NORM_CX; REAL_ABS_NUM; COMPLEX_MUL_LID] THEN
    REAL_ARITH_TAC;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[COMPLEX_RING_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
  CONV_TAC COMPLEX_RING);;

let CR_ELL_BASE_IN_GL = prove
 (`!r th. &0 < r ==> (ring_mat2 (Cx(sqrt r * cos(th / &2))) (Cx(sqrt r * sin(th
   / &2))) (Cx(--(sqrt r * sin(th / &2)))) (Cx(sqrt r * cos(th / &2)))) IN
   group_carrier(general_linear_group complex_ring)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2; GSYM CX_MUL; GSYM CX_SUB;
              CX_INJ] THEN
  MP_TAC(SPEC `th / &2` SIN_CIRCLE) THEN
  MP_TAC(SPEC `r:real` SQRT_POW_2) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  UNDISCH_TAC `&0 < r` THEN CONV_TAC REAL_FIELD);;

let CR_ELL_DP_IN_GL = prove
 (`!r th. &0 < r ==> (ring_mat2 (Cx(&0)) (Cx(sqrt r) * cexp(Cx(th / &2) * ii))
   (Cx(sqrt r) * cexp(--(Cx(th / &2) * ii))) (Cx(&0))) IN
   group_carrier(general_linear_group complex_ring)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2] THEN
  SUBGOAL_THEN
   `cexp(Cx(th / &2) * ii) * cexp(--(Cx(th / &2) * ii)) = Cx(&1)`
  MP_TAC THENL
   [REWRITE_TAC[GSYM CEXP_ADD; COMPLEX_ADD_RINV; CEXP_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx(sqrt r) = Cx(&0))` MP_TAC THENL
   [ASM_SIMP_TAC[CX_INJ; SQRT_EQ_0; REAL_LT_IMP_NZ]; ALL_TAC] THEN
  CONV_TAC COMPLEX_FIELD);;

(* The matrix of the tree's twisted elliptic transform is invertible.        *)
let CR_ELL_MATRIX_IN_GL = prove
 (`!r th p (u:complex).
     &0 < r /\ ~(p = &0) ==> (ring_mat2 (Cx(sqrt r) * --(u * Cx p *
       cexp(--(Cx(th / &2) * ii)))) (Cx(sqrt r) * (inv(Cx p) * cexp(Cx(th / &2)
       * ii) - Cx(norm u pow 2) * Cx p * cexp(--(Cx(th / &2) * ii)))) (Cx(sqrt
       r) * (Cx p * cexp(--(Cx(th / &2) * ii)))) (Cx(sqrt r) * (cnj u * Cx p *
       cexp(--(Cx(th / &2) * ii))))) IN group_carrier(general_linear_group
       complex_ring)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2] THEN
  SUBGOAL_THEN `Cx(norm(u:complex) pow 2) = cnj u * u` SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_MUL_CNJ; CX_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `cexp(Cx(th / &2) * ii) * cexp(--(Cx(th / &2) * ii)) = Cx(&1)`
  MP_TAC THENL
   [REWRITE_TAC[GSYM CEXP_ADD; COMPLEX_ADD_RINV; CEXP_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx(sqrt r) = Cx(&0)) /\ ~(Cx p = Cx(&0))` MP_TAC THENL
   [ASM_SIMP_TAC[CX_INJ; SQRT_EQ_0; REAL_LT_IMP_NZ]; ALL_TAC] THEN
  CONV_TAC COMPLEX_FIELD);;

let CR_ELL_TORUS_SUBGROUP = prove
 (`IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(x$2)) (Cx(--(x$2))) (Cx(x$1)))
   {x:real^2 | ~(x$1 pow 2 + x$2 pow 2 = &0)} subgroup_of general_linear_group
   complex_ring`,
  REWRITE_TAC[subgroup_of; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
              CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE;
              IN_ELIM_THM] THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2;
              COMPLEX_RING_MATRIX_MUL_MAT2; COMPLEX_RING_MATRIX_INV_MAT2;
              COMPLEX_RING_MATRIX_1_MAT2; IN_IMAGE; IN_ELIM_THM] THEN
  REWRITE_TAC[GSYM CX_MUL; GSYM CX_SUB; GSYM CX_ADD; GSYM CX_NEG;
              GSYM CX_INV; CX_INJ; RING_MAT2_EQ] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:real^2` THEN CONV_TAC REAL_RING;
    EXISTS_TAC `vector[&1; &0]:real^2` THEN REWRITE_TAC[VECTOR_2] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN
    EXISTS_TAC
     `vector[(x:real^2)$1 / (x$1 pow 2 + x$2 pow 2);
             --(x$2) / (x$1 pow 2 + x$2 pow 2)]:real^2` THEN
    REWRITE_TAC[VECTOR_2] THEN POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD;
    X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN
    X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN
    EXISTS_TAC
     `vector[(x:real^2)$1 * (y:real^2)$1 - x$2 * y$2;
             x$1 * y$2 + x$2 * y$1]:real^2` THEN
    REWRITE_TAC[VECTOR_2] THEN
    MAP_EVERY UNDISCH_TAC
     [`~((x:real^2)$1 pow 2 + x$2 pow 2 = &0)`;
      `~((y:real^2)$1 pow 2 + y$2 pow 2 = &0)`] THEN
    CONV_TAC REAL_RING]);;

(* The twisted centralizer of sqrt r rot(th/2) in the form of the            *)
(* uniqueness theorem.                                                       *)
let CR_ELL_TCENT = prove
 (`!(r:real) (th:real).
     &0 < r /\ ~(sin th = &0)
     ==> {x | x IN group_carrier(general_linear_group complex_ring) /\
              group_mul (general_linear_group complex_ring)
                (group_mul (general_linear_group complex_ring) (group_inv
                  (general_linear_group complex_ring) x) (ring_mat2 (Cx(sqrt r
                  * cos(th / &2))) (Cx(sqrt r * sin(th / &2))) (Cx(--(sqrt r *
                  sin(th / &2)))) (Cx(sqrt r * cos(th / &2)))))
                  (ring_matrix_map cnj x) = (ring_mat2 (Cx(sqrt r * cos(th /
                  &2))) (Cx(sqrt r * sin(th / &2))) (Cx(--(sqrt r * sin(th /
                  &2)))) (Cx(sqrt r * cos(th / &2))))} =
         IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(x$2)) (Cx(--(x$2)))
           (Cx(x$1))) {x:real^2 | ~(x$1 pow 2 + x$2 pow 2 = &0)}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CR_TWISTED_CENTRALIZER_FORMS] THEN
  ASM_SIMP_TAC[CR_TWISTED_CENTRALIZER_ROT_EXPLICIT]);;

let CR_ELL_TORUS_TWISTED = prove
 (`!(r:real) (th:real).
     &0 < r /\ ~(sin th = &0)
     ==> !t. t IN IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(x$2)) (Cx(--(x$2)))
       (Cx(x$1))) {x:real^2 | ~(x$1 pow 2 + x$2 pow 2 = &0)}
             ==> t IN group_carrier(general_linear_group complex_ring) /\
                 ring_matrix_mul complex_ring
                   (ring_matrix_mul complex_ring
                      (ring_matrix_inv complex_ring t) (ring_mat2 (Cx(sqrt r *
                        cos(th / &2))) (Cx(sqrt r * sin(th / &2))) (Cx(--(sqrt
                        r * sin(th / &2)))) (Cx(sqrt r * cos(th / &2)))))
                        (ring_matrix_map cnj t) = (ring_mat2 (Cx(sqrt r *
                        cos(th / &2))) (Cx(sqrt r * sin(th / &2))) (Cx(--(sqrt
                        r * sin(th / &2)))) (Cx(sqrt r * cos(th / &2))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP CR_ELL_TCENT) THEN
  REWRITE_TAC[IN_ELIM_THM; CONJUNCT2 GENERAL_LINEAR_GROUP]);;

let CR_ELL_TORUS_MEMBER = prove
 (`!t:complex^2^2.
     t IN IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(x$2)) (Cx(--(x$2)))
       (Cx(x$1))) {x:real^2 | ~(x$1 pow 2 + x$2 pow 2 = &0)} <=>
     ?x1 x2. ~(x1 pow 2 + x2 pow 2 = &0) /\
             t = ring_mat2 (Cx x1) (Cx x2) (Cx(--x2)) (Cx x1)`,
  GEN_TAC THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:real^2` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`(x:real^2)$1`; `(x:real^2)$2`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `x1:real` (X_CHOOSE_THEN `x2:real`
      STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `vector[x1; x2]:real^2` THEN ASM_REWRITE_TAC[VECTOR_2]]);;

let CR_ELL_TORUS_DET = prove
 (`!x1 x2. ring_matrix_det complex_ring
             (ring_mat2 (Cx x1) (Cx x2) (Cx(--x2)) (Cx x1)) =
           Cx(x1 pow 2 + x2 pow 2)`,
  REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2; GSYM CX_MUL; GSYM CX_SUB;
              CX_INJ] THEN
  CONV_TAC REAL_RING);;

let CR_ELL_TORUS_SCALE = prove
 (`!c x1 x2.
     ring_matrix_mul complex_ring
       (ring_mat2 (Cx c) (Cx(&0)) (Cx(--(&0))) (Cx c))
       (ring_mat2 (Cx x1) (Cx x2) (Cx(--x2)) (Cx x1)) =
     ring_mat2 (Cx(c * x1)) (Cx(c * x2)) (Cx(--(c * x2))) (Cx(c * x1))`,
  REWRITE_TAC[COMPLEX_RING_MATRIX_MUL_MAT2; RING_MAT2_EQ; CX_MUL; CX_NEG] THEN
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC COMPLEX_RING);;

(* The box of the elliptic torus has finite positive measure.                *)
let CR_ELL_BOX = prove
 (`!nu. haar_measure (subgroup_generated (general_linear_group complex_ring)
   (IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(x$2)) (Cx(--(x$2))) (Cx(x$1)))
   {x:real^2 | ~(x$1 pow 2 + x$2 pow 2 = &0)}))
                     (subtopology (general_linear_topology complex_ring
                       euclidean) (IMAGE (\x:real^2. ring_mat2 (Cx(x$1))
                       (Cx(x$2)) (Cx(--(x$2))) (Cx(x$1))) {x:real^2 | ~(x$1 pow
                       2 + x$2 pow 2 = &0)})) nu
        ==> {t | t IN IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(x$2))
          (Cx(--(x$2))) (Cx(x$1))) {x:real^2 | ~(x$1 pow 2 + x$2 pow 2 = &0)}
          /\ Re(ring_matrix_det complex_ring t) IN real_interval[&1,exp(&2)]}
          IN measure_finite nu /\ &0 < measure_value nu {t | t IN IMAGE
          (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(x$2)) (Cx(--(x$2))) (Cx(x$1)))
          {x:real^2 | ~(x$1 pow 2 + x$2 pow 2 = &0)} /\ Re(ring_matrix_det
          complex_ring t) IN real_interval[&1,exp(&2)]}`,
  let comp_tac =
    REPEAT(FIRST
     [MATCH_MP_TAC CONTINUOUS_MAP_CX;
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_NEG;
      MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT;
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY;
      MATCH_ACCEPT_TAC CONTINUOUS_MAP_ID]) in
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC HAAR_MEASURE_SUBGROUP_COMPACT_FINITE_POS THEN
  MAP_EVERY EXISTS_TAC
   [`general_linear_group complex_ring:(complex^2^2)group`;
     `general_linear_topology complex_ring euclidean:(complex^2^2)topology`;
    `IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(x$2)) (Cx(--(x$2))) (Cx(x$1)))
      {x:real^2 | ~(x$1 pow 2 + x$2 pow 2 = &0)}`;
    `{t | t IN IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(x$2)) (Cx(--(x$2)))
      (Cx(x$1))) {x:real^2 | ~(x$1 pow 2 + x$2 pow 2 = &0)} /\
          &1 < Re(ring_matrix_det complex_ring t) /\
          Re(ring_matrix_det complex_ring t) < exp(&2)}`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&3 <= exp(&2)` ASSUME_TAC THENL
   [MP_TAC(SPEC `&2` REAL_EXP_LE_X) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `{t | t IN IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(x$2)) (Cx(--(x$2)))
       (Cx(x$1))) {x:real^2 | ~(x$1 pow 2 + x$2 pow 2 = &0)} /\
       Re(ring_matrix_det complex_ring t) IN real_interval[&1,exp(&2)]} =
      IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(x$2)) (Cx(--(x$2))) (Cx(x$1)))
        (cball(vec 0,exp(&1)) DIFF ball(vec 0,&1))`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; CR_NORM2_ANNULUS;
                  IN_REAL_INTERVAL] THEN
      X_GEN_TAC `t:complex^2^2` THEN EQ_TAC THENL
       [DISCH_THEN(CONJUNCTS_THEN2
         (X_CHOOSE_THEN `x:real^2` STRIP_ASSUME_TAC) MP_TAC) THEN
        ASM_REWRITE_TAC[CR_ELL_TORUS_DET; RE_CX] THEN DISCH_TAC THEN
        EXISTS_TAC `x:real^2` THEN ASM_REWRITE_TAC[];
        DISCH_THEN(X_CHOOSE_THEN `x:real^2` STRIP_ASSUME_TAC) THEN
        ASM_REWRITE_TAC[CR_ELL_TORUS_DET; RE_CX] THEN
        EXISTS_TAC `x:real^2` THEN REWRITE_TAC[] THEN CR_ASM_ARITH_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC
     `subtopology euclidean
        (cball(vec 0:real^2,exp(&1)) DIFF ball(vec 0,&1))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; SUBSET_REFL;
                  COMPACT_IN_EUCLIDEAN] THEN
      MATCH_MP_TAC COMPACT_DIFF THEN REWRITE_TAC[COMPACT_CBALL; OPEN_BALL];
      MATCH_MP_TAC CONTINUOUS_MAP_INTO_GENERAL_LINEAR_COMPLEX_MAT2 THEN
      REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY; CR_NORM2_ANNULUS] THEN
      REPEAT CONJ_TAC THENL
       [comp_tac; comp_tac; comp_tac; comp_tac;
        REWRITE_TAC[GSYM CX_MUL; GSYM CX_SUB; CX_INJ] THEN
        GEN_TAC THEN REAL_ARITH_TAC]];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    MATCH_MP_TAC CR_OPEN_IN_SUBTOPOLOGY_GL2C_INTERVAL THEN
    REWRITE_TAC[REWRITE_RULE[subgroup_of] CR_ELL_TORUS_SUBGROUP] THEN
    REWRITE_TAC[CR_MATRIX_DET_2; RE_DEF] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT THEN
    STRIP_ASSUME_TAC CR_GL2C_ENTRY_CONTINUOUS THEN CR_CONT_TAC;
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    EXISTS_TAC
     `ring_mat2 (Cx(&3 / &2)) (Cx(&0)) (Cx(--(&0)))
                (Cx(&3 / &2)):complex^2^2` THEN
    REWRITE_TAC[CR_ELL_TORUS_DET; RE_CX] THEN CONJ_TAC THENL
     [REWRITE_TAC[CR_ELL_TORUS_MEMBER] THEN
      MAP_EVERY EXISTS_TAC [`&3 / &2`; `&0`] THEN REWRITE_TAC[] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV;
      CONV_TAC REAL_RAT_REDUCE_CONV THEN CR_ASM_ARITH_TAC];
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_REAL_INTERVAL] THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CR_ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* I. The elliptic case: bounds, the compact set, the section function.      *)
(* ------------------------------------------------------------------------- *)

(* Bounds for p and u from bounds for three entries of the matrix of the     *)
(* tree's twisted elliptic transform.                                        *)
let CR_ELL_ENTRY_BOUNDS = prove
 (`!r th p (u:complex) B.
     &0 < r /\ ~(sin th = &0) /\ &0 < p /\
     norm(Cx(sqrt r) *
          (inv(Cx p) * cexp(Cx(th / &2) * ii) -
           Cx(norm u pow 2) * Cx p * cexp(--(Cx(th / &2) * ii)))) <= B /\
     norm(Cx(sqrt r) * (Cx p * cexp(--(Cx(th / &2) * ii)))) <= B /\
     norm(Cx(sqrt r) * (cnj u * Cx p * cexp(--(Cx(th / &2) * ii)))) <= B
     ==> sqrt r * abs(sin(th / &2)) / B <= p /\
         p <= B / sqrt r /\
         norm u <= B pow 2 / (r * abs(sin(th / &2)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  SUBGOAL_THEN `&0 < sqrt r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `~(sin(th / &2) = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(sin th = &0)` THEN
    MP_TAC(SPEC `th / &2` SIN_DOUBLE) THEN
    ASM_REWRITE_TAC[REAL_ARITH `&2 * th / &2 = th`; REAL_MUL_LZERO;
                    REAL_MUL_RZERO] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(cexp(--(Cx(th / &2) * ii))) = &1` ASSUME_TAC THENL
   [REWRITE_TAC[NORM_CEXP; RE_NEG; RE_MUL_CX; RE_II; REAL_MUL_RZERO;
                REAL_NEG_0; REAL_EXP_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; COMPLEX_NORM_CNJ;
                  REAL_MUL_RID] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
  ABBREV_TAC `nu2 = norm(u:complex) pow 2` THEN
  SUBGOAL_THEN `&0 <= nu2` ASSUME_TAC THENL
   [EXPAND_TAC "nu2" THEN REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
  MP_TAC(SPEC
   `inv(Cx p) * cexp(Cx(th / &2) * ii) -
    Cx nu2 * Cx p * cexp(--(Cx(th / &2) * ii))` COMPLEX_NORM_GE_RE_IM) THEN
  REWRITE_TAC[CR_CEXP_HALF_ANGLE; GSYM CX_INV; IM_SUB; IM_ADD; IM_MUL_CX;
              IM_CX; IM_MUL_II; RE_CX; REAL_ADD_LID; REAL_SUB_LZERO] THEN
  ABBREV_TAC `s = sin(th / &2)` THEN
  ABBREV_TAC
   `zn = norm(Cx(inv p) * (Cx(cos(th / &2)) + ii * Cx s) -
              Cx nu2 * Cx p * (Cx(cos(th / &2)) - ii * Cx s))` THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[REAL_ARITH
   `inv p * s - nu2 * p * --s = s * (inv p + nu2 * p)`] THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&0 < inv p /\ &0 <= nu2 * p /\ &0 < abs s`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_INV_EQ; REAL_LE_MUL; REAL_LT_IMP_LE;
                 GSYM REAL_ABS_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(inv p + nu2 * p) = inv p + nu2 * p` SUBST_ALL_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `sqrt r * abs s <= p * B` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `p * (sqrt r * abs s * (inv p + nu2 * p))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `p * (sqrt r * abs s * inv p)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_EQ_IMP_LE THEN
        UNDISCH_TAC `&0 < p` THEN CONV_TAC REAL_FIELD;
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
        ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `sqrt r * zn` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < B` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `sqrt r * p` THEN
    ASM_SIMP_TAC[REAL_LT_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `a * b / c = (a * b) / c`] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ; REAL_LT_MUL] THEN
  CONJ_TAC THENL
   [ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(sqrt r * norm(u:complex)) * (p * B)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(sqrt r * norm(u:complex)) * (sqrt r * abs s)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_EQ_IMP_LE THEN
        SUBGOAL_THEN `r = sqrt r * sqrt r` MP_TAC THENL
         [ASM_SIMP_TAC[GSYM REAL_POW_2; SQRT_POW_2; REAL_LT_IMP_LE];
          CONV_TAC REAL_RING];
        MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE; NORM_POS_LE]];
      REWRITE_TAC[REAL_POW_2] THEN
      SUBGOAL_THEN
       `(sqrt r * norm(u:complex)) * p * B = (sqrt r * norm u * p) * B`
      SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]]);;

let CR_ELL_PLO_POS = prove
 (`!r th B. &0 < r /\ ~(sin th = &0) /\ &0 < B
            ==> &0 < sqrt r * abs(sin(th / &2)) / B`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN
  ASM_SIMP_TAC[SQRT_POS_LT] THEN MATCH_MP_TAC REAL_LT_DIV THEN
  ASM_SIMP_TAC[GSYM REAL_ABS_NZ; CR_SIN_HALF_NZ]);;

(* Bounds for the Iwasawa coordinates of m x from bounds for the entries of  *)
(* the twisted conjugate of sqrt r rot(th/2) by x.                           *)
let CR_ELL_COORDS_BOUNDS = prove
 (`!r th (x:complex^2^2) (g:complex^2^2) B.
     &0 < r /\ ~(sin th = &0) /\ x IN group_carrier(general_linear_group
       complex_ring) /\
     ring_matrix_mul complex_ring (ring_matrix_inv complex_ring x)
       (ring_matrix_mul complex_ring (ring_mat2 (Cx(sqrt r * cos(th / &2)))
         (Cx(sqrt r * sin(th / &2))) (Cx(--(sqrt r * sin(th / &2)))) (Cx(sqrt r
         * cos(th / &2)))) (ring_matrix_map cnj x)) = g /\
     norm(g$1$1) <= B /\ norm(g$1$2) <= B /\
     norm(g$2$1) <= B /\ norm(g$2$2) <= B
     ==> sqrt r * abs(sin(th / &2)) / (&4 * B) <=
         exp((cbd_real_iwasawa_coords(ring_matrix_mul complex_ring (ring_mat2
           (Cx(inv(sqrt(&2)))) (--ii * Cx(inv(sqrt(&2)))) (Cx(inv(sqrt(&2))))
           (ii * Cx(inv(sqrt(&2))))) x))$1 -
             (cbd_real_iwasawa_coords(ring_matrix_mul complex_ring (ring_mat2
               (Cx(inv(sqrt(&2)))) (--ii * Cx(inv(sqrt(&2))))
               (Cx(inv(sqrt(&2)))) (ii * Cx(inv(sqrt(&2))))) x))$2) /\
         exp((cbd_real_iwasawa_coords(ring_matrix_mul complex_ring (ring_mat2
           (Cx(inv(sqrt(&2)))) (--ii * Cx(inv(sqrt(&2)))) (Cx(inv(sqrt(&2))))
           (ii * Cx(inv(sqrt(&2))))) x))$1 -
             (cbd_real_iwasawa_coords(ring_matrix_mul complex_ring (ring_mat2
               (Cx(inv(sqrt(&2)))) (--ii * Cx(inv(sqrt(&2))))
               (Cx(inv(sqrt(&2)))) (ii * Cx(inv(sqrt(&2))))) x))$2) <=
         (&4 * B) / sqrt r /\
         norm(complex
               ((cbd_real_iwasawa_coords(ring_matrix_mul complex_ring
                 (ring_mat2 (Cx(inv(sqrt(&2)))) (--ii * Cx(inv(sqrt(&2))))
                 (Cx(inv(sqrt(&2)))) (ii * Cx(inv(sqrt(&2))))) x))$3,
                (cbd_real_iwasawa_coords(ring_matrix_mul complex_ring
                  (ring_mat2 (Cx(inv(sqrt(&2)))) (--ii * Cx(inv(sqrt(&2))))
                  (Cx(inv(sqrt(&2)))) (ii * Cx(inv(sqrt(&2))))) x))$4))
         <= (&4 * B) pow 2 / (r * abs(sin(th / &2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:real`; `th:real`; `x:complex^2^2`] CR_ELL_CONJ) THEN
  ASM_REWRITE_TAC[] THEN
  ASSUME_TAC(CONJUNCT1 CR_ELL_UNITARY) THEN
  ABBREV_TAC `m:complex^2^2 = (ring_mat2 (Cx(inv(sqrt(&2)))) (--ii *
    Cx(inv(sqrt(&2)))) (Cx(inv(sqrt(&2)))) (ii * Cx(inv(sqrt(&2)))))` THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP COMPLEX_ROW_ISOMETRY_IN_GENERAL_LINEAR_GROUP) THEN
  SUBGOAL_THEN
   `ring_matrix_mul complex_ring (m:complex^2^2) (x:complex^2^2) IN
     group_carrier(general_linear_group complex_ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[CR_GL2C_MUL_IN]; ALL_TAC] THEN
  MP_TAC(SPEC `ring_matrix_mul complex_ring (m:complex^2^2) (x:complex^2^2)`
    CR_IWASAWA_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `y:complex^2^2 = ring_matrix_mul complex_ring (m:complex^2^2)
     (x:complex^2^2)` THEN
  ABBREV_TAC `q = cbd_real_iwasawa_coords y` THEN
  DISCH_THEN(X_CHOOSE_THEN `k:complex^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))) THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `(k:complex^2^2) IN group_carrier(general_linear_group
    complex_ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_ROW_ISOMETRY_IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_inv complex_ring k IN group_carrier(general_linear_group
     complex_ring) /\
    complex_row_isometry (ring_matrix_inv complex_ring k) /\
    complex_row_isometry
      (ring_matrix_inv complex_ring (ring_matrix_inv complex_ring k)) /\
    complex_row_isometry (ring_matrix_map cnj (ring_matrix_inv complex_ring
      k))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CR_GL2C_INV_IN; COMPLEX_ROW_ISOMETRY_INV;
                 COMPLEX_ROW_ISOMETRY_CNJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cbd_real_iwasawa_chart q =
    ring_matrix_mul complex_ring y (ring_matrix_inv complex_ring k)`
  ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[CR_GL2C_MUL_RCANCEL_INV];
    ALL_TAC] THEN
  MP_TAC(SPECL [`r:real`; `th:real`; `q:real^4`]
    CR_TWISTED_CONJ_CHART_ELL_RING) THEN
  FIRST_X_ASSUM(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o ONCE_DEPTH_CONV) [th]) THEN
  ASM_SIMP_TAC[CR_TWISTED_CONJ_RMUL] THEN
  DISCH_THEN(fun th ->
    MP_TAC(ISPECL
     [`ring_matrix_inv complex_ring
         (ring_matrix_inv complex_ring (k:complex^2^2))`;
      `ring_matrix_map cnj (ring_matrix_inv complex_ring (k:complex^2^2))`;
      `g:complex^2^2`; `B:real`] CR_U2_CONJ_ENTRY_BOUND) THEN
    ASM_REWRITE_TAC[th; RING_MAT2_COMPONENT]) THEN
  STRIP_TAC THEN MATCH_MP_TAC CR_ELL_ENTRY_BOUNDS THEN
  ASM_REWRITE_TAC[REAL_EXP_POS_LT]);;

(* The set on which the section function is constant is compact.             *)
let CR_ELL_SECTION_COMPACT = prove
 (`!(ph:complex^2^2->complex) r th.
     compact_in (general_linear_topology complex_ring euclidean)
       (general_linear_topology complex_ring euclidean closure_of {x | ~(ph x =
       vec 0)}) /\
     &0 < r /\ ~(sin th = &0)
     ==> compact_in (general_linear_topology complex_ring euclidean) {x | x IN
       group_carrier(general_linear_group complex_ring) /\ norm(ring_matrix_det
       complex_ring x) IN real_interval[&1,exp(&2)] /\ ring_matrix_mul
       complex_ring (ring_matrix_inv complex_ring x) (ring_matrix_mul
       complex_ring (ring_mat2 (Cx(sqrt r * cos(th / &2))) (Cx(sqrt r * sin(th
       / &2))) (Cx(--(sqrt r * sin(th / &2)))) (Cx(sqrt r * cos(th / &2))))
       (ring_matrix_map cnj x)) IN general_linear_topology complex_ring
       euclidean closure_of {x | ~((ph:complex^2^2->complex) x = vec 0)}}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`r:real`; `th:real`] CR_ELL_BASE_IN_GL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC o
    MATCH_MP CR_COMPACT_ENTRY_BOUND) THEN
  ASSUME_TAC(CONJUNCT1 CR_ELL_UNITARY) THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP COMPLEX_ROW_ISOMETRY_IN_GENERAL_LINEAR_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP COMPLEX_ROW_ISOMETRY_NORM_DET) THEN
  MATCH_MP_TAC CLOSED_COMPACT_IN THEN
  EXISTS_TAC
   `IMAGE (\y. ring_matrix_mul complex_ring
                 (ring_matrix_inv complex_ring (ring_mat2 (Cx(inv(sqrt(&2))))
                   (--ii * Cx(inv(sqrt(&2)))) (Cx(inv(sqrt(&2)))) (ii *
                   Cx(inv(sqrt(&2)))))) y)
      {y | y IN group_carrier(general_linear_group complex_ring) /\
           cbd_real_iwasawa_coords y IN
           interval[vector[log(sqrt r * abs(sin(th / &2)) / (&4 * B)) / &2;
                           --(log((&4 * B) / sqrt r)) / &2;
                           --((&4 * B) pow 2 / (r * abs(sin(th / &2))));
                           --((&4 * B) pow 2 / (r * abs(sin(th / &2))))],
                    vector[(&2 + log((&4 * B) / sqrt r)) / &2;
                           (&2 - log(sqrt r * abs(sin(th / &2)) / (&4 * B))) /
                           &2;
                           (&4 * B) pow 2 / (r * abs(sin(th / &2)));
                           (&4 * B) pow 2 / (r * abs(sin(th / &2)))]]}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CR_GL2C_LEFT_TRANSLATE_COMPACT THEN
    ASM_SIMP_TAC[CR_GL2C_INV_IN] THEN
    MATCH_MP_TAC CR_IWASAWA_COORDS_PROPER THEN REWRITE_TAC[COMPACT_INTERVAL];
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `x:complex^2^2` THEN STRIP_TAC THEN
    EXISTS_TAC `ring_matrix_mul complex_ring (ring_mat2 (Cx(inv(sqrt(&2))))
      (--ii * Cx(inv(sqrt(&2)))) (Cx(inv(sqrt(&2)))) (ii * Cx(inv(sqrt(&2)))))
      (x:complex^2^2)` THEN
    REWRITE_TAC[COMPLEX_RING_MATRIX_MUL_ASSOC_2] THEN
    ASM_SIMP_TAC[CR_GL2C_MUL_LINV; CR_GL2C_MUL_LID; CR_GL2C_MUL_IN] THEN
    MP_TAC(ISPECL
     [`r:real`; `th:real`; `x:complex^2^2`;
      `ring_matrix_mul complex_ring (ring_matrix_inv complex_ring x)
         (ring_matrix_mul complex_ring (ring_mat2 (Cx(sqrt r * cos(th / &2)))
           (Cx(sqrt r * sin(th / &2))) (Cx(--(sqrt r * sin(th / &2)))) (Cx(sqrt
           r * cos(th / &2)))) (ring_matrix_map cnj x)):complex^2^2`;
      `B:real`] CR_ELL_COORDS_BOUNDS) THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `&0 <= (cbd_real_iwasawa_coords
              (ring_matrix_mul complex_ring (ring_mat2 (Cx(inv(sqrt(&2))))
                (--ii * Cx(inv(sqrt(&2)))) (Cx(inv(sqrt(&2)))) (ii *
                Cx(inv(sqrt(&2))))) (x:complex^2^2)))$1 +
            (cbd_real_iwasawa_coords
              (ring_matrix_mul complex_ring (ring_mat2 (Cx(inv(sqrt(&2))))
                (--ii * Cx(inv(sqrt(&2)))) (Cx(inv(sqrt(&2)))) (ii *
                Cx(inv(sqrt(&2))))) x))$2 /\
      (cbd_real_iwasawa_coords
        (ring_matrix_mul complex_ring (ring_mat2 (Cx(inv(sqrt(&2)))) (--ii *
          Cx(inv(sqrt(&2)))) (Cx(inv(sqrt(&2)))) (ii * Cx(inv(sqrt(&2)))))
          x))$1 +
      (cbd_real_iwasawa_coords
        (ring_matrix_mul complex_ring (ring_mat2 (Cx(inv(sqrt(&2)))) (--ii *
          Cx(inv(sqrt(&2)))) (Cx(inv(sqrt(&2)))) (ii * Cx(inv(sqrt(&2)))))
          x))$2 <= &2`
    MP_TAC THENL
     [REWRITE_TAC[cbd_real_iwasawa_coords; VECTOR_4;
                  GSYM CR_MATRIX_DET_2;
                  REAL_ARITH `(a - b) + b:real = a`] THEN
      ASM_REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MUL_2; COMPLEX_NORM_MUL;
                      REAL_MUL_LID] THEN
      UNDISCH_TAC
       `norm(ring_matrix_det complex_ring (x:complex^2^2)) IN
        real_interval[&1,exp(&2)]` THEN
      REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[];
        GEN_REWRITE_TAC RAND_CONV [GSYM LOG_EXP] THEN
        MATCH_MP_TAC LOG_MONO_LE_IMP THEN CR_ASM_ARITH_TAC];
      ALL_TAC] THEN
    ABBREV_TAC
     `q = cbd_real_iwasawa_coords
            (ring_matrix_mul complex_ring (ring_mat2 (Cx(inv(sqrt(&2)))) (--ii
              * Cx(inv(sqrt(&2)))) (Cx(inv(sqrt(&2)))) (ii *
              Cx(inv(sqrt(&2))))) (x:complex^2^2))` THEN
    ABBREV_TAC `plo = sqrt r * abs(sin(th / &2)) / (&4 * B)` THEN
    ABBREV_TAC `pup = (&4 * B) / sqrt r` THEN
    ABBREV_TAC `R = (&4 * B) pow 2 / (r * abs(sin(th / &2)))` THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 < plo` ASSUME_TAC THENL
     [EXPAND_TAC "plo" THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[SQRT_POS_LT] THEN
      MATCH_MP_TAC REAL_LT_DIV THEN
      CONJ_TAC THENL [ALL_TAC; CR_ASM_ARITH_TAC] THEN
      REWRITE_TAC[GSYM REAL_ABS_NZ] THEN DISCH_TAC THEN
      UNDISCH_TAC `~(sin th = &0)` THEN
      MP_TAC(SPEC `th / &2` SIN_DOUBLE) THEN
      ASM_REWRITE_TAC[REAL_ARITH `&2 * th / &2 = th`; REAL_MUL_LZERO;
                      REAL_MUL_RZERO] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`plo:real`; `exp((q:real^4)$1 - q$2)`] LOG_MONO_LE_IMP) THEN
    MP_TAC(SPECL [`exp((q:real^4)$1 - q$2)`; `pup:real`] LOG_MONO_LE_IMP) THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LT; LOG_EXP] THEN
    MP_TAC(SPEC `complex((q:real^4)$3,q$4)` COMPLEX_NORM_GE_RE_IM) THEN
    REWRITE_TAC[RE; IM] THEN
    REWRITE_TAC[IN_INTERVAL; DIMINDEX_4; FORALL_4; VECTOR_4] THEN
    CR_ASM_ARITH_TAC;
    SUBGOAL_THEN
     `{x | x IN group_carrier(general_linear_group complex_ring) /\
       norm(ring_matrix_det complex_ring x) IN real_interval[&1,exp(&2)] /\
       ring_matrix_mul complex_ring (ring_matrix_inv complex_ring x)
       (ring_matrix_mul complex_ring (ring_mat2 (Cx(sqrt r * cos(th / &2)))
       (Cx(sqrt r * sin(th / &2))) (Cx(--(sqrt r * sin(th / &2)))) (Cx(sqrt r *
       cos(th / &2)))) (ring_matrix_map cnj x)) IN general_linear_topology
       complex_ring euclidean closure_of {x | ~((ph:complex^2^2->complex) x =
       vec 0)}} =
      {x | x IN topspace(general_linear_topology complex_ring euclidean) /\
           (\x:complex^2^2. norm(ring_matrix_det complex_ring x)) x IN
           real_interval[&1,exp(&2)]} INTER
      {x | x IN topspace(general_linear_topology complex_ring euclidean) /\
           (\x:complex^2^2.
               ring_matrix_mul complex_ring (ring_matrix_inv complex_ring x)
                 (ring_matrix_mul complex_ring (ring_mat2 (Cx(sqrt r * cos(th /
                   &2))) (Cx(sqrt r * sin(th / &2))) (Cx(--(sqrt r * sin(th /
                   &2)))) (Cx(sqrt r * cos(th / &2)))) (ring_matrix_map cnj
                   x))) x IN
           general_linear_topology complex_ring euclidean closure_of {x |
             ~((ph:complex^2^2->complex) x = vec 0)}}`
    SUBST1_TAC THENL
     [REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; EXTENSION; IN_INTER;
                  IN_ELIM_THM] THEN
      GEN_TAC THEN CONV_TAC TAUT;
      ALL_TAC] THEN
    MATCH_MP_TAC CLOSED_IN_INTER THEN CONJ_TAC THEN
    MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THENL
     [EXISTS_TAC `euclideanreal` THEN
      REWRITE_TAC[GSYM REAL_CLOSED_IN; REAL_CLOSED_REAL_INTERVAL] THEN
      REWRITE_TAC[CR_MATRIX_DET_2] THEN
      STRIP_ASSUME_TAC CR_GL2C_ENTRY_CONTINUOUS THEN CR_CONT_TAC;
      EXISTS_TAC `general_linear_topology complex_ring
        euclidean:(complex^2^2)topology` THEN
      REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN
      MATCH_MP_TAC CR_TWISTED_CONJ_MAP_CONTINUOUS THEN ASM_REWRITE_TAC[]]]);;

(* The fibres of the compact set over the points of the twisted orbit.       *)
let CR_ELL_FIBRE = prove
 (`!(ph:complex^2^2->complex) r th.
     &0 < r /\ ~(sin th = &0)
     ==> !x. x IN group_carrier(general_linear_group complex_ring) /\
             ~(ph(ring_matrix_mul complex_ring (ring_matrix_inv complex_ring x)
                    (ring_matrix_mul complex_ring (ring_mat2 (Cx(sqrt r *
                      cos(th / &2))) (Cx(sqrt r * sin(th / &2))) (Cx(--(sqrt r
                      * sin(th / &2)))) (Cx(sqrt r * cos(th / &2))))
                      (ring_matrix_map cnj x))) = vec 0)
             ==> ?a. a IN IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(x$2))
               (Cx(--(x$2))) (Cx(x$1))) {x:real^2 | ~(x$1 pow 2 + x$2 pow 2 =
               &0)} /\
                     !t. t IN IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(x$2))
                       (Cx(--(x$2))) (Cx(x$1))) {x:real^2 | ~(x$1 pow 2 + x$2
                       pow 2 = &0)}
                         ==> (ring_matrix_mul complex_ring t x IN {x | x IN
                           group_carrier(general_linear_group complex_ring) /\
                           norm(ring_matrix_det complex_ring x) IN
                           real_interval[&1,exp(&2)] /\ ring_matrix_mul
                           complex_ring (ring_matrix_inv complex_ring x)
                           (ring_matrix_mul complex_ring (ring_mat2 (Cx(sqrt r
                           * cos(th / &2))) (Cx(sqrt r * sin(th / &2)))
                           (Cx(--(sqrt r * sin(th / &2)))) (Cx(sqrt r * cos(th
                           / &2)))) (ring_matrix_map cnj x)) IN
                           general_linear_topology complex_ring euclidean
                           closure_of {x | ~((ph:complex^2^2->complex) x = vec
                           0)}} <=>
                              ring_matrix_mul complex_ring a t IN {t | t IN
                                IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(x$2))
                                (Cx(--(x$2))) (Cx(x$1))) {x:real^2 | ~(x$1 pow
                                2 + x$2 pow 2 = &0)} /\ Re(ring_matrix_det
                                complex_ring t) IN
                                real_interval[&1,exp(&2)]})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:complex^2^2` THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`r:real`; `th:real`] CR_ELL_BASE_IN_GL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`r:real`; `th:real`] CR_ELL_TORUS_TWISTED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `de:complex^2^2 = (ring_mat2 (Cx(sqrt r * cos(th / &2))) (Cx(sqrt
    r * sin(th / &2))) (Cx(--(sqrt r * sin(th / &2)))) (Cx(sqrt r * cos(th /
    &2))))` THEN
  ABBREV_TAC `n = norm(ring_matrix_det complex_ring (x:complex^2^2))` THEN
  SUBGOAL_THEN `&0 < n` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ASM_SIMP_TAC[COMPLEX_NORM_NZ; CR_GL2C_DET_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt n pow 2 = n /\ &0 < sqrt n` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POW_2; SQRT_POS_LT; REAL_LT_IMP_LE]; ALL_TAC] THEN
  ABBREV_TAC `c = sqrt n` THEN
  SUBGOAL_THEN
   `ring_matrix_mul complex_ring (ring_matrix_inv complex_ring x)
      (ring_matrix_mul complex_ring de (ring_matrix_map cnj x)) IN
    general_linear_topology complex_ring euclidean closure_of {x |
      ~((ph:complex^2^2->complex) x = vec 0)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[SUBSET] CLOSURE_OF_SUBSET_INTER) THEN
    ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM;
                    TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    MATCH_MP_TAC CR_GL2C_MUL_IN THEN ASM_SIMP_TAC[CR_GL2C_INV_IN] THEN
    MATCH_MP_TAC CR_GL2C_MUL_IN THEN ASM_SIMP_TAC[CR_GL2C_CNJ_IN];
    ALL_TAC] THEN
  EXISTS_TAC `ring_mat2 (Cx c) (Cx(&0)) (Cx(--(&0))) (Cx c):complex^2^2` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[CR_ELL_TORUS_MEMBER] THEN
    MAP_EVERY EXISTS_TAC [`c:real`; `&0`] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    CR_ASM_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `t:complex^2^2` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:complex^2^2` o
    check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `ring_matrix_mul complex_ring
      (ring_matrix_inv complex_ring
         (ring_matrix_mul complex_ring (t:complex^2^2) (x:complex^2^2)))
      (ring_matrix_mul complex_ring (de:complex^2^2)
         (ring_matrix_map cnj (ring_matrix_mul complex_ring t x))) =
    ring_matrix_mul complex_ring (ring_matrix_inv complex_ring x)
      (ring_matrix_mul complex_ring de (ring_matrix_map cnj x))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CR_TWISTED_CONJ_LMUL_CENTRALIZER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CR_GL2C_MUL_IN; COMPLEX_RING_MATRIX_DET_MUL_2;
               COMPLEX_NORM_MUL] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CR_ELL_TORUS_MEMBER]) THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:real` (X_CHOOSE_THEN `x2:real`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
  SUBGOAL_THEN
   `ring_mat2 (Cx(c * x1)) (Cx(c * x2)) (Cx(--(c * x2))) (Cx(c * x1)) IN
    IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(x$2)) (Cx(--(x$2))) (Cx(x$1)))
      {x:real^2 | ~(x$1 pow 2 + x$2 pow 2 = &0)}`
  ASSUME_TAC THENL
   [REWRITE_TAC[CR_ELL_TORUS_MEMBER] THEN
    MAP_EVERY EXISTS_TAC [`c * x1:real`; `c * x2:real`] THEN
    REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`c pow 2 = n`; `&0 < n`; `~(x1 pow 2 + x2 pow 2 = &0)`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[CR_ELL_TORUS_SCALE; CR_ELL_TORUS_DET; COMPLEX_NORM_CX;
                  GSYM CX_MUL; RE_CX; IN_REAL_INTERVAL] THEN
  MATCH_MP_TAC(MESON[]
   `a = b ==> ((&1 <= a /\ a <= e) <=> (&1 <= b /\ b <= e))`) THEN
  SUBGOAL_THEN `abs(x1 pow 2 + x2 pow 2) = x1 pow 2 + x2 pow 2`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_ABS_REFL] THEN MATCH_MP_TAC REAL_LE_ADD THEN
    REWRITE_TAC[REAL_LE_POW_2];
    UNDISCH_TAC `c pow 2 = n` THEN CONV_TAC REAL_RING]);;

(* The section function of the elliptic case.                                *)
let CR_ELL_SECTION = prove
 (`!(ph:complex^2^2->complex) r th nu.
     compact_in (general_linear_topology complex_ring euclidean)
       (general_linear_topology complex_ring euclidean closure_of {x | ~(ph x =
       vec 0)}) /\
     &0 < r /\ ~(sin th = &0) /\
     haar_measure (subgroup_generated (general_linear_group complex_ring)
       (IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(x$2)) (Cx(--(x$2)))
       (Cx(x$1))) {x:real^2 | ~(x$1 pow 2 + x$2 pow 2 = &0)}))
                  (subtopology (general_linear_topology complex_ring euclidean)
                    (IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(x$2))
                    (Cx(--(x$2))) (Cx(x$1))) {x:real^2 | ~(x$1 pow 2 + x$2 pow
                    2 = &0)})) nu
     ==> twisted_section_fn_on (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean) (ring_matrix_map cnj)
       (ring_mat2 (Cx(sqrt r * cos(th / &2))) (Cx(sqrt r * sin(th / &2)))
       (Cx(--(sqrt r * sin(th / &2)))) (Cx(sqrt r * cos(th / &2)))) nu ph
           (\x. if x IN {x | x IN group_carrier(general_linear_group
             complex_ring) /\ norm(ring_matrix_det complex_ring x) IN
             real_interval[&1,exp(&2)] /\ ring_matrix_mul complex_ring
             (ring_matrix_inv complex_ring x) (ring_matrix_mul complex_ring
             (ring_mat2 (Cx(sqrt r * cos(th / &2))) (Cx(sqrt r * sin(th / &2)))
             (Cx(--(sqrt r * sin(th / &2)))) (Cx(sqrt r * cos(th / &2))))
             (ring_matrix_map cnj x)) IN general_linear_topology complex_ring
             euclidean closure_of {x | ~((ph:complex^2^2->complex) x = vec 0)}}
             then inv(measure_value nu {t | t IN IMAGE (\x:real^2. ring_mat2
             (Cx(x$1)) (Cx(x$2)) (Cx(--(x$2))) (Cx(x$1))) {x:real^2 | ~(x$1 pow
             2 + x$2 pow 2 = &0)} /\ Re(ring_matrix_det complex_ring t) IN
             real_interval[&1,exp(&2)]}) else &0)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TWISTED_SECTION_FN_ON_INDICATOR THEN
  EXISTS_TAC `IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(x$2)) (Cx(--(x$2)))
    (Cx(x$1))) {x:real^2 | ~(x$1 pow 2 + x$2 pow 2 = &0)}` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CR_ELL_BOX) THEN
  ASM_REWRITE_TAC[CR_GL2C_HAUSDORFF; CR_ELL_TORUS_SUBGROUP;
                  CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CR_ELL_SECTION_COMPACT THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    MATCH_MP_TAC CR_ELL_FIBRE THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* J. The elliptic case: the value of the integral and the theorem.          *)
(* ------------------------------------------------------------------------- *)

(* For a function psi p u (p > 0, u complex) that is continuous and has      *)
(* compact support in (0,oo) x C: the integral over the Iwasawa coordinates  *)
(* q of [q1 + q2 in [0,2]] kap psi(exp(q1 - q2), q3 + i q4) is kap times the *)
(* iterated integral of psi(p,u) / p over u in C and p > 0.                  *)
let CR_ELLIPTIC_INTEGRAL_REAL4 = prove
 (`!(psi:real->complex->complex) kap p1 p2 R.
      &0 < p1 /\
      (\z:real^3. psi (z$1) (complex(z$2,z$3))) continuous_on
      interval[vector[p1; --R; --R],vector[p2; R; R]] /\
      (!p u. &0 < p /\
             ~(p1 <= p /\ p <= p2 /\ abs(Re u) <= R /\ abs(Im u) <= R)
             ==> psi p u = Cx(&0))
      ==> (\q:real^4. (if &0 <= q$1 + q$2 /\ q$1 + q$2 <= &2
                       then kap else &0) %
                      psi (exp(q$1 - q$2)) (complex(q$3,q$4)))
          absolutely_integrable_on (:real^4) /\
          integral (:real^4)
            (\q:real^4. (if &0 <= q$1 + q$2 /\ q$1 + q$2 <= &2
                         then kap else &0) %
                        psi (exp(q$1 - q$2)) (complex(q$3,q$4))) =
          kap % integral {p:real^1 | &0 < drop p}
                  (\p. integral (:complex)
                         (\u. inv(Cx(drop p)) * psi (drop p) u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `fv = \z:real^4. (if &0 <= z$1 /\ z$1 <= &2 then kap else &0) %
                    (inv(&2 * z$2) %
                     (psi:real->complex->complex) (z$2) (complex(z$3,z$4)))`
                       THEN
  ABBREV_TAC
   `ff = \q:real^4. (if &0 <= q$1 + q$2 /\ q$1 + q$2 <= &2
                     then kap else &0) %
                    (psi:real->complex->complex) (exp(q$1 - q$2))
                       (complex(q$3,q$4))` THEN
  (* Step 1: the change of variables (q1 + q2, exp(q1 - q2), q3, q4).        *)
  MP_TAC(ISPECL
   [`\q:real^4. vector[q$1 + q$2; exp(q$1 - q$2); q$3; q$4]:real^4`;
    `\q:real^4. \h:real^4.
        (vector[vector[&1; &1; &0; &0];
                vector[exp(q$1 - q$2); --(exp(q$1 - q$2)); &0; &0];
                vector[&0; &0; &1; &0];
                vector[&0; &0; &0; &1]]:real^4^4) ** h`;
    `(:real^4)`; `fv:real^4->complex`]
   MEASURE_INTEGRAL_RESTRICT_LEBESGUE_CHANGE_OF_VARIABLES) THEN
  REWRITE_TAC[LEBESGUE_MEASURABLE_UNIV; WITHIN_UNIV; IN_UNIV] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `p:real^4` THEN
      ONCE_REWRITE_TAC[HAS_DERIVATIVE_COMPONENTWISE_AT] THEN
      REWRITE_TAC[DIMINDEX_4; FORALL_4; VECTOR_4] THEN
      SIMP_TAC[matrix_vector_mul; LAMBDA_BETA; DIMINDEX_4; ARITH; SUM_4;
               VECTOR_4] THEN
      REPEAT CONJ_TAC THEN CR_DIFF_LIFT_TAC THEN GEN_TAC THEN
      REWRITE_TAC[LIFT_EQ] THEN CONV_TAC REAL_RING;
      SIMP_TAC[CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4; REAL_EXP_INJ] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\q:real^4. vector[q$1 + q$2; exp(q$1 - q$2); q$3; q$4]:real^4)
          (:real^4) = {z | &0 < z$2}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV; IN_ELIM_THM] THEN
    X_GEN_TAC `z:real^4` THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_4; REAL_EXP_POS_LT];
      DISCH_TAC THEN
      EXISTS_TAC `vector[((z:real^4)$1 + log(z$2)) / &2;
                         (z$1 - log(z$2)) / &2; z$3; z$4]:real^4` THEN
      ASM_SIMP_TAC[CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4; EXP_LOG;
                   REAL_ARITH `(a + b) / &2 - (a - b) / &2 = b`] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[CR_RESTRICT_LEBESGUE_UNIV; MATRIX_OF_MATRIX_VECTOR_MUL] THEN
  SUBGOAL_THEN
   `!q:real^4.
      det(vector[vector[&1; &1; &0; &0];
                 vector[exp(q$1 - q$2); --(exp(q$1 - q$2)); &0; &0];
                 vector[&0; &0; &1; &0];
                 vector[&0; &0; &0; &1]]:real^4^4) =
      -- &2 * exp(q$1 - q$2)`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[DET_4; VECTOR_4] THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x:real^4. abs(-- &2 * exp(x$1 - x$2)) %
                (fv:real^4->complex)
                  (vector[x$1 + x$2; exp(x$1 - x$2); x$3; x$4])) = ff`
  SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["fv"; "ff"] THEN
    REWRITE_TAC[FUN_EQ_THM; VECTOR_4] THEN X_GEN_TAC `q:real^4` THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NEG; REAL_ABS_NUM; REAL_ABS_EXP;
                VECTOR_MUL_ASSOC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(SPEC `(q:real^4)$1 - q$2` REAL_EXP_NZ) THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) (ASSUME_TAC o SYM)) THEN
  (* Step 2: the function on {z2 > 0} is a product of a function of z1 and   *)
  (* a function hh of (z2,z3,z4) with compact support.                       *)
  ABBREV_TAC
   `hh = \w:real^3. if &0 < w$1
                    then inv(w$1) %
                         (psi:real->complex->complex) (w$1) (complex(w$2,w$3))
                    else Cx(&0)` THEN
  SUBGOAL_THEN
   `(hh:real^3->complex) absolutely_integrable_on (:real^3)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`hh:real^3->complex`;
                   `vector[p1; --R; --R]:real^3`; `vector[p2; R; R]:real^3`]
      ABSOLUTELY_INTEGRABLE_COMPACT_SUPPORT_INTERVAL) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
      EXISTS_TAC
       `\w:real^3. inv(w$1) %
                   (psi:real->complex->complex) (w$1) (complex(w$2,w$3))` THEN
      CONJ_TAC THENL
       [EXPAND_TAC "hh" THEN
        REWRITE_TAC[IN_INTERVAL; DIMINDEX_3; FORALL_3; VECTOR_3] THEN
        REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
        CR_ASM_ARITH_TAC;
        MATCH_MP_TAC CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[o_DEF] THEN
        MATCH_MP_TAC(REWRITE_RULE[o_DEF] CONTINUOUS_ON_INV) THEN
        SIMP_TAC[CONTINUOUS_ON_LIFT_COMPONENT; DIMINDEX_3; ARITH] THEN
            REWRITE_TAC[IN_INTERVAL; DIMINDEX_3; FORALL_3; VECTOR_3] THEN
            REPEAT STRIP_TAC THEN CR_ASM_ARITH_TAC];
      EXPAND_TAC "hh" THEN
      REWRITE_TAC[IN_INTERVAL; DIMINDEX_3; FORALL_3; VECTOR_3] THEN
      X_GEN_TAC `w:real^3` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[COMPLEX_VEC_0] THEN
      SUBGOAL_THEN
       `(psi:real->complex->complex) ((w:real^3)$1) (complex(w$2,w$3)) =
        Cx(&0)`
       (fun th -> REWRITE_TAC[th; COMPLEX_CMUL; COMPLEX_MUL_RZERO]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[RE; IM] THEN
      CR_ASM_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC
   `gg = \s:real^1. if &0 <= drop s /\ drop s <= &2 then kap / &2 else &0` THEN
  SUBGOAL_THEN
   `(\x:real^1. lift((gg:real^1->real) x)) absolutely_integrable_on (:real^1)
     /\
    integral (:real^1) (\x:real^1. lift((gg:real^1->real) x)) = lift kap`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\x:real^1. lift((gg:real^1->real) x)) =
      (\x. if x IN interval[lift(&0),lift(&2)] then lift(kap / &2) else vec 0)`
    SUBST1_TAC THENL
     [EXPAND_TAC "gg" THEN
      REWRITE_TAC[FUN_EQ_THM; IN_INTERVAL_1; LIFT_DROP] THEN GEN_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[LIFT_NUM];
      ALL_TAC] THEN
    REWRITE_TAC[ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV; INTEGRAL_RESTRICT_UNIV;
                ABSOLUTELY_INTEGRABLE_CONST; INTEGRAL_CONST; CONTENT_1;
                LIFT_DROP] THEN
    SIMP_TAC[CONTENT_1; LIFT_DROP; REAL_POS; GSYM LIFT_CMUL] THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`gg:real^1->real`; `hh:real^3->complex`]
    REAL4_HAS_INTEGRAL_PRODUCT_1_3) THEN
  ASM_REWRITE_TAC[LIFT_DROP] THEN
  SUBGOAL_THEN
   `(\p:real^4. (gg:real^1->real)(lift(p$1)) %
                (hh:real^3->complex)(vector[p$2; p$3; p$4])) =
    (\z. if z IN {z:real^4 | &0 < z$2} then (fv:real^4->complex) z else vec 0)`
  SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["gg"; "hh"; "fv"] THEN
    REWRITE_TAC[FUN_EQ_THM; IN_ELIM_THM; LIFT_DROP; VECTOR_3] THEN
    X_GEN_TAC `z:real^4` THEN
    ASM_CASES_TAC `&0 < (z:real^4)$2` THEN
    ASM_REWRITE_TAC[COMPLEX_CMUL; COMPLEX_MUL_RZERO; COMPLEX_VEC_0] THEN
    COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; CX_DIV; CX_MUL; CX_INV;
                COMPLEX_INV_MUL] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(fv:real^4->complex) absolutely_integrable_on {z:real^4 | &0 < z$2} /\
    integral {z:real^4 | &0 < z$2} (fv:real^4->complex) =
    kap % integral (:real^3) (hh:real^3->complex)`
  STRIP_ASSUME_TAC THENL
   [ALL_TAC;
    SUBGOAL_THEN `lebesgue_measurable {z:real^4 | &0 < z$2}` ASSUME_TAC THENL
     [MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
      REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`{z:real^4 | &0 < z$2}`; `fv:real^4->complex`]
      MEASURE_INTEGRAL_RESTRICT_LEBESGUE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `measure_integrable lebesgue_measure (ff:real^4->complex)`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[GSYM MEASURE_INTEGRABLE_LEBESGUE]; ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP MEASURE_INTEGRAL_LEBESGUE) THEN
    ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
    (* Step 3: Fubini on real^3 and the form of the tree.                    *)
    FIRST_ASSUM(MP_TAC o MATCH_MP REAL3_FUBINI_ABSOLUTELY_INTEGRABLE_1_2) THEN
    DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP INTEGRAL_UNIQUE) THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM INTEGRAL_RESTRICT_UNIV] THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; IN_ELIM_THM] THEN
    X_GEN_TAC `p:real^1` THEN EXPAND_TAC "hh" THEN
    REWRITE_TAC[VECTOR_3] THEN COND_CASES_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; INTEGRAL_0] THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `u:complex` THEN
    REWRITE_TAC[COMPLEX_CMUL; CX_INV] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[COMPLEX_EQ; RE; IM; RE_DEF; IM_DEF]] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV] THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [GSYM INTEGRAL_RESTRICT_UNIV] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
  REWRITE_TAC[] THEN
  (* absolute integrability of the product: continuous on a compact interval *)
  MP_TAC(ISPECL
   [`\z:real^4. if z IN {z:real^4 | &0 < z$2}
                then (fv:real^4->complex) z else vec 0`;
    `vector[&0; p1; --R; --R]:real^4`; `vector[&2; p2; R; R]:real^4`]
   ABSOLUTELY_INTEGRABLE_COMPACT_SUPPORT_INTERVAL) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
    EXISTS_TAC
     `\z:real^4. (kap / &2) %
                 (hh:real^3->complex) (vector[z$2; z$3; z$4])` THEN
    CONJ_TAC THENL
     [MAP_EVERY EXPAND_TAC ["fv"; "hh"] THEN
      REWRITE_TAC[IN_INTERVAL; DIMINDEX_4; FORALL_4; VECTOR_4; VECTOR_3;
                  IN_ELIM_THM] THEN
      X_GEN_TAC `z:real^4` THEN STRIP_TAC THEN
      SUBGOAL_THEN `&0 < (z:real^4)$2` ASSUME_TAC THENL
       [CR_ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[COMPLEX_CMUL; CX_DIV; CX_MUL; CX_INV;
                      COMPLEX_INV_MUL] THEN
      CONV_TAC COMPLEX_RING;
      MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN
      (* hh o (z2,z3,z4) is continuous on the interval *)
      SUBGOAL_THEN
       `(\z:real^4. (hh:real^3->complex) (vector[z$2; z$3; z$4])) =
        hh o (\z:real^4. vector[z$2; z$3; z$4]:real^3)`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
       [MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN
        SIMP_TAC[linear; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3;
                 VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT];
        MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
        EXISTS_TAC `interval[vector[p1; --R; --R]:real^3,vector[p2; R; R]]`
          THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
          EXISTS_TAC
           `\w:real^3. inv(w$1) %
                (psi:real->complex->complex) (w$1) (complex(w$2,w$3))` THEN
          CONJ_TAC THENL
           [EXPAND_TAC "hh" THEN
            REWRITE_TAC[IN_INTERVAL; DIMINDEX_3; FORALL_3; VECTOR_3] THEN
            REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
            CR_ASM_ARITH_TAC;
            MATCH_MP_TAC CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[o_DEF] THEN
            MATCH_MP_TAC(REWRITE_RULE[o_DEF] CONTINUOUS_ON_INV) THEN
            SIMP_TAC[CONTINUOUS_ON_LIFT_COMPONENT; DIMINDEX_3; ARITH] THEN
            REWRITE_TAC[IN_INTERVAL; DIMINDEX_3; FORALL_3; VECTOR_3] THEN
            REPEAT STRIP_TAC THEN CR_ASM_ARITH_TAC];
          REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INTERVAL; DIMINDEX_3;
                      DIMINDEX_4; FORALL_3; FORALL_4; VECTOR_3; VECTOR_4] THEN
          REAL_ARITH_TAC]]];
    MAP_EVERY EXPAND_TAC ["fv"] THEN
    REWRITE_TAC[IN_INTERVAL; DIMINDEX_4; FORALL_4; VECTOR_4; IN_ELIM_THM] THEN
    X_GEN_TAC `z:real^4` THEN DISCH_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[VECTOR_MUL_LZERO] THEN
    SUBGOAL_THEN
     `(psi:real->complex->complex) ((z:real^4)$2) (complex(z$3,z$4)) = Cx(&0)`
     (fun th -> REWRITE_TAC[th; COMPLEX_CMUL; COMPLEX_MUL_RZERO;
                            COMPLEX_VEC_0]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[RE; IM] THEN
    CR_ASM_ARITH_TAC]);;

(* Where ph does not vanish at that matrix, p and u are bounded.             *)
let CR_ELL_PSI_SUPPORT = prove
 (`!(ph:complex^2^2->complex) r th B.
     &0 < r /\ ~(sin th = &0) /\
     (!x. x IN group_carrier(general_linear_group complex_ring) /\ ~(ph x = vec
       0)
          ==> norm(x$1$1) <= B /\ norm(x$1$2) <= B /\
              norm(x$2$1) <= B /\ norm(x$2$2) <= B)
     ==> !p u. &0 < p /\ ~(ph (ring_mat2 (Cx(sqrt r) * --(u * Cx p *
       cexp(--(Cx(th / &2) * ii)))) (Cx(sqrt r) * (inv(Cx p) * cexp(Cx(th / &2)
       * ii) - Cx(norm u pow 2) * Cx p * cexp(--(Cx(th / &2) * ii)))) (Cx(sqrt
       r) * (Cx p * cexp(--(Cx(th / &2) * ii)))) (Cx(sqrt r) * (cnj u * Cx p *
       cexp(--(Cx(th / &2) * ii))))) = Cx(&0))
               ==> sqrt r * abs(sin(th / &2)) / B <= p /\
                   p <= B / sqrt r /\
                   abs(Re u) <= B pow 2 / (r * abs(sin(th / &2))) /\
                   abs(Im u) <= B pow 2 / (r * abs(sin(th / &2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(ring_mat2 (Cx(sqrt r) * --(u * Cx p *
    cexp(--(Cx(th / &2) * ii)))) (Cx(sqrt r) * (inv(Cx p) * cexp(Cx(th / &2) *
    ii) - Cx(norm u pow 2) * Cx p * cexp(--(Cx(th / &2) * ii)))) (Cx(sqrt r) *
    (Cx p * cexp(--(Cx(th / &2) * ii)))) (Cx(sqrt r) * (cnj u * Cx p *
    cexp(--(Cx(th / &2) * ii))))):complex^2^2`) THEN
  ASM_SIMP_TAC[CR_ELL_MATRIX_IN_GL; REAL_LT_IMP_NZ; COMPLEX_VEC_0;
               RING_MAT2_COMPONENT] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`r:real`; `th:real`; `p:real`; `u:complex`; `B:real`]
    CR_ELL_ENTRY_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `norm(u:complex)` THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_GE_RE_IM]);;

(* Continuity in (p,u) for p > 0.                                            *)
let CR_ELL_PSI_CONTINUOUS = prove
 (`!(ph:complex^2^2->complex) r th (a:real^3) b.
     continuous_map (general_linear_topology complex_ring euclidean,euclidean)
       ph /\ &0 < r /\ &0 < a$1
     ==> (\z:real^3. ph (ring_mat2 (Cx(sqrt r) * --((complex(z$2,z$3)) *
       Cx(z$1) * cexp(--(Cx(th / &2) * ii)))) (Cx(sqrt r) * (inv(Cx(z$1)) *
       cexp(Cx(th / &2) * ii) - Cx(norm (complex(z$2,z$3)) pow 2) * Cx(z$1) *
       cexp(--(Cx(th / &2) * ii)))) (Cx(sqrt r) * (Cx(z$1) * cexp(--(Cx(th /
       &2) * ii)))) (Cx(sqrt r) * (cnj (complex(z$2,z$3)) * Cx(z$1) *
       cexp(--(Cx(th / &2) * ii)))))) continuous_on interval[a,b]`,
  let comp_tac =
    REPEAT(FIRST
     [MATCH_MP_TAC CONTINUOUS_MAP_CX;
      MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT;
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY;
      MATCH_ACCEPT_TAC CONTINUOUS_MAP_ID]) in
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM CONTINUOUS_MAP_EUCLIDEAN] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM o_DEF] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `general_linear_topology complex_ring
    euclidean:(complex^2^2)topology` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_INTO_GENERAL_LINEAR_COMPLEX_MAT2 THEN
  REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY] THEN
  SUBGOAL_THEN `!z:real^3. z IN interval[a,b] ==> ~(z$1 = &0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_INTERVAL; DIMINDEX_3; FORALL_3] THEN
    REPEAT STRIP_TAC THEN CR_ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (subtopology euclidean (interval[a:real^3,b]),euclidean)
      (\z:real^3. Cx(z$1)) /\
    continuous_map (subtopology euclidean (interval[a:real^3,b]),euclidean)
      (\z:real^3. complex(z$2,z$3))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [comp_tac;
      REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_2; FORALL_2] THEN
      REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; RE; IM] THEN
      CONJ_TAC THEN comp_tac];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (subtopology euclidean (interval[a:real^3,b]),euclidean)
      (\z:real^3. inv(Cx(z$1)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_INV THEN
    ASM_SIMP_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY; CX_INJ];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [CR_CONT_TAC; CR_CONT_TAC; CR_CONT_TAC; CR_CONT_TAC;
    X_GEN_TAC `z:real^3` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:real`; `th:real`; `(z:real^3)$1`;
                   `complex((z:real^3)$2,z$3)`] CR_ELL_MATRIX_IN_GL) THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2]]);;

(* The tree's twisted elliptic transform of a bi-U(2)-invariant function.    *)
let CR_TWISTED_ELLIPTIC_TRANSFORM_U2 = prove
 (`!(ph:complex^2^2->complex) r th.
     cbd_real_u2_bi_invariant ph /\ &0 < r
     ==> twisted_elliptic_transform ph r th =
         Cx(&4 * sin th pow 2) *
         integral {p:real^1 | &0 < drop p}
           (\p. integral (:complex)
                  (\u. inv(Cx(drop p)) * (ph (ring_mat2 (Cx(sqrt r) * --((u) *
                    Cx(drop p) * cexp(--(Cx(th / &2) * ii)))) (Cx(sqrt r) *
                    (inv(Cx(drop p)) * cexp(Cx(th / &2) * ii) - Cx(norm (u) pow
                    2) * Cx(drop p) * cexp(--(Cx(th / &2) * ii)))) (Cx(sqrt r)
                    * (Cx(drop p) * cexp(--(Cx(th / &2) * ii)))) (Cx(sqrt r) *
                    (cnj (u) * Cx(drop p) * cexp(--(Cx(th / &2) * ii))))) + ph
                    (ring_mat2 (Cx(sqrt r) * --((u) * Cx(drop p) *
                    cexp(--(Cx(th / &2) * ii)))) (Cx(sqrt r) * (inv(Cx(drop p))
                    * cexp(Cx(th / &2) * ii) - Cx(norm (u) pow 2) * Cx(drop p)
                    * cexp(--(Cx(th / &2) * ii)))) (Cx(sqrt r) * (Cx(drop p) *
                    cexp(--(Cx(th / &2) * ii)))) (Cx(sqrt r) * (cnj (u) *
                    Cx(drop p) * cexp(--(Cx(th / &2) * ii))))))))`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[twisted_elliptic_transform] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC INTEGRAL_EQ THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `p:real^1` THEN DISCH_TAC THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `u:complex` THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_SIMP_TAC[CR_SU2_AVERAGE_U2] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC CR_TWISTED_ELL_SYMMETRY THEN ASM_REWRITE_TAC[]);;

let CR_DET_BAND_CLOSED = prove
 (`closed_in (general_linear_topology complex_ring euclidean) {y:complex^2^2 |
   y IN group_carrier(general_linear_group complex_ring) /\
   norm(ring_matrix_det complex_ring y) IN real_interval[&1,exp(&2)]}`,
  SUBGOAL_THEN
   `{y:complex^2^2 | y IN group_carrier(general_linear_group complex_ring) /\
     norm(ring_matrix_det complex_ring y) IN real_interval[&1,exp(&2)]} =
    {y | y IN topspace(general_linear_topology complex_ring euclidean) /\
         (\y:complex^2^2. norm(ring_matrix_det complex_ring y)) y IN
         real_interval[&1,exp(&2)]}`
  SUBST1_TAC THENL
   [REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY]; ALL_TAC] THEN
  MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
  EXISTS_TAC `euclideanreal` THEN
  REWRITE_TAC[GSYM REAL_CLOSED_IN; REAL_CLOSED_REAL_INTERVAL] THEN
  REWRITE_TAC[CR_MATRIX_DET_2] THEN
  STRIP_ASSUME_TAC CR_GL2C_ENTRY_CONTINUOUS THEN CR_CONT_TAC);;

let CR_IWASAWA_CHART_NORM_DET = prove
 (`!q:real^4.
     norm(ring_matrix_det complex_ring (cbd_real_iwasawa_chart q)) =
     exp(q$1 + q$2)`,
  REWRITE_TAC[cbd_real_iwasawa_chart; COMPLEX_RING_MATRIX_DET_MAT2;
              COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO; GSYM CX_MUL;
              COMPLEX_NORM_CX; GSYM REAL_EXP_ADD; REAL_ABS_EXP]);;

(* The value of the integral of the explicit section function.               *)
let CR_ELL_VALUE = prove
 (`!(ph:complex^2^2->complex) mu r th kap.
     continuous_map (general_linear_topology complex_ring euclidean,euclidean)
       ph /\ compact_in (general_linear_topology complex_ring euclidean)
       (general_linear_topology complex_ring euclidean closure_of {x | ~(ph x =
       vec 0)}) /\ cbd_real_u2_bi_invariant ph /\
     haar_measure (general_linear_group complex_ring) (general_linear_topology
       complex_ring euclidean) mu /\ &0 < r /\ ~(sin th = &0)
     ==> measure_integral mu
           (\x. (if x IN {x | x IN group_carrier(general_linear_group
             complex_ring) /\ norm(ring_matrix_det complex_ring x) IN
             real_interval[&1,exp(&2)] /\ ring_matrix_mul complex_ring
             (ring_matrix_inv complex_ring x) (ring_matrix_mul complex_ring
             (ring_mat2 (Cx(sqrt r * cos(th / &2))) (Cx(sqrt r * sin(th / &2)))
             (Cx(--(sqrt r * sin(th / &2)))) (Cx(sqrt r * cos(th / &2))))
             (ring_matrix_map cnj x)) IN general_linear_topology complex_ring
             euclidean closure_of {x | ~((ph:complex^2^2->complex) x = vec 0)}}
             then kap else &0) %
                ph(ring_matrix_mul complex_ring (ring_matrix_inv complex_ring
                  x)
                     (ring_matrix_mul complex_ring (ring_mat2 (Cx(sqrt r *
                       cos(th / &2))) (Cx(sqrt r * sin(th / &2))) (Cx(--(sqrt r
                       * sin(th / &2)))) (Cx(sqrt r * cos(th / &2))))
                       (ring_matrix_map cnj x)))) =
         Cx(measure_value mu cbd_real_box_c * kap) *
         twisted_elliptic_transform ph r th / Cx(&8 * sin th pow 2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`r:real`; `th:real`] CR_ELL_BASE_IN_GL) THEN
  MP_TAC(SPECL [`r:real`; `th:real`] CR_ELL_DP_IN_GL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  ASSUME_TAC(CONJUNCT1 CR_ELL_UNITARY) THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP COMPLEX_ROW_ISOMETRY_IN_GENERAL_LINEAR_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP COMPLEX_ROW_ISOMETRY_NORM_DET) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CR_HAAR_MEASURE_GL2C_FACTS) THEN
  MP_TAC(ISPEC `ph:complex^2^2->complex` CR_COMPACT_SUPPORT_ENTRY_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`r:real`; `th:real`; `B:real`] CR_ELL_PLO_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `ff = \y:complex^2^2.
           (if y IN {y:complex^2^2 | y IN group_carrier(general_linear_group
             complex_ring) /\ norm(ring_matrix_det complex_ring y) IN
             real_interval[&1,exp(&2)]} then kap else &0) %
           (ph:complex^2^2->complex)
             (ring_matrix_mul complex_ring (ring_matrix_inv complex_ring y)
                (ring_matrix_mul complex_ring (ring_mat2 (Cx(&0)) (Cx(sqrt r) *
                  cexp(Cx(th / &2) * ii)) (Cx(sqrt r) * cexp(--(Cx(th / &2) *
                  ii))) (Cx(&0))) (ring_matrix_map cnj y)))` THEN
  ABBREV_TAC
   `psi = \(p:real) (u:complex).
            (ph:complex^2^2->complex) (ring_mat2 (Cx(sqrt r) * --(u * Cx p *
              cexp(--(Cx(th / &2) * ii)))) (Cx(sqrt r) * (inv(Cx p) *
              cexp(Cx(th / &2) * ii) - Cx(norm u pow 2) * Cx p * cexp(--(Cx(th
              / &2) * ii)))) (Cx(sqrt r) * (Cx p * cexp(--(Cx(th / &2) * ii))))
              (Cx(sqrt r) * (cnj u * Cx p * cexp(--(Cx(th / &2) * ii))))) + ph
              (ring_mat2 (Cx(sqrt r) * --(u * Cx p * cexp(--(Cx(th / &2) *
              ii)))) (Cx(sqrt r) * (inv(Cx p) * cexp(Cx(th / &2) * ii) -
              Cx(norm u pow 2) * Cx p * cexp(--(Cx(th / &2) * ii)))) (Cx(sqrt
              r) * (Cx p * cexp(--(Cx(th / &2) * ii)))) (Cx(sqrt r) * (cnj u *
              Cx p * cexp(--(Cx(th / &2) * ii)))))` THEN
  (* Step 1: the integrand is ff o (left translation by m) on GL2(C).        *)
  MP_TAC(ISPECL
   [`mu:(complex^2^2)measure_space`;
    `\x:complex^2^2.
        (if x IN {x | x IN group_carrier(general_linear_group complex_ring) /\
          norm(ring_matrix_det complex_ring x) IN real_interval[&1,exp(&2)] /\
          ring_matrix_mul complex_ring (ring_matrix_inv complex_ring x)
          (ring_matrix_mul complex_ring (ring_mat2 (Cx(sqrt r * cos(th / &2)))
          (Cx(sqrt r * sin(th / &2))) (Cx(--(sqrt r * sin(th / &2)))) (Cx(sqrt
          r * cos(th / &2)))) (ring_matrix_map cnj x)) IN
          general_linear_topology complex_ring euclidean closure_of {x |
          ~((ph:complex^2^2->complex) x = vec 0)}} then kap else &0) %
        (ph:complex^2^2->complex)
          (ring_matrix_mul complex_ring (ring_matrix_inv complex_ring x)
             (ring_matrix_mul complex_ring (ring_mat2 (Cx(sqrt r * cos(th /
               &2))) (Cx(sqrt r * sin(th / &2))) (Cx(--(sqrt r * sin(th /
               &2)))) (Cx(sqrt r * cos(th / &2)))) (ring_matrix_map cnj x)))`;
    `\x:complex^2^2. (ff:complex^2^2->complex)
                       (group_mul (general_linear_group complex_ring)
                         (ring_mat2 (Cx(inv(sqrt(&2)))) (--ii *
                         Cx(inv(sqrt(&2)))) (Cx(inv(sqrt(&2)))) (ii *
                         Cx(inv(sqrt(&2))))) x)`]
   MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
    X_GEN_TAC `x:complex^2^2` THEN DISCH_TAC THEN EXPAND_TAC "ff" THEN
    ASM_SIMP_TAC[GSYM CR_ELL_CONJ] THEN
    ASM_CASES_TAC
     `(ph:complex^2^2->complex)
        (ring_matrix_mul complex_ring (ring_matrix_inv complex_ring x)
           (ring_matrix_mul complex_ring (ring_mat2 (Cx(sqrt r * cos(th / &2)))
             (Cx(sqrt r * sin(th / &2))) (Cx(--(sqrt r * sin(th / &2))))
             (Cx(sqrt r * cos(th / &2)))) (ring_matrix_map cnj x))) = vec 0`
    THENL [ASM_REWRITE_TAC[VECTOR_MUL_RZERO]; ALL_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_mul complex_ring (ring_matrix_inv complex_ring x)
        (ring_matrix_mul complex_ring (ring_mat2 (Cx(sqrt r * cos(th / &2)))
          (Cx(sqrt r * sin(th / &2))) (Cx(--(sqrt r * sin(th / &2)))) (Cx(sqrt
          r * cos(th / &2)))) (ring_matrix_map cnj x)) IN
      general_linear_topology complex_ring euclidean closure_of {x |
        ~((ph:complex^2^2->complex) x = vec 0)}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CR_SUPPORT_IN_CLOSURE THEN
      ASM_SIMP_TAC[CR_TWISTED_CONJ_IN_GL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[IN_ELIM_THM; CR_GL2C_MUL_IN; COMPLEX_RING_MATRIX_DET_MUL_2;
                 COMPLEX_NORM_MUL; REAL_MUL_LID];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  (* Step 2: left translation by m.                                          *)
  MP_TAC(ISPECL
   [`general_linear_group complex_ring:(complex^2^2)group`;
     `general_linear_topology complex_ring euclidean:(complex^2^2)topology`;
    `mu:(complex^2^2)measure_space`; `ff:complex^2^2->complex`;
    `(ring_mat2 (Cx(inv(sqrt(&2)))) (--ii * Cx(inv(sqrt(&2))))
      (Cx(inv(sqrt(&2)))) (ii * Cx(inv(sqrt(&2))))):complex^2^2`]
      HAAR_MEASURE_INTEGRAL_LEFT_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  (* Step 3: the integral in Iwasawa coordinates.                            *)
  FIRST_ASSUM(MP_TAC o ISPEC `ff:complex^2^2->complex` o
   CONJUNCT2 o MATCH_MP CR_GL2C_HAAR_IWASAWA_EXP) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "ff" THEN CONJ_TAC THENL
     [MATCH_MP_TAC BOREL_MEASURABLE_MAP_VECTOR_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC BOREL_MEASURABLE_MAP_INDICATOR_REAL THEN
        MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
        REWRITE_TAC[CR_DET_BAND_CLOSED];
        MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
        MATCH_MP_TAC CR_TWISTED_CONJ_CONTINUOUS THEN ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`y:complex^2^2`; `k:complex^2^2`] THEN
      STRIP_TAC THEN
      ASM_SIMP_TAC[CR_TWISTED_CONJ_RIGHT_U2; IN_ELIM_THM; CR_GL2C_MUL_IN;
                   COMPLEX_ROW_ISOMETRY_IN_GENERAL_LINEAR_GROUP;
                   COMPLEX_RING_MATRIX_DET_MUL_2; COMPLEX_NORM_MUL;
                   COMPLEX_ROW_ISOMETRY_NORM_DET; REAL_MUL_RID]];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  (* Step 4: the integrand in the coordinates.                               *)
  SUBGOAL_THEN
   `(\q:real^4. (ff:complex^2^2->complex) (cbd_real_iwasawa_chart q)) =
    (\q. (if &0 <= q$1 + q$2 /\ q$1 + q$2 <= &2 then kap / &2 else &0) %
         (psi:real->complex->complex) (exp(q$1 - q$2)) (complex(q$3,q$4)))`
  SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ff"; "psi"] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `q:real^4` THEN
    REWRITE_TAC[CR_TWISTED_CONJ_CHART_ELL_RING; IN_ELIM_THM;
                CR_IWASAWA_CHART_IN_GL; CR_IWASAWA_CHART_NORM_DET;
                IN_REAL_INTERVAL; CR_REAL_EXP_GE_1; REAL_EXP_MONO_LE] THEN
    COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_CMUL; CX_DIV; COMPLEX_MUL_LZERO] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  (* Step 5: the integral over real^4.                                       *)
  MP_TAC(ISPECL
   [`psi:real->complex->complex`; `kap / &2`;
    `sqrt r * abs(sin(th / &2)) / B`; `B / sqrt r`;
    `B pow 2 / (r * abs(sin(th / &2)))`] CR_ELLIPTIC_INTEGRAL_REAL4) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "psi" THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_ADD THEN CONJ_TAC THEN
      MATCH_MP_TAC CR_ELL_PSI_CONTINUOUS THEN ASM_REWRITE_TAC[VECTOR_3];
      MAP_EVERY X_GEN_TAC [`p:real`; `u:complex`] THEN STRIP_TAC THEN
      ASM_CASES_TAC `(ph:complex^2^2->complex) (ring_mat2 (Cx(sqrt r) * --(u *
        Cx p * cexp(--(Cx(th / &2) * ii)))) (Cx(sqrt r) * (inv(Cx p) *
        cexp(Cx(th / &2) * ii) - Cx(norm u pow 2) * Cx p * cexp(--(Cx(th / &2)
        * ii)))) (Cx(sqrt r) * (Cx p * cexp(--(Cx(th / &2) * ii)))) (Cx(sqrt r)
        * (cnj u * Cx p * cexp(--(Cx(th / &2) * ii))))) = Cx(&0)` THENL
       [ASM_REWRITE_TAC[COMPLEX_ADD_LID]; ALL_TAC] THEN
      MP_TAC(SPECL [`ph:complex^2^2->complex`; `r:real`; `th:real`; `B:real`]
        CR_ELL_PSI_SUPPORT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`p:real`; `u:complex`]) THEN
      ASM_REWRITE_TAC[]];
    STRIP_TAC] THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_LEBESGUE; MEASURE_INTEGRABLE_LEBESGUE] THEN
  MP_TAC(SPECL [`ph:complex^2^2->complex`; `r:real`; `th:real`]
    CR_TWISTED_ELLIPTIC_TRANSFORM_U2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  EXPAND_TAC "psi" THEN
  REWRITE_TAC[COMPLEX_CMUL; CX_MUL; CX_DIV; CX_POW] THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `~(s = Cx(&0))
    ==> a * k / Cx(&2) * j =
        (a * k) * ((Cx(&4) * s pow 2) * j) / (Cx(&8) * s pow 2)`) THEN
  ASM_REWRITE_TAC[CX_INJ]);;

let CR_TWISTED_ORBITAL_INTEGRAL_ELLIPTIC_CORE = prove
 (`!(ph:complex^2^2->complex) mu r th nu v.
     continuous_map (general_linear_topology complex_ring euclidean,euclidean)
       ph /\ compact_in (general_linear_topology complex_ring euclidean)
       (general_linear_topology complex_ring euclidean closure_of {x | ~(ph x =
       vec 0)}) /\ cbd_real_u2_bi_invariant ph /\
     haar_measure (general_linear_group complex_ring) (general_linear_topology
       complex_ring euclidean) mu /\
     &0 < r /\ ~(sin th = &0) /\
     haar_measure (subgroup_generated (general_linear_group complex_ring)
       (IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(x$2)) (Cx(--(x$2)))
       (Cx(x$1))) {x:real^2 | ~(x$1 pow 2 + x$2 pow 2 = &0)}))
                  (subtopology (general_linear_topology complex_ring euclidean)
                    (IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(x$2))
                    (Cx(--(x$2))) (Cx(x$1))) {x:real^2 | ~(x$1 pow 2 + x$2 pow
                    2 = &0)})) nu /\
     is_twisted_orbital_integral_on (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean) (ring_matrix_map cnj)
       (ring_mat2 (Cx(sqrt r * cos(th / &2))) (Cx(sqrt r * sin(th / &2)))
       (Cx(--(sqrt r * sin(th / &2)))) (Cx(sqrt r * cos(th / &2)))) mu nu ph v
     ==> v = Cx(measure_value mu cbd_real_box_c / measure_value nu {t | t IN
       IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(x$2)) (Cx(--(x$2))) (Cx(x$1)))
       {x:real^2 | ~(x$1 pow 2 + x$2 pow 2 = &0)} /\ Re(ring_matrix_det
       complex_ring t) IN real_interval[&1,exp(&2)]}) *
             twisted_elliptic_transform ph r th / Cx(&8 * sin th pow 2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`r:real`; `th:real`] CR_ELL_BASE_IN_GL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ph:complex^2^2->complex`; `r:real`; `th:real`;
    `nu:(complex^2^2)measure_space`] CR_ELL_SECTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ph:complex^2^2->complex`; `mu:(complex^2^2)measure_space`;
    `r:real`; `th:real`; `inv(measure_value nu {t | t IN IMAGE (\x:real^2.
      ring_mat2 (Cx(x$1)) (Cx(x$2)) (Cx(--(x$2))) (Cx(x$1))) {x:real^2 | ~(x$1
      pow 2 + x$2 pow 2 = &0)} /\ Re(ring_matrix_det complex_ring t) IN
      real_interval[&1,exp(&2)]})`] CR_ELL_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `measure_integral mu
     (\x:complex^2^2.
        (if x IN {x | x IN group_carrier(general_linear_group complex_ring) /\
          norm(ring_matrix_det complex_ring x) IN real_interval[&1,exp(&2)] /\
          ring_matrix_mul complex_ring (ring_matrix_inv complex_ring x)
          (ring_matrix_mul complex_ring (ring_mat2 (Cx(sqrt r * cos(th / &2)))
          (Cx(sqrt r * sin(th / &2))) (Cx(--(sqrt r * sin(th / &2)))) (Cx(sqrt
          r * cos(th / &2)))) (ring_matrix_map cnj x)) IN
          general_linear_topology complex_ring euclidean closure_of {x |
          ~((ph:complex^2^2->complex) x = vec 0)}} then inv(measure_value nu {t
          | t IN IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(x$2)) (Cx(--(x$2)))
          (Cx(x$1))) {x:real^2 | ~(x$1 pow 2 + x$2 pow 2 = &0)} /\
          Re(ring_matrix_det complex_ring t) IN real_interval[&1,exp(&2)]})
          else &0) %
        (ph:complex^2^2->complex)
          (ring_matrix_mul complex_ring (ring_matrix_inv complex_ring x)
             (ring_matrix_mul complex_ring (ring_mat2 (Cx(sqrt r * cos(th /
               &2))) (Cx(sqrt r * sin(th / &2))) (Cx(--(sqrt r * sin(th /
               &2)))) (Cx(sqrt r * cos(th / &2)))) (ring_matrix_map cnj x))))`
               THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CR_TWISTED_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`ph:complex^2^2->complex`; `mu:(complex^2^2)measure_space`;
      `nu:(complex^2^2)measure_space`; `(ring_mat2 (Cx(sqrt r * cos(th / &2)))
        (Cx(sqrt r * sin(th / &2))) (Cx(--(sqrt r * sin(th / &2)))) (Cx(sqrt r
        * cos(th / &2)))):complex^2^2`] THEN
    ASM_SIMP_TAC[CR_ELL_TCENT] THEN CONJ_TAC THENL
     [REWRITE_TAC[CR_ELL_TORUS_MEMBER] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_RING_MATRIX_MUL_MAT2; RING_MAT2_EQ; CX_NEG] THEN
      REPEAT CONJ_TAC THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[is_twisted_orbital_integral_on] THEN
      EXISTS_TAC
       `\x:complex^2^2.
          if x IN {x | x IN group_carrier(general_linear_group complex_ring) /\
            norm(ring_matrix_det complex_ring x) IN real_interval[&1,exp(&2)]
            /\ ring_matrix_mul complex_ring (ring_matrix_inv complex_ring x)
            (ring_matrix_mul complex_ring (ring_mat2 (Cx(sqrt r * cos(th /
            &2))) (Cx(sqrt r * sin(th / &2))) (Cx(--(sqrt r * sin(th / &2))))
            (Cx(sqrt r * cos(th / &2)))) (ring_matrix_map cnj x)) IN
            general_linear_topology complex_ring euclidean closure_of {x |
            ~((ph:complex^2^2->complex) x = vec 0)}} then inv(measure_value nu
            {t | t IN IMAGE (\x:real^2. ring_mat2 (Cx(x$1)) (Cx(x$2))
            (Cx(--(x$2))) (Cx(x$1))) {x:real^2 | ~(x$1 pow 2 + x$2 pow 2 = &0)}
            /\ Re(ring_matrix_det complex_ring t) IN
            real_interval[&1,exp(&2)]}) else &0` THEN
      ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP]];
    ASM_REWRITE_TAC[real_div]]);;

let GL2_COMPLEX_TWISTED_ORBITAL_INTEGRAL_ELLIPTIC = prove
 (`!(ph:complex^2^2->complex) mu.
     continuous_map (general_linear_topology complex_ring euclidean,euclidean)
       ph /\ compact_in (general_linear_topology complex_ring euclidean)
       (general_linear_topology complex_ring euclidean closure_of {x | ~(ph x =
       vec 0)}) /\ cbd_real_u2_bi_invariant ph /\ haar_measure
       (general_linear_group complex_ring) (general_linear_topology
       complex_ring euclidean) mu
     ==> !r th nu v.
           &0 < r /\ ~(sin th = &0) /\
           haar_measure
            (subgroup_generated (general_linear_group complex_ring)
              {t | t IN group_carrier (general_linear_group complex_ring) /\
                   group_mul (general_linear_group complex_ring) (group_mul
                     (general_linear_group complex_ring) t (ring_mat2 (Cx(sqrt
                     r * cos(th / &2))) (Cx(sqrt r * sin(th / &2))) (Cx(--(sqrt
                     r * sin(th / &2)))) (Cx(sqrt r * cos(th / &2)))))
                             (group_inv (general_linear_group complex_ring)
                               (ring_matrix_map cnj t)) = (ring_mat2 (Cx(sqrt r
                               * cos(th / &2))) (Cx(sqrt r * sin(th / &2)))
                               (Cx(--(sqrt r * sin(th / &2)))) (Cx(sqrt r *
                               cos(th / &2))))})
            (subtopology (general_linear_topology complex_ring euclidean)
              {t | t IN group_carrier (general_linear_group complex_ring) /\
                   group_mul (general_linear_group complex_ring) (group_mul
                     (general_linear_group complex_ring) t (ring_mat2 (Cx(sqrt
                     r * cos(th / &2))) (Cx(sqrt r * sin(th / &2))) (Cx(--(sqrt
                     r * sin(th / &2)))) (Cx(sqrt r * cos(th / &2)))))
                             (group_inv (general_linear_group complex_ring)
                               (ring_matrix_map cnj t)) = (ring_mat2 (Cx(sqrt r
                               * cos(th / &2))) (Cx(sqrt r * sin(th / &2)))
                               (Cx(--(sqrt r * sin(th / &2)))) (Cx(sqrt r *
                               cos(th / &2))))}) nu /\
           is_twisted_orbital_integral_on (general_linear_group complex_ring)
             (general_linear_topology complex_ring euclidean) (ring_matrix_map
             cnj) (ring_mat2 (Cx(sqrt r * cos(th / &2))) (Cx(sqrt r * sin(th /
             &2))) (Cx(--(sqrt r * sin(th / &2)))) (Cx(sqrt r * cos(th / &2))))
             mu nu ph v
           ==> v = Cx(measure_value mu cbd_real_box_c /
                      measure_value nu
                       {t | t IN {t | t IN group_carrier (general_linear_group
                         complex_ring) /\
                                      group_mul (general_linear_group
                                        complex_ring)
                                        (group_mul (general_linear_group
                                        complex_ring) t (ring_mat2 (Cx(sqrt r *
                                        cos(th / &2))) (Cx(sqrt r * sin(th /
                                        &2))) (Cx(--(sqrt r * sin(th / &2))))
                                        (Cx(sqrt r * cos(th / &2)))))
                                        (group_inv (general_linear_group
                                        complex_ring) (ring_matrix_map cnj t))
                                        = (ring_mat2 (Cx(sqrt r * cos(th /
                                        &2))) (Cx(sqrt r * sin(th / &2)))
                                        (Cx(--(sqrt r * sin(th / &2))))
                                        (Cx(sqrt r * cos(th / &2))))} /\
                            Re(ring_matrix_det complex_ring t) IN
                            real_interval[&1,exp(&2)]}) *
                   twisted_elliptic_transform ph r th / Cx(&8 * sin th pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
    THEN
  ASM_SIMP_TAC[CR_TWISTED_CENTRALIZER_ROT_EXPLICIT] THEN STRIP_TAC THEN
  MATCH_MP_TAC CR_TWISTED_ORBITAL_INTEGRAL_ELLIPTIC_CORE THEN
  ASM_REWRITE_TAC[]);;

the_interface := cbd_real_twistedorb_saved_interface;;
