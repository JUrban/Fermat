(* ========================================================================= *)
(* cbd_real_conv_assoc.ml -- the place C over R / the split complex places   *)
(* (cyclic base change for GL2, Langlands-Tunnell): the convolution on       *)
(* GL2(C) is associative.                                                    *)
(*                                                                           *)
(*   CR_GL2C_CONV_ASSOC   for a Haar measure m of GL2(C) and smooth          *)
(*      functions a, b, c with compact support on GL2(C)                     *)
(*      (smooth_compact_gl2c; no invariance is assumed),                     *)
(*        cbd_real_gl2c_conv m (cbd_real_gl2c_conv m a b) c =                *)
(*        cbd_real_gl2c_conv m a (cbd_real_gl2c_conv m b c)                  *)
(*      as functions on all complex 2 x 2 matrices (both sides are 0 at the  *)
(*      singular matrices). It is an antecedent of LS_K3_BC_TENSOR (         *)
(*      FLT/cbd_split_tensors.ml).                                           *)
(*                                                                           *)
(* PART I, GENERAL LEMMAS:                                                   *)
(*                                                                           *)
(*   HAAR_MEASURE_CONVOLUTION_ASSOC   G a group with a second countable      *)
(*      topology top and a Haar measure m, f1 and f2 continuous with compact *)
(*      support, f3 continuous, z in G:                                      *)
(*        INT (INT f1 y * f2 (y^-1 s) dm(y)) * f3 (s^-1 z) dm(s) =           *)
(*        INT f1 y * (INT f2 u * f3 (u^-1 (y^-1 z)) dm(u)) dm(y),            *)
(*      that is ((f1 * f2) * f3) z = (f1 * (f2 * f3)) z for the convolution  *)
(*      (f * h) x = INT f y * h (y^-1 x) dm(y).                              *)
(*                                                                           *)
(* Method. F(y,s) = f1 y * f2 (y^-1 s) * f3 (s^-1 z) is continuous on G x G  *)
(* and vanishes off c1 x (c1 c2) for compact sets c1, c2 that carry f1, f2;  *)
(* so it is integrable for the product measure and its two iterated          *)
(* integrals agree (Fubini: PROD_FUBINI_VECTOR, PROD_FUBINI_VECTOR_SWAP of   *)
(* FLT/measureproduct.ml, with the product of two Haar measures,             *)
(* HAAR_MEASURE_PROD_GROUP of FLT/haarconstruct.ml). The integral over       *)
(* y first is the left side (a constant factor on the right of an integral); *)
(* the integral over s first is the right side after the translation         *)
(* u = y^-1 s of the inner variable (left invariance: HAAR_MEASURE_INTEGRAL_ *)
(* LEFT_TRANSLATE of FLT/cbd_real_twistedorb.ml). On GL2(C): a function      *)
(* of the class smooth_compact_gl2c is continuous for the topology of GL2(C) *)
(* and vanishes off a compact subset of GL2(C) (CR_CONV_GL2C_SUPPORT of      *)
(* FLT/cbd_real_conv.ml), in particular at the singular matrices, and        *)
(* a convolution vanishes at the singular matrices when its second function  *)
(* does.                                                                     *)
(*                                                                           *)
(* COPIES. Five general lemmas are in files that this file does not load     *)
(* (files of the tree outside the closure of FLT/cbd_real_conv.ml);          *)
(* they are proved here again under names with the prefix CRA_, with the     *)
(* same statements:                                                          *)
(*   CRA_HAAR_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT =                        *)
(*      HAAR_MEASURE_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT of                *)
(*      FLT/cuspcyclic.ml (same proof text);                                 *)
(*   CRA_HAAR_TOPSPACE = HAAR_MEASURE_TOPSPACE                               *)
(*      (FLT/cbd_split_tensor.ml, same proof text);                          *)
(*   CRA_HAAR_FUBINI_COMPACT_SUPPORT = HAAR_MEASURE_FUBINI_COMPACT_SUPPORT   *)
(*      (FLT/cbd_split_arch.ml, same proof text);                            *)
(*   CRA_INTEGRAL_COMPLEX_RMUL = MEASURE_INTEGRAL_COMPLEX_RMUL_GEN           *)
(*      (FLT/cbd_ann_smear.ml, same proof text);                             *)
(*   CRA_CONTINUOUS_MAP_COMPOSE = TWFN_CONTINUOUS_MAP_COMPOSE_LAMBDA of      *)
(*      FLT/thetaweylfinite.ml.                                              *)
(* On GL2(C): CRA_GL2C_CONV_SINGULAR is CR_ADELIC_GL2C_CONV_SINGULAR of      *)
(* FLT/cbd_real_adelic.ml (same proof text) with its two implications        *)
(* joined, and CRA_SMOOTH_COMPACT_GL2C_SINGULAR has the statement of         *)
(* LSKT_SMOOTH_COMPACT_SINGULAR (FLT/cbd_split_tensors.ml), proved here      *)
(* from CR_CONV_GL2C_SUPPORT.                                                *)
(* CRA_INTEGRAL_EQ_ON, CRA_INTEGRAL_ZERO_ON are the second conjuncts of      *)
(* MEASURE_INTEGRAL_EQ_ON and MEASURE_INTEGRAL_ZERO_ON of the tree, and      *)
(* CRA_GROUP_CONV_ARG is a group identity (by GROUP_TAC).                    *)
(*                                                                           *)
(* Loading: FLT/cbd_real_conv.ml alone (the real place family).              *)
(* The load runs with type_invention_error off; the text of this file loads  *)
(* with the flag on, pins the numeral priorities after the needs line and    *)
(* puts the interface and the flag back at its end.                          *)
(* ========================================================================= *)

let cbd_real_conv_assoc_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_real_conv.ml";;
type_invention_error := true;;

let cbd_real_conv_assoc_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* PART I. General lemmas.                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Copies of general lemmas of files that this file does not load.           *)
(*                                                                           *)
(* A continuous complex function that vanishes off a compact set is          *)
(* integrable for a Haar measure: HAAR_MEASURE_INTEGRABLE_CONTINUOUS_        *)
(* COMPACT_SUPPORT of FLT/cuspcyclic.ml (the same proof text; local          *)
(* lemmas: integrals over the restriction of the measure to a measurable     *)
(* set, and the restriction to a compact set).                               *)
(* ------------------------------------------------------------------------- *)

let CRA_HAAR_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT =
  (* Integrals of h vanishing off e over restrict_measure m e (complex). *)
  let cr = prove
   (`!(m:A measure_space) e (h:A->complex).
          e IN measure_sets m /\
          (!x. x IN measure_carrier m /\ ~(x IN e) ==> h x = Cx(&0))
          ==> (measure_integrable (restrict_measure m e) h <=>
               measure_integrable m h) /\
              measure_integral (restrict_measure m e) h = measure_integral m
                  h`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. (measure_real_integrable (restrict_measure (m:A measure_space) e)
             (\x. (h:A->complex) x$i) <=>
           measure_real_integrable m (\x. h x$i)) /\
          measure_real_integral (restrict_measure m e) (\x. h x$i) =
          measure_real_integral m (\x. h x$i)`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN
      MP_TAC(ISPECL [`m:A measure_space`; `e:A->bool`;
                     `\x. (h:A->complex) x$i`]
        MEASURE_REAL_INTEGRAL_RESTRICT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[GSYM COMPLEX_VEC_0; VEC_COMPONENT];
      ASM_REWRITE_TAC[measure_integrable; measure_integral]]) in
  (* restrict_measure m k for compact k: carrier k, finite, open pieces. *)
  let rk = prove
   (`!G top (m:A measure_space) k.
          haar_measure G top m /\ compact_in top k
          ==> k IN measure_sets m /\
              measure_carrier(restrict_measure m k) = k /\
              measure_carrier(restrict_measure m k) IN
                measure_finite(restrict_measure m k) /\
              (!u. open_in top u
                   ==> {x | x IN measure_carrier(restrict_measure m k) /\
                            x IN u} IN measure_sets(restrict_measure m k))`,
    REWRITE_TAC[haar_measure; radon_measure] THEN REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `borel_in (top:A topology) k` ASSUME_TAC THENL
     [MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
      MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(k:A->bool) IN measure_sets m` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `k:A->bool`] RESTRICT_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET_REFL] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `u:A->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM INTER; INTER_SUBSET] THEN
    ASM_SIMP_TAC[BOREL_IN_INTER; OPEN_IMP_BOREL_IN]) in
  prove
   (`!G top (m:A measure_space) (f:A->complex) k.
        haar_measure G top m /\
        continuous_map (top,euclidean) f /\
        compact_in top k /\
        (!x. x IN topspace top /\ ~(x IN k) ==> f x = Cx(&0))
        ==> measure_integrable m f`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                   `k:A->bool`] rk) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `k:A->bool`; `f:A->complex`] cr) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_conj o concl) o
        GEN_REWRITE_RULE I [haar_measure]) THEN
      REWRITE_TAC[radon_measure] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT1 th)]) THEN
    MATCH_MP_TAC MEASURE_INTEGRABLE_CONTINUOUS_MAP_COMPACT THEN
    MAP_EVERY EXISTS_TAC [`top:A topology`; `k:A->bool`] THEN
    ASM_REWRITE_TAC[SUBSET_REFL]);;

(* The space of a Haar measure is the group: HAAR_MEASURE_TOPSPACE of        *)
(* FLT/cbd_split_tensor.ml.                                                  *)

let CRA_HAAR_TOPSPACE = prove
 (`!(G:A group) (top:A topology) (m0:A measure_space).
     haar_measure G top m0 ==> topspace top = group_carrier G`,
  SIMP_TAC[haar_measure; topological_group]);;

(* Fubini for a continuous function with compact support on the product of   *)
(* two second countable groups with Haar measures:                           *)
(* HAAR_MEASURE_FUBINI_COMPACT_SUPPORT (FLT/cbd_split_arch.ml; the           *)
(* same proof text).                                                         *)

let CRA_HAAR_FUBINI_COMPACT_SUPPORT = prove
 (`!(G:A group) (H:B group) top top' m1 m2 (f:A#B->complex) c1 c2.
     haar_measure G top m1 /\ haar_measure H top' m2 /\
     second_countable top /\ second_countable top' /\
     continuous_map (prod_topology top top',euclidean) f /\
     compact_in top c1 /\ compact_in top' c2 /\
     (!x y. x IN group_carrier G /\ y IN group_carrier H /\
            ~(x IN c1 /\ y IN c2) ==> f(x,y) = Cx(&0))
     ==> measure_integrable (prod_measure m1 m2) f /\
         measure_integrable m1 (\x. measure_integral m2 (\y. f(x,y))) /\
         measure_integrable m2 (\y. measure_integral m1 (\x. f(x,y))) /\
         measure_integral m1 (\x. measure_integral m2 (\y. f(x,y))) =
         measure_integral (prod_measure m1 m2) f /\
         measure_integral m2 (\y. measure_integral m1 (\x. f(x,y))) =
         measure_integral (prod_measure m1 m2) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC CRA_HAAR_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT THEN
    MAP_EVERY EXISTS_TAC
     [`prod_group (G:A group) (H:B group)`;
      `prod_topology (top:A topology) (top':B topology)`;
      `(c1:A->bool) CROSS (c2:B->bool)`] THEN
    ASM_SIMP_TAC[HAAR_MEASURE_PROD_GROUP] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[COMPACT_IN_CROSS];
      REWRITE_TAC[FORALL_PAIR_THM; TOPSPACE_PROD_TOPOLOGY; IN_CROSS] THEN
      MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m1:A measure_space`]
        CRA_HAAR_TOPSPACE) THEN
      MP_TAC(ISPECL [`H:B group`; `top':B topology`; `m2:B measure_space`]
        CRA_HAAR_TOPSPACE) THEN
      ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                   `f:A#B->complex`] PROD_FUBINI_VECTOR) THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                   `f:A#B->complex`] PROD_FUBINI_VECTOR_SWAP) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* A constant factor on the right of a complex integral:                     *)
(* MEASURE_INTEGRAL_COMPLEX_RMUL_GEN (FLT/cbd_ann_smear.ml; the same         *)
(* proof text).                                                              *)

let CRA_INTEGRAL_COMPLEX_RMUL = prove
 (`!(m:A measure_space) (f:A->complex) a.
        measure_integral m (\x. f x * a) = measure_integral m f * a`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o ABS_CONV) [COMPLEX_MUL_SYM] THEN
  GEN_REWRITE_TAC RAND_CONV [COMPLEX_MUL_SYM] THEN
  REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN]);;

(* ------------------------------------------------------------------------- *)
(* Auxiliary forms of theorems of the tree: the integrals of two functions   *)
(* that agree on the carrier (MEASURE_INTEGRAL_EQ_ON), of a function that    *)
(* vanishes on the carrier (MEASURE_INTEGRAL_ZERO_ON); the composition of    *)
(* continuous maps written without the composition operator                  *)
(* (CONTINUOUS_MAP_COMPOSE; the statement of TWFN_CONTINUOUS_MAP_COMPOSE_    *)
(* LAMBDA of FLT/thetaweylfinite.ml); and the group identity behind the      *)
(* translation u = y^-1 s in a convolution: (y^-1 s)^-1 (y^-1 z) = s^-1 z.   *)
(* ------------------------------------------------------------------------- *)

let CRA_INTEGRAL_EQ_ON = prove
 (`!(m:A measure_space) (f:A->real^N) f'.
     (!x. x IN measure_carrier m ==> f x = f' x)
     ==> measure_integral m f = measure_integral m f'`,
  MESON_TAC[MEASURE_INTEGRAL_EQ_ON]);;

let CRA_INTEGRAL_ZERO_ON = prove
 (`!(m:A measure_space) (f:A->real^N).
     (!x. x IN measure_carrier m ==> f x = vec 0)
     ==> measure_integral m f = vec 0`,
  MESON_TAC[MEASURE_INTEGRAL_ZERO_ON]);;

let CRA_CONTINUOUS_MAP_COMPOSE = prove
 (`!top top' top'' (f:A->B) (h:B->C).
     continuous_map (top,top') f /\ continuous_map (top',top'') h
     ==> continuous_map (top,top'') (\x. h(f x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x. (h:B->C)((f:A->B) x)) = h o f` SUBST1_TAC THENL
   [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `top':B topology` THEN ASM_REWRITE_TAC[]);;

let CRA_GROUP_CONV_ARG = prove
 (`!(G:A group) y s z.
     y IN group_carrier G /\ s IN group_carrier G /\ z IN group_carrier G
     ==> group_mul G (group_inv G (group_mul G (group_inv G y) s))
                     (group_mul G (group_inv G y) z) =
         group_mul G (group_inv G s) z`,
  GROUP_TAC);;

(* ------------------------------------------------------------------------- *)
(* The convolution (f * h) x = INT f y * h (y^-1 x) dm(y) on a group with a  *)
(* second countable topology and a Haar measure m is associative:            *)
(* ((f1 * f2) * f3) z = (f1 * (f2 * f3)) z for z in the group, f1 and f2     *)
(* continuous with compact support and f3 continuous.                        *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_CONVOLUTION_ASSOC = prove
 (`!(G:A group) top (m:A measure_space) (f1:A->complex) f2 f3 c1 c2 z.
     haar_measure G top m /\ second_countable top /\
     continuous_map (top,euclidean) f1 /\
     continuous_map (top,euclidean) f2 /\
     continuous_map (top,euclidean) f3 /\
     compact_in top c1 /\ compact_in top c2 /\
     (!x. x IN group_carrier G /\ ~(x IN c1) ==> f1 x = Cx(&0)) /\
     (!x. x IN group_carrier G /\ ~(x IN c2) ==> f2 x = Cx(&0)) /\
     z IN group_carrier G
     ==> measure_integral m
           (\s. measure_integral m
                  (\y. f1 y * f2(group_mul G (group_inv G y) s)) *
                f3(group_mul G (group_inv G s) z)) =
         measure_integral m
           (\y. f1 y *
                measure_integral m
                  (\u. f2 u *
                       f3(group_mul G (group_inv G u)
                            (group_mul G (group_inv G y) z))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `topological_group (G:A group) top /\ left_invariant_measure G m /\
    measure_carrier m = group_carrier G /\ topspace top = group_carrier G`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure (G:A group) top m` THEN
    SIMP_TAC[haar_measure; left_invariant_measure; topological_group;
             radon_measure];
    ALL_TAC] THEN
  (* Fubini for F(y,s) = f1 y * f2 (y^-1 s) * f3 (s^-1 z). *)
  MP_TAC(ISPECL
   [`G:A group`; `G:A group`; `top:A topology`; `top:A topology`;
    `m:A measure_space`; `m:A measure_space`;
    `\p:A#A. (f1:A->complex) (FST p) *
             f2(group_mul G (group_inv G (FST p)) (SND p)) *
             f3(group_mul G (group_inv G (SND p)) z)`;
    `c1:A->bool`; `group_setmul G (c1:A->bool) c2`]
   CRA_HAAR_FUBINI_COMPACT_SUPPORT) THEN
  REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[COMPACT_IN_GROUP_SETMUL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC CRA_CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `top:A topology` THEN
        ASM_REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_FST];
        ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THEN
      MATCH_MP_TAC CRA_CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      TRY(MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
      ASM_REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND;
                      CONTINUOUS_MAP_CONST];
      MAP_EVERY X_GEN_TAC [`y:A`; `s:A`] THEN STRIP_TAC THEN
      ASM_CASES_TAC `(y:A) IN c1` THENL
       [ALL_TAC; ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]] THEN
      MATCH_MP_TAC(COMPLEX_RING `d = Cx(&0) ==> a * d * b = Cx(&0)`) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      ASM_REWRITE_TAC[IN_GROUP_SETMUL] THEN
      MAP_EVERY EXISTS_TAC
       [`y:A`; `group_mul G (group_inv G y) (s:A)`] THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                   GROUP_MUL_LID]];
    DISCH_THEN(fun th -> LABEL_TAC "fub"
     (TRANS (CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 th))))
            (SYM(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))))))] THEN
  (* The left side is the integral over y first. *)
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `measure_integral m
     (\s:A. measure_integral m
        (\y:A. (f1:A->complex) y * f2(group_mul G (group_inv G y) s) *
               f3(group_mul G (group_inv G s) z)))` THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `s:A` THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC; CRA_INTEGRAL_COMPLEX_RMUL];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `measure_integral m
     (\y:A. measure_integral m
        (\s:A. (f1:A->complex) y * f2(group_mul G (group_inv G y) s) *
               f3(group_mul G (group_inv G s) z)))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN USE_THEN "fub" ACCEPT_TAC; ALL_TAC] THEN
  (* The right side is the integral over s first, with u = y^-1 s. *)
  MATCH_MP_TAC CRA_INTEGRAL_EQ_ON THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `measure_integral m
     (\s:A. (f2:A->complex)(group_mul G (group_inv G y) s) *
            f3(group_mul G
                 (group_inv G (group_mul G (group_inv G y) s))
                 (group_mul G (group_inv G y) z)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CRA_INTEGRAL_EQ_ON THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `s:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[CRA_GROUP_CONV_ARG];
    MP_TAC(ISPECL
     [`G:A group`; `top:A topology`; `m:A measure_space`;
      `\u:A. (f2:A->complex) u *
             f3(group_mul G (group_inv G u)
                  (group_mul G (group_inv G y) z))`;
      `group_inv G (y:A)`] HAAR_MEASURE_INTEGRAL_LEFT_TRANSLATE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; REWRITE_TAC[]]]);;

(* ========================================================================= *)
(* PART II. The convolution on GL2(C).                                       *)
(* ========================================================================= *)

(* A smooth compactly supported function on GL2(C) vanishes at the singular  *)
(* matrices: its support is a compact subset of GL2(C)                       *)
(* (CR_CONV_GL2C_SUPPORT). The content of LSKT_SMOOTH_COMPACT_SINGULAR.      *)

let CRA_SMOOTH_COMPACT_GL2C_SINGULAR = prove
 (`!(f:complex^2^2->complex) x.
     smooth_compact_gl2c f /\ ring_matrix_det complex_ring x = Cx(&0)
     ==> f x = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CR_CONV_GL2C_SUPPORT) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:complex^2^2->bool` STRIP_ASSUME_TAC o
             CONJUNCT2) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(x:complex^2^2) IN
    topspace(general_linear_topology complex_ring euclidean)`
  MP_TAC THENL
   [ASM_MESON_TAC[COMPACT_IN_SUBSET_TOPSPACE; SUBSET];
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                    CR_CONV_GL2C_IN_CARRIER]]);;

(* A convolution vanishes at the singular matrices when its second function  *)
(* does: CR_ADELIC_GL2C_CONV_SINGULAR of FLT/cbd_real_adelic.ml (the         *)
(* same proof text), with its two implications joined.                       *)

let CRA_GL2C_CONV_SINGULAR = prove
 (`!(m:(complex^2^2)measure_space) (f:complex^2^2->complex)
    (h:complex^2^2->complex) x.
     haar_measure (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean) m /\
     (!y. ring_matrix_det complex_ring y = Cx(&0) ==> h y = Cx(&0)) /\
     ring_matrix_det complex_ring x = Cx(&0)
     ==> cbd_real_gl2c_conv m f h x = Cx(&0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_real_gl2c_conv] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
  MATCH_MP_TAC CRA_INTEGRAL_ZERO_ON THEN
  X_GEN_TAC `y:complex^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_ENTIRE] THEN DISJ2_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  SIMP_TAC[RING_MATRIX_DET_MUL; ring_matrix; COMPLEX_RING_CLAUSES; IN_UNIV]
    THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* The statement of this file: at an invertible matrix it is the general     *)
(* theorem for G = GL2(C); at a singular matrix both sides are 0.            *)
(* ------------------------------------------------------------------------- *)

let CR_GL2C_CONV_ASSOC = prove
 (`!(m:(complex^2^2)measure_space) a b c.
     haar_measure (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean) m /\
     smooth_compact_gl2c a /\ smooth_compact_gl2c b /\
     smooth_compact_gl2c c
     ==> cbd_real_gl2c_conv m (cbd_real_gl2c_conv m a b) c =
         cbd_real_gl2c_conv m a (cbd_real_gl2c_conv m b c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `z:complex^2^2` THEN
  ASM_CASES_TAC `ring_matrix_det complex_ring (z:complex^2^2) = Cx(&0)` THENL
   [SUBGOAL_THEN
     `!y:complex^2^2. ring_matrix_det complex_ring y = Cx(&0)
                      ==> (c:complex^2^2->complex) y = Cx(&0)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC CRA_SMOOTH_COMPACT_GL2C_SINGULAR THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(MESON[]
     `(u:complex) = Cx(&0) /\ v = Cx(&0) ==> u = v`) THEN
    CONJ_TAC THEN MATCH_MP_TAC CRA_GL2C_CONV_SINGULAR THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:complex^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC CRA_GL2C_CONV_SINGULAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `a:complex^2^2->complex` CR_CONV_GL2C_SUPPORT) THEN
  MP_TAC(SPEC `b:complex^2^2->complex` CR_CONV_GL2C_SUPPORT) THEN
  MP_TAC(SPEC `c:complex^2^2->complex` CR_CONV_GL2C_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `kb:complex^2^2->bool` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `ka:complex^2^2->bool` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`general_linear_group complex_ring:(complex^2^2)group`;
    `general_linear_topology complex_ring euclidean:(complex^2^2)topology`;
    `m:(complex^2^2)measure_space`;
    `a:complex^2^2->complex`; `b:complex^2^2->complex`;
    `c:complex^2^2->complex`;
    `ka:complex^2^2->bool`; `kb:complex^2^2->bool`; `z:complex^2^2`]
   HAAR_MEASURE_CONVOLUTION_ASSOC) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CR_GL2C_SECOND_COUNTABLE; CR_CONV_GL2C_IN_CARRIER];
    REWRITE_TAC[cbd_real_gl2c_conv;
                CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)] THEN
    DISCH_THEN ACCEPT_TAC]);;

the_interface := cbd_real_conv_assoc_saved_interface;;
type_invention_error := cbd_real_conv_assoc_saved_tie;;
