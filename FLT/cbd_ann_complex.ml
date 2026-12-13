(* ========================================================================= *)
(* The wave operator at a complex place of a number field without real       *)
(* places (Langlands-Tunnell, the annihilator).                              *)
(*                                                                           *)
(* cbd_arch_wave k v c r fa is cbd_real_wave c (the operator of              *)
(* FLT/cbd_real_wave.ml on functions on GL2(C) that are smooth, of           *)
(* compact support and invariant under U(2) on both sides) applied to fa in  *)
(* its variable at the complex place v, read at r times the argument. The    *)
(* file proves eight statements:                                             *)
(*   ANN_ARCH_WAVE_VALUES, ANN_ARCH_WAVE_TENSOR, ANN_ARCH_WAVE_LINEAR        *)
(*     (values off GL2; pure tensors; linearity on accepted factors),        *)
(*   ANN_ARCH_WAVE_ACCEPTED, ANN_ARCH_CONVOLUTION_ACCEPTED                   *)
(*     (the accepted factors are stable under the wave operator and under    *)
(*     convolution; these two use LS_ARCH_TENSOR),                           *)
(*   ANN_ARCH_WAVE_CONVOLUTION (the wave operator goes to either factor of   *)
(*     a convolution),                                                       *)
(*   ANN_WAVE_KERNEL (kernel form: the horocycle integral of the wave piece  *)
(*     is the sum of the two translates by diag(r e^(c/2), r e^(-c/2)) and   *)
(*     its mirror at v, with the factors e^(-c) and e^c),                    *)
(*   ANN_COMPLEX_ACTION (operator form: the action of a function of the      *)
(*     class at v on a function invariant under the upper unipotent group    *)
(*     and under U(2) at v, as an integral over the diagonal with the        *)
(*     twisted split transform).                                             *)
(*                                                                           *)
(* How. An accepted factor is a finite sum of pure tensors of functions of   *)
(* the class, or the number field has one place (then its slice at the       *)
(* identity is in the class): CBDANN3_ACCEPTED_REP. The wave operator acts   *)
(* on the factor at v of a pure tensor (PARTS 2 to 6). Kernel form: the      *)
(* horocycle integral over the adeles is sliced along the complex line at v  *)
(* (HAAR_MEASURE_INTEGRAL_SLICE), where the integral over n(z) of a function *)
(* of the class is a twisted split transform by the Iwasawa decomposition,   *)
(* on which CR_WAVE_CLASS gives the action of the wave operator (PARTS 7 to  *)
(* 9). Operator form: left translation by the U(2) part of the point, the    *)
(* Haar integral of GL2(C) in Iwasawa coordinates, Fubini (PART 10).         *)
(* Convolutions: a product formula for the Haar integral of a pure tensor    *)
(* (peeling one place at a time by the slice lemma) turns the convolution of *)
(* two pure tensors into the pure tensor of the convolutions on GL2(C), up   *)
(* to one constant; then CR_CONV_CLASS_C and CR_WAVE_CONVOLUTION place by    *)
(* place, and the dilation by r commutes with convolution (PARTS 11, 12).    *)
(*                                                                           *)
(* PART 1 holds general lemmas. The files cbd_real_partner and               *)
(* cbd_real_wavekernel are needed for a few lemmas on Haar integrals.        *)
(* Lemmas of this file have the prefix CBDANN3_. The file uses               *)
(* LS_ARCH_TENSOR (FLT/cbd_split_tensors.ml).                                *)
(* ========================================================================= *)
(* Pruned for this repository: 115 of 122 theorems of this file are kept.    *)

let cbd_ann_complex_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_ann_defs.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_wave.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/cbd_real_adelic.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_partner.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_wavekernel.ml";;
(* LS_ARCH_TENSOR.                                                           *)
type_invention_error := false;;
needs "FLT/cbd_split_tensors.ml";;
type_invention_error := true;;

let cbd_ann_complex_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* PART 1. General lemmas (no notion of this proof).                         *)
(* ========================================================================= *)

(* A sum over an initial segment of a concatenation.                         *)
let VSUM_CONCAT_LT = prove
 (`!(f:num->real^N) (h:num->real^N) m n.
     vsum {j | j < m + n} (\j. if j < m then f j else h(j - m)) =
     vsum {j | j < m} f + vsum {j | j < n} h`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES; LT; EMPTY_GSPEC; VSUM_CLAUSES;
                VECTOR_ADD_RID] THEN
    MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[ADD_CLAUSES] THEN
  SUBGOAL_THEN
   `{j:num | j < SUC(m + n)} = (m + n) INSERT {j | j < m + n} /\
    {j:num | j < SUC n} = n INSERT {j | j < n}`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM; LT]; ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
  REWRITE_TAC[ARITH_RULE `((m:num) + n < m) <=> F`; ADD_SUB2] THEN
  MATCH_ACCEPT_TAC(VECTOR_ARITH `(a:real^N) + b + c = b + a + c`));;

(* Finite sums of functions that are finite sums of functions with a         *)
(* property are such sums (the two index sets are concatenated).             *)
let FINITE_VSUMS_CLOSED = prove
 (`!(P:(X->real^N)->bool) (h:num->X->real^N) n.
     (!q. q < n
          ==> ?(m:num) gj. (!j. j < m ==> P(gj j)) /\
                           (!x. h q x = vsum {j | j < m} (\j. gj j x)))
     ==> ?(m:num) gj. (!j. j < m ==> P(gj j)) /\
                      (!x. vsum {q | q < n} (\q. h q x) =
                           vsum {j | j < m} (\j. gj j x))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`0`; `(\j x. vec 0):num->X->real^N`] THEN
    REWRITE_TAC[LT; EMPTY_GSPEC; VSUM_CLAUSES];
    ALL_TAC] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m0:num` (X_CHOOSE_THEN `g0:num->X->real^N`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o
    check (is_exists o rand o snd o dest_forall o concl)) THEN
  ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m1:num` (X_CHOOSE_THEN `g1:num->X->real^N`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `m0 + m1:num` THEN
  EXISTS_TAC
   `\j:num. if j < m0 then (g0:num->X->real^N) j else g1(j - m0)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_ARITH_TAC);
    ALL_TAC] THEN
  X_GEN_TAC `x:X` THEN REWRITE_TAC[COND_RATOR] THEN
  MP_TAC(ISPECL
   [`\j:num. (g0:num->X->real^N) j x`; `\j:num. (g1:num->X->real^N) j x`;
    `m0:num`; `m1:num`] VSUM_CONCAT_LT) THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `{q:num | q < SUC n} = n INSERT {q | q < n}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM; LT]; ALL_TAC] THEN
  SIMP_TAC[VSUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
  ASM_REWRITE_TAC[] THEN MATCH_ACCEPT_TAC VECTOR_ADD_SYM);;

(* ------------------------------------------------------------------------- *)
(* Slices of a Haar integral along a factor group. G and H are locally       *)
(* compact second countable groups with Haar measures m and nu, io a         *)
(* continuous homomorphism from H to G and p a continuous map from G to H    *)
(* with p(io h * y) = h * p y (G = GL2 of a product and H = GL2 of one       *)
(* factor; or the additive groups). For a bump b on H and a continuous f on  *)
(* G that vanishes off a compact set, the integral of f is the integral over *)
(* G of b(p y) times the integral over H of f(io h * y), if the integral of  *)
(* b(h^-1) is 1 (Fubini on G x H for the two kernels below, and the left     *)
(* invariance of both measures).                                             *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_SLICE_INTEGRABLE = prove
 (`!(G:A group) (top:A topology) (m:A measure_space)
    (H:B group) (top':B topology) (nu:B measure_space)
    (io:B->A) (p:A->B) (b:B->real) (f:A->complex).
     haar_measure G top m /\ second_countable top /\
     haar_measure H top' nu /\ second_countable top' /\
     group_homomorphism (H,G) io /\ continuous_map (top',top) io /\
     continuous_map (top,top') p /\
     (!h y. h IN group_carrier H /\ y IN group_carrier G
            ==> p(group_mul G (io h) y) = group_mul H h (p y)) /\
     continuous_map (top',euclideanreal) b /\
     (?kb. compact_in top' kb /\
           !h. h IN group_carrier H /\ ~(h IN kb) ==> b h = &0) /\
     continuous_map (top,euclidean) f /\
     (?kf. compact_in top kf /\
           !y. y IN group_carrier G /\ ~(y IN kf) ==> f y = Cx(&0))
     ==> measure_integrable (prod_measure m nu)
           (\z. Cx(b(p(FST z))) * f(group_mul G (io(SND z)) (FST z))) /\
         measure_integrable (prod_measure m nu)
           (\z. Cx(b(group_mul H (group_inv H (SND z)) (p(FST z)))) *
                f(FST z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `topological_group (G:A group) top /\
    topological_group (H:B group) top' /\
    topspace top = group_carrier G /\ topspace top' = group_carrier H`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun th -> MP_TAC(GEN_REWRITE_RULE I [haar_measure] th))
     [ASSUME `haar_measure (G:A group) top m`;
      ASSUME `haar_measure (H:B group) top' nu`] THEN
    SIMP_TAC[topological_group];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `radon_measure (prod_topology (top:A topology) (top':B topology))
                  (prod_measure (m:A measure_space) (nu:B measure_space))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`G:A group`; `H:B group`; `top:A topology`; `top':B topology`;
      `m:A measure_space`; `nu:B measure_space`] HAAR_MEASURE_PROD_GROUP) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[haar_measure];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y. y IN group_carrier G ==> (p:A->B) y IN group_carrier H) /\
    (!h. h IN group_carrier H ==> (io:B->A) h IN group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`top:A topology`; `top':B topology`; `p:A->B`]
        CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      UNDISCH_TAC `group_homomorphism (H,G) (io:B->A)` THEN
      REWRITE_TAC[group_homomorphism] THEN SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (top':B topology,top') (group_inv (H:B group))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `topological_group (H:B group) top'` THEN
    SIMP_TAC[topological_group];
    ALL_TAC] THEN
  ABBREV_TAC
   `kh = group_setmul (H:B group) (IMAGE (p:A->B) kf)
                      (IMAGE (group_inv H) kb)` THEN
  SUBGOAL_THEN `compact_in (top':B topology) kh` ASSUME_TAC THENL
   [EXPAND_TAC "kh" THEN MATCH_MP_TAC COMPACT_IN_GROUP_SETMUL THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC IMAGE_COMPACT_IN THENL
     [EXISTS_TAC `top:A topology`; EXISTS_TAC `top':B topology`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `kg = group_setmul (G:A group)
           (IMAGE (\h. group_inv G ((io:B->A) h)) kh) kf` THEN
  SUBGOAL_THEN `compact_in (top:A topology) kg` ASSUME_TAC THENL
   [EXPAND_TAC "kg" THEN MATCH_MP_TAC COMPACT_IN_GROUP_SETMUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `top':B topology` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THEN
  MATCH_MP_TAC RADON_MEASURE_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT THEN
  EXISTS_TAC `prod_topology (top:A topology) (top':B topology)` THENL
   [EXISTS_TAC `(kg:A->bool) CROSS (kh:B->bool)`;
    EXISTS_TAC `(kf:A->bool) CROSS (kh:B->bool)`] THEN
  ASM_REWRITE_TAC[COMPACT_IN_CROSS; TOPSPACE_PROD_TOPOLOGY; FORALL_PAIR_THM;
                  IN_CROSS; FST; SND] THEN
  (CONJ_TAC THENL
    [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
      [MATCH_MP_TAC CONTINUOUS_MAP_CX_EUCLIDEANREAL; ALL_TAC];
     MAP_EVERY X_GEN_TAC [`y:A`; `h:B`] THEN STRIP_TAC THEN
     REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ]]) THENL
   [SUBGOAL_THEN
     `(\z:A#B. (b:B->real)((p:A->B)(FST z))) = b o p o FST`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `top':B topology` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[CONTINUOUS_MAP_FST];
    SUBGOAL_THEN
     `(\z:A#B. (f:A->complex)(group_mul G ((io:B->A)(SND z)) (FST z))) =
      f o (\z. group_mul G (io(SND z)) (FST z))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_FST] THEN
    SUBGOAL_THEN `(\z:A#B. (io:B->A)(SND z)) = io o SND` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `top':B topology` THEN ASM_REWRITE_TAC[CONTINUOUS_MAP_SND];
    ASM_CASES_TAC `(b:B->real)((p:A->B) y) = &0` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC
     `(f:A->complex)(group_mul G ((io:B->A) h) y) = Cx(&0)` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(p:A->B) y IN kb /\ group_mul G ((io:B->A) h) y IN kf`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[GROUP_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:B) IN kh` ASSUME_TAC THENL
     [EXPAND_TAC "kh" THEN REWRITE_TAC[IN_GROUP_SETMUL] THEN
      MAP_EVERY EXISTS_TAC
       [`(p:A->B)(group_mul G ((io:B->A) h) y)`;
        `group_inv H ((p:A->B) y)`] THEN
      ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
      MATCH_MP_TAC(GROUP_RULE
       `x = group_mul (H:B group) (group_mul H x z) (group_inv H z)`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(y:A) IN kg` ASSUME_TAC THENL
     [EXPAND_TAC "kg" THEN REWRITE_TAC[IN_GROUP_SETMUL] THEN
      MAP_EVERY EXISTS_TAC
       [`group_inv G ((io:B->A) h)`; `group_mul G ((io:B->A) h) (y:A)`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `h:B` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC(GROUP_RULE
         `y = group_mul (G:A group) (group_inv G x) (group_mul G x y)`) THEN
        ASM_SIMP_TAC[]];
      ASM_SMT_TAC[]];
    SUBGOAL_THEN
     `(\z:A#B. (b:B->real)
                (group_mul H (group_inv H (SND z)) ((p:A->B)(FST z)))) =
      b o (\z. group_mul H (group_inv H (SND z)) (p(FST z)))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `top':B topology` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_SND];
      SUBGOAL_THEN `(\z:A#B. (p:A->B)(FST z)) = p o FST` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[CONTINUOUS_MAP_FST]];
    SUBGOAL_THEN `(\z:A#B. (f:A->complex)(FST z)) = f o FST` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[CONTINUOUS_MAP_FST];
    ASM_CASES_TAC
     `(b:B->real)(group_mul H (group_inv H h) ((p:A->B) y)) = &0` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(f:A->complex) y = Cx(&0)` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(y:A) IN kf /\ group_mul H (group_inv H h) ((p:A->B) y) IN kb`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:B) IN kh` ASSUME_TAC THENL
     [EXPAND_TAC "kh" THEN REWRITE_TAC[IN_GROUP_SETMUL] THEN
      MAP_EVERY EXISTS_TAC
       [`(p:A->B) y`;
        `group_inv H (group_mul H (group_inv H h) ((p:A->B) y))`] THEN
      ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
      MATCH_MP_TAC(GROUP_RULE
       `x = group_mul (H:B group) z
              (group_inv H (group_mul H (group_inv H x) z))`) THEN
      ASM_SIMP_TAC[];
      ASM_SMT_TAC[]]]);;

let CBDANN3_MEASURE_INTEGRAL_EQ = prove
 (`!(m:A measure_space) (f:A->real^N) h.
     (!x. x IN measure_carrier m ==> f x = h x)
     ==> measure_integral m f = measure_integral m h`,
  MESON_TAC[MEASURE_INTEGRAL_EQ_ON]);;

let HAAR_MEASURE_INTEGRAL_SLICE = prove
 (`!(G:A group) (top:A topology) (m:A measure_space)
    (H:B group) (top':B topology) (nu:B measure_space)
    (io:B->A) (p:A->B) (b:B->real) (f:A->complex).
     haar_measure G top m /\ second_countable top /\
     haar_measure H top' nu /\ second_countable top' /\
     group_homomorphism (H,G) io /\ continuous_map (top',top) io /\
     continuous_map (top,top') p /\
     (!h y. h IN group_carrier H /\ y IN group_carrier G
            ==> p(group_mul G (io h) y) = group_mul H h (p y)) /\
     continuous_map (top',euclideanreal) b /\
     (?kb. compact_in top' kb /\
           !h. h IN group_carrier H /\ ~(h IN kb) ==> b h = &0) /\
     continuous_map (top,euclidean) f /\
     (?kf. compact_in top kf /\
           !y. y IN group_carrier G /\ ~(y IN kf) ==> f y = Cx(&0)) /\
     measure_integral nu (\h. Cx(b(group_inv H h))) = Cx(&1)
     ==> measure_integrable m
           (\y. Cx(b(p y)) *
                measure_integral nu (\h. f(group_mul G (io h) y))) /\
         measure_integral m
           (\y. Cx(b(p y)) *
                measure_integral nu (\h. f(group_mul G (io h) y))) =
         measure_integral m f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `m:A measure_space`;
    `H:B group`; `top':B topology`; `nu:B measure_space`;
    `io:B->A`; `p:A->B`; `b:B->real`; `f:A->complex`]
   HAAR_MEASURE_SLICE_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_carrier (m:A measure_space) = group_carrier (G:A group) /\
    measure_carrier (nu:B measure_space) = group_carrier (H:B group) /\
    topspace (top:A topology) = group_carrier G /\
    topspace (top':B topology) = group_carrier H`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun th -> MP_TAC(GEN_REWRITE_RULE I [haar_measure] th))
     [ASSUME `haar_measure (G:A group) top m`;
      ASSUME `haar_measure (H:B group) top' nu`] THEN
    SIMP_TAC[left_invariant_measure; topological_group];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y. y IN group_carrier G ==> (p:A->B) y IN group_carrier H) /\
    (!h. h IN group_carrier H ==> (io:B->A) h IN group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`top:A topology`; `top':B topology`; `p:A->B`]
        CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      UNDISCH_TAC `group_homomorphism (H,G) (io:B->A)` THEN
      REWRITE_TAC[group_homomorphism] THEN SET_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY (fun (th,tm) ->
     MP_TAC(ISPECL [`m:A measure_space`; `nu:B measure_space`; tm] th))
   [PROD_FUBINI_VECTOR,
    `\z:A#B. Cx((b:B->real)((p:A->B)(FST z))) *
             (f:A->complex)(group_mul G ((io:B->A)(SND z)) (FST z))`;
    PROD_FUBINI_VECTOR_SWAP,
    `\z:A#B. Cx((b:B->real)((p:A->B)(FST z))) *
             (f:A->complex)(group_mul G ((io:B->A)(SND z)) (FST z))`;
    PROD_FUBINI_VECTOR,
    `\z:A#B. Cx((b:B->real)
                 (group_mul H (group_inv H (SND z)) ((p:A->B)(FST z)))) *
             (f:A->complex)(FST z)`;
    PROD_FUBINI_VECTOR_SWAP,
    `\z:A#B. Cx((b:B->real)
                 (group_mul H (group_inv H (SND z)) ((p:A->B)(FST z)))) *
             (f:A->complex)(FST z)`] THEN
  ASM_REWRITE_TAC[FST; SND; MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  DISCH_THEN(LABEL_TAC "s2" o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(LABEL_TAC "f2" o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(LABEL_TAC "s1" o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "f1"))) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "f1" SUBST1_TAC THEN
  USE_THEN "s1" (SUBST1_TAC o SYM) THEN
  USE_THEN "s1" (fun th1 -> USE_THEN "s2" (fun th2 ->
    SUBGOAL_THEN (mk_eq(lhand(concl th1),lhand(concl th2))) SUBST1_TAC))
  THENL
   [MATCH_MP_TAC CBDANN3_MEASURE_INTEGRAL_EQ THEN X_GEN_TAC `h:B` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`G:A group`; `top:A topology`; `m:A measure_space`;
      `\x:A. Cx((b:B->real)
                 (group_mul H (group_inv H h) ((p:A->B) x))) *
             (f:A->complex) x`;
      `(io:B->A) h`] HAAR_MEASURE_INTEGRAL_LEFT_TRANSLATE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC CBDANN3_MEASURE_INTEGRAL_EQ THEN X_GEN_TAC `x:A` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GROUP_RULE
     `group_mul (H:B group) (group_inv H x) (group_mul H x z) = z`];
    ALL_TAC] THEN
  USE_THEN "s2" SUBST1_TAC THEN USE_THEN "f2" (SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC CBDANN3_MEASURE_INTEGRAL_EQ THEN X_GEN_TAC `x:A` THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\y:B. Cx((b:B->real)(group_mul H (group_inv H y) ((p:A->B) x))) *
           (f:A->complex) x) =
    (\y. f x * Cx(b(group_mul H (group_inv H y) (p x))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    MATCH_ACCEPT_TAC COMPLEX_MUL_SYM;
    ALL_TAC] THEN
  REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  SUBGOAL_THEN
   `measure_integral nu
      (\y:B. Cx((b:B->real)(group_mul H (group_inv H y) ((p:A->B) x)))) =
    Cx(&1)`
   (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RID]) THEN
  MP_TAC(ISPECL
   [`H:B group`; `top':B topology`; `nu:B measure_space`;
    `\y:B. Cx((b:B->real)(group_inv H y))`;
    `group_inv H ((p:A->B) x)`] HAAR_MEASURE_INTEGRAL_LEFT_TRANSLATE) THEN
  ASM_SIMP_TAC[GROUP_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC CBDANN3_MEASURE_INTEGRAL_EQ THEN X_GEN_TAC `h:B` THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC(GROUP_RULE
   `group_mul (H:B group) (group_inv H x) z =
    group_inv H (group_mul H (group_inv H z) x)`) THEN
  ASM_SIMP_TAC[]);;

(* A continuous function b of compact support on a group with a right        *)
(* invariant Haar measure nu with integral of b(h^-1) equal to 1 (from       *)
(* EXISTS_CONTINUOUS_COMPACT_SUPPORT_INTEGRAL_COMP_MUL_EQ_ONE of             *)
(* FLT/haarquotient.ml, for the whole group and the set {1}).                *)
let HAAR_MEASURE_BUMP_EXISTS = prove
 (`!(H:B group) (top':B topology) (nu:B measure_space).
     haar_measure H top' nu /\ right_invariant_measure H nu
     ==> ?b:B->real.
            continuous_map (top',euclideanreal) b /\
            (?kb. compact_in top' kb /\
                  !h. h IN group_carrier H /\ ~(h IN kb) ==> b h = &0) /\
            measure_integral nu (\h. Cx(b(group_inv H h))) = Cx(&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
  SUBGOAL_THEN
   `measure_carrier (nu:B measure_space) = group_carrier (H:B group)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [left_invariant_measure]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`H:B group`; `top':B topology`; `group_carrier(H:B group)`;
    `nu:B measure_space`; `{group_id(H:B group)}`]
   EXISTS_CONTINUOUS_COMPACT_SUPPORT_INTEGRAL_COMP_MUL_EQ_ONE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; SUBGROUP_GENERATED_GROUP_CARRIER;
                    COMPACT_IN_SING; GROUP_ID] THEN
    UNDISCH_THEN `topspace (top':B topology) = group_carrier (H:B group)`
     (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[CLOSED_IN_TOPSPACE; SUBTOPOLOGY_TOPSPACE] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B->real` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `kw:B->bool` STRIP_ASSUME_TAC)
     (CONJUNCTS_THEN2 ASSUME_TAC
       (MP_TAC o SPECL [`group_id(H:B group)`; `group_id(H:B group)`]))))) THEN
  SIMP_TAC[IN_SING; GROUP_ID; GROUP_MUL_LID] THEN
  DISCH_THEN(LABEL_TAC "int") THEN
  EXISTS_TAC `\x:B. (w:B->real)(group_inv H x)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\x:B. (w:B->real)(group_inv H x)) = w o group_inv H`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `top':B topology` THEN
    ASM_REWRITE_TAC[];
    EXISTS_TAC `IMAGE (group_inv (H:B group)) kw` THEN CONJ_TAC THENL
     [MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top':B topology` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `h:B` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
    DISCH_TAC THEN
    UNDISCH_TAC `~((h:B) IN IMAGE (group_inv (H:B group)) kw)` THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `group_inv (H:B group) h` THEN
    ASM_SIMP_TAC[GROUP_INV_INV];
    TRANS_TAC EQ_TRANS
     `measure_integral (nu:B measure_space) (\h. Cx((w:B->real) h))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CBDANN3_MEASURE_INTEGRAL_EQ THEN
      ASM_SIMP_TAC[GROUP_INV_INV];
      ALL_TAC] THEN
    REWRITE_TAC[MEASURE_INTEGRAL_CX; CX_INJ] THEN
    MP_TAC(ISPECL
     [`nu:B measure_space`;
      `\t:B. (w:B->real)(group_mul H t (group_id H))`; `w:B->real`]
     MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL_RID]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    USE_THEN "int" ACCEPT_TAC]);;

(* The unipotent slice s |-> fq(g1 n(s) g2), n(s) = [[1,s],[0,1]], of a      *)
(* continuous function on GL2 of a topological ring that vanishes off a      *)
(* compact set: it is continuous and vanishes off a compact set. (The        *)
(* support part is GL2_UNIPOTENT_SLICE_COMPACT_SUPPORT of                    *)
(* FLT/unipotentslice.ml, which is not in the needs closure.)                *)
let GL2_UNIPOTENT_SLICE_CONTINUOUS_COMPACT = prove
 (`!(r:A ring) (top:A topology) (fq:A^2^2->complex) (g1:A^2^2) (g2:A^2^2).
     topological_ring r top /\
     continuous_map (general_linear_topology r top,euclidean) fq /\
     (?c. compact_in (general_linear_topology r top) c /\
          !x. x IN group_carrier(general_linear_group r) /\ ~(x IN c)
              ==> fq x = Cx(&0)) /\
     g1 IN group_carrier(general_linear_group r) /\
     g2 IN group_carrier(general_linear_group r)
     ==> continuous_map (top,euclidean)
           (\s. fq(ring_matrix_mul r
                     (ring_matrix_mul r g1
                        (ring_mat2 (ring_1 r) s (ring_0 r) (ring_1 r)))
                     g2)) /\
         ?kc. compact_in top kc /\
              !s. s IN ring_carrier r /\ ~(s IN kc)
                  ==> fq(ring_matrix_mul r
                           (ring_matrix_mul r g1
                              (ring_mat2 (ring_1 r) s (ring_0 r) (ring_1 r)))
                           g2) = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_ring])
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `c:(A^2^2)->bool` STRIP_ASSUME_TAC)
     STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `topological_group (general_linear_group r:(A^2^2)group)
                      (general_linear_topology r top)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (top,general_linear_topology r top:(A^2^2)topology)
      (\s. ring_mat2 (ring_1 r) s (ring_0 r) (ring_1 r)) /\
    (!s:A. s IN ring_carrier r
           ==> ring_mat2 (ring_1 r) s (ring_0 r) (ring_1 r) IN
               group_carrier(general_linear_group r)) /\
    ring_matrix_inv r (g1:A^2^2) IN group_carrier(general_linear_group r) /\
    ring_matrix_inv r (g2:A^2^2) IN group_carrier(general_linear_group r)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_GL2_UNIPOTENT THEN ASM_REWRITE_TAC[];
      SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1];
      REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2
        GENERAL_LINEAR_GROUP)))] THEN
      ASM_SIMP_TAC[GROUP_INV];
      REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2
        GENERAL_LINEAR_GROUP)))] THEN
      ASM_SIMP_TAC[GROUP_INV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (top,general_linear_topology r top:(A^2^2)topology)
      (\x. ring_matrix_mul r
             (ring_matrix_mul r g1
                (ring_mat2 (ring_1 r) x (ring_0 r) (ring_1 r))) g2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2
      GENERAL_LINEAR_GROUP)))] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST;
                    TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST;
                    TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\x:A. (fq:A^2^2->complex)
               (ring_matrix_mul r
                  (ring_matrix_mul r g1
                     (ring_mat2 (ring_1 r) x (ring_0 r) (ring_1 r))) g2)) =
      fq o (\x. ring_matrix_mul r
                  (ring_matrix_mul r g1
                     (ring_mat2 (ring_1 r) x (ring_0 r) (ring_1 r))) g2)`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `general_linear_topology r top:(A^2^2)topology` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `IMAGE (\m:A^2^2. (ring_matrix_mul r
                        (ring_matrix_mul r (ring_matrix_inv r g1) m)
                        (ring_matrix_inv r g2))$1$2) c` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `general_linear_topology r top:(A^2^2)topology` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`general_linear_topology r top:(A^2^2)topology`; `r:A ring`;
      `top:A topology`;
      `\m:A^2^2. ring_matrix_mul r
                   (ring_matrix_mul r (ring_matrix_inv r g1) m)
                   (ring_matrix_inv r g2)`; `1`; `2`]
     CONTINUOUS_MAP_GENERAL_LINEAR_COMPONENTS) THEN
    REWRITE_TAC[DIMINDEX_2; ARITH] THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2
      GENERAL_LINEAR_GROUP)))] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST;
                    TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID;
                    TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  X_GEN_TAC `s:A` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o
    check (is_imp o snd o strip_forall o concl)) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MUL_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC
   `ring_matrix_mul r
      (ring_matrix_mul r (g1:A^2^2)
         (ring_mat2 (ring_1 r) s (ring_0 r) (ring_1 r)))
      (g2:A^2^2)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_matrix_mul r
      (ring_matrix_mul r (ring_matrix_inv r g1)
         (ring_matrix_mul r
            (ring_matrix_mul r (g1:A^2^2)
               (ring_mat2 (ring_1 r) s (ring_0 r) (ring_1 r)))
            (g2:A^2^2)))
      (ring_matrix_inv r g2) =
    ring_mat2 (ring_1 r) s (ring_0 r) (ring_1 r)`
  SUBST1_TAC THENL
   [REWRITE_TAC
     [GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)));
      GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
    MATCH_MP_TAC(GROUP_RULE
     `group_mul (G:A group)
        (group_mul G (group_inv G a) (group_mul G (group_mul G a n) b))
        (group_inv G b) = n`) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[RING_MAT2_COMPONENT]]);;

(* The element x^-1 n(t) y lies in GL2.                                      *)
let GL2_HOROCYCLE_IN_GL = prove
 (`!(r:A ring) (x:A^2^2) (y:A^2^2) (t:A).
     x IN group_carrier(general_linear_group r) /\
     y IN group_carrier(general_linear_group r) /\
     t IN ring_carrier r
     ==> ring_matrix_mul r
           (ring_matrix_mul r (ring_matrix_inv r x)
              (ring_mat2 (ring_1 r) t (ring_0 r) (ring_1 r))) y IN
         group_carrier(general_linear_group r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `r:A ring`; `\x:A. x`; `x:A^2^2`; `y:A^2^2`; `t:A`]
   GL2_HOROCYCLE_RING_MATRIX_MAP) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_ID] THEN SIMP_TAC[]);;

(* A double sum over two initial segments as one sum (j = p * n2 + q).       *)
let VSUM_DOUBLE_LT = prove
 (`!(a:num->num->real^N) n2 n1.
     vsum {p | p < n1} (\p. vsum {q | q < n2} (\q. a p q)) =
     vsum {j | j < n1 * n2} (\j. a (j DIV n2) (j MOD n2))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES; LT; EMPTY_GSPEC; VSUM_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `{p:num | p < SUC n1} = n1 INSERT {p | p < n1}` SUBST1_TAC
  THENL [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM; LT]; ALL_TAC] THEN
  SIMP_TAC[VSUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARITH_RULE `SUC n1 * n2 = n1 * n2 + n2`] THEN
  GEN_REWRITE_TAC LAND_CONV [VECTOR_ADD_SYM] THEN
  MP_TAC(ISPECL
   [`\j:num. (a:num->num->real^N) (j DIV n2) (j MOD n2)`;
    `\q:num. (a:num->num->real^N) n1 q`; `(n1:num) * n2`; `n2:num`]
   VSUM_CONCAT_LT) THEN
  REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(SPECL
   [`j:num`; `n2:num`; `n1:num`; `(j:num) - n1 * n2`] DIVMOD_UNIQ) THEN
  ANTS_TAC THENL
   [ASM_ARITH_TAC; DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN REFL_TAC]);;

(* ========================================================================= *)
(* PART 2. A complex place v of a number field k: the embedding e_v chosen   *)
(* by infinite_place_embedding, its conjugate, and the matrix that           *)
(* cbd_arch_wave puts into its factor (x with m in the place of its          *)
(* component at v: "the splice").                                            *)
(* ========================================================================= *)

let CBDANN3_PLACE_FACTS = prove
 (`!(k:A ring) (v:A->real).
     v IN infinite_places k /\ ~(v IN real_infinite_places k)
     ==> infinite_place_embedding k v IN complex_embeddings k /\
         RESTRICTION (ring_carrier k) (cnj o infinite_place_embedding k v) IN
         complex_embeddings k /\
         ~(RESTRICTION (ring_carrier k) (cnj o infinite_place_embedding k v) =
           infinite_place_embedding k v) /\
         ~(infinite_place_embedding k v =
           RESTRICTION (ring_carrier k)
             (cnj o infinite_place_embedding k v)) /\
         (!s. s IN complex_embeddings k
              ==> (RESTRICTION (ring_carrier k) (cnj o s) =
                   infinite_place_embedding k v <=>
                   s = RESTRICTION (ring_carrier k)
                         (cnj o infinite_place_embedding k v)) /\
                  (RESTRICTION (ring_carrier k) (cnj o s) =
                   RESTRICTION (ring_carrier k)
                     (cnj o infinite_place_embedding k v) <=>
                   s = infinite_place_embedding k v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] INFINITE_PLACE_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP COMPLEX_EMBEDDINGS_CNJ) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ r ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `infinite_place_embedding (k:A ring) v`]
      IN_REAL_INFINITE_PLACES_NORM) THEN
    ASM_REWRITE_TAC[REAL_EMBEDDINGS_CNJ];
    MESON_TAC[];
    X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `s:A->complex`]
      COMPLEX_EMBEDDINGS_CNJ_CNJ) THEN
    MP_TAC(ISPECL [`k:A ring`; `infinite_place_embedding (k:A ring) v`]
      COMPLEX_EMBEDDINGS_CNJ_CNJ) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

(* The chosen embeddings of the other places are neither e_v nor its         *)
(* conjugate.                                                                *)
let CBDANN3_PLACE_EMBEDDING_EQ = prove
 (`!(k:A ring) (v:A->real) (w:A->real).
     v IN infinite_places k /\ ~(v IN real_infinite_places k) /\
     w IN infinite_places k
     ==> (infinite_place_embedding k w = infinite_place_embedding k v <=>
          w = v) /\
         ~(infinite_place_embedding k w =
           RESTRICTION (ring_carrier k)
             (cnj o infinite_place_embedding k v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] CBDANN3_PLACE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [EQ_TAC THENL [DISCH_TAC; DISCH_THEN SUBST1_TAC THEN REFL_TAC] THEN
    MP_TAC(CONJUNCT2(MATCH_MP INFINITE_PLACE_EMBEDDING
      (ASSUME `(w:A->real) IN infinite_places k`))) THEN
    MP_TAC(CONJUNCT2(MATCH_MP INFINITE_PLACE_EMBEDDING
      (ASSUME `(v:A->real) IN infinite_places k`))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
      ACCEPT_TAC(TRANS (SYM th2) th1)));
    DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `w:A->real = v` SUBST_ALL_TAC THENL
     [MP_TAC(CONJUNCT2(MATCH_MP INFINITE_PLACE_EMBEDDING
        (ASSUME `(w:A->real) IN infinite_places k`))) THEN
      MP_TAC(CONJUNCT2(MATCH_MP INFINITE_PLACE_EMBEDDING
        (ASSUME `(v:A->real) IN infinite_places k`))) THEN
      MP_TAC(MATCH_MP NORM_CONJUGATE_EMBEDDING
        (ASSUME `infinite_place_embedding (k:A ring) v IN
                 complex_embeddings k`)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th0 -> DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
        ACCEPT_TAC(TRANS (SYM th2) (TRANS th0 th1)))));
      ASM_MESON_TAC[]]]);;

(* The determinant of the conjugate matrix.                                  *)
let CBDANN3_DET_CNJ = prove
 (`!m:complex^2^2.
     ring_matrix_det complex_ring (ring_matrix_map cnj m) =
     cnj(ring_matrix_det complex_ring m)`,
  GEN_TAC THEN MATCH_MP_TAC RING_MATRIX_DET_MAP THEN
  REWRITE_TAC[RING_HOMOMORPHISM_CNJ; ring_matrix; COMPLEX_RING_CLAUSES;
              IN_UNIV]);;

(* The components of the splice at the complex embeddings.                   *)
let CBDANN3_SPLICE_COMPONENT = prove
 (`!(k:A ring) (v:A->real) (x:((A->complex)->complex)^2^2)
    (m:complex^2^2) s.
     s IN complex_embeddings k
     ==> ring_matrix_map (\z. z s)
           ((lambda i j.
               RESTRICTION (complex_embeddings k)
                 (\em. if em = infinite_place_embedding k v then m$i$j
                       else if em = RESTRICTION (ring_carrier k)
                                      (cnj o infinite_place_embedding k v)
                       then cnj(m$i$j)
                       else (x$i$j) em)):((A->complex)->complex)^2^2) =
         (if s = infinite_place_embedding k v then m
          else if s = RESTRICTION (ring_carrier k)
                        (cnj o infinite_place_embedding k v)
          then ring_matrix_map cnj m
          else ring_matrix_map (\z. z s) x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_matrix_map] THEN
  REPEAT COND_CASES_TAC THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  GEN_REWRITE_TAC I [CART_EQ] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [CART_EQ] THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LAMBDA_BETA] THEN ASM_REWRITE_TAC[RESTRICTION]);;

(* The splice is a matrix over the infinite adeles.                          *)
let CBDANN3_SPLICE_MATRIX = prove
 (`!(k:A ring) (v:A->real) (x:((A->complex)->complex)^2^2)
    (m:complex^2^2).
     v IN infinite_places k /\ ~(v IN real_infinite_places k) /\
     ring_matrix (infinite_adele_ring k) x
     ==> ring_matrix (infinite_adele_ring k)
           ((lambda i j.
               RESTRICTION (complex_embeddings k)
                 (\em. if em = infinite_place_embedding k v then m$i$j
                       else if em = RESTRICTION (ring_carrier k)
                                      (cnj o infinite_place_embedding k v)
                       then cnj(m$i$j)
                       else (x$i$j) em)):((A->complex)->complex)^2^2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] CBDANN3_PLACE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `ring_matrix (infinite_adele_ring (k:A ring))
      (x:((A->complex)->complex)^2^2)` THEN
  REWRITE_TAC[ring_matrix] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LAMBDA_BETA] THEN
  REWRITE_TAC[RESTRICTION_IN_INFINITE_ADELES] THEN
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:A->complex` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_CASES_TAC `s:A->complex = infinite_place_embedding k v` THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC
   `s:A->complex = RESTRICTION (ring_carrier k)
                     (cnj o infinite_place_embedding k v)` THENL
   [ASM_REWRITE_TAC[CNJ_CNJ]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INFINITE_ADELE_CNJ THEN
  ASM_SIMP_TAC[]);;

(* The splice lies in GL2 of the infinite adeles when m is not singular.     *)
let CBDANN3_SPLICE_IN_GL = prove
 (`!(k:A ring) (v:A->real) (x:((A->complex)->complex)^2^2)
    (m:complex^2^2).
     v IN infinite_places k /\ ~(v IN real_infinite_places k) /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     ~(ring_matrix_det complex_ring m = Cx(&0))
     ==> ((lambda i j.
             RESTRICTION (complex_embeddings k)
               (\em. if em = infinite_place_embedding k v then m$i$j
                     else if em = RESTRICTION (ring_carrier k)
                                    (cnj o infinite_place_embedding k v)
                     then cnj(m$i$j)
                     else (x$i$j) em)):((A->complex)->complex)^2^2) IN
         group_carrier(general_linear_group(infinite_adele_ring k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CBDANN3_SPLICE_MATRIX THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[CBDANN3_SPLICE_COMPONENT] THEN
  REPEAT COND_CASES_TAC THEN
  ASM_SIMP_TAC[CBDANN3_DET_CNJ; CNJ_EQ_0]);;

(* Two splices agree when the matrices agree away from the place.            *)
let CBDANN3_SPLICE_AGREE = prove
 (`!(k:A ring) (v:A->real) (x:((A->complex)->complex)^2^2)
    (y:((A->complex)->complex)^2^2) (m:complex^2^2).
     (!s. s IN complex_embeddings k /\
          ~(s = infinite_place_embedding k v) /\
          ~(s = RESTRICTION (ring_carrier k)
                  (cnj o infinite_place_embedding k v))
          ==> ring_matrix_map (\z. z s) y = ring_matrix_map (\z. z s) x)
     ==> ((lambda i j.
             RESTRICTION (complex_embeddings k)
               (\em. if em = infinite_place_embedding k v then m$i$j
                     else if em = RESTRICTION (ring_carrier k)
                                    (cnj o infinite_place_embedding k v)
                     then cnj(m$i$j)
                     else (y$i$j) em)):((A->complex)->complex)^2^2) =
         (lambda i j.
             RESTRICTION (complex_embeddings k)
               (\em. if em = infinite_place_embedding k v then m$i$j
                     else if em = RESTRICTION (ring_carrier k)
                                    (cnj o infinite_place_embedding k v)
                     then cnj(m$i$j)
                     else (x$i$j) em))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [CART_EQ] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [CART_EQ] THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LAMBDA_BETA] THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:A->complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\m:complex^2^2. m$i$j`) THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT]);;

(* Putting its own component back gives the matrix.                          *)
let CBDANN3_SPLICE_SELF = prove
 (`!(k:A ring) (v:A->real) (x:((A->complex)->complex)^2^2).
     v IN infinite_places k /\ ~(v IN real_infinite_places k) /\
     ring_matrix (infinite_adele_ring k) x
     ==> ((lambda i j.
             RESTRICTION (complex_embeddings k)
               (\em. if em = infinite_place_embedding k v
                     then (ring_matrix_map
                             (\z. z(infinite_place_embedding k v)) x:
                           complex^2^2)$i$j
                     else if em = RESTRICTION (ring_carrier k)
                                    (cnj o infinite_place_embedding k v)
                     then cnj((ring_matrix_map
                                 (\z. z(infinite_place_embedding k v)) x:
                               complex^2^2)$i$j)
                     else (x$i$j) em)):((A->complex)->complex)^2^2) = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] CBDANN3_PLACE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC INFINITE_ADELE_MATRIX_EQ THEN EXISTS_TAC `k:A ring` THEN
  ASM_SIMP_TAC[CBDANN3_SPLICE_MATRIX] THEN
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[CBDANN3_SPLICE_COMPONENT] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC I [CART_EQ] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [CART_EQ] THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC INFINITE_ADELE_CNJ THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix]) THEN ASM_SIMP_TAC[]);;

(* The component of the splice at an infinite place.                         *)
let CBDANN3_SPLICE_PLACE = prove
 (`!(k:A ring) (v:A->real) (x:((A->complex)->complex)^2^2)
    (m:complex^2^2) (w:A->real).
     v IN infinite_places k /\ ~(v IN real_infinite_places k) /\
     w IN infinite_places k
     ==> ((lambda i j.
            (((lambda i j.
                 RESTRICTION (complex_embeddings k)
                   (\em. if em = infinite_place_embedding k v then m$i$j
                         else if em = RESTRICTION (ring_carrier k)
                                        (cnj o infinite_place_embedding k v)
                         then cnj(m$i$j)
                         else (x$i$j) em)):((A->complex)->complex)^2^2)$i$j)
            (infinite_place_embedding k w)):complex^2^2) =
         (if w = v then m
          else (lambda i j. (x$i$j) (infinite_place_embedding k w)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `w:A->real`]
    CBDANN3_PLACE_EMBEDDING_EQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`] INFINITE_PLACE_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[INFINITE_ADELE_MATRIX_LAMBDA_EVAL] THEN
  ASM_SIMP_TAC[CBDANN3_SPLICE_COMPONENT]);;

(* A finite product with one factor taken out (ITERATE_DELETE).              *)
let CBDANN3_CPRODUCT_DELETE = prove
 (`!(s:B->bool) a.
     FINITE s /\ a IN s
     ==> !f:B->complex. cproduct s f = f a * cproduct (s DELETE a) f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cproduct] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC(MATCH_MP ITERATE_DELETE MONOIDAL_COMPLEX_MUL) THEN
  ASM_REWRITE_TAC[]);;

(* A pure tensor at the splice: the factor at v is read at m, the others at  *)
(* the components of x.                                                      *)
let CBDANN3_TENSOR_SPLICE = prove
 (`!(k:A ring) (v:A->real) (ft:(A->real)->complex^2^2->complex)
    (x:((A->complex)->complex)^2^2) (m:complex^2^2).
     number_field k /\ v IN infinite_places k /\
     ~(v IN real_infinite_places k) /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     ~(ring_matrix_det complex_ring m = Cx(&0))
     ==> cbd_arch_pure_tensor k ft
           ((lambda i j.
               RESTRICTION (complex_embeddings k)
                 (\em. if em = infinite_place_embedding k v then m$i$j
                       else if em = RESTRICTION (ring_carrier k)
                                      (cnj o infinite_place_embedding k v)
                       then cnj(m$i$j)
                       else (x$i$j) em)):((A->complex)->complex)^2^2) =
         ft v m *
         cproduct (infinite_places k DELETE v)
           (\w. ft w ((lambda i j. (x$i$j) (infinite_place_embedding k w))
                      :complex^2^2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[cbd_arch_pure_tensor] THEN
  ASM_SIMP_TAC[CBDANN3_SPLICE_IN_GL] THEN
  MP_TAC(ISPECL [`infinite_places (k:A ring)`; `v:A->real`]
    CBDANN3_CPRODUCT_DELETE) THEN
  ASM_SIMP_TAC[FINITE_INFINITE_PLACES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[CBDANN3_SPLICE_PLACE] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `w:A->real` THEN
  REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CBDANN3_SPLICE_PLACE]);;

(* The same without the splice: a pure tensor at a point of GL2.             *)
let CBDANN3_TENSOR_FACTOR = prove
 (`!(k:A ring) (v:A->real) (ft:(A->real)->complex^2^2->complex)
    (x:((A->complex)->complex)^2^2).
     number_field k /\ v IN infinite_places k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> cbd_arch_pure_tensor k ft x =
         ft v ((lambda i j. (x$i$j) (infinite_place_embedding k v))
               :complex^2^2) *
         cproduct (infinite_places k DELETE v)
           (\w. ft w ((lambda i j. (x$i$j) (infinite_place_embedding k w))
                      :complex^2^2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[cbd_arch_pure_tensor] THEN
  MP_TAC(ISPECL [`infinite_places (k:A ring)`; `v:A->real`]
    CBDANN3_CPRODUCT_DELETE) THEN
  ASM_SIMP_TAC[FINITE_INFINITE_PLACES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ========================================================================= *)
(* PART 3. The class of the wave operator (smooth, compact support,          *)
(* invariant under U(2) on both sides): finite linear combinations; the      *)
(* wave operator on them; dilations.                                         *)
(* ========================================================================= *)

let CBDANN3_CLASS_CMUL = prove
 (`!(ph:complex^2^2->complex) (a:complex).
     smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph
     ==> smooth_compact_gl2c (\m. a * ph m) /\
         cbd_real_u2_bi_invariant (\m. a * ph m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\m:complex^2^2. a * (ph:complex^2^2->complex) m) =
    (\m. a * ph m + Cx(&0) * ph m)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CR_SMOOTH_COMPACT_GL2C_LINEAR THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CR_U2_BI_INVARIANT_LINEAR_COMBINATION THEN
    ASM_REWRITE_TAC[]]);;

let CBDANN3_CLASS_VSUM = prove
 (`!(ph:num->complex^2^2->complex) (a:num->complex) (n:num).
     (!j. j < n
          ==> smooth_compact_gl2c (ph j) /\ cbd_real_u2_bi_invariant (ph j))
     ==> smooth_compact_gl2c (\m. vsum {j | j < n} (\j. a j * ph j m)) /\
         cbd_real_u2_bi_invariant
           (\m. vsum {j | j < n} (\j. a j * ph j m))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\(j:num) (m:complex^2^2).
          (a:num->complex) j * (ph:num->complex^2^2->complex) j m`;
      `n:num`] CRS_SMOOTH_COMPACT_GL2C_VSUM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`(ph:num->complex^2^2->complex) j`;
                   `(a:num->complex) j`] CBDANN3_CLASS_CMUL) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[cbd_real_u2_bi_invariant] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN
    ASM_REWRITE_TAC[cbd_real_u2_bi_invariant] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]]);;

(* The wave operator on a multiple, on zero and on a finite linear           *)
(* combination (CR_WAVE_LINEAR).                                             *)
let CBDANN3_WAVE_CMUL = prove
 (`!(c:real) (ph:complex^2^2->complex) (a:complex).
     smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph
     ==> cbd_real_wave c (\m. a * ph m) =
         (\m. a * cbd_real_wave c ph m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\m:complex^2^2. a * (ph:complex^2^2->complex) m) =
    (\m. a * ph m + Cx(&0) * ph m)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:real`; `ph:complex^2^2->complex`;
                `ph:complex^2^2->complex`; `a:complex`; `Cx(&0)`]
    CR_WAVE_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING);;

let CBDANN3_WAVE_ZERO = prove
 (`!c:real. cbd_real_wave c (\m:complex^2^2. Cx(&0)) = (\m. Cx(&0))`,
  GEN_TAC THEN
  MP_TAC(SPECL [`c:real`; `\m:complex^2^2. Cx(&0)`; `Cx(&0)`]
    CBDANN3_WAVE_CMUL) THEN
  REWRITE_TAC[CRS_SMOOTH_COMPACT_GL2C_ZERO; COMPLEX_MUL_LZERO] THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[cbd_real_u2_bi_invariant]);;

let CBDANN3_WAVE_VSUM = prove
 (`!(c:real) (ph:num->complex^2^2->complex) (a:num->complex) (n:num).
     (!j. j < n
          ==> smooth_compact_gl2c (ph j) /\ cbd_real_u2_bi_invariant (ph j))
     ==> cbd_real_wave c (\m. vsum {j | j < n} (\j. a j * ph j m)) =
         (\m. vsum {j | j < n} (\j. a j * cbd_real_wave c (ph j) m))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[LT; EMPTY_GSPEC; VSUM_CLAUSES; COMPLEX_VEC_0;
                CBDANN3_WAVE_ZERO];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `smooth_compact_gl2c ((ph:num->complex^2^2->complex) n) /\
    cbd_real_u2_bi_invariant (ph n)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN ARITH_TAC); ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < n
        ==> smooth_compact_gl2c ((ph:num->complex^2^2->complex) j) /\
            cbd_real_u2_bi_invariant (ph j)`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_ARITH_TAC);
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ph:num->complex^2^2->complex`; `a:num->complex`;
                 `n:num`] CBDANN3_CLASS_VSUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `{j:num | j < SUC n} = n INSERT {j | j < n}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM; LT]; ALL_TAC] THEN
  SIMP_TAC[VSUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
  SUBGOAL_THEN
   `(\m:complex^2^2.
        (a:num->complex) n * (ph:num->complex^2^2->complex) n m +
        vsum {j | j < n} (\j. a j * ph j m)) =
    (\m. a n * ph n m + Cx(&1) * vsum {j | j < n} (\j. a j * ph j m))`
  SUBST1_TAC THENL [REWRITE_TAC[COMPLEX_MUL_LID]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`c:real`; `(ph:num->complex^2^2->complex) n`;
    `\m:complex^2^2.
        vsum {j | j < n}
             (\j. (a:num->complex) j *
                  (ph:num->complex^2^2->complex) j m)`;
    `(a:num->complex) n`; `Cx(&1)`] CR_WAVE_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_LID]);;

(* Dilations of the argument.                                                *)
let CBDANN3_SCALE_MAP = prove
 (`!(r:real) (m:complex^2^2).
     (lambda i j. Cx r * m$i$j):complex^2^2 =
     ring_matrix_map (\z. Cx r * z) m`,
  REWRITE_TAC[ring_matrix_map]);;

let CBDANN3_SCALE_EVAL = prove
 (`!(r:real) (x:((A->complex)->complex)^2^2) (s:A->complex).
     (lambda i j. Cx r * ((lambda i j. (x$i$j) s):complex^2^2)$i$j)
     :complex^2^2 =
     (lambda i j. Cx r * (x$i$j) s)`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC I [CART_EQ] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [CART_EQ] THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LAMBDA_BETA]);;

let CBDANN3_SCALE_CLASS = prove
 (`!(r:real) (ps:complex^2^2->complex).
     smooth_compact_gl2c ps /\ cbd_real_u2_bi_invariant ps /\ &0 < r
     ==> smooth_compact_gl2c
           (\m. ps((lambda i j. Cx r * m$i$j):complex^2^2)) /\
         cbd_real_u2_bi_invariant
           (\m. ps((lambda i j. Cx r * m$i$j):complex^2^2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[CBDANN3_SCALE_MAP] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CRW_SCALE_SMOOTH_COMPACT THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    MATCH_MP_TAC CRW_SCALE_U2 THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* PART 4. The slice of a function fa on GL2 of the infinite adeles at a     *)
(* point x and a complex place v: the function sl of one complex matrix m    *)
(* that is 0 at the singular matrices and fa at the splice otherwise         *)
(* (the function that cbd_arch_wave hands to cbd_real_wave). In the lemmas   *)
(* a slice is a variable sl with the pointwise hypothesis.                   *)
(* ========================================================================= *)

let CBDANN3_SLICE_EXISTS = prove
 (`!(k:A ring) (v:A->real) (fa:((A->complex)->complex)^2^2->complex)
    (x:((A->complex)->complex)^2^2).
     ?sl. !m:complex^2^2.
            sl m =
            if ring_matrix_det complex_ring m = Cx(&0) then Cx(&0)
            else fa((lambda i j.
                       RESTRICTION (complex_embeddings k)
                         (\em. if em = infinite_place_embedding k v
                               then m$i$j
                               else if em = RESTRICTION (ring_carrier k)
                                              (cnj o
                                               infinite_place_embedding k v)
                               then cnj(m$i$j)
                               else (x$i$j) em))
                    :((A->complex)->complex)^2^2)`,
  REPEAT GEN_TAC THEN
  W(fun (asl,w) ->
      let sl,bod = dest_exists w in
      let m,eq = dest_forall bod in
      EXISTS_TAC(mk_abs(m,rand eq))) THEN
  REWRITE_TAC[]);;

(* cbd_arch_wave through a slice.                                            *)
let CBDANN3_WAVE_UNFOLD = prove
 (`!(k:A ring) (v:A->real) (c:real) (r:real)
    (fa:((A->complex)->complex)^2^2->complex)
    (x:((A->complex)->complex)^2^2) (sl:complex^2^2->complex).
     x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     (!m:complex^2^2.
            sl m =
            if ring_matrix_det complex_ring m = Cx(&0) then Cx(&0)
            else fa((lambda i j.
                       RESTRICTION (complex_embeddings k)
                         (\em. if em = infinite_place_embedding k v
                               then m$i$j
                               else if em = RESTRICTION (ring_carrier k)
                                              (cnj o
                                               infinite_place_embedding k v)
                               then cnj(m$i$j)
                               else (x$i$j) em))
                    :((A->complex)->complex)^2^2))
     ==> cbd_arch_wave k v c r fa x =
         cbd_real_wave c sl
           ((lambda i j. Cx r * (x$i$j) (infinite_place_embedding k v))
            :complex^2^2)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[cbd_arch_wave] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:complex^2^2` THEN
  BETA_TAC THEN CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_ACCEPT_TAC);;

(* The slice of a pure tensor: a constant times its factor at v.             *)
let CBDANN3_SLICE_TENSOR = prove
 (`!(k:A ring) (v:A->real) (ft:(A->real)->complex^2^2->complex)
    (x:((A->complex)->complex)^2^2) (sl:complex^2^2->complex).
     number_field k /\ v IN infinite_places k /\
     ~(v IN real_infinite_places k) /\
     smooth_compact_gl2c (ft v) /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     (!m:complex^2^2.
            sl m =
            if ring_matrix_det complex_ring m = Cx(&0) then Cx(&0)
            else cbd_arch_pure_tensor k ft
                   ((lambda i j.
                       RESTRICTION (complex_embeddings k)
                         (\em. if em = infinite_place_embedding k v
                               then m$i$j
                               else if em = RESTRICTION (ring_carrier k)
                                              (cnj o
                                               infinite_place_embedding k v)
                               then cnj(m$i$j)
                               else (x$i$j) em))
                    :((A->complex)->complex)^2^2))
     ==> ?pc. cproduct (infinite_places k DELETE v)
                (\w. ft w ((lambda i j.
                              (x$i$j) (infinite_place_embedding k w))
                           :complex^2^2)) = pc /\
              sl = (\m. pc * ft v m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  W(fun (asl,w) ->
      let pc,bod = dest_exists w in
      EXISTS_TAC(lhand(lhand bod))) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:complex^2^2` THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL
   [SUBGOAL_THEN
     `(ft:(A->real)->complex^2^2->complex) v m = Cx(&0)`
     (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RZERO]) THEN
    MATCH_MP_TAC CRW_GL2C_SINGULAR THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[CBDANN3_TENSOR_SPLICE] THEN
    MATCH_ACCEPT_TAC COMPLEX_MUL_SYM]);;

(* The slice of a finite sum of pure tensors.                                *)
let CBDANN3_SLICE_TENSORS = prove
 (`!(k:A ring) (v:A->real) (n:num)
    (fj:num->(A->real)->complex^2^2->complex)
    (fa:((A->complex)->complex)^2^2->complex)
    (x:((A->complex)->complex)^2^2) (sl:complex^2^2->complex).
     number_field k /\ v IN infinite_places k /\
     ~(v IN real_infinite_places k) /\
     (!q. q < n ==> smooth_compact_gl2c (fj q v)) /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> fa y = vsum {q | q < n}
                          (\q. cbd_arch_pure_tensor k (fj q) y)) /\
     (!m:complex^2^2.
            sl m =
            if ring_matrix_det complex_ring m = Cx(&0) then Cx(&0)
            else fa((lambda i j.
                       RESTRICTION (complex_embeddings k)
                         (\em. if em = infinite_place_embedding k v
                               then m$i$j
                               else if em = RESTRICTION (ring_carrier k)
                                              (cnj o
                                               infinite_place_embedding k v)
                               then cnj(m$i$j)
                               else (x$i$j) em))
                    :((A->complex)->complex)^2^2))
     ==> ?pc. (!q. cproduct (infinite_places k DELETE v)
                     (\w. fj q w ((lambda i j.
                                     (x$i$j) (infinite_place_embedding k w))
                                  :complex^2^2)) = pc q) /\
              sl = (\m. vsum {q | q < n} (\q. pc q * fj q v m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC
   `\q:num. cproduct (infinite_places (k:A ring) DELETE v)
              (\w. (fj:num->(A->real)->complex^2^2->complex) q w
                     ((lambda i j.
                         ((x:((A->complex)->complex)^2^2)$i$j)
                         (infinite_place_embedding k w)):complex^2^2))` THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:complex^2^2` THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL
   [CONV_TAC SYM_CONV THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    MATCH_MP_TAC VSUM_EQ_0 THEN X_GEN_TAC `q:num` THEN
    REWRITE_TAC[IN_ELIM_THM; COMPLEX_VEC_0] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(fj:num->(A->real)->complex^2^2->complex) q v m = Cx(&0)`
     (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RZERO]) THEN
    MATCH_MP_TAC CRW_GL2C_SINGULAR THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[CBDANN3_SPLICE_IN_GL] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `q:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[CBDANN3_TENSOR_SPLICE] THEN
    MATCH_ACCEPT_TAC COMPLEX_MUL_SYM]);;

(* The slice of a factor that the companion accepts is in the class of the   *)
(* wave operator.                                                            *)
let CBDANN3_SLICE_CLASS = prove
 (`!(k:A ring) (v:A->real) (fa:((A->complex)->complex)^2^2->complex)
    (x:((A->complex)->complex)^2^2) (sl:complex^2^2->complex).
     number_field k /\ real_infinite_places k = {} /\
     v IN infinite_places k /\ fa IN cbd_arch_accepted k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     (!m:complex^2^2.
            sl m =
            if ring_matrix_det complex_ring m = Cx(&0) then Cx(&0)
            else fa((lambda i j.
                       RESTRICTION (complex_embeddings k)
                         (\em. if em = infinite_place_embedding k v
                               then m$i$j
                               else if em = RESTRICTION (ring_carrier k)
                                              (cnj o
                                               infinite_place_embedding k v)
                               then cnj(m$i$j)
                               else (x$i$j) em))
                    :((A->complex)->complex)^2^2))
     ==> smooth_compact_gl2c sl /\ cbd_real_u2_bi_invariant sl`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_arch_accepted; IN_ELIM_THM] THEN
  STRIP_TAC THENL
   [SUBGOAL_THEN `w:A->real = v` SUBST_ALL_TAC THENL
     [UNDISCH_TAC `(v:A->real) IN infinite_places k` THEN
      ASM_REWRITE_TAC[IN_SING] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `is_arch_test_factor (k:A ring) fa` ASSUME_TAC THENL
     [MATCH_MP_TAC CRS_ALGEBRA_TEST_FACTOR THEN EXISTS_TAC `v:A->real` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `sl = (\m:complex^2^2.
              if ring_matrix_det complex_ring m = Cx(&0) then Cx(&0)
              else (fa:((A->complex)->complex)^2^2->complex)
                     (arch_inf_gl_incl_at (k:A ring) v m))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN ASM_SIMP_TAC[CRW_WAVE_SPLICE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->real`;
                   `fa:((A->complex)->complex)^2^2->complex`]
      CR_ARCH_TEST_FACTOR_COMPLEX) THEN
    ASM_REWRITE_TAC[];
    UNDISCH_TAC
     `(fa:((A->complex)->complex)^2^2->complex) IN cbd_arch_tensors k` THEN
    REWRITE_TAC[cbd_arch_tensors; IN_ELIM_THM; FUN_EQ_THM;
                LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`n:num`; `fj:num->(A->real)->complex^2^2->complex`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `v:A->real`; `n:num`;
      `fj:num->(A->real)->complex^2^2->complex`;
      `fa:((A->complex)->complex)^2^2->complex`;
      `x:((A->complex)->complex)^2^2`; `sl:complex^2^2->complex`]
     CBDANN3_SLICE_TENSORS) THEN
    ASM_SIMP_TAC[NOT_IN_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_THEN `pc:num->complex`
      (CONJUNCTS_THEN2 (K ALL_TAC) SUBST1_TAC)) THEN
    MP_TAC(ISPECL
     [`\q:num. (fj:num->(A->real)->complex^2^2->complex) q v`;
      `pc:num->complex`; `n:num`] CBDANN3_CLASS_VSUM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* PART 5. The wave operator in the variable at a complex place: values,     *)
(* pure tensors, linearity.                                                  *)
(* ========================================================================= *)

let ANN_ARCH_WAVE_VALUES = prove
 (`!(k:A ring) (v:A->real) c r
    (fa:((A->complex)->complex)^2^2->complex)
    (fb:((A->complex)->complex)^2^2->complex).
     number_field k /\ v IN infinite_places k /\
     ~(v IN real_infinite_places k) /\
     (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> fa x = fb x)
     ==> !x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
             ==> cbd_arch_wave k v c r fa x = cbd_arch_wave k v c r fb x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[cbd_arch_wave] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:complex^2^2` THEN
  BETA_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC CBDANN3_SPLICE_IN_GL THEN ASM_REWRITE_TAC[]);;

let ANN_ARCH_WAVE_TENSOR = prove
 (`!(k:A ring) (v:A->real) c r (ft:(A->real)->complex^2^2->complex) x.
     number_field k /\ real_infinite_places k = {} /\
     v IN infinite_places k /\
     (!w. w IN infinite_places k
          ==> smooth_compact_gl2c (ft w) /\ cbd_real_u2_bi_invariant (ft w)) /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> cbd_arch_wave k v c r (cbd_arch_pure_tensor k ft) x =
         cbd_arch_pure_tensor k
           (\w. if w = v
                then (\m. cbd_real_wave c (ft v)
                            ((lambda i j. Cx r * m$i$j):complex^2^2))
                else ft w) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((v:A->real) IN real_infinite_places k)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NOT_IN_EMPTY]; ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_compact_gl2c ((ft:(A->real)->complex^2^2->complex) v) /\
    cbd_real_u2_bi_invariant (ft v)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  X_CHOOSE_TAC `sl:complex^2^2->complex`
   (ISPECL [`k:A ring`; `v:A->real`;
            `cbd_arch_pure_tensor (k:A ring) ft`;
            `x:((A->complex)->complex)^2^2`] CBDANN3_SLICE_EXISTS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `c:real`; `r:real`;
    `cbd_arch_pure_tensor (k:A ring) ft`;
    `x:((A->complex)->complex)^2^2`; `sl:complex^2^2->complex`]
   CBDANN3_WAVE_UNFOLD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `ft:(A->real)->complex^2^2->complex`;
    `x:((A->complex)->complex)^2^2`; `sl:complex^2^2->complex`]
   CBDANN3_SLICE_TENSOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `pc:complex`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL [`c:real`; `(ft:(A->real)->complex^2^2->complex) v`;
                 `pc:complex`] CBDANN3_WAVE_CMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`;
    `(\w. if w = v
          then (\m. cbd_real_wave c
                      ((ft:(A->real)->complex^2^2->complex) v)
                      ((lambda i j. Cx r * m$i$j):complex^2^2))
          else ft w):(A->real)->complex^2^2->complex`;
    `x:((A->complex)->complex)^2^2`] CBDANN3_TENSOR_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[CBDANN3_SCALE_EVAL] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rand o concl)) THEN
  GEN_REWRITE_TAC LAND_CONV [COMPLEX_MUL_SYM] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `w:A->real` THEN
  REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let ANN_ARCH_WAVE_LINEAR = prove
 (`!(k:A ring) (v:A->real) c r c1 c2
    (fa:((A->complex)->complex)^2^2->complex)
    (fb:((A->complex)->complex)^2^2->complex) x.
     number_field k /\ real_infinite_places k = {} /\
     v IN infinite_places k /\
     fa IN cbd_arch_accepted k /\ fb IN cbd_arch_accepted k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> cbd_arch_wave k v c r (\y. c1 * fa y + c2 * fb y) x =
         c1 * cbd_arch_wave k v c r fa x + c2 * cbd_arch_wave k v c r fb x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_CHOOSE_TAC `sla:complex^2^2->complex`
   (ISPECL [`k:A ring`; `v:A->real`;
            `fa:((A->complex)->complex)^2^2->complex`;
            `x:((A->complex)->complex)^2^2`] CBDANN3_SLICE_EXISTS) THEN
  X_CHOOSE_TAC `slb:complex^2^2->complex`
   (ISPECL [`k:A ring`; `v:A->real`;
            `fb:((A->complex)->complex)^2^2->complex`;
            `x:((A->complex)->complex)^2^2`] CBDANN3_SLICE_EXISTS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `fa:((A->complex)->complex)^2^2->complex`;
    `x:((A->complex)->complex)^2^2`; `sla:complex^2^2->complex`]
   CBDANN3_SLICE_CLASS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `fb:((A->complex)->complex)^2^2->complex`;
    `x:((A->complex)->complex)^2^2`; `slb:complex^2^2->complex`]
   CBDANN3_SLICE_CLASS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `c:real`; `r:real`;
    `fa:((A->complex)->complex)^2^2->complex`;
    `x:((A->complex)->complex)^2^2`; `sla:complex^2^2->complex`]
   CBDANN3_WAVE_UNFOLD) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `c:real`; `r:real`;
    `fb:((A->complex)->complex)^2^2->complex`;
    `x:((A->complex)->complex)^2^2`; `slb:complex^2^2->complex`]
   CBDANN3_WAVE_UNFOLD) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `c:real`; `r:real`;
    `\y:((A->complex)->complex)^2^2.
        (c1:complex) * (fa:((A->complex)->complex)^2^2->complex) y +
        c2 * (fb:((A->complex)->complex)^2^2->complex) y`;
    `x:((A->complex)->complex)^2^2`;
    `\m:complex^2^2. (c1:complex) * (sla:complex^2^2->complex) m +
                     c2 * (slb:complex^2^2->complex) m`]
   CBDANN3_WAVE_UNFOLD) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `m:complex^2^2` THEN COND_CASES_TAC THEN
    REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MP_TAC(ISPECL [`c:real`; `sla:complex^2^2->complex`;
                 `slb:complex^2^2->complex`; `c1:complex`; `c2:complex`]
    CR_WAVE_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

(* ========================================================================= *)
(* PART 6. Finite sums in the archimedean algebra; the wave operator maps    *)
(* the accepted factors to accepted factors.                                 *)
(* ========================================================================= *)

let CBDANN3_ARCH_ALGEBRA_VSUM = prove
 (`!(k:A ring) chis
    (h:num->((A->complex)->complex)^2^2->complex) (n:num).
     (!q. q < n ==> h q IN cbd_arch_algebra k chis)
     ==> (\x. vsum {q | q < n} (\q. h q x)) IN cbd_arch_algebra k chis`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_arch_algebra; IN_ELIM_THM; FUN_EQ_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\f:((A->complex)->complex)^2^2->complex.
        ?chi. chi IN chis /\ is_arch_test_factor (k:A ring) f /\
              is_arch_factor_bi_finite k (arch_type_of_char chi) f`;
    `h:num->((A->complex)->complex)^2^2->complex`; `n:num`]
   FINITE_VSUMS_CLOSED) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_ASSUM ACCEPT_TAC);;

let CBDANN3_ARCH_BI_INVARIANT_VSUM = prove
 (`!(k:A ring) (h:num->((A->complex)->complex)^2^2->complex) (n:num).
     (!q. q < n ==> arch_bi_invariant k (h q))
     ==> arch_bi_invariant k (\x. vsum {q | q < n} (\q. h q x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[arch_bi_invariant] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `q:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* The wave operator on a finite sum of pure tensors acts on the factors at  *)
(* v (the family gj is the family fj with the factor at v changed).          *)
let CBDANN3_WAVE_TENSORS = prove
 (`!(k:A ring) (v:A->real) c r (n:num)
    (fj:num->(A->real)->complex^2^2->complex)
    (gj:num->(A->real)->complex^2^2->complex)
    (fa:((A->complex)->complex)^2^2->complex).
     number_field k /\ real_infinite_places k = {} /\
     v IN infinite_places k /\
     (!q w. q < n /\ w IN infinite_places k
            ==> smooth_compact_gl2c (fj q w) /\
                cbd_real_u2_bi_invariant (fj q w)) /\
     (!y. fa y = vsum {q | q < n} (\q. cbd_arch_pure_tensor k (fj q) y)) /\
     (!q w. gj q w =
            if w = v
            then (\m. cbd_real_wave c (fj q v)
                        ((lambda i j. Cx r * m$i$j):complex^2^2))
            else fj q w)
     ==> cbd_arch_wave k v c r fa =
         (\y. vsum {q | q < n} (\q. cbd_arch_pure_tensor k (gj q) y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `y:((A->complex)->complex)^2^2` THEN
  ASM_CASES_TAC
   `(y:((A->complex)->complex)^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))`
  THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[cbd_arch_wave; cbd_arch_pure_tensor;
                    GSYM COMPLEX_VEC_0; VSUM_0]] THEN
  X_CHOOSE_TAC `sl:complex^2^2->complex`
   (ISPECL [`k:A ring`; `v:A->real`;
            `fa:((A->complex)->complex)^2^2->complex`;
            `y:((A->complex)->complex)^2^2`] CBDANN3_SLICE_EXISTS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `c:real`; `r:real`;
    `fa:((A->complex)->complex)^2^2->complex`;
    `y:((A->complex)->complex)^2^2`; `sl:complex^2^2->complex`]
   CBDANN3_WAVE_UNFOLD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `n:num`;
    `fj:num->(A->real)->complex^2^2->complex`;
    `fa:((A->complex)->complex)^2^2->complex`;
    `y:((A->complex)->complex)^2^2`; `sl:complex^2^2->complex`]
   CBDANN3_SLICE_TENSORS) THEN
  ASM_SIMP_TAC[NOT_IN_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_THEN `pc:num->complex`
    (CONJUNCTS_THEN2 (LABEL_TAC "pc") SUBST1_TAC)) THEN
  MP_TAC(ISPECL
   [`c:real`; `\q:num. (fj:num->(A->real)->complex^2^2->complex) q v`;
    `pc:num->complex`; `n:num`] CBDANN3_WAVE_VSUM) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `q:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`;
    `(gj:num->(A->real)->complex^2^2->complex) q`;
    `y:((A->complex)->complex)^2^2`] CBDANN3_TENSOR_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[CBDANN3_SCALE_EVAL] THEN
  GEN_REWRITE_TAC LAND_CONV [COMPLEX_MUL_SYM] THEN AP_TERM_TAC THEN
  REMOVE_THEN "pc" (fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM th]) THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `w:A->real` THEN
  REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* One infinite place: the wave piece is the function ps = cbd_real_wave c   *)
(* (the function of fa on GL2(C)) read at r times the coordinates.           *)
let CBDANN3_WAVE_ONE_PLACE = prove
 (`!(k:A ring) (v:A->real) c r
    (fa:((A->complex)->complex)^2^2->complex).
     number_field k /\ real_infinite_places k = {} /\
     infinite_places k = {v} /\
     is_arch_test_factor k fa /\ arch_bi_invariant k fa
     ==> ?ps. smooth_compact_gl2c ps /\ cbd_real_u2_bi_invariant ps /\
              cbd_arch_wave k v c r fa =
              cbd_arch_pure_tensor k
                (\w m. ps((lambda i j. Cx r * m$i$j):complex^2^2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `sl = \m:complex^2^2.
           if ring_matrix_det complex_ring m = Cx(&0) then Cx(&0)
           else (fa:((A->complex)->complex)^2^2->complex)
                  (arch_inf_gl_incl_at (k:A ring) v m)` THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`;
                 `fa:((A->complex)->complex)^2^2->complex`]
    CR_ARCH_TEST_FACTOR_COMPLEX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `cbd_real_wave c (sl:complex^2^2->complex)` THEN
  MP_TAC(ISPECL [`c:real`; `sl:complex^2^2->complex`] CR_WAVE_CLASS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `y:((A->complex)->complex)^2^2` THEN
  REWRITE_TAC[cbd_arch_pure_tensor] THEN
  ASM_CASES_TAC
   `(y:((A->complex)->complex)^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))`
  THENL [ALL_TAC; ASM_REWRITE_TAC[cbd_arch_wave]] THEN
  ASM_REWRITE_TAC[CPRODUCT_SING] THEN
  REWRITE_TAC[CBDANN3_SCALE_EVAL] THEN
  MATCH_MP_TAC CBDANN3_WAVE_UNFOLD THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `m:complex^2^2` THEN EXPAND_TAC "sl" THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[CRW_WAVE_SPLICE]);;

let ANN_ARCH_WAVE_ACCEPTED = prove
 (`!(k:A ring) (v:A->real) c r
    (fa:((A->complex)->complex)^2^2->complex).
     number_field k /\ real_infinite_places k = {} /\
     v IN infinite_places k /\ &0 < r /\ fa IN cbd_arch_accepted k
     ==> cbd_arch_wave k v c r fa IN cbd_arch_accepted k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_arch_accepted; IN_ELIM_THM] THEN
  STRIP_TAC THENL
   [SUBGOAL_THEN `w:A->real = v` SUBST_ALL_TAC THENL
     [UNDISCH_TAC `(v:A->real) IN infinite_places k` THEN
      ASM_REWRITE_TAC[IN_SING] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `is_arch_test_factor (k:A ring) fa` ASSUME_TAC THENL
     [MATCH_MP_TAC CRS_ALGEBRA_TEST_FACTOR THEN EXISTS_TAC `v:A->real` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `c:real`; `r:real`;
                   `fa:((A->complex)->complex)^2^2->complex`]
      CBDANN3_WAVE_ONE_PLACE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `ps:complex^2^2->complex`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        SUBST1_TAC))) THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `(\w m. ps((lambda i j. Cx r * m$i$j):complex^2^2))
       :(A->real)->complex^2^2->complex`] LS_ARCH_TENSOR) THEN
    ASM_REWRITE_TAC[IN_SING] THEN ANTS_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC CBDANN3_SCALE_CLASS THEN
      ASM_REWRITE_TAC[];
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN
      EXISTS_TAC `v:A->real` THEN REFL_TAC];
    ALL_TAC] THEN
  UNDISCH_TAC
   `(fa:((A->complex)->complex)^2^2->complex) IN cbd_arch_tensors k` THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [cbd_arch_tensors] THEN
  REWRITE_TAC[IN_ELIM_THM; FUN_EQ_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`n:num`; `fj:num->(A->real)->complex^2^2->complex`] THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `gj = \(q:num) (w:A->real).
            if w = v
            then (\m. cbd_real_wave c
                        ((fj:num->(A->real)->complex^2^2->complex) q v)
                        ((lambda i j. Cx r * m$i$j):complex^2^2))
            else fj q w` THEN
  SUBGOAL_THEN
   `!(q:num) (w:A->real).
        (gj:num->(A->real)->complex^2^2->complex) q w =
        if w = v
        then (\m. cbd_real_wave c
                    ((fj:num->(A->real)->complex^2^2->complex) q v)
                    ((lambda i j. Cx r * m$i$j):complex^2^2))
        else fj q w`
  (LABEL_TAC "spec") THENL
   [EXPAND_TAC "gj" THEN REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `c:real`; `r:real`; `n:num`;
    `fj:num->(A->real)->complex^2^2->complex`;
    `gj:num->(A->real)->complex^2^2->complex`;
    `fa:((A->complex)->complex)^2^2->complex`] CBDANN3_WAVE_TENSORS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!(q:num) (w:A->real).
        q < n /\ w IN infinite_places k
        ==> smooth_compact_gl2c
              ((gj:num->(A->real)->complex^2^2->complex) q w) /\
            cbd_real_u2_bi_invariant (gj q w)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "spec" (fun th -> REWRITE_TAC[th]) THEN
    COND_CASES_TAC THENL
     [MATCH_MP_TAC CBDANN3_SCALE_CLASS THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`c:real`; `(fj:num->(A->real)->complex^2^2->complex) q v`]
       CR_WAVE_CLASS) THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "spec" (K ALL_TAC) THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `cbd_ktypes (k:A ring)`;
      `\q:num. cbd_arch_pure_tensor (k:A ring)
                 ((gj:num->(A->real)->complex^2^2->complex) q)`;
      `n:num`] CBDANN3_ARCH_ALGEBRA_VSUM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `(gj:num->(A->real)->complex^2^2->complex) q`]
     LS_ARCH_TENSOR) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`;
      `\q:num. cbd_arch_pure_tensor (k:A ring)
                 ((gj:num->(A->real)->complex^2^2->complex) q)`;
      `n:num`] CBDANN3_ARCH_BI_INVARIANT_VSUM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `(gj:num->(A->real)->complex^2^2->complex) q`]
     LS_ARCH_TENSOR) THEN
    ASM_SIMP_TAC[];
    DISJ2_TAC THEN REWRITE_TAC[cbd_arch_tensors; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC
     [`n:num`; `gj:num->(A->real)->complex^2^2->complex`] THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* PART 7. Horocycle integrals on GL2(C): for ph in the class and a, b in    *)
(* GL2(C) the integral over z in C of ph(a n(z) b), n(z) = [[1,z],[0,1]], is *)
(* (p1 q2)^-2 times the twisted split transform of ph at ((p1 q1)^2,         *)
(* (p2 q2)^2), where a = k1 T1, b = T2 k2 with k1, k2 in U(2) and T1, T2     *)
(* upper triangular with the positive diagonals (p1,p2), (q1,q2). The wave   *)
(* operator read at r times the argument acts on these integrals by the two  *)
(* left translations of b by diag(r e^(c/2), r e^(-c/2)) and its mirror.     *)
(* ========================================================================= *)

let CBDANN3_TRIANGULAR_PRODUCT = prove
 (`!(k1:complex^2^2) (k2:complex^2^2) (a1:complex) (b1:complex)
    (d1:complex) (a2:complex) (b2:complex) (d2:complex) (z:complex).
     ring_matrix_mul complex_ring
       (ring_matrix_mul complex_ring
          (ring_matrix_mul complex_ring k1 (ring_mat2 a1 b1 (Cx(&0)) d1))
          (ring_mat2 (Cx(&1)) z (Cx(&0)) (Cx(&1))))
       (ring_matrix_mul complex_ring (ring_mat2 a2 b2 (Cx(&0)) d2) k2) =
     ring_matrix_mul complex_ring
       (ring_matrix_mul complex_ring k1
          (ring_mat2 (a1 * a2) (a1 * d2 * z + (a1 * b2 + b1 * d2))
                     (Cx(&0)) (d1 * d2)))
       k2`,
  REWRITE_TAC[FORALL_RING_MAT2; COMPLEX_RING_MATRIX_MUL_MAT2;
              RING_MAT2_EQ] THEN
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC COMPLEX_RING);;

let CBDANN3_HOROCYCLE_TRIANGULAR = prove
 (`!(ph:complex^2^2->complex) (k1:complex^2^2) (k2:complex^2^2)
    (p1:real) (p2:real) (q1:real) (q2:real) (b1:complex) (b2:complex).
     smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph /\
     complex_row_isometry k1 /\ complex_row_isometry k2 /\
     &0 < p1 /\ &0 < p2 /\ &0 < q1 /\ &0 < q2
     ==> (\z:complex.
            ph(ring_matrix_mul complex_ring
                 (ring_matrix_mul complex_ring
                    (ring_matrix_mul complex_ring k1
                       (ring_mat2 (Cx p1) b1 (Cx(&0)) (Cx p2)))
                    (ring_mat2 (Cx(&1)) z (Cx(&0)) (Cx(&1))))
                 (ring_matrix_mul complex_ring
                    (ring_mat2 (Cx q1) b2 (Cx(&0)) (Cx q2)) k2)))
         absolutely_integrable_on (:complex) /\
         integral (:complex)
          (\z:complex.
            ph(ring_matrix_mul complex_ring
                 (ring_matrix_mul complex_ring
                    (ring_matrix_mul complex_ring k1
                       (ring_mat2 (Cx p1) b1 (Cx(&0)) (Cx p2)))
                    (ring_mat2 (Cx(&1)) z (Cx(&0)) (Cx(&1))))
                 (ring_matrix_mul complex_ring
                    (ring_mat2 (Cx q1) b2 (Cx(&0)) (Cx q2)) k2))) =
         Cx(inv((p1 * q2) pow 2)) *
         twisted_split_transform ph ((p1 * q1) pow 2) ((p2 * q2) pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < p1 * q1 /\ &0 < p2 * q2 /\ &0 < p1 * q2`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [cbd_real_u2_bi_invariant]) THEN
  SUBGOAL_THEN
   `(\z:complex.
        (ph:complex^2^2->complex)
        (ring_matrix_mul complex_ring
           (ring_matrix_mul complex_ring
              (ring_matrix_mul complex_ring k1
                 (ring_mat2 (Cx p1) b1 (Cx(&0)) (Cx p2)))
              (ring_mat2 (Cx(&1)) z (Cx(&0)) (Cx(&1))))
           (ring_matrix_mul complex_ring
              (ring_mat2 (Cx q1) b2 (Cx(&0)) (Cx q2)) k2))) =
    (\z. (\u. ph(ring_mat2 (Cx(p1 * q1)) u (Cx(&0)) (Cx(p2 * q2))))
         ((p1 * q2) % z + (Cx p1 * b2 + b1 * Cx q2)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:complex` THEN
    ASM_SIMP_TAC[CBDANN3_TRIANGULAR_PRODUCT] THEN AP_TERM_TAC THEN
    REWRITE_TAC[RING_MAT2_EQ; CX_MUL; COMPLEX_CMUL] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ph:complex^2^2->complex`; `p1 * q1:real`; `p2 * q2:real`]
    CR_CONV_TWISTED_SLICE_INTEGRABLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_AFFINITY_UNIV THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\u:complex. (ph:complex^2^2->complex)
                 (ring_mat2 (Cx(p1 * q1)) u (Cx(&0)) (Cx(p2 * q2)))`;
    `integral (:complex)
       (\u:complex. (ph:complex^2^2->complex)
                    (ring_mat2 (Cx(p1 * q1)) u (Cx(&0)) (Cx(p2 * q2))))`;
    `p1 * q2:real`; `Cx p1 * b2 + b1 * Cx q2`]
   HAS_INTEGRAL_AFFINITY_UNIV) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_NZ; GSYM HAS_INTEGRAL_INTEGRAL;
                 ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
  REWRITE_TAC[DIMINDEX_2; COMPLEX_CMUL] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`ph:complex^2^2->complex`; `(p1 * q1) pow 2`;
                 `(p2 * q2) pow 2`] CR_CONV_TWISTED_SPLIT_U2) THEN
  ASM_SIMP_TAC[REAL_POW_LT; POW_2_SQRT; REAL_LT_IMP_LE]);;

(* The two triangular forms of an invertible complex matrix (Iwasawa).       *)
let CBDANN3_IWASAWA_RIGHT = prove
 (`!x:complex^2^2.
     x IN group_carrier(general_linear_group complex_ring)
     ==> ?(k:complex^2^2) (q1:real) (q2:real) (b:complex).
            complex_row_isometry k /\ &0 < q1 /\ &0 < q2 /\
            x = ring_matrix_mul complex_ring
                  (ring_mat2 (Cx q1) b (Cx(&0)) (Cx q2)) k`,
  GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP CR_IWASAWA_DECOMPOSITION) THEN
  REWRITE_TAC[cbd_real_iwasawa_chart] THEN
  MESON_TAC[REAL_EXP_POS_LT]);;

let CBDANN3_IWASAWA_LEFT = prove
 (`!x:complex^2^2.
     x IN group_carrier(general_linear_group complex_ring)
     ==> ?(k:complex^2^2) (p1:real) (p2:real) (b:complex).
            complex_row_isometry k /\ &0 < p1 /\ &0 < p2 /\
            x = ring_matrix_mul complex_ring k
                  (ring_mat2 (Cx p1) b (Cx(&0)) (Cx p2))`,
  X_GEN_TAC `x:complex^2^2` THEN DISCH_TAC THEN
  MP_TAC(SPEC `ring_matrix_inv complex_ring (x:complex^2^2)`
    CBDANN3_IWASAWA_RIGHT) THEN
  ASM_SIMP_TAC[CR_GL2C_INV_IN] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:complex^2^2` (X_CHOOSE_THEN `q1:real`
   (X_CHOOSE_THEN `q2:real` (X_CHOOSE_THEN `b0:complex`
     STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_matrix_inv complex_ring (k:complex^2^2)`; `inv q1:real`;
    `inv q2:real`; `inv(Cx q1 * Cx q2) * --(b0:complex)`] THEN
  ASM_SIMP_TAC[COMPLEX_ROW_ISOMETRY_INV; REAL_LT_INV_EQ] THEN
  SUBGOAL_THEN
   `ring_mat2 (Cx q1) b0 (Cx(&0)) (Cx q2) IN
    group_carrier(general_linear_group complex_ring) /\
    ~(Cx q1 = Cx(&0)) /\ ~(Cx q2 = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2; COMPLEX_MUL_RZERO;
                COMPLEX_SUB_RZERO; COMPLEX_ENTIRE; CX_INJ] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`general_linear_group complex_ring:(complex^2^2)group`;
                 `x:complex^2^2`] GROUP_INV_INV) THEN
  ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[CR_GL2C_INV_MUL;
               COMPLEX_ROW_ISOMETRY_IN_GENERAL_LINEAR_GROUP] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[COMPLEX_RING_MATRIX_INV_MAT2; RING_MAT2_EQ; CX_INV;
              COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO; COMPLEX_NEG_0] THEN
  MAP_EVERY UNDISCH_TAC [`~(Cx q1 = Cx(&0))`; `~(Cx q2 = Cx(&0))`] THEN
  CONV_TAC COMPLEX_FIELD);;

let CBDANN3_DIAG_TRIANGULAR = prove
 (`!(d1:real) (d2:real) (q1:real) (q2:real) (b2:complex) (k2:complex^2^2).
     ring_matrix_mul complex_ring
       (ring_mat2 (Cx d1) (Cx(&0)) (Cx(&0)) (Cx d2))
       (ring_matrix_mul complex_ring
          (ring_mat2 (Cx q1) b2 (Cx(&0)) (Cx q2)) k2) =
     ring_matrix_mul complex_ring
       (ring_mat2 (Cx(d1 * q1)) (Cx d1 * b2) (Cx(&0)) (Cx(d2 * q2))) k2`,
  REWRITE_TAC[FORALL_RING_MAT2; COMPLEX_RING_MATRIX_MUL_MAT2; RING_MAT2_EQ;
              CX_MUL] THEN
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC COMPLEX_RING);;

(* The wave operator, read at r times the argument, on horocycle integrals.  *)
let CBDANN3_HOROCYCLE_WAVE = prove
 (`!(ph:complex^2^2->complex) (c:real) (r:real)
    (a:complex^2^2) (b:complex^2^2).
     smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph /\ &0 < r /\
     a IN group_carrier(general_linear_group complex_ring) /\
     b IN group_carrier(general_linear_group complex_ring)
     ==> (\z:complex.
            cbd_real_wave c ph
              ((lambda i j.
                  Cx r *
                  (ring_matrix_mul complex_ring
                     (ring_matrix_mul complex_ring a
                        (ring_mat2 (Cx(&1)) z (Cx(&0)) (Cx(&1)))) b)$i$j)
               :complex^2^2))
         absolutely_integrable_on (:complex) /\
         (\z:complex.
            ph(ring_matrix_mul complex_ring
                 (ring_matrix_mul complex_ring a
                    (ring_mat2 (Cx(&1)) z (Cx(&0)) (Cx(&1))))
                 (ring_matrix_mul complex_ring
                    (ring_mat2 (Cx(r * exp(c / &2))) (Cx(&0)) (Cx(&0))
                               (Cx(r * exp(--c / &2)))) b)))
         absolutely_integrable_on (:complex) /\
         (\z:complex.
            ph(ring_matrix_mul complex_ring
                 (ring_matrix_mul complex_ring a
                    (ring_mat2 (Cx(&1)) z (Cx(&0)) (Cx(&1))))
                 (ring_matrix_mul complex_ring
                    (ring_mat2 (Cx(r * exp(--c / &2))) (Cx(&0)) (Cx(&0))
                               (Cx(r * exp(c / &2)))) b)))
         absolutely_integrable_on (:complex) /\
         integral (:complex)
          (\z:complex.
            cbd_real_wave c ph
              ((lambda i j.
                  Cx r *
                  (ring_matrix_mul complex_ring
                     (ring_matrix_mul complex_ring a
                        (ring_mat2 (Cx(&1)) z (Cx(&0)) (Cx(&1)))) b)$i$j)
               :complex^2^2)) =
         Cx(exp(--c)) *
         integral (:complex)
          (\z:complex.
            ph(ring_matrix_mul complex_ring
                 (ring_matrix_mul complex_ring a
                    (ring_mat2 (Cx(&1)) z (Cx(&0)) (Cx(&1))))
                 (ring_matrix_mul complex_ring
                    (ring_mat2 (Cx(r * exp(c / &2))) (Cx(&0)) (Cx(&0))
                               (Cx(r * exp(--c / &2)))) b))) +
         Cx(exp c) *
         integral (:complex)
          (\z:complex.
            ph(ring_matrix_mul complex_ring
                 (ring_matrix_mul complex_ring a
                    (ring_mat2 (Cx(&1)) z (Cx(&0)) (Cx(&1))))
                 (ring_matrix_mul complex_ring
                    (ring_mat2 (Cx(r * exp(--c / &2))) (Cx(&0)) (Cx(&0))
                               (Cx(r * exp(c / &2)))) b)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `a:complex^2^2` CBDANN3_IWASAWA_LEFT) THEN
  MP_TAC(SPEC `b:complex^2^2` CBDANN3_IWASAWA_RIGHT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k2:complex^2^2` (X_CHOOSE_THEN `q1:real`
   (X_CHOOSE_THEN `q2:real` (X_CHOOSE_THEN `b2:complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `k1:complex^2^2` (X_CHOOSE_THEN `p1:real`
   (X_CHOOSE_THEN `p2:real` (X_CHOOSE_THEN `b1:complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))))))) THEN
  REWRITE_TAC[CBDANN3_DIAG_TRIANGULAR] THEN
  MP_TAC(SPECL [`c:real`; `ph:complex^2^2->complex`] CR_WAVE_CLASS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:real`; `cbd_real_wave c (ph:complex^2^2->complex)`]
    CBDANN3_SCALE_CLASS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`\m:complex^2^2. cbd_real_wave c (ph:complex^2^2->complex)
                       ((lambda i j. Cx r * m$i$j):complex^2^2)`;
    `k1:complex^2^2`; `k2:complex^2^2`; `p1:real`; `p2:real`; `q1:real`;
    `q2:real`; `b1:complex`; `b2:complex`] CBDANN3_HOROCYCLE_TRIANGULAR)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  MP_TAC(ISPECL
   [`ph:complex^2^2->complex`; `k1:complex^2^2`; `k2:complex^2^2`;
    `p1:real`; `p2:real`; `(r * exp(c / &2)) * q1`;
    `(r * exp(--c / &2)) * q2`; `b1:complex`;
    `Cx(r * exp(c / &2)) * b2`] CBDANN3_HOROCYCLE_TRIANGULAR) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL; REAL_EXP_POS_LT]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  MP_TAC(ISPECL
   [`ph:complex^2^2->complex`; `k1:complex^2^2`; `k2:complex^2^2`;
    `p1:real`; `p2:real`; `(r * exp(--c / &2)) * q1`;
    `(r * exp(c / &2)) * q2`; `b1:complex`;
    `Cx(r * exp(--c / &2)) * b2`] CBDANN3_HOROCYCLE_TRIANGULAR) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL; REAL_EXP_POS_LT]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[CBDANN3_SCALE_MAP] THEN
  MP_TAC(ISPECL [`r:real`; `cbd_real_wave c (ph:complex^2^2->complex)`;
                 `(p1 * q1:real) pow 2`; `(p2 * q2:real) pow 2`]
    CRW_SCALE_TWISTED_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT; REAL_LT_MUL]; DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`(r:real) pow 2 * (p1 * q1) pow 2`;
    `(r:real) pow 2 * (p2 * q2) pow 2`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT; REAL_LT_MUL]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `exp(c / &2) pow 2 = exp c /\ exp(--c / &2) pow 2 = exp(--c)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_N] THEN CONJ_TAC THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(p1 * ((r * exp(c / &2)) * q1)) pow 2 =
    (r pow 2 * (p1 * q1) pow 2) * exp c /\
    (p2 * ((r * exp(--c / &2)) * q2)) pow 2 =
    (r pow 2 * (p2 * q2) pow 2) * exp(--c) /\
    (p1 * ((r * exp(--c / &2)) * q1)) pow 2 =
    (r pow 2 * (p1 * q1) pow 2) * exp(--c) /\
    (p2 * ((r * exp(c / &2)) * q2)) pow 2 =
    (r pow 2 * (p2 * q2) pow 2) * exp c /\
    exp(--c) * inv((p1 * ((r * exp(--c / &2)) * q2)) pow 2) =
    inv((p1 * q2) pow 2) * inv(r pow 2) /\
    exp c * inv((p1 * ((r * exp(c / &2)) * q2)) pow 2) =
    inv((p1 * q2) pow 2) * inv(r pow 2)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_RING
     `(p * ((r * x) * q)) pow 2 = (r pow 2 * (p * q) pow 2) * x pow 2`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC(REAL_FIELD
     `~(x = &0) ==> x * inv((b * a) * x) = inv a * inv b`) THEN
    REWRITE_TAC[REAL_EXP_NZ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM CX_MUL; COMPLEX_ADD_LDISTRIB]);;
(* ========================================================================= *)
(* PART 8. The kernel form over the infinite adeles. The complex line at the *)
(* place v: z |-> (z at e_v, cnj z at its conjugate, 0 elsewhere).           *)
(* ========================================================================= *)

let CBDANN3_IO_FACTS = prove
 (`!(k:A ring) (v:A->real).
     v IN infinite_places k /\ ~(v IN real_infinite_places k)
     ==> (!z. RESTRICTION (complex_embeddings k)
                (\em. if em = infinite_place_embedding k v then z
                      else if em = RESTRICTION (ring_carrier k)
                                     (cnj o infinite_place_embedding k v)
                      then cnj z else Cx(&0)) IN
              ring_carrier(infinite_adele_ring k)) /\
         (!z. RESTRICTION (complex_embeddings k)
                (\em. if em = infinite_place_embedding k v then z
                      else if em = RESTRICTION (ring_carrier k)
                                     (cnj o infinite_place_embedding k v)
                      then cnj z else Cx(&0))
              (infinite_place_embedding k v) = z) /\
         (!z s. s IN complex_embeddings k /\
                ~(s = infinite_place_embedding k v) /\
                ~(s = RESTRICTION (ring_carrier k)
                        (cnj o infinite_place_embedding k v))
                ==> RESTRICTION (complex_embeddings k)
                      (\em. if em = infinite_place_embedding k v then z
                            else if em = RESTRICTION (ring_carrier k)
                                     (cnj o infinite_place_embedding k v)
                            then cnj z else Cx(&0)) s = Cx(&0)) /\
         group_homomorphism
           (ring_additive_group complex_ring,
            ring_additive_group(infinite_adele_ring k))
           (\z. RESTRICTION (complex_embeddings k)
                  (\em. if em = infinite_place_embedding k v then z
                        else if em = RESTRICTION (ring_carrier k)
                                       (cnj o infinite_place_embedding k v)
                        then cnj z else Cx(&0))) /\
         continuous_map (euclidean,infinite_adele_topology k)
           (\z. RESTRICTION (complex_embeddings k)
                  (\em. if em = infinite_place_embedding k v then z
                        else if em = RESTRICTION (ring_carrier k)
                                       (cnj o infinite_place_embedding k v)
                        then cnj z else Cx(&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] CBDANN3_PLACE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[RESTRICTION_IN_INFINITE_ADELES] THEN
    X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_CASES_TAC `s:A->complex = infinite_place_embedding k v` THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
    REWRITE_TAC[CNJ_CNJ; CNJ_CX];
    DISCH_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[RESTRICTION];
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION];
    REWRITE_TAC[GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP;
                COMPLEX_RING_CLAUSES; SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONJUNCT2 INFINITE_ADELE_RING; RESTRICTION_EXTENSION] THEN
    MAP_EVERY X_GEN_TAC [`x:complex`; `y:complex`; `s:A->complex`] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    ASM_CASES_TAC `s:A->complex = infinite_place_embedding k v` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC
     `s:A->complex = RESTRICTION (ring_carrier k)
                       (cnj o infinite_place_embedding k v)` THEN
    ASM_REWRITE_TAC[CNJ_ADD; COMPLEX_ADD_LID];
    REWRITE_TAC[CONTINUOUS_MAP_INTO_INFINITE_ADELES] THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    ASM_CASES_TAC `s:A->complex = infinite_place_embedding k v` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_ID] THEN
    ASM_CASES_TAC
     `s:A->complex = RESTRICTION (ring_carrier k)
                       (cnj o infinite_place_embedding k v)` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV] THEN
    REWRITE_TAC[CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN; ETA_AX;
                CONTINUOUS_ON_CNJ]]);;

(* n(z + u) = n(u) n(z) between two complex matrices.                        *)
let CBDANN3_UNIPOTENT_SPLIT = prove
 (`!(a:complex^2^2) (u:complex) (z:complex) (b:complex^2^2).
     ring_matrix_mul complex_ring
       (ring_matrix_mul complex_ring a
          (ring_mat2 (Cx(&1)) (z + u) (Cx(&0)) (Cx(&1)))) b =
     ring_matrix_mul complex_ring
       (ring_matrix_mul complex_ring
          (ring_matrix_mul complex_ring a
             (ring_mat2 (Cx(&1)) u (Cx(&0)) (Cx(&1))))
          (ring_mat2 (Cx(&1)) z (Cx(&0)) (Cx(&1)))) b`,
  REWRITE_TAC[FORALL_RING_MAT2; COMPLEX_RING_MATRIX_MUL_MAT2;
              RING_MAT2_EQ] THEN
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC COMPLEX_RING);;

(* The value of fa at a point y that agrees with x away from the place v is  *)
(* the slice of fa at x, taken at the component of y at v.                   *)
let CBDANN3_SLICE_AT = prove
 (`!(k:A ring) (v:A->real) (fa:((A->complex)->complex)^2^2->complex)
    (x:((A->complex)->complex)^2^2) (y:((A->complex)->complex)^2^2)
    (sl:complex^2^2->complex).
     v IN infinite_places k /\ ~(v IN real_infinite_places k) /\
     y IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     (!s. s IN complex_embeddings k /\
          ~(s = infinite_place_embedding k v) /\
          ~(s = RESTRICTION (ring_carrier k)
                  (cnj o infinite_place_embedding k v))
          ==> ring_matrix_map (\z. z s) y = ring_matrix_map (\z. z s) x) /\
     (!m:complex^2^2.
            sl m =
            if ring_matrix_det complex_ring m = Cx(&0) then Cx(&0)
            else fa((lambda i j.
                       RESTRICTION (complex_embeddings k)
                         (\em. if em = infinite_place_embedding k v
                               then m$i$j
                               else if em = RESTRICTION (ring_carrier k)
                                              (cnj o
                                               infinite_place_embedding k v)
                               then cnj(m$i$j)
                               else (x$i$j) em))
                    :((A->complex)->complex)^2^2))
     ==> fa y =
         sl(ring_matrix_map (\z. z(infinite_place_embedding k v)) y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] CBDANN3_PLACE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o
    GEN_REWRITE_RULE I [IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPEC `infinite_place_embedding (k:A ring) v`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `x:((A->complex)->complex)^2^2`;
    `y:((A->complex)->complex)^2^2`;
    `ring_matrix_map
       (\z:(A->complex)->complex. z(infinite_place_embedding k v)) y
     :complex^2^2`] CBDANN3_SPLICE_AGREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CBDANN3_SPLICE_SELF THEN
  ASM_REWRITE_TAC[]);;

(* The same for cbd_arch_wave: the wave operator applied to the slice.       *)
let CBDANN3_WAVE_AT = prove
 (`!(k:A ring) (v:A->real) (c:real) (r:real)
    (fa:((A->complex)->complex)^2^2->complex)
    (x:((A->complex)->complex)^2^2) (y:((A->complex)->complex)^2^2)
    (sl:complex^2^2->complex).
     y IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     (!s. s IN complex_embeddings k /\
          ~(s = infinite_place_embedding k v) /\
          ~(s = RESTRICTION (ring_carrier k)
                  (cnj o infinite_place_embedding k v))
          ==> ring_matrix_map (\z. z s) y = ring_matrix_map (\z. z s) x) /\
     (!m:complex^2^2.
            sl m =
            if ring_matrix_det complex_ring m = Cx(&0) then Cx(&0)
            else fa((lambda i j.
                       RESTRICTION (complex_embeddings k)
                         (\em. if em = infinite_place_embedding k v
                               then m$i$j
                               else if em = RESTRICTION (ring_carrier k)
                                              (cnj o
                                               infinite_place_embedding k v)
                               then cnj(m$i$j)
                               else (x$i$j) em))
                    :((A->complex)->complex)^2^2))
     ==> cbd_arch_wave k v c r fa y =
         cbd_real_wave c sl
           ((lambda i j.
               Cx r *
               (ring_matrix_map (\z. z(infinite_place_embedding k v)) y
                :complex^2^2)$i$j):complex^2^2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `c:real`; `r:real`;
    `fa:((A->complex)->complex)^2^2->complex`;
    `y:((A->complex)->complex)^2^2`; `sl:complex^2^2->complex`]
   CBDANN3_WAVE_UNFOLD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:complex^2^2` THEN
    MP_TAC(ISPECL
     [`k:A ring`; `v:A->real`; `x:((A->complex)->complex)^2^2`;
      `y:((A->complex)->complex)^2^2`; `m:complex^2^2`]
     CBDANN3_SPLICE_AGREE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM INFINITE_ADELE_MATRIX_LAMBDA_EVAL;
                CBDANN3_SCALE_EVAL]]);;

(* The point xa^-1 n(io z + t) yb of the horocycle through xa^-1 n(t) ya,    *)
(* for yb that agrees with ya away from v: it agrees with xa^-1 n(t) ya away *)
(* from v, and its component at v is (xa_v^-1 n(t_v)) n(z) yb_v.             *)
let CBDANN3_HOROCYCLE_POINT = prove
 (`!(k:A ring) (v:A->real)
    (xa:((A->complex)->complex)^2^2) (ya:((A->complex)->complex)^2^2)
    (yb:((A->complex)->complex)^2^2) (t:(A->complex)->complex) (z:complex).
     v IN infinite_places k /\ ~(v IN real_infinite_places k) /\
     xa IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     ya IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     yb IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     t IN ring_carrier(infinite_adele_ring k) /\
     (!s. s IN complex_embeddings k /\
          ~(s = infinite_place_embedding k v) /\
          ~(s = RESTRICTION (ring_carrier k)
                  (cnj o infinite_place_embedding k v))
          ==> ring_matrix_map (\w. w s) yb = ring_matrix_map (\w. w s) ya)
     ==> ring_matrix_mul (infinite_adele_ring k)
           (ring_matrix_mul (infinite_adele_ring k)
              (ring_matrix_inv (infinite_adele_ring k) xa)
              (ring_mat2 (ring_1(infinite_adele_ring k))
                 (ring_add (infinite_adele_ring k)
                    (RESTRICTION (complex_embeddings k)
                       (\em. if em = infinite_place_embedding k v then z
                             else if em = RESTRICTION (ring_carrier k)
                                      (cnj o infinite_place_embedding k v)
                             then cnj z else Cx(&0))) t)
                 (ring_0(infinite_adele_ring k))
                 (ring_1(infinite_adele_ring k))))
           yb IN
         group_carrier(general_linear_group(infinite_adele_ring k)) /\
         (!s. s IN complex_embeddings k /\
              ~(s = infinite_place_embedding k v) /\
              ~(s = RESTRICTION (ring_carrier k)
                      (cnj o infinite_place_embedding k v))
              ==> ring_matrix_map (\w. w s)
                    (ring_matrix_mul (infinite_adele_ring k)
                       (ring_matrix_mul (infinite_adele_ring k)
                          (ring_matrix_inv (infinite_adele_ring k) xa)
                          (ring_mat2 (ring_1(infinite_adele_ring k))
                             (ring_add (infinite_adele_ring k)
                                (RESTRICTION (complex_embeddings k)
                                   (\em. if em = infinite_place_embedding k v
                                         then z
                                         else if em =
                                                 RESTRICTION (ring_carrier k)
                                                  (cnj o
                                                   infinite_place_embedding
                                                     k v)
                                         then cnj z else Cx(&0))) t)
                             (ring_0(infinite_adele_ring k))
                             (ring_1(infinite_adele_ring k))))
                       yb) =
                  ring_matrix_map (\w. w s)
                    (ring_matrix_mul (infinite_adele_ring k)
                       (ring_matrix_mul (infinite_adele_ring k)
                          (ring_matrix_inv (infinite_adele_ring k) xa)
                          (ring_mat2 (ring_1(infinite_adele_ring k)) t
                             (ring_0(infinite_adele_ring k))
                             (ring_1(infinite_adele_ring k))))
                       ya)) /\
         ring_matrix_map (\w. w(infinite_place_embedding k v))
           (ring_matrix_mul (infinite_adele_ring k)
              (ring_matrix_mul (infinite_adele_ring k)
                 (ring_matrix_inv (infinite_adele_ring k) xa)
                 (ring_mat2 (ring_1(infinite_adele_ring k))
                    (ring_add (infinite_adele_ring k)
                       (RESTRICTION (complex_embeddings k)
                          (\em. if em = infinite_place_embedding k v then z
                                else if em = RESTRICTION (ring_carrier k)
                                         (cnj o infinite_place_embedding k v)
                                then cnj z else Cx(&0))) t)
                    (ring_0(infinite_adele_ring k))
                    (ring_1(infinite_adele_ring k))))
              yb) =
         ring_matrix_mul complex_ring
           (ring_matrix_mul complex_ring
              (ring_matrix_mul complex_ring
                 (ring_matrix_inv complex_ring
                    (ring_matrix_map (\w. w(infinite_place_embedding k v))
                                     xa))
                 (ring_mat2 (Cx(&1)) (t(infinite_place_embedding k v))
                            (Cx(&0)) (Cx(&1))))
              (ring_mat2 (Cx(&1)) z (Cx(&0)) (Cx(&1))))
           (ring_matrix_map (\w. w(infinite_place_embedding k v)) yb)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] CBDANN3_PLACE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] CBDANN3_IO_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(SPEC `z:complex` (CONJUNCT1 th)) THEN
    ASSUME_TAC(SPEC `z:complex` (CONJUNCT1(CONJUNCT2 th))) THEN
    ASSUME_TAC(SPEC `z:complex` (CONJUNCT1(CONJUNCT2(CONJUNCT2 th))))) THEN
  ABBREV_TAC
   `u = RESTRICTION (complex_embeddings (k:A ring))
          (\em. if em = infinite_place_embedding k v then z
                else if em = RESTRICTION (ring_carrier k)
                               (cnj o infinite_place_embedding k v)
                then cnj z else Cx(&0))` THEN
  SUBGOAL_THEN
   `ring_add (infinite_adele_ring (k:A ring)) u t IN
    ring_carrier(infinite_adele_ring k) /\
    (!s. s IN complex_embeddings k
         ==> ring_add (infinite_adele_ring k) u t s = u s + t s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_ADD] THEN
    SIMP_TAC[CONJUNCT2 INFINITE_ADELE_RING; RESTRICTION];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`infinite_adele_ring (k:A ring)`; `complex_ring`;
      `\w:(A->complex)->complex. w (infinite_place_embedding (k:A ring) v)`;
      `xa:((A->complex)->complex)^2^2`; `yb:((A->complex)->complex)^2^2`;
      `ring_add (infinite_adele_ring (k:A ring)) u t`]
     GL2_HOROCYCLE_RING_MATRIX_MAP) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_EVAL] THEN SIMP_TAC[];
    X_GEN_TAC `s:A->complex` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`infinite_adele_ring (k:A ring)`; `complex_ring`;
      `\w:(A->complex)->complex. w (s:A->complex)`;
      `xa:((A->complex)->complex)^2^2`; `yb:((A->complex)->complex)^2^2`;
      `ring_add (infinite_adele_ring (k:A ring)) u t`]
     GL2_HOROCYCLE_RING_MATRIX_MAP) THEN
    MP_TAC(ISPECL
     [`infinite_adele_ring (k:A ring)`; `complex_ring`;
      `\w:(A->complex)->complex. w (s:A->complex)`;
      `xa:((A->complex)->complex)^2^2`; `ya:((A->complex)->complex)^2^2`;
      `t:(A->complex)->complex`]
     GL2_HOROCYCLE_RING_MATRIX_MAP) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_EVAL;
                 COMPLEX_RING_CLAUSES; COMPLEX_ADD_LID] THEN
    SIMP_TAC[];
    MP_TAC(ISPECL
     [`infinite_adele_ring (k:A ring)`; `complex_ring`;
      `\w:(A->complex)->complex. w (infinite_place_embedding (k:A ring) v)`;
      `xa:((A->complex)->complex)^2^2`; `yb:((A->complex)->complex)^2^2`;
      `ring_add (infinite_adele_ring (k:A ring)) u t`]
     GL2_HOROCYCLE_RING_MATRIX_MAP) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_EVAL;
                 COMPLEX_RING_CLAUSES] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    MATCH_ACCEPT_TAC CBDANN3_UNIPOTENT_SPLIT]);;

(* The inclusion of an invertible complex matrix at the place v.             *)
let CBDANN3_ARCH_INCL_FACTS = prove
 (`!(k:A ring) (v:A->real) (d:complex^2^2).
     v IN infinite_places k /\ ~(v IN real_infinite_places k) /\
     ~(ring_matrix_det complex_ring d = Cx(&0))
     ==> arch_inf_gl_incl_at k v d IN
         group_carrier(general_linear_group(infinite_adele_ring k)) /\
         ring_matrix_map (\w. w(infinite_place_embedding k v))
           (arch_inf_gl_incl_at k v d) = d /\
         (!s. s IN complex_embeddings k /\
              ~(s = infinite_place_embedding k v) /\
              ~(s = RESTRICTION (ring_carrier k)
                      (cnj o infinite_place_embedding k v))
              ==> ring_matrix_map (\w. w s) (arch_inf_gl_incl_at k v d) =
                  ring_matrix_1 complex_ring)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] CBDANN3_PLACE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ring_matrix; arch_inf_gl_incl_at; arch_gl_incl_at] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[LAMBDA_BETA; FST] THEN
    REWRITE_TAC[RESTRICTION_IN_INFINITE_ADELES] THEN
    X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_CASES_TAC `s:A->complex = infinite_place_embedding k v` THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC
     `s:A->complex = RESTRICTION (ring_carrier k)
                       (cnj o infinite_place_embedding k v)` THEN
    ASM_REWRITE_TAC[CNJ_CNJ] THEN COND_CASES_TAC THEN
    REWRITE_TAC[CNJ_CX];
    X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ARCH_INF_GL_INCL_AT_COMPONENT] THEN
    ASM_CASES_TAC `s:A->complex = infinite_place_embedding k v` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC
     `s:A->complex = RESTRICTION (ring_carrier k)
                       (cnj o infinite_place_embedding k v)` THEN
    ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN
       `((lambda i j. cnj((d:complex^2^2)$i$j)):complex^2^2) =
        ring_matrix_map cnj d`
      SUBST1_TAC THENL
       [REWRITE_TAC[ring_matrix_map];
        ASM_REWRITE_TAC[CBDANN3_DET_CNJ; CNJ_EQ_0]];
      REWRITE_TAC[RING_MATRIX_DET_1; COMPLEX_RING_CLAUSES; CX_INJ;
                  REAL_OF_NUM_EQ; ARITH_EQ]];
    ASM_SIMP_TAC[ARCH_INF_GL_INCL_AT_COMPONENT];
    X_GEN_TAC `s:A->complex` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ARCH_INF_GL_INCL_AT_COMPONENT]]);;

(* Lebesgue measure on the complex numbers as a Haar measure of the additive *)
(* group of complex_ring (the argument of HAAR_MEASURE_COMPLEX_EXISTS of     *)
(* FLT/adelichaar.ml), invariant on both sides.                              *)
let CBDANN3_CX_HAAR = prove
 (`haar_measure (ring_additive_group complex_ring) euclidean
     (lebesgue_measure:(real^2)measure_space) /\
   right_invariant_measure (ring_additive_group complex_ring)
     (lebesgue_measure:(real^2)measure_space)`,
  SUBGOAL_THEN
   `ring_additive_group complex_ring =
    group((:real^2),vec 0,(\x:real^2. --x),(\x y:real^2. x + y))`
  ASSUME_TAC THENL
   [MP_TAC(fst(EQ_IMP_RULE(ISPEC
       `((:real^2),(vec 0:real^2),(\x:real^2. --x),(\x y:real^2. x + y))`
       (CONJUNCT2 group_tybij)))) THEN
    REWRITE_TAC[IN_UNIV] THEN
    ANTS_TAC THENL [VECTOR_ARITH_TAC; DISCH_TAC] THEN
    ASM_REWRITE_TAC[GROUPS_EQ; RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES;
                    group_carrier; group_id; group_inv; group_mul] THEN
    REWRITE_TAC[FUN_EQ_THM; COMPLEX_VEC_0];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[LEBESGUE_MEASURE_HAAR]; ALL_TAC] THEN
  REWRITE_TAC[haar_measure; left_invariant_measure; right_invariant_measure;
              RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `a:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\x:complex. x + a) = (+) a` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* The slice lemma along the complex line at v: one bump function b on the   *)
(* complex numbers for all continuous functions f on the infinite adeles     *)
(* that vanish off a compact set.                                            *)
let CBDANN3_COMPLEX_LINE_SLICE = prove
 (`!(k:A ring) (v:A->real) (m1:((A->complex)->complex)measure_space).
     number_field k /\
     v IN infinite_places k /\ ~(v IN real_infinite_places k) /\
     haar_measure (ring_additive_group(infinite_adele_ring k))
       (infinite_adele_topology k) m1
     ==> ?b:complex->real.
           !f:((A->complex)->complex)->complex.
             continuous_map (infinite_adele_topology k,euclidean) f /\
             (?kf. compact_in (infinite_adele_topology k) kf /\
                   !y. y IN ring_carrier(infinite_adele_ring k) /\
                       ~(y IN kf)
                       ==> f y = Cx(&0))
             ==> measure_integrable m1 f /\
                 measure_integrable m1
                  (\y. Cx(b(y(infinite_place_embedding k v))) *
                       measure_integral lebesgue_measure
                        (\h. f(ring_add (infinite_adele_ring k)
                                (RESTRICTION (complex_embeddings k)
                                  (\em. if em = infinite_place_embedding k v
                                        then h
                                        else if em =
                                                RESTRICTION (ring_carrier k)
                                                 (cnj o
                                                  infinite_place_embedding
                                                    k v)
                                        then cnj h else Cx(&0)))
                                y))) /\
                 measure_integral m1
                  (\y. Cx(b(y(infinite_place_embedding k v))) *
                       measure_integral lebesgue_measure
                        (\h. f(ring_add (infinite_adele_ring k)
                                (RESTRICTION (complex_embeddings k)
                                  (\em. if em = infinite_place_embedding k v
                                        then h
                                        else if em =
                                                RESTRICTION (ring_carrier k)
                                                 (cnj o
                                                  infinite_place_embedding
                                                    k v)
                                        then cnj h else Cx(&0)))
                                y))) =
                 measure_integral m1 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] CBDANN3_PLACE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] CBDANN3_IO_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ring_additive_group complex_ring`; `euclidean:complex topology`;
    `lebesgue_measure:(real^2)measure_space`] HAAR_MEASURE_BUMP_EXISTS) THEN
  REWRITE_TAC[CBDANN3_CX_HAAR] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:complex->real` THEN
  STRIP_TAC THEN
  X_GEN_TAC `f:((A->complex)->complex)->complex` THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RADON_MEASURE_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT THEN
    MAP_EVERY EXISTS_TAC
     [`infinite_adele_topology (k:A ring)`;
      `kf:((A->complex)->complex)->bool`] THEN
    ASM_REWRITE_TAC[TOPSPACE_INFINITE_ADELE_TOPOLOGY] THEN
    FIRST_ASSUM(ACCEPT_TAC o el 3 o CONJUNCTS o
      GEN_REWRITE_RULE I [haar_measure]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_additive_group(infinite_adele_ring (k:A ring))`;
    `infinite_adele_topology (k:A ring)`;
    `m1:((A->complex)->complex)measure_space`;
    `ring_additive_group complex_ring`; `euclidean:complex topology`;
    `lebesgue_measure:(real^2)measure_space`;
    `\z:complex.
        RESTRICTION (complex_embeddings (k:A ring))
          (\em. if em = infinite_place_embedding k v then z
                else if em = RESTRICTION (ring_carrier k)
                               (cnj o infinite_place_embedding k v)
                then cnj z else Cx(&0))`;
    `\y:(A->complex)->complex. y(infinite_place_embedding (k:A ring) v)`;
    `b:complex->real`; `f:((A->complex)->complex)->complex`]
   HAAR_MEASURE_INTEGRAL_SLICE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CBDANN3_CX_HAAR; SECOND_COUNTABLE_EUCLIDEAN] THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY;
                 CONTINUOUS_MAP_INFINITE_ADELE_EVAL] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES; IN_UNIV;
                  CONJUNCT2 INFINITE_ADELE_RING] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION];
      EXISTS_TAC `kb:complex->bool` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
      EXISTS_TAC `kf:((A->complex)->complex)->bool` THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[RING_ADDITIVE_GROUP]]);;

(* The left translate of ya by the inclusion of d at v: only the components  *)
(* at v (and at its conjugate) change.                                       *)
let CBDANN3_ARCH_INCL_MUL = prove
 (`!(k:A ring) (v:A->real) (d:complex^2^2)
    (ya:((A->complex)->complex)^2^2).
     v IN infinite_places k /\ ~(v IN real_infinite_places k) /\
     ~(ring_matrix_det complex_ring d = Cx(&0)) /\
     ya IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> ring_matrix_mul (infinite_adele_ring k)
           (arch_inf_gl_incl_at k v d) ya IN
         group_carrier(general_linear_group(infinite_adele_ring k)) /\
         ring_matrix_map (\w. w(infinite_place_embedding k v))
           (ring_matrix_mul (infinite_adele_ring k)
              (arch_inf_gl_incl_at k v d) ya) =
         ring_matrix_mul complex_ring d
           (ring_matrix_map (\w. w(infinite_place_embedding k v)) ya) /\
         (!s. s IN complex_embeddings k /\
              ~(s = infinite_place_embedding k v) /\
              ~(s = RESTRICTION (ring_carrier k)
                      (cnj o infinite_place_embedding k v))
              ==> ring_matrix_map (\w. w s)
                    (ring_matrix_mul (infinite_adele_ring k)
                       (arch_inf_gl_incl_at k v d) ya) =
                  ring_matrix_map (\w. w s) ya)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] CBDANN3_PLACE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `d:complex^2^2`]
    CBDANN3_ARCH_INCL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix (infinite_adele_ring (k:A ring))
      (arch_inf_gl_incl_at k v d) /\
    ring_matrix (infinite_adele_ring k)
      (ya:((A->complex)->complex)^2^2)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[IN_GENERAL_LINEAR_GROUP]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MUL_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`infinite_adele_ring (k:A ring)`; `complex_ring`;
      `\w:(A->complex)->complex. w (infinite_place_embedding (k:A ring) v)`;
      `arch_inf_gl_incl_at (k:A ring) v d`;
      `ya:((A->complex)->complex)^2^2`] RING_MATRIX_MAP_MUL) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_EVAL];
    X_GEN_TAC `s:A->complex` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`infinite_adele_ring (k:A ring)`; `complex_ring`;
      `\w:(A->complex)->complex. w (s:A->complex)`;
      `arch_inf_gl_incl_at (k:A ring) v d`;
      `ya:((A->complex)->complex)^2^2`] RING_MATRIX_MAP_MUL) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_EVAL] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_MATRIX_MUL_LID THEN
    REWRITE_TAC[ring_matrix; COMPLEX_RING_CLAUSES; IN_UNIV]]);;

(* An archimedean test factor is continuous and vanishes off a compact set   *)
(* (IS_ARCH_TEST_FACTOR_CONTINUOUS_COMPACT_SUPPORT of                        *)
(* FLT/convlevelcore.ml, which is not in the needs closure).                 *)
let CBDANN3_TEST_FACTOR_CONTINUOUS = prove
 (`!(k:A ring) (fa:((A->complex)->complex)^2^2->complex).
     is_arch_test_factor k fa
     ==> continuous_map
           (general_linear_topology (infinite_adele_ring k)
              (infinite_adele_topology k),euclidean) fa /\
         ?kc. compact_in (general_linear_topology (infinite_adele_ring k)
                            (infinite_adele_topology k)) kc /\
              !x. x IN group_carrier
                         (general_linear_group(infinite_adele_ring k)) /\
                  ~(x IN kc)
                  ==> fa x = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_arch_test_factor] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN SMT_TAC[]);;

(* The components of an element of GL2 of the infinite adeles are in GL2(C). *)
let CBDANN3_EVAL_GL = prove
 (`!(k:A ring) (s:A->complex) (x:((A->complex)->complex)^2^2).
     s IN complex_embeddings k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> ring_matrix_map (\w. w s) x IN
         group_carrier(general_linear_group complex_ring)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`infinite_adele_ring (k:A ring)`; `complex_ring`;
    `\w:(A->complex)->complex. w (s:A->complex)`]
   (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_EVAL] THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]);;

(* The values of fa and of its wave transform on the complex line through    *)
(* xa^-1 n(t) yb, by the slice sl of fa at the point xa^-1 n(t) ya, for yb   *)
(* that agrees with ya away from v and has the component mb at v.            *)
let CBDANN3_INNER_POINT = prove
 (`!(k:A ring) (v:A->real) (c:real) (r:real)
    (fa:((A->complex)->complex)^2^2->complex)
    (xa:((A->complex)->complex)^2^2) (ya:((A->complex)->complex)^2^2)
    (yb:((A->complex)->complex)^2^2) (mb:complex^2^2)
    (t:(A->complex)->complex) (sl:complex^2^2->complex).
     v IN infinite_places k /\ ~(v IN real_infinite_places k) /\
     xa IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     ya IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     yb IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     t IN ring_carrier(infinite_adele_ring k) /\
     (!s. s IN complex_embeddings k /\
          ~(s = infinite_place_embedding k v) /\
          ~(s = RESTRICTION (ring_carrier k)
                  (cnj o infinite_place_embedding k v))
          ==> ring_matrix_map (\w. w s) yb = ring_matrix_map (\w. w s) ya) /\
     ring_matrix_map (\w. w(infinite_place_embedding k v)) yb = mb /\
     (!m:complex^2^2.
            sl m =
            if ring_matrix_det complex_ring m = Cx(&0) then Cx(&0)
            else fa((lambda i j.
                       RESTRICTION (complex_embeddings k)
                         (\em. if em = infinite_place_embedding k v
                               then m$i$j
                               else if em = RESTRICTION (ring_carrier k)
                                              (cnj o
                                               infinite_place_embedding k v)
                               then cnj(m$i$j)
                               else ((ring_matrix_mul (infinite_adele_ring k)
                                       (ring_matrix_mul (infinite_adele_ring k)
                                          (ring_matrix_inv
                                             (infinite_adele_ring k) xa)
                                          (ring_mat2
                                             (ring_1(infinite_adele_ring k))
                                             t
                                             (ring_0(infinite_adele_ring k))
                                             (ring_1(infinite_adele_ring k))))
                                       ya)$i$j) em))
                    :((A->complex)->complex)^2^2))
     ==> !h. fa(ring_matrix_mul (infinite_adele_ring k)
                  (ring_matrix_mul (infinite_adele_ring k)
                     (ring_matrix_inv (infinite_adele_ring k) xa)
                     (ring_mat2 (ring_1(infinite_adele_ring k))
                        (ring_add (infinite_adele_ring k)
                           (RESTRICTION (complex_embeddings k)
                              (\em. if em = infinite_place_embedding k v
                                    then h
                                    else if em = RESTRICTION (ring_carrier k)
                                             (cnj o
                                              infinite_place_embedding k v)
                                    then cnj h else Cx(&0))) t)
                        (ring_0(infinite_adele_ring k))
                        (ring_1(infinite_adele_ring k))))
                  yb) =
             sl(ring_matrix_mul complex_ring
                  (ring_matrix_mul complex_ring
                     (ring_matrix_mul complex_ring
                        (ring_matrix_inv complex_ring
                           (ring_matrix_map
                              (\w. w(infinite_place_embedding k v)) xa))
                        (ring_mat2 (Cx(&1)) (t(infinite_place_embedding k v))
                                   (Cx(&0)) (Cx(&1))))
                     (ring_mat2 (Cx(&1)) h (Cx(&0)) (Cx(&1))))
                  mb) /\
             cbd_arch_wave k v c r fa
               (ring_matrix_mul (infinite_adele_ring k)
                  (ring_matrix_mul (infinite_adele_ring k)
                     (ring_matrix_inv (infinite_adele_ring k) xa)
                     (ring_mat2 (ring_1(infinite_adele_ring k))
                        (ring_add (infinite_adele_ring k)
                           (RESTRICTION (complex_embeddings k)
                              (\em. if em = infinite_place_embedding k v
                                    then h
                                    else if em = RESTRICTION (ring_carrier k)
                                             (cnj o
                                              infinite_place_embedding k v)
                                    then cnj h else Cx(&0))) t)
                        (ring_0(infinite_adele_ring k))
                        (ring_1(infinite_adele_ring k))))
                  yb) =
             cbd_real_wave c sl
               ((lambda i j.
                   Cx r *
                   (ring_matrix_mul complex_ring
                      (ring_matrix_mul complex_ring
                         (ring_matrix_mul complex_ring
                            (ring_matrix_inv complex_ring
                               (ring_matrix_map
                                  (\w. w(infinite_place_embedding k v)) xa))
                            (ring_mat2 (Cx(&1))
                               (t(infinite_place_embedding k v))
                               (Cx(&0)) (Cx(&1))))
                         (ring_mat2 (Cx(&1)) h (Cx(&0)) (Cx(&1))))
                      mb)$i$j):complex^2^2)`,
  let pt =
   `ring_matrix_mul (infinite_adele_ring (k:A ring))
      (ring_matrix_mul (infinite_adele_ring k)
         (ring_matrix_inv (infinite_adele_ring k)
            (xa:((A->complex)->complex)^2^2))
         (ring_mat2 (ring_1(infinite_adele_ring k)) t
            (ring_0(infinite_adele_ring k))
            (ring_1(infinite_adele_ring k))))
      (ya:((A->complex)->complex)^2^2)` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  X_GEN_TAC `h:complex` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `xa:((A->complex)->complex)^2^2`;
    `ya:((A->complex)->complex)^2^2`; `yb:((A->complex)->complex)^2^2`;
    `t:(A->complex)->complex`; `h:complex`] CBDANN3_HOROCYCLE_POINT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "comp"))) THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (is_var o rand o concl)) THEN
  USE_THEN "comp" (SUBST1_TAC o SYM) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CBDANN3_SLICE_AT; MATCH_MP_TAC CBDANN3_WAVE_AT] THEN
  EXISTS_TAC pt THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* The inner integrals over the complex line through xa^-1 n(t) ya: the wave *)
(* transform against the two translates of ya by the diagonal elements at v  *)
(* (ya1, ya2 are any elements with the components of these translates).      *)
let CBDANN3_INNER_WAVE = prove
 (`!(k:A ring) (v:A->real) (c:real) (r:real)
    (fa:((A->complex)->complex)^2^2->complex)
    (xa:((A->complex)->complex)^2^2) (ya:((A->complex)->complex)^2^2)
    (ya1:((A->complex)->complex)^2^2) (ya2:((A->complex)->complex)^2^2).
     number_field k /\ real_infinite_places k = {} /\
     v IN infinite_places k /\ &0 < r /\
     fa IN cbd_arch_accepted k /\
     xa IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     ya IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     ya1 IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     ya2 IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     (!s. s IN complex_embeddings k /\
          ~(s = infinite_place_embedding k v) /\
          ~(s = RESTRICTION (ring_carrier k)
                  (cnj o infinite_place_embedding k v))
          ==> ring_matrix_map (\w. w s) ya1 = ring_matrix_map (\w. w s) ya) /\
     ring_matrix_map (\w. w(infinite_place_embedding k v)) ya1 =
     ring_matrix_mul complex_ring
       (ring_mat2 (Cx(r * exp(c / &2))) (Cx(&0)) (Cx(&0))
                  (Cx(r * exp(--c / &2))))
       (ring_matrix_map (\w. w(infinite_place_embedding k v)) ya) /\
     (!s. s IN complex_embeddings k /\
          ~(s = infinite_place_embedding k v) /\
          ~(s = RESTRICTION (ring_carrier k)
                  (cnj o infinite_place_embedding k v))
          ==> ring_matrix_map (\w. w s) ya2 = ring_matrix_map (\w. w s) ya) /\
     ring_matrix_map (\w. w(infinite_place_embedding k v)) ya2 =
     ring_matrix_mul complex_ring
       (ring_mat2 (Cx(r * exp(--c / &2))) (Cx(&0)) (Cx(&0))
                  (Cx(r * exp(c / &2))))
       (ring_matrix_map (\w. w(infinite_place_embedding k v)) ya)
     ==> !t. t IN ring_carrier(infinite_adele_ring k)
             ==>
         measure_integral lebesgue_measure
          (\h. cbd_arch_wave k v c r fa
                (ring_matrix_mul (infinite_adele_ring k)
                  (ring_matrix_mul (infinite_adele_ring k)
                     (ring_matrix_inv (infinite_adele_ring k) xa)
                     (ring_mat2 (ring_1(infinite_adele_ring k))
                        (ring_add (infinite_adele_ring k)
                           (RESTRICTION (complex_embeddings k)
                              (\em. if em = infinite_place_embedding k v
                                    then h
                                    else if em = RESTRICTION (ring_carrier k)
                                             (cnj o
                                              infinite_place_embedding k v)
                                    then cnj h else Cx(&0))) t)
                        (ring_0(infinite_adele_ring k))
                        (ring_1(infinite_adele_ring k))))
                  ya)) =
         Cx(exp(--c)) *
         measure_integral lebesgue_measure
          (\h. fa(ring_matrix_mul (infinite_adele_ring k)
                  (ring_matrix_mul (infinite_adele_ring k)
                     (ring_matrix_inv (infinite_adele_ring k) xa)
                     (ring_mat2 (ring_1(infinite_adele_ring k))
                        (ring_add (infinite_adele_ring k)
                           (RESTRICTION (complex_embeddings k)
                              (\em. if em = infinite_place_embedding k v
                                    then h
                                    else if em = RESTRICTION (ring_carrier k)
                                             (cnj o
                                              infinite_place_embedding k v)
                                    then cnj h else Cx(&0))) t)
                        (ring_0(infinite_adele_ring k))
                        (ring_1(infinite_adele_ring k))))
                  ya1)) +
         Cx(exp c) *
         measure_integral lebesgue_measure
          (\h. fa(ring_matrix_mul (infinite_adele_ring k)
                  (ring_matrix_mul (infinite_adele_ring k)
                     (ring_matrix_inv (infinite_adele_ring k) xa)
                     (ring_mat2 (ring_1(infinite_adele_ring k))
                        (ring_add (infinite_adele_ring k)
                           (RESTRICTION (complex_embeddings k)
                              (\em. if em = infinite_place_embedding k v
                                    then h
                                    else if em = RESTRICTION (ring_carrier k)
                                             (cnj o
                                              infinite_place_embedding k v)
                                    then cnj h else Cx(&0))) t)
                        (ring_0(infinite_adele_ring k))
                        (ring_1(infinite_adele_ring k))))
                  ya2))`,
  let pt =
   `ring_matrix_mul (infinite_adele_ring (k:A ring))
      (ring_matrix_mul (infinite_adele_ring k)
         (ring_matrix_inv (infinite_adele_ring k)
            (xa:((A->complex)->complex)^2^2))
         (ring_mat2 (ring_1(infinite_adele_ring k)) t
            (ring_0(infinite_adele_ring k))
            (ring_1(infinite_adele_ring k))))
      (ya:((A->complex)->complex)^2^2)`
  and ye =
   `ring_matrix_map
      (\w:(A->complex)->complex. w(infinite_place_embedding (k:A ring) v))
      (ya:((A->complex)->complex)^2^2):complex^2^2`
  and a1 =
   `ring_matrix_mul complex_ring
      (ring_matrix_inv complex_ring
         (ring_matrix_map
           (\w:(A->complex)->complex. w(infinite_place_embedding (k:A ring) v))
           (xa:((A->complex)->complex)^2^2)))
      (ring_mat2 (Cx(&1))
         ((t:(A->complex)->complex)(infinite_place_embedding k v))
         (Cx(&0)) (Cx(&1)))` in
  let inner x y =
    MP_TAC(ISPECL
     [`k:A ring`; `v:A->real`; `c:real`; `r:real`;
      `fa:((A->complex)->complex)^2^2->complex`;
      `xa:((A->complex)->complex)^2^2`; `ya:((A->complex)->complex)^2^2`;
      x; y; `t:(A->complex)->complex`; `sl:complex^2^2->complex`]
     CBDANN3_INNER_POINT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      (FIRST_ASSUM ACCEPT_TAC ORELSE REFL_TAC ORELSE
       (REPEAT STRIP_TAC THEN REFL_TAC));
      ALL_TAC] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  X_GEN_TAC `t:(A->complex)->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~((v:A->real) IN real_infinite_places k)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NOT_IN_EMPTY]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] CBDANN3_PLACE_FACTS) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`infinite_adele_ring (k:A ring)`; `xa:((A->complex)->complex)^2^2`;
    `ya:((A->complex)->complex)^2^2`; `t:(A->complex)->complex`]
   GL2_HOROCYCLE_IN_GL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  X_CHOOSE_THEN `sl:complex^2^2->complex` (LABEL_TAC "slice")
   (ISPECL [`k:A ring`; `v:A->real`;
            `fa:((A->complex)->complex)^2^2->complex`; pt]
      CBDANN3_SLICE_EXISTS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `fa:((A->complex)->complex)^2^2->complex`;
    pt; `sl:complex^2^2->complex`] CBDANN3_SLICE_CLASS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  inner `ya:((A->complex)->complex)^2^2` ye THEN
  DISCH_THEN(LABEL_TAC "pw") THEN
  inner `ya1:((A->complex)->complex)^2^2`
   `ring_matrix_mul complex_ring
      (ring_mat2 (Cx(r * exp(c / &2))) (Cx(&0)) (Cx(&0))
                 (Cx(r * exp(--c / &2))))
      (ring_matrix_map
        (\w:(A->complex)->complex. w(infinite_place_embedding (k:A ring) v))
        (ya:((A->complex)->complex)^2^2))` THEN
  DISCH_THEN(LABEL_TAC "p1") THEN
  inner `ya2:((A->complex)->complex)^2^2`
   `ring_matrix_mul complex_ring
      (ring_mat2 (Cx(r * exp(--c / &2))) (Cx(&0)) (Cx(&0))
                 (Cx(r * exp(c / &2))))
      (ring_matrix_map
        (\w:(A->complex)->complex. w(infinite_place_embedding (k:A ring) v))
        (ya:((A->complex)->complex)^2^2))` THEN
  DISCH_THEN(LABEL_TAC "p2") THEN
  REMOVE_THEN "slice" (K ALL_TAC) THEN
  USE_THEN "pw" (fun th -> REWRITE_TAC[CONJUNCT2(SPEC_ALL th)]) THEN
  USE_THEN "p1" (fun th -> REWRITE_TAC[CONJUNCT1(SPEC_ALL th)]) THEN
  USE_THEN "p2" (fun th -> REWRITE_TAC[CONJUNCT1(SPEC_ALL th)]) THEN
  MP_TAC(ISPECL [`sl:complex^2^2->complex`; `c:real`; `r:real`; a1; ye]
    CBDANN3_HOROCYCLE_WAVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MUL_GENERAL_LINEAR_GROUP THEN CONJ_TAC THENL
       [MATCH_MP_TAC CR_GL2C_INV_IN THEN MATCH_MP_TAC CBDANN3_EVAL_GL THEN
        EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2] THEN
        CONV_TAC COMPLEX_RING];
      MATCH_MP_TAC CBDANN3_EVAL_GL THEN EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM MEASURE_INTEGRABLE_LEBESGUE] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_LEBESGUE]);;

(* Linear combinations under a weighted integral, the relation holding on    *)
(* the carrier only.                                                         *)
let CBDANN3_INTEGRAL_COMBINATION = prove
 (`!(m:A measure_space) (w:A->complex) (f:A->complex) (f1:A->complex)
    (f2:A->complex) (a1:complex) (a2:complex).
     (!y. y IN measure_carrier m ==> f y = a1 * f1 y + a2 * f2 y) /\
     measure_integrable m (\y. w y * f1 y) /\
     measure_integrable m (\y. w y * f2 y)
     ==> measure_integral m (\y. w y * f y) =
         a1 * measure_integral m (\y. w y * f1 y) +
         a2 * measure_integral m (\y. w y * f2 y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`m:A measure_space`; `\y:A. (w:A->complex) y * f1 y`; `a1:complex`]
   MEASURE_INTEGRAL_COMPLEX_LMUL)) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`m:A measure_space`; `\y:A. (w:A->complex) y * f2 y`; `a2:complex`]
   MEASURE_INTEGRAL_COMPLEX_LMUL)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`m:A measure_space`; `\x:A. a1 * ((w:A->complex) x * f1 x)`;
    `\x:A. a2 * ((w:A->complex) x * f2 x)`] MEASURE_INTEGRAL_ADD)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MATCH_MP_TAC CBDANN3_MEASURE_INTEGRAL_EQ THEN
  X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING);;

(* The kernel form over the infinite adeles, for ya1, ya2 with the           *)
(* components of the two translates of ya by the diagonal elements at v.     *)
let CBDANN3_WAVE_KERNEL_GEN = prove
 (`!(k:A ring) (v:A->real) (c:real) (r:real)
    (fa:((A->complex)->complex)^2^2->complex)
    (m1:((A->complex)->complex)measure_space)
    (xa:((A->complex)->complex)^2^2) (ya:((A->complex)->complex)^2^2)
    (ya1:((A->complex)->complex)^2^2) (ya2:((A->complex)->complex)^2^2).
     number_field k /\ real_infinite_places k = {} /\
     v IN infinite_places k /\ &0 < r /\
     fa IN cbd_arch_accepted k /\
     is_arch_test_factor k fa /\
     is_arch_test_factor k (cbd_arch_wave k v c r fa) /\
     haar_measure (ring_additive_group(infinite_adele_ring k))
       (infinite_adele_topology k) m1 /\
     xa IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     ya IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     ya1 IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     ya2 IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     (!s. s IN complex_embeddings k /\
          ~(s = infinite_place_embedding k v) /\
          ~(s = RESTRICTION (ring_carrier k)
                  (cnj o infinite_place_embedding k v))
          ==> ring_matrix_map (\w. w s) ya1 = ring_matrix_map (\w. w s) ya) /\
     ring_matrix_map (\w. w(infinite_place_embedding k v)) ya1 =
     ring_matrix_mul complex_ring
       (ring_mat2 (Cx(r * exp(c / &2))) (Cx(&0)) (Cx(&0))
                  (Cx(r * exp(--c / &2))))
       (ring_matrix_map (\w. w(infinite_place_embedding k v)) ya) /\
     (!s. s IN complex_embeddings k /\
          ~(s = infinite_place_embedding k v) /\
          ~(s = RESTRICTION (ring_carrier k)
                  (cnj o infinite_place_embedding k v))
          ==> ring_matrix_map (\w. w s) ya2 = ring_matrix_map (\w. w s) ya) /\
     ring_matrix_map (\w. w(infinite_place_embedding k v)) ya2 =
     ring_matrix_mul complex_ring
       (ring_mat2 (Cx(r * exp(--c / &2))) (Cx(&0)) (Cx(&0))
                  (Cx(r * exp(c / &2))))
       (ring_matrix_map (\w. w(infinite_place_embedding k v)) ya)
     ==> measure_integrable m1
          (\s. cbd_arch_wave k v c r fa
                (ring_matrix_mul (infinite_adele_ring k)
                  (ring_matrix_mul (infinite_adele_ring k)
                     (ring_matrix_inv (infinite_adele_ring k) xa)
                     (ring_mat2 (ring_1(infinite_adele_ring k)) s
                        (ring_0(infinite_adele_ring k))
                        (ring_1(infinite_adele_ring k))))
                  ya)) /\
         measure_integrable m1
          (\s. fa(ring_matrix_mul (infinite_adele_ring k)
                  (ring_matrix_mul (infinite_adele_ring k)
                     (ring_matrix_inv (infinite_adele_ring k) xa)
                     (ring_mat2 (ring_1(infinite_adele_ring k)) s
                        (ring_0(infinite_adele_ring k))
                        (ring_1(infinite_adele_ring k))))
                  ya1)) /\
         measure_integrable m1
          (\s. fa(ring_matrix_mul (infinite_adele_ring k)
                  (ring_matrix_mul (infinite_adele_ring k)
                     (ring_matrix_inv (infinite_adele_ring k) xa)
                     (ring_mat2 (ring_1(infinite_adele_ring k)) s
                        (ring_0(infinite_adele_ring k))
                        (ring_1(infinite_adele_ring k))))
                  ya2)) /\
         measure_integral m1
          (\s. cbd_arch_wave k v c r fa
                (ring_matrix_mul (infinite_adele_ring k)
                  (ring_matrix_mul (infinite_adele_ring k)
                     (ring_matrix_inv (infinite_adele_ring k) xa)
                     (ring_mat2 (ring_1(infinite_adele_ring k)) s
                        (ring_0(infinite_adele_ring k))
                        (ring_1(infinite_adele_ring k))))
                  ya)) =
         Cx(exp(--c)) *
         measure_integral m1
          (\s. fa(ring_matrix_mul (infinite_adele_ring k)
                  (ring_matrix_mul (infinite_adele_ring k)
                     (ring_matrix_inv (infinite_adele_ring k) xa)
                     (ring_mat2 (ring_1(infinite_adele_ring k)) s
                        (ring_0(infinite_adele_ring k))
                        (ring_1(infinite_adele_ring k))))
                  ya1)) +
         Cx(exp c) *
         measure_integral m1
          (\s. fa(ring_matrix_mul (infinite_adele_ring k)
                  (ring_matrix_mul (infinite_adele_ring k)
                     (ring_matrix_inv (infinite_adele_ring k) xa)
                     (ring_mat2 (ring_1(infinite_adele_ring k)) s
                        (ring_0(infinite_adele_ring k))
                        (ring_1(infinite_adele_ring k))))
                  ya2))`,
  let slice l fq x =
    let th1 = ISPECL
     [`infinite_adele_ring (k:A ring)`; `infinite_adele_topology (k:A ring)`;
      fq;
      `ring_matrix_inv (infinite_adele_ring (k:A ring))
         (xa:((A->complex)->complex)^2^2)`; x]
     GL2_UNIPOTENT_SLICE_CONTINUOUS_COMPACT in
    let f = rand(lhand(rand(concl th1))) in
    MP_TAC th1 THEN
    ANTS_TAC THENL
     [REWRITE_TAC[TOPOLOGICAL_RING_INFINITE_ADELE_RING] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "line" (fun th ->
      DISCH_THEN(fun th' ->
        let th2 = MATCH_MP (BETA_RULE(SPEC f th)) th' in
        ASSUME_TAC(CONJUNCT1 th2) THEN
        ASSUME_TAC(CONJUNCT1(CONJUNCT2 th2)) THEN
        LABEL_TAC l (CONJUNCT2(CONJUNCT2 th2)))) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~((v:A->real) IN real_infinite_places k)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NOT_IN_EMPTY]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_inv (infinite_adele_ring (k:A ring))
      (xa:((A->complex)->complex)^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring k)) /\
    measure_carrier (m1:((A->complex)->complex)measure_space) =
    ring_carrier(infinite_adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2
        GENERAL_LINEAR_GROUP)))] THEN
      MATCH_MP_TAC GROUP_INV THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC CRW_HAAR_RING_CARRIER THEN
      EXISTS_TAC `infinite_adele_topology (k:A ring)` THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `m1:((A->complex)->complex)measure_space`]
   CBDANN3_COMPLEX_LINE_SLICE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:complex->real` (LABEL_TAC "line")) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `fa:((A->complex)->complex)^2^2->complex`]
   CBDANN3_TEST_FACTOR_CONTINUOUS) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `cbd_arch_wave (k:A ring) v c r fa`]
   CBDANN3_TEST_FACTOR_CONTINUOUS) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
  slice "eW" `cbd_arch_wave (k:A ring) v c r fa`
             `ya:((A->complex)->complex)^2^2` THEN
  slice "e1" `fa:((A->complex)->complex)^2^2->complex`
             `ya1:((A->complex)->complex)^2^2` THEN
  slice "e2" `fa:((A->complex)->complex)^2^2->complex`
             `ya2:((A->complex)->complex)^2^2` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `c:real`; `r:real`;
    `fa:((A->complex)->complex)^2^2->complex`;
    `xa:((A->complex)->complex)^2^2`; `ya:((A->complex)->complex)^2^2`;
    `ya1:((A->complex)->complex)^2^2`; `ya2:((A->complex)->complex)^2^2`]
   CBDANN3_INNER_WAVE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "inner")] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REMOVE_THEN "eW" (SUBST1_TAC o SYM) THEN
  REMOVE_THEN "e1" (SUBST1_TAC o SYM) THEN
  REMOVE_THEN "e2" (SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC CBDANN3_INTEGRAL_COMBINATION THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  ASM_REWRITE_TAC[]);;

(* The kernel form over the infinite adeles: the horocycle integral of the   *)
(* wave transform of an accepted factor is the combination of the horocycle  *)
(* integrals of the factor at the two translates of ya by the inclusions of  *)
(* diag(r e^(c/2), r e^(-c/2)) and diag(r e^(-c/2), r e^(c/2)) at v.         *)
let CBDANN3_WAVE_KERNEL_INF = prove
 (`!(k:A ring) (v:A->real) (c:real) (r:real)
    (fa:((A->complex)->complex)^2^2->complex)
    (m1:((A->complex)->complex)measure_space)
    (xa:((A->complex)->complex)^2^2) (ya:((A->complex)->complex)^2^2).
     number_field k /\ real_infinite_places k = {} /\
     v IN infinite_places k /\ &0 < r /\
     fa IN cbd_arch_accepted k /\
     is_arch_test_factor k fa /\
     is_arch_test_factor k (cbd_arch_wave k v c r fa) /\
     haar_measure (ring_additive_group(infinite_adele_ring k))
       (infinite_adele_topology k) m1 /\
     xa IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     ya IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> measure_integrable m1
          (\s. cbd_arch_wave k v c r fa
                (ring_matrix_mul (infinite_adele_ring k)
                  (ring_matrix_mul (infinite_adele_ring k)
                     (ring_matrix_inv (infinite_adele_ring k) xa)
                     (ring_mat2 (ring_1(infinite_adele_ring k)) s
                        (ring_0(infinite_adele_ring k))
                        (ring_1(infinite_adele_ring k))))
                  ya)) /\
         measure_integrable m1
          (\s. fa(ring_matrix_mul (infinite_adele_ring k)
                  (ring_matrix_mul (infinite_adele_ring k)
                     (ring_matrix_inv (infinite_adele_ring k) xa)
                     (ring_mat2 (ring_1(infinite_adele_ring k)) s
                        (ring_0(infinite_adele_ring k))
                        (ring_1(infinite_adele_ring k))))
                  (ring_matrix_mul (infinite_adele_ring k)
                     (arch_inf_gl_incl_at k v
                        (ring_mat2 (Cx(r * exp(c / &2))) (Cx(&0)) (Cx(&0))
                                   (Cx(r * exp(--c / &2)))))
                     ya))) /\
         measure_integrable m1
          (\s. fa(ring_matrix_mul (infinite_adele_ring k)
                  (ring_matrix_mul (infinite_adele_ring k)
                     (ring_matrix_inv (infinite_adele_ring k) xa)
                     (ring_mat2 (ring_1(infinite_adele_ring k)) s
                        (ring_0(infinite_adele_ring k))
                        (ring_1(infinite_adele_ring k))))
                  (ring_matrix_mul (infinite_adele_ring k)
                     (arch_inf_gl_incl_at k v
                        (ring_mat2 (Cx(r * exp(--c / &2))) (Cx(&0)) (Cx(&0))
                                   (Cx(r * exp(c / &2)))))
                     ya))) /\
         measure_integral m1
          (\s. cbd_arch_wave k v c r fa
                (ring_matrix_mul (infinite_adele_ring k)
                  (ring_matrix_mul (infinite_adele_ring k)
                     (ring_matrix_inv (infinite_adele_ring k) xa)
                     (ring_mat2 (ring_1(infinite_adele_ring k)) s
                        (ring_0(infinite_adele_ring k))
                        (ring_1(infinite_adele_ring k))))
                  ya)) =
         Cx(exp(--c)) *
         measure_integral m1
          (\s. fa(ring_matrix_mul (infinite_adele_ring k)
                  (ring_matrix_mul (infinite_adele_ring k)
                     (ring_matrix_inv (infinite_adele_ring k) xa)
                     (ring_mat2 (ring_1(infinite_adele_ring k)) s
                        (ring_0(infinite_adele_ring k))
                        (ring_1(infinite_adele_ring k))))
                  (ring_matrix_mul (infinite_adele_ring k)
                     (arch_inf_gl_incl_at k v
                        (ring_mat2 (Cx(r * exp(c / &2))) (Cx(&0)) (Cx(&0))
                                   (Cx(r * exp(--c / &2)))))
                     ya))) +
         Cx(exp c) *
         measure_integral m1
          (\s. fa(ring_matrix_mul (infinite_adele_ring k)
                  (ring_matrix_mul (infinite_adele_ring k)
                     (ring_matrix_inv (infinite_adele_ring k) xa)
                     (ring_mat2 (ring_1(infinite_adele_ring k)) s
                        (ring_0(infinite_adele_ring k))
                        (ring_1(infinite_adele_ring k))))
                  (ring_matrix_mul (infinite_adele_ring k)
                     (arch_inf_gl_incl_at k v
                        (ring_mat2 (Cx(r * exp(--c / &2))) (Cx(&0)) (Cx(&0))
                                   (Cx(r * exp(c / &2)))))
                     ya)))`,
  let incl d =
    MP_TAC(ISPECL
     [`k:A ring`; `v:A->real`; d; `ya:((A->complex)->complex)^2^2`]
     CBDANN3_ARCH_INCL_MUL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2; COMPLEX_MUL_RZERO;
                  COMPLEX_SUB_RZERO; COMPLEX_ENTIRE; CX_INJ; REAL_ENTIRE;
                  REAL_EXP_NZ] THEN
      ASM_SIMP_TAC[REAL_LT_IMP_NZ];
      STRIP_TAC] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~((v:A->real) IN real_infinite_places k)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NOT_IN_EMPTY]; ALL_TAC] THEN
  incl `ring_mat2 (Cx(r * exp(c / &2))) (Cx(&0)) (Cx(&0))
                  (Cx(r * exp(--c / &2)))` THEN
  incl `ring_mat2 (Cx(r * exp(--c / &2))) (Cx(&0)) (Cx(&0))
                  (Cx(r * exp(c / &2)))` THEN
  MATCH_MP_TAC CBDANN3_WAVE_KERNEL_GEN THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ========================================================================= *)
(* PART 9. The kernel form on GL2 of the adeles (ANN_WAVE_KERNEL): the       *)
(* assembly of the kernel form over the infinite adeles with the finite      *)
(* factor, as in CR_ARCH_PARTNER_WAVE_KERNEL of the real place.              *)
(* ========================================================================= *)

(* The left translate of y in GL2 of the adeles by the inclusion of an       *)
(* invertible complex matrix at v: the finite part is that of y, the         *)
(* infinite part is the translate by the inclusion in the infinite adeles.   *)
let CBDANN3_ARCH_ADELIC_MUL = prove
 (`!(k:A ring) (v:A->real) (d:complex^2^2)
    (y:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
     v IN infinite_places k /\ ~(v IN real_infinite_places k) /\
     ~(ring_matrix_det complex_ring d = Cx(&0)) /\
     y IN group_carrier(general_linear_group(adele_ring k))
     ==> ring_matrix_mul (adele_ring k) (arch_gl_incl_at k v d) y IN
         group_carrier(general_linear_group(adele_ring k)) /\
         ring_matrix_map SND
           (ring_matrix_mul (adele_ring k) (arch_gl_incl_at k v d) y) =
         ring_matrix_map SND y /\
         ring_matrix_map FST
           (ring_matrix_mul (adele_ring k) (arch_gl_incl_at k v d) y) =
         ring_matrix_mul (infinite_adele_ring k)
           (arch_inf_gl_incl_at k v d) (ring_matrix_map FST y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `d:complex^2^2`]
    CBDANN3_ARCH_INCL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_matrix_map FST (arch_gl_incl_at (k:A ring) v d) =
    arch_inf_gl_incl_at k v d /\
    ring_matrix_map SND (arch_gl_incl_at (k:A ring) v d) =
    ring_matrix_1 (finite_adele_ring(ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[arch_inf_gl_incl_at; ring_matrix_map] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; arch_gl_incl_at; ring_matrix_1; SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `arch_gl_incl_at (k:A ring) v d IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [REWRITE_TAC[adele_ring; GENERAL_LINEAR_GROUP_PROD_RING] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP));
                GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map FST
      (y:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring (k:A ring))) /\
    ring_matrix_map SND y IN
    group_carrier
      (general_linear_group(finite_adele_ring(ring_of_integers k)))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(y:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
    REWRITE_TAC[adele_ring; GENERAL_LINEAR_GROUP_PROD_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (adele_ring (k:A ring)) (arch_gl_incl_at k v d) /\
    ring_matrix (adele_ring k)
      (y:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[IN_GENERAL_LINEAR_GROUP]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ADELICGL2_FST_SND_MATRIX] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MUL_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM(CONJUNCT2 GENERAL_LINEAR_GROUP)] THEN
    MATCH_MP_TAC GROUP_MUL_LID THEN ASM_REWRITE_TAC[]]);;

let ANN_WAVE_KERNEL = prove
 (`!(k:A ring) (v:A->real) c r s f fa fq fs f' x y.
     number_field k /\ real_infinite_places k = {} /\
     v IN infinite_places k /\ &0 < r /\ fa IN cbd_arch_accepted k /\
     is_unit_factorization k s f fa fq fs /\
     is_unit_factorization k s f' (cbd_arch_wave k v c r fa) fq fs /\
     x IN group_carrier(general_linear_group(adele_ring k)) /\
     y IN group_carrier(general_linear_group(adele_ring k))
     ==> cbd_horocycle k f' x y =
         Cx(exp(--c)) *
         cbd_horocycle k f x
           (ring_matrix_mul (adele_ring k)
              (arch_gl_incl_at k v
                 (ring_mat2 (Cx(r * exp(c / &2))) (Cx(&0)) (Cx(&0))
                            (Cx(r * exp(--c / &2))))) y) +
         Cx(exp c) *
         cbd_horocycle k f x
           (ring_matrix_mul (adele_ring k)
              (arch_gl_incl_at k v
                 (ring_mat2 (Cx(r * exp(--c / &2))) (Cx(&0)) (Cx(&0))
                            (Cx(r * exp(c / &2))))) y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[cbd_horocycle] THEN
  SUBGOAL_THEN `~((v:A->real) IN real_infinite_places k)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NOT_IN_EMPTY]; ALL_TAC] THEN
  (* The archimedean factors and the factorizations on GL2 of the adeles.    *)
  SUBGOAL_THEN
   `is_arch_test_factor (k:A ring)
      (fa:((A->complex)->complex)^2^2->complex) /\
    is_arch_test_factor k (cbd_arch_wave k v c r fa) /\
    (!z. z IN group_carrier(general_linear_group(adele_ring k))
         ==> (f:(((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
                ->complex) z =
             fa(ring_matrix_map FST z) *
             (fq:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2
                 ->complex) (ring_matrix_map SND z)) /\
    (!z. z IN group_carrier(general_linear_group(adele_ring k))
         ==> (f':(((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
                 ->complex) z =
             cbd_arch_wave k v c r fa (ring_matrix_map FST z) *
             fq(ring_matrix_map SND z))`
  STRIP_ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o
      GEN_REWRITE_RULE I [is_unit_factorization])) THEN
    REWRITE_TAC[ring_matrix_map] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* Haar measures of the infinite and of the finite adeles.                 *)
  MP_TAC(ISPEC `k:A ring` INFINITE_ADELE_RING_HAAR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `m1:((A->complex)->complex)measure_space`) THEN
  MP_TAC(ISPEC `k:A ring` FINITE_ADELE_RING_HAAR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `m2:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`
   (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `sigma_finite_measure (m1:((A->complex)->complex)measure_space) /\
    sigma_finite_measure
      (m2:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space) /\
    measure_carrier m1 = ring_carrier(infinite_adele_ring (k:A ring)) /\
    measure_carrier m2 =
    ring_carrier(finite_adele_ring(ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN
      MAP_EVERY EXISTS_TAC
       [`ring_additive_group(infinite_adele_ring (k:A ring))`;
        `infinite_adele_topology (k:A ring)`] THEN
      ASM_SIMP_TAC[SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY];
      MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN
      MAP_EVERY EXISTS_TAC
       [`ring_additive_group
           (finite_adele_ring(ring_of_integers (k:A ring)))`;
        `finite_adele_topology(ring_of_integers (k:A ring))`] THEN
      ASM_SIMP_TAC[SECOND_COUNTABLE_FINITE_ADELE_TOPOLOGY;
                   DEDEKIND_RING_OF_INTEGERS; COUNTABLE_RING_OF_INTEGERS];
      MATCH_MP_TAC CRW_HAAR_RING_CARRIER THEN
      EXISTS_TAC `infinite_adele_topology (k:A ring)` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC CRW_HAAR_RING_CARRIER THEN
      EXISTS_TAC `finite_adele_topology(ring_of_integers (k:A ring))` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* The chosen Haar measure of the adeles is a multiple of the product.     *)
  SUBGOAL_THEN
   `haar_measure (ring_additive_group(adele_ring (k:A ring)))
      (adele_topology k) (prod_measure m1 m2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[adele_ring; adele_topology;
                RING_ADDITIVE_GROUP_PROD_RING] THEN
    MATCH_MP_TAC HAAR_MEASURE_PROD_GROUP THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY;
                 SECOND_COUNTABLE_FINITE_ADELE_TOPOLOGY;
                 DEDEKIND_RING_OF_INTEGERS; COUNTABLE_RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` ADELE_RING_HAAR_EXISTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SELECT_RULE) THEN
  ABBREV_TAC
   `ma = @m. haar_measure (ring_additive_group(adele_ring (k:A ring)))
               (adele_topology k) m` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ring_additive_group(adele_ring (k:A ring))`;
    `adele_topology (k:A ring)`;
    `prod_measure
       (m1:((A->complex)->complex)measure_space)
       (m2:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space)`;
    `ma:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`]
   (INST_TYPE [`:2`,`:N`] CRW_HAAR_INTEGRAL_MULTIPLE)) THEN
  ASM_SIMP_TAC[SECOND_COUNTABLE_ADELE_TOPOLOGY] THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (fun th -> REWRITE_TAC[th]))) THEN
  REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  (* The translates of y by the two diagonal elements at the place v.        *)
  SUBGOAL_THEN
   `~(ring_matrix_det complex_ring
        (ring_mat2 (Cx(r * exp(c / &2))) (Cx(&0)) (Cx(&0))
                   (Cx(r * exp(--c / &2)))) = Cx(&0)) /\
    ~(ring_matrix_det complex_ring
        (ring_mat2 (Cx(r * exp(--c / &2))) (Cx(&0)) (Cx(&0))
                   (Cx(r * exp(c / &2)))) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2; COMPLEX_MUL_RZERO;
                COMPLEX_SUB_RZERO; COMPLEX_ENTIRE; CX_INJ; REAL_ENTIRE;
                REAL_EXP_NZ] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`;
    `ring_mat2 (Cx(r * exp(c / &2))) (Cx(&0)) (Cx(&0))
               (Cx(r * exp(--c / &2)))`;
    `y:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   CBDANN3_ARCH_ADELIC_MUL) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`;
    `ring_mat2 (Cx(r * exp(--c / &2))) (Cx(&0)) (Cx(&0))
               (Cx(r * exp(c / &2)))`;
    `y:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   CBDANN3_ARCH_ADELIC_MUL) THEN
  ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN
  ABBREV_TAC
   `yd1 = ring_matrix_mul (adele_ring (k:A ring))
            (arch_gl_incl_at k v
               (ring_mat2 (Cx(r * exp(c / &2))) (Cx(&0)) (Cx(&0))
                          (Cx(r * exp(--c / &2)))))
            (y:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)` THEN
  ABBREV_TAC
   `yd2 = ring_matrix_mul (adele_ring (k:A ring))
            (arch_gl_incl_at k v
               (ring_mat2 (Cx(r * exp(--c / &2))) (Cx(&0)) (Cx(&0))
                          (Cx(r * exp(c / &2)))))
            (y:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)` THEN
  STRIP_TAC THEN STRIP_TAC THEN
  (* The infinite parts and the kernel form over the infinite adeles.        *)
  SUBGOAL_THEN
   `!z:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
       z IN group_carrier(general_linear_group(adele_ring (k:A ring)))
       ==> ring_matrix_map FST z IN
           group_carrier(general_linear_group(infinite_adele_ring k))`
  (LABEL_TAC "fst") THENL
   [REWRITE_TAC[adele_ring; GENERAL_LINEAR_GROUP_PROD_RING] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `xa = ring_matrix_map FST
          (x:(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)` THEN
  ABBREV_TAC
   `ya = ring_matrix_map FST
          (y:(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)` THEN
  SUBGOAL_THEN
   `(xa:((A->complex)->complex)^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring (k:A ring))) /\
    (ya:((A->complex)->complex)^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["xa"; "ya"] THEN
    CONJ_TAC THEN USE_THEN "fst" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `c:real`; `r:real`;
    `fa:((A->complex)->complex)^2^2->complex`;
    `m1:((A->complex)->complex)measure_space`;
    `xa:((A->complex)->complex)^2^2`; `ya:((A->complex)->complex)^2^2`]
   CBDANN3_WAVE_KERNEL_INF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  (* The three integrals over the product.                                   *)
  MP_TAC(REWRITE_RULE[GSYM adele_ring] (ISPECL
   [`infinite_adele_ring (k:A ring)`;
    `finite_adele_ring(ring_of_integers (k:A ring))`;
    `m1:((A->complex)->complex)measure_space`;
    `m2:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`;
    `cbd_arch_wave (k:A ring) v c r fa`;
    `fq:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
    `f':(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `y:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   MEASURE_INTEGRAL_PROD_GL2_HOROCYCLE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(REWRITE_RULE[GSYM adele_ring] (ISPECL
   [`infinite_adele_ring (k:A ring)`;
    `finite_adele_ring(ring_of_integers (k:A ring))`;
    `m1:((A->complex)->complex)measure_space`;
    `m2:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`;
    `fa:((A->complex)->complex)^2^2->complex`;
    `fq:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
    `f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `yd1:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   MEASURE_INTEGRAL_PROD_GL2_HOROCYCLE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(REWRITE_RULE[GSYM adele_ring] (ISPECL
   [`infinite_adele_ring (k:A ring)`;
    `finite_adele_ring(ring_of_integers (k:A ring))`;
    `m1:((A->complex)->complex)measure_space`;
    `m2:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`;
    `fa:((A->complex)->complex)^2^2->complex`;
    `fq:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
    `f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `yd2:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   MEASURE_INTEGRAL_PROD_GL2_HOROCYCLE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[COMPLEX_CMUL] THEN CONV_TAC COMPLEX_RING);;

(* ========================================================================= *)
(* PART 10. The operator form at a complex place (ANN_COMPLEX_ACTION): the   *)
(* inclusion of GL2(C) at v in GL2 of the adeles is a continuous             *)
(* homomorphism; Iwasawa coordinates on GL2(C) and Fubini.                   *)
(* ========================================================================= *)

(* Matrices over a product are equal when their two parts are.               *)
let CBDANN3_PAIR_MATRIX_EQ = prove
 (`!(m1:(B#C)^2^2) (m2:(B#C)^2^2).
     ring_matrix_map FST m1 = ring_matrix_map FST m2 /\
     ring_matrix_map SND m1 = ring_matrix_map SND m2
     ==> m1 = m2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [CART_EQ] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [CART_EQ] THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC(SMT[PAIR_EQ; PAIR]
   `!p q:B#C. FST p = FST q /\ SND p = SND q ==> p = q`) THEN
  CONJ_TAC THENL
   [UNDISCH_TAC
     `ring_matrix_map FST (m1:(B#C)^2^2) =
      ring_matrix_map FST (m2:(B#C)^2^2)` THEN
    DISCH_THEN(MP_TAC o AP_TERM `\m:B^2^2. m$i$j`);
    UNDISCH_TAC
     `ring_matrix_map SND (m1:(B#C)^2^2) =
      ring_matrix_map SND (m2:(B#C)^2^2)` THEN
    DISCH_THEN(MP_TAC o AP_TERM `\m:C^2^2. m$i$j`)] THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT]);;

(* The component at the conjugate embedding is the conjugate component.      *)
let CBDANN3_EVAL_CNJ = prove
 (`!(k:A ring) (s:A->complex) (x:((A->complex)->complex)^2^2).
     ring_matrix (infinite_adele_ring k) x /\ s IN complex_embeddings k
     ==> ring_matrix_map (\w. w(RESTRICTION (ring_carrier k) (cnj o s))) x =
         ring_matrix_map cnj (ring_matrix_map (\w. w s) x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix] THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [CART_EQ] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [CART_EQ] THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT] THEN
  MATCH_MP_TAC INFINITE_ADELE_CNJ THEN ASM_SIMP_TAC[]);;

(* Matrices over the infinite adeles are equal when their components at v    *)
(* and at the embeddings away from v are.                                    *)
let CBDANN3_INFINITE_MATRIX_EQ = prove
 (`!(k:A ring) (v:A->real) (x:((A->complex)->complex)^2^2)
    (y:((A->complex)->complex)^2^2).
     v IN infinite_places k /\ ~(v IN real_infinite_places k) /\
     ring_matrix (infinite_adele_ring k) x /\
     ring_matrix (infinite_adele_ring k) y /\
     ring_matrix_map (\w. w(infinite_place_embedding k v)) x =
     ring_matrix_map (\w. w(infinite_place_embedding k v)) y /\
     (!s. s IN complex_embeddings k /\
          ~(s = infinite_place_embedding k v) /\
          ~(s = RESTRICTION (ring_carrier k)
                  (cnj o infinite_place_embedding k v))
          ==> ring_matrix_map (\w. w s) x = ring_matrix_map (\w. w s) y)
     ==> x = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] CBDANN3_PLACE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC INFINITE_ADELE_MATRIX_EQ THEN EXISTS_TAC `k:A ring` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  ASM_CASES_TAC `s:A->complex = infinite_place_embedding k v` THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC
   `s:A->complex = RESTRICTION (ring_carrier k)
                     (cnj o infinite_place_embedding k v)`
  THENL [ASM_SIMP_TAC[CBDANN3_EVAL_CNJ]; ASM_SIMP_TAC[]]);;

(* The inclusion of an invertible complex matrix in GL2 of the adeles.       *)
let CBDANN3_ARCH_GL_INCL = prove
 (`!(k:A ring) (v:A->real) (d:complex^2^2).
     v IN infinite_places k /\ ~(v IN real_infinite_places k) /\
     ~(ring_matrix_det complex_ring d = Cx(&0))
     ==> arch_gl_incl_at k v d IN
         group_carrier(general_linear_group(adele_ring k)) /\
         ring_matrix (adele_ring k) (arch_gl_incl_at k v d) /\
         ring_matrix (infinite_adele_ring k) (arch_inf_gl_incl_at k v d) /\
         ring_matrix_map FST (arch_gl_incl_at k v d) =
         arch_inf_gl_incl_at k v d /\
         ring_matrix_map SND (arch_gl_incl_at k v d) =
         ring_matrix_1 (finite_adele_ring(ring_of_integers k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `d:complex^2^2`]
    CBDANN3_ARCH_INCL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_matrix_map FST (arch_gl_incl_at (k:A ring) v d) =
    arch_inf_gl_incl_at k v d /\
    ring_matrix_map SND (arch_gl_incl_at (k:A ring) v d) =
    ring_matrix_1 (finite_adele_ring(ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[arch_inf_gl_incl_at; ring_matrix_map] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; arch_gl_incl_at; ring_matrix_1; SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `arch_gl_incl_at (k:A ring) v d IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [REWRITE_TAC[adele_ring; GENERAL_LINEAR_GROUP_PROD_RING] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP));
                GROUP_ID];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_GENERAL_LINEAR_GROUP]) THEN
  ASM_REWRITE_TAC[]);;

let CBDANN3_COMPLEX_MATRIX = prove
 (`!m:complex^2^2. ring_matrix complex_ring m`,
  REWRITE_TAC[ring_matrix; COMPLEX_RING_CLAUSES; IN_UNIV]);;

(* The components of a product over the infinite adeles.                     *)
let CBDANN3_MUL_COMPONENT = prove
 (`!(k:A ring) (s:A->complex) (x:((A->complex)->complex)^2^2)
    (y:((A->complex)->complex)^2^2).
     ring_matrix (infinite_adele_ring k) x /\
     ring_matrix (infinite_adele_ring k) y /\ s IN complex_embeddings k
     ==> ring_matrix_map (\w. w s)
           (ring_matrix_mul (infinite_adele_ring k) x y) =
         ring_matrix_mul complex_ring
           (ring_matrix_map (\w. w s) x) (ring_matrix_map (\w. w s) y)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP_MUL THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_EVAL]);;

(* The inclusion at v is multiplicative.                                     *)
let CBDANN3_ARCH_GL_INCL_MUL = prove
 (`!(k:A ring) (v:A->real) (d1:complex^2^2) (d2:complex^2^2).
     v IN infinite_places k /\ ~(v IN real_infinite_places k) /\
     ~(ring_matrix_det complex_ring d1 = Cx(&0)) /\
     ~(ring_matrix_det complex_ring d2 = Cx(&0))
     ==> arch_gl_incl_at k v (ring_matrix_mul complex_ring d1 d2) =
         ring_matrix_mul (adele_ring k)
           (arch_gl_incl_at k v d1) (arch_gl_incl_at k v d2)`,
  let facts d =
    MP_TAC(ISPECL [`k:A ring`; `v:A->real`; d] CBDANN3_ARCH_GL_INCL) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->real`; d] CBDANN3_ARCH_INCL_FACTS) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] CBDANN3_PLACE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ring_matrix_det complex_ring
        (ring_matrix_mul complex_ring (d1:complex^2^2) d2) = Cx(&0))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MUL_2; COMPLEX_ENTIRE]; ALL_TAC]
     THEN
  facts `d1:complex^2^2` THEN facts `d2:complex^2^2` THEN
  facts `ring_matrix_mul complex_ring (d1:complex^2^2) (d2:complex^2^2)`
  THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CBDANN3_PAIR_MATRIX_EQ THEN
  ASM_SIMP_TAC[ADELICGL2_FST_SND_MATRIX] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CBDANN3_INFINITE_MATRIX_EQ THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->real`] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL; CBDANN3_MUL_COMPONENT;
                 RING_MATRIX_MUL_LID; CBDANN3_COMPLEX_MATRIX];
    SIMP_TAC[RING_MATRIX_MUL_LID; RING_MATRIX_1]]);;

(* The inclusion carries inverses to inverses.                               *)
let CBDANN3_ARCH_GL_INCL_INV = prove
 (`!(k:A ring) (v:A->real) (d:complex^2^2).
     v IN infinite_places k /\ ~(v IN real_infinite_places k) /\
     d IN group_carrier(general_linear_group complex_ring)
     ==> ring_matrix_inv (adele_ring k) (arch_gl_incl_at k v d) =
         arch_gl_incl_at k v (ring_matrix_inv complex_ring d)`,
  let gp =
   `general_linear_group (adele_ring (k:A ring)):
    ((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`
  and one = `ring_matrix_1 complex_ring:complex^2^2` in
  let incl x =
    MP_TAC(ISPECL [`k:A ring`; `v:A->real`; x] CBDANN3_ARCH_GL_INCL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ring_matrix_det complex_ring (d:complex^2^2) = Cx(&0)) /\
    ~(ring_matrix_det complex_ring (ring_matrix_inv complex_ring d) =
      Cx(&0)) /\
    ~(ring_matrix_det complex_ring
        (ring_matrix_1 complex_ring:complex^2^2) = Cx(&0)) /\
    ring_matrix_mul complex_ring d (ring_matrix_inv complex_ring d) =
    ring_matrix_1 complex_ring`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CR_GL2C_DET_NZ THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CR_GL2C_DET_NZ THEN ASM_SIMP_TAC[CR_GL2C_INV_IN];
      REWRITE_TAC[RING_MATRIX_DET_1; COMPLEX_RING_CLAUSES; CX_INJ;
                  REAL_OF_NUM_EQ; ARITH_EQ];
      REWRITE_TAC[GSYM(CONJUNCT2 GENERAL_LINEAR_GROUP)] THEN
      MATCH_MP_TAC GROUP_MUL_RINV THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; one; one]
    CBDANN3_ARCH_GL_INCL_MUL) THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_LID; CBDANN3_COMPLEX_MATRIX] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `d:complex^2^2`;
    `ring_matrix_inv complex_ring (d:complex^2^2)`]
   CBDANN3_ARCH_GL_INCL_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  incl one THEN incl `d:complex^2^2` THEN
  incl `ring_matrix_inv complex_ring (d:complex^2^2)` THEN
  SUBGOAL_THEN
   `arch_gl_incl_at (k:A ring) v (ring_matrix_1 complex_ring) =
    ring_matrix_1 (adele_ring k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [gp; `arch_gl_incl_at (k:A ring) v (ring_matrix_1 complex_ring)`;
      `arch_gl_incl_at (k:A ring) v (ring_matrix_1 complex_ring)`]
     GROUP_LID_UNIQUE) THEN
    ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [gp; `arch_gl_incl_at (k:A ring) v d`;
    `arch_gl_incl_at (k:A ring) v (ring_matrix_inv complex_ring d)`]
   GROUP_LINV_UNIQUE) THEN
  ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP]);;

(* The entries of the inclusion of a matrix with continuous entries.         *)
let CBDANN3_ARCH_GL_INCL_ENTRY = prove
 (`!(tp:B topology) (k:A ring) (v:A->real) (h:B->complex^2^2) i j.
     number_field k /\
     v IN infinite_places k /\ ~(v IN real_infinite_places k) /\
     1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2) /\
     continuous_map (tp,euclidean) (\x. (h x)$i$j)
     ==> continuous_map (tp,adele_topology k)
           (\x. (arch_gl_incl_at k v (h x))$i$j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] CBDANN3_PLACE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[arch_gl_incl_at; adele_topology] THEN
  ASM_SIMP_TAC[LAMBDA_BETA] THEN
  REWRITE_TAC[CONTINUOUS_MAP_PAIRED] THEN CONJ_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_INTO_INFINITE_ADELES] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      REWRITE_TAC[RESTRICTION_IN_INFINITE_ADELES] THEN
      X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      ASM_CASES_TAC `s:A->complex = infinite_place_embedding k v` THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC
       `s:A->complex = RESTRICTION (ring_carrier k)
                         (cnj o infinite_place_embedding k v)` THEN
      ASM_REWRITE_TAC[CNJ_CNJ] THEN COND_CASES_TAC THEN
      REWRITE_TAC[CNJ_CX];
      X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      ASM_CASES_TAC `s:A->complex = infinite_place_embedding k v` THEN
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC
       `s:A->complex = RESTRICTION (ring_carrier k)
                         (cnj o infinite_place_embedding k v)` THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV] THEN
      SUBGOAL_THEN
       `(\x:B. cnj((h x:complex^2^2)$i$j)) = cnj o (\x. (h x)$i$j)`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `euclidean:complex topology` THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN;
                      CONTINUOUS_ON_CNJ]];
    REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN DISJ2_TAC THEN
    MP_TAC(ISPEC `ring_of_integers (k:A ring)`
      TOPOLOGICAL_RING_FINITE_ADELE_RING) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; topological_ring] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]]);;

(* The inclusion at v is continuous.                                         *)
let CBDANN3_ARCH_GL_INCL_CONTINUOUS = prove
 (`!(k:A ring) (v:A->real).
     number_field k /\
     v IN infinite_places k /\ ~(v IN real_infinite_places k)
     ==> continuous_map
           (general_linear_topology complex_ring euclidean,
            general_linear_topology (adele_ring k) (adele_topology k))
           (arch_gl_incl_at k v)`,
  let entry h =
    MP_TAC(ISPECL
     [`general_linear_topology complex_ring euclidean:
       (complex^2^2)topology`;
      `k:A ring`; `v:A->real`; h; `i:num`; `j:num`]
     CBDANN3_ARCH_GL_INCL_ENTRY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL
     [`complex_ring`; `euclidean:complex topology`; `i:num`; `j:num`]
     (INST_TYPE [`:2`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY)) THEN
    ASM_REWRITE_TAC[TOPSPACE_EUCLIDEAN; COMPLEX_RING_CLAUSES] THEN
    SIMP_TAC[] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY;
               TOPSPACE_ADELE_TOPOLOGY; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `d:complex^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `d:complex^2^2`]
      CBDANN3_ARCH_GL_INCL) THEN
    ASM_SIMP_TAC[CR_GL2C_DET_NZ];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN CONJ_TAC THENL
   [entry `\x:complex^2^2. x`;
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `\x:complex^2^2.
        (arch_gl_incl_at (k:A ring) v (ring_matrix_inv complex_ring x))$i$j`
    THEN CONJ_TAC THENL
     [REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      X_GEN_TAC `d:complex^2^2` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[CBDANN3_ARCH_GL_INCL_INV];
      entry `\x:complex^2^2. ring_matrix_inv complex_ring x`]]);;

(* ========================================================================= *)
(* PART 11. Convolution on GL2 of the infinite adeles: the Haar integral of  *)
(* a pure tensor is a constant times the product of the Haar integrals of    *)
(* its factors (one place at a time, by the slice lemma); the convolution of *)
(* two pure tensors is that constant times the pure tensor of the            *)
(* convolutions.                                                             *)
(* ========================================================================= *)

(* The component of GL2 of the infinite adeles at an embedding.              *)
let CBDANN3_EVAL_CONTINUOUS = prove
 (`!(k:A ring) (s:A->complex).
     s IN complex_embeddings k
     ==> continuous_map
           (general_linear_topology (infinite_adele_ring k)
              (infinite_adele_topology k):
            (((A->complex)->complex)^2^2)topology,
            general_linear_topology complex_ring euclidean)
           (ring_matrix_map (\z. z s))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GENERAL_LINEAR_MATRIX_MAP THEN
  ASM_SIMP_TAC[TOPSPACE_INFINITE_ADELE_TOPOLOGY; TOPSPACE_EUCLIDEAN;
               COMPLEX_RING_CLAUSES; RING_HOMOMORPHISM_INFINITE_ADELE_EVAL;
               CONTINUOUS_MAP_INFINITE_ADELE_EVAL]);;

(* Every embedding is the chosen embedding of its place or the conjugate.    *)
let CBDANN3_EMBEDDING_PLACE = prove
 (`!(k:A ring) (s:A->complex).
     s IN complex_embeddings k
     ==> ?w. w IN infinite_places k /\
             (s = infinite_place_embedding k w \/
              s = RESTRICTION (ring_carrier k)
                    (cnj o infinite_place_embedding k w))`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `\x:A. norm((s:A->complex) x)` THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[infinite_places; IN_IMAGE] THEN
    EXISTS_TAC `s:A->complex` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP INFINITE_PLACE_EMBEDDING) THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `infinite_place_embedding (k:A ring) (\x. norm((s:A->complex) x))`;
      `s:A->complex`] COMPLEX_EMBEDDINGS_NORM_FUN_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[]]);;

(* A finite product of continuous complex functions is continuous.           *)
let CBDANN3_CPRODUCT_CONTINUOUS = prove
 (`!(top:B topology) (f:C->B->complex) s.
     FINITE s /\ (!w. w IN s ==> continuous_map (top,euclidean) (f w))
     ==> continuous_map (top,euclidean) (\x. cproduct s (\w. f w x))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[CPRODUCT_CLAUSES; CONTINUOUS_MAP_VECTOR_CONST;
           FORALL_IN_INSERT] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
  ASM_SIMP_TAC[ETA_AX]);;

(* A continuous complex function is bounded on a compact set.                *)
let CBDANN3_COMPACT_IN_BOUNDED = prove
 (`!(top:B topology) (f:B->complex) s.
     compact_in top s /\ continuous_map (top,euclidean) f
     ==> ?b. !x. x IN s ==> norm(f x) <= b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `compact(IMAGE (f:B->complex) s)` MP_TAC THENL
   [REWRITE_TAC[GSYM COMPACT_IN_EUCLIDEAN] THEN
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:B topology` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN MESON_TAC[]);;

(* The entries of the elements of a compact set of GL2(C) and of their       *)
(* inverses are bounded.                                                     *)
let CBDANN3_GL2C_COMPACT_BOUNDED = prove
 (`!kw. compact_in (general_linear_topology complex_ring euclidean) kw
        ==> ?b. !x:complex^2^2.
                  x IN kw
                  ==> !i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                            ==> norm(x$i$j) <= b /\
                                norm((ring_matrix_inv complex_ring x)$i$j)
                                <= b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
          ==> ?b. !x:complex^2^2.
                    x IN kw
                    ==> norm(x$i$j) <= b /\
                        norm((ring_matrix_inv complex_ring x)$i$j) <= b`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`complex_ring`; `euclidean:complex topology`; `i:num`; `j:num`]
     (INST_TYPE [`:2`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY)) THEN
    ASM_REWRITE_TAC[TOPSPACE_EUCLIDEAN; COMPLEX_RING_CLAUSES; DIMINDEX_2] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`general_linear_topology complex_ring euclidean:(complex^2^2)topology`;
      `\x:complex^2^2. x$i$j`; `kw:complex^2^2->bool`]
     CBDANN3_COMPACT_IN_BOUNDED) THEN
    MP_TAC(ISPECL
     [`general_linear_topology complex_ring euclidean:(complex^2^2)topology`;
      `\x:complex^2^2. (ring_matrix_inv complex_ring x)$i$j`;
      `kw:complex^2^2->bool`]
     CBDANN3_COMPACT_IN_BOUNDED) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `b1:real`) THEN
    DISCH_THEN(X_CHOOSE_TAC `b2:real`) THEN
    EXISTS_TAC `abs b1 + abs b2` THEN
    X_GEN_TAC `x:complex^2^2` THEN DISCH_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `x:complex^2^2` o
      check (is_forall o concl))) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `bf:num->num->real` o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  EXISTS_TAC `abs(bf 1 1) + abs(bf 1 2) + abs(bf 2 1) + abs(bf 2 2)` THEN
  X_GEN_TAC `x:complex^2^2` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:complex^2^2`) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `bf (i:num) (j:num) <=
    abs(bf 1 1) + abs(bf 1 2) + abs(bf 2 1) + abs(bf 2 2)`
  MP_TAC THENL
   [SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC
    THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

(* A matrix over the infinite adeles whose components at the chosen          *)
(* embeddings of the places have entries of norm at most rb has its entries  *)
(* in the box of radius rb.                                                  *)
let CBDANN3_ENTRIES_IN_BOX = prove
 (`!(k:A ring) (m:((A->complex)->complex)^2^2) (rb:real).
     ring_matrix (infinite_adele_ring k) m /\
     (!w i j. w IN infinite_places k /\
              1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
              ==> norm((ring_matrix_map
                         (\z. z(infinite_place_embedding k w)) m
                        :complex^2^2)$i$j) <= rb)
     ==> !i j. 1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2)
               ==> m$i$j IN
                   {z | z IN ring_carrier(infinite_adele_ring k) /\
                        !s. s IN complex_embeddings k ==> norm(z s) <= rb}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[IN_ELIM_THM] THEN X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:A->complex`] CBDANN3_EMBEDDING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A->real` (CONJUNCTS_THEN2 ASSUME_TAC
    (DISJ_CASES_THEN SUBST_ALL_TAC))) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`w:A->real`; `i:num`; `j:num`]) THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `(m:((A->complex)->complex)^2^2)$i$j`;
    `infinite_place_embedding (k:A ring) w`] INFINITE_ADELE_CNJ) THEN
  ASM_SIMP_TAC[COMPLEX_NORM_CNJ; INFINITE_PLACE_EMBEDDING] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[COMPLEX_NORM_CNJ]);;

(* A pure tensor of continuous functions on GL2(C) that vanish off compact   *)
(* sets is continuous on GL2 of the infinite adeles and vanishes off a       *)
(* compact set.                                                              *)
let CBDANN3_TENSOR_CONTINUOUS_COMPACT = prove
 (`!(k:A ring) (hh:(A->real)->complex^2^2->complex).
     number_field k /\
     (!w. w IN infinite_places k
          ==> continuous_map
                (general_linear_topology complex_ring euclidean,euclidean)
                (hh w) /\
              ?kw. compact_in
                     (general_linear_topology complex_ring euclidean) kw /\
                   !x. x IN group_carrier(general_linear_group complex_ring) /\
                       ~(x IN kw)
                       ==> hh w x = Cx(&0))
     ==> continuous_map
           (general_linear_topology (infinite_adele_ring k)
              (infinite_adele_topology k),euclidean)
           (cbd_arch_pure_tensor k hh) /\
         ?kt. compact_in
                (general_linear_topology (infinite_adele_ring k)
                   (infinite_adele_topology k)) kt /\
              !y. y IN group_carrier
                        (general_linear_group(infinite_adele_ring k)) /\
                  ~(y IN kt)
                  ==> cbd_arch_pure_tensor k hh y = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hh")) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_INFINITE_PLACES) THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> cbd_arch_pure_tensor (k:A ring) hh y =
            cproduct (infinite_places k)
              (\w. hh w (ring_matrix_map
                           (\z. z(infinite_place_embedding k w)) y))`
  (LABEL_TAC "val") THENL
   [SIMP_TAC[cbd_arch_pure_tensor; INFINITE_ADELE_MATRIX_LAMBDA_EVAL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `\y:((A->complex)->complex)^2^2.
        cproduct (infinite_places (k:A ring))
          (\w. (hh:(A->real)->complex^2^2->complex) w
               (ring_matrix_map (\z. z(infinite_place_embedding k w)) y))`
    THEN CONJ_TAC THENL
     [REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology k):
       (((A->complex)->complex)^2^2)topology`;
      `\(w:A->real) (y:((A->complex)->complex)^2^2).
          (hh:(A->real)->complex^2^2->complex) w
          (ring_matrix_map (\z. z(infinite_place_embedding (k:A ring) w)) y)`;
      `infinite_places (k:A ring)`] CBDANN3_CPRODUCT_CONTINUOUS) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(\y:((A->complex)->complex)^2^2.
         (hh:(A->real)->complex^2^2->complex) w
         (ring_matrix_map (\z. z(infinite_place_embedding (k:A ring) w)) y)) =
      hh w o ring_matrix_map (\z. z(infinite_place_embedding k w))`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC
     `general_linear_topology complex_ring euclidean:(complex^2^2)topology`
    THEN ASM_SIMP_TAC[CBDANN3_EVAL_CONTINUOUS; INFINITE_PLACE_EMBEDDING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?bw:(A->real)->real.
      !w. w IN infinite_places (k:A ring)
          ==> !x:complex^2^2.
                ~((hh:(A->real)->complex^2^2->complex) w x = Cx(&0)) /\
                x IN group_carrier(general_linear_group complex_ring)
                ==> !i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                          ==> norm(x$i$j) <= bw w /\
                              norm((ring_matrix_inv complex_ring x)$i$j)
                              <= bw w`
  (X_CHOOSE_THEN `bw:(A->real)->real` (LABEL_TAC "bw")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
    USE_THEN "hh" (MP_TAC o SPEC `w:A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `kw:complex^2^2->bool` STRIP_ASSUME_TAC o
      CONJUNCT2) THEN
    FIRST_ASSUM(X_CHOOSE_TAC `b:real` o
      MATCH_MP CBDANN3_GL2C_COMPACT_BOUNDED) THEN
    EXISTS_TAC `b:real` THEN X_GEN_TAC `x:complex^2^2` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `rb:real` (LABEL_TAC "rb") o
    SPEC `bw:(A->real)->real` o
    MATCH_MP UPPER_BOUND_FINITE_SET_REAL) THEN
  EXISTS_TAC
   `{y:((A->complex)->complex)^2^2 |
       y IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
       !i j. 1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2)
             ==> y$i$j IN
                 {z | z IN ring_carrier(infinite_adele_ring (k:A ring)) /\
                      !s. s IN complex_embeddings k ==> norm(z s) <= rb} /\
                 (ring_matrix_inv (infinite_adele_ring k) y)$i$j IN
                 {z | z IN ring_carrier(infinite_adele_ring k) /\
                      !s. s IN complex_embeddings k ==> norm(z s) <= rb}}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC COMPACT_IN_GENERAL_LINEAR_ENTRIES_IN THEN
    REWRITE_TAC[TOPOLOGICAL_RING_INFINITE_ADELE_RING;
                HAUSDORFF_SPACE_INFINITE_ADELE_TOPOLOGY;
                COMPACT_IN_INFINITE_ADELE_BOX];
    ALL_TAC] THEN
  X_GEN_TAC `y:((A->complex)->complex)^2^2` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[CPRODUCT_EQ_0] THEN
  GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ b) <=> a ==> ~b`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_matrix (infinite_adele_ring (k:A ring))
      (y:((A->complex)->complex)^2^2) /\
    ring_matrix (infinite_adele_ring k)
      (ring_matrix_inv (infinite_adele_ring k) y) /\
    (!w i j. w IN infinite_places k /\
             1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
             ==> norm((ring_matrix_map
                        (\z. z(infinite_place_embedding k w)) y
                       :complex^2^2)$i$j) <= rb) /\
    (!w i j. w IN infinite_places k /\
             1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
             ==> norm((ring_matrix_map
                        (\z. z(infinite_place_embedding k w))
                        (ring_matrix_inv (infinite_adele_ring k) y)
                       :complex^2^2)$i$j) <= rb)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT
     `(a /\ b) /\ (a /\ b ==> c /\ d) ==> a /\ b /\ c /\ d`) THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `ring_matrix_inv (infinite_adele_ring (k:A ring))
          (y:((A->complex)->complex)^2^2) IN
        group_carrier(general_linear_group(infinite_adele_ring k))`
      MP_TAC THENL
       [REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2
          GENERAL_LINEAR_GROUP)))] THEN
        MATCH_MP_TAC GROUP_INV THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      UNDISCH_TAC
       `(y:((A->complex)->complex)^2^2) IN
        group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))`
      THEN SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
      ALL_TAC] THEN
    STRIP_TAC THEN REWRITE_TAC[AND_FORALL_THM] THEN
    MAP_EVERY X_GEN_TAC [`w:A->real`; `i:num`; `j:num`] THEN
    REWRITE_TAC[TAUT `(a ==> p) /\ (a ==> q) <=> a ==> p /\ q`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `infinite_place_embedding (k:A ring) w IN complex_embeddings k`
    ASSUME_TAC THENL [ASM_SIMP_TAC[INFINITE_PLACE_EMBEDDING]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`infinite_adele_ring (k:A ring)`; `complex_ring`;
      `\z:(A->complex)->complex. z(infinite_place_embedding (k:A ring) w)`;
      `y:((A->complex)->complex)^2^2`] RING_MATRIX_MAP_INV) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_EVAL] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "bw" (MP_TAC o SPEC `w:A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC
     `ring_matrix_map
        (\z:(A->complex)->complex. z(infinite_place_embedding (k:A ring) w))
        (y:((A->complex)->complex)^2^2):complex^2^2`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        MATCH_MP_TAC CBDANN3_EVAL_GL THEN EXISTS_TAC `k:A ring` THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN(MP_TAC o SPECL [`i:num`; `j:num`])] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "rb" (MP_TAC o SPEC `w:A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `y:((A->complex)->complex)^2^2`; `rb:real`]
   CBDANN3_ENTRIES_IN_BOX) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `ring_matrix_inv (infinite_adele_ring (k:A ring))
       (y:((A->complex)->complex)^2^2)`; `rb:real`]
   CBDANN3_ENTRIES_IN_BOX) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]);;

(* Right translations under a right invariant measure.                       *)
let CBDANN3_INTEGRAL_RIGHT_TRANSLATE = prove
 (`!(G:B group) (m:B measure_space) (f:B->real^N) a.
     right_invariant_measure G m /\ a IN group_carrier G
     ==> measure_integral m (\x. f(group_mul G x a)) = measure_integral m f`,
  REWRITE_TAC[right_invariant_measure] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x:B. group_mul G x (a:B)`; `group_carrier (G:B group)`;
    `m:B measure_space`; `f:B->real^N`] MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ASM_SIMP_TAC[GROUP_MUL; o_DEF] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN REFL_TAC);;

(* The inclusion in GL2 of the infinite adeles is the first part of the      *)
(* inclusion in GL2 of the adeles: a continuous homomorphism.                *)
let CBDANN3_ARCH_INF_FST = prove
 (`!(k:A ring) (v:A->real) (d:complex^2^2).
     arch_inf_gl_incl_at k v d =
     ring_matrix_map FST (arch_gl_incl_at k v d)`,
  REWRITE_TAC[arch_inf_gl_incl_at; ring_matrix_map]);;

let CBDANN3_ARCH_INF_INCL_HOM = prove
 (`!(k:A ring) (v:A->real).
     number_field k /\
     v IN infinite_places k /\ ~(v IN real_infinite_places k)
     ==> group_homomorphism
           (general_linear_group complex_ring,
            general_linear_group(infinite_adele_ring k))
           (arch_inf_gl_incl_at k v) /\
         continuous_map
           (general_linear_topology complex_ring euclidean,
            general_linear_topology (infinite_adele_ring k)
              (infinite_adele_topology k))
           (arch_inf_gl_incl_at k v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `d:complex^2^2` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `d:complex^2^2`]
        CBDANN3_ARCH_INCL_FACTS) THEN
      ASM_SIMP_TAC[CR_GL2C_DET_NZ];
      REPEAT STRIP_TAC THEN REWRITE_TAC[CBDANN3_ARCH_INF_FST] THEN
      ASM_SIMP_TAC[CBDANN3_ARCH_GL_INCL_MUL; CR_GL2C_DET_NZ;
                   ADELICGL2_FST_SND_MATRIX; CBDANN3_ARCH_GL_INCL]];
    SUBGOAL_THEN
     `arch_inf_gl_incl_at (k:A ring) v =
      ring_matrix_map FST o arch_gl_incl_at k v`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; CBDANN3_ARCH_INF_FST]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC
     `general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
      ((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology` THEN
    ASM_SIMP_TAC[CBDANN3_ARCH_GL_INCL_CONTINUOUS;
                 CONTINUOUS_MAP_GL2_ADELE_ARCH]]);;

(* The value of a pure tensor at a left translate by the inclusion of h at   *)
(* the place v.                                                              *)
let CBDANN3_TENSOR_TRANSLATE = prove
 (`!(k:A ring) (v:A->real) (hh:(A->real)->complex^2^2->complex)
    (h:complex^2^2) (y:((A->complex)->complex)^2^2).
     number_field k /\
     v IN infinite_places k /\ ~(v IN real_infinite_places k) /\
     h IN group_carrier(general_linear_group complex_ring) /\
     y IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> cbd_arch_pure_tensor k hh
           (ring_matrix_mul (infinite_adele_ring k)
              (arch_inf_gl_incl_at k v h) y) =
         hh v (ring_matrix_mul complex_ring h
                 (ring_matrix_map (\z. z(infinite_place_embedding k v)) y)) *
         cproduct (infinite_places k DELETE v)
           (\w. hh w (ring_matrix_map
                        (\z. z(infinite_place_embedding k w)) y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `h:complex^2^2`;
    `y:((A->complex)->complex)^2^2`] CBDANN3_ARCH_INCL_MUL) THEN
  ASM_SIMP_TAC[CR_GL2C_DET_NZ] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `hh:(A->real)->complex^2^2->complex`;
    `ring_matrix_mul (infinite_adele_ring (k:A ring))
       (arch_inf_gl_incl_at k v h) (y:((A->complex)->complex)^2^2)`]
   CBDANN3_TENSOR_FACTOR) THEN
  ASM_REWRITE_TAC[INFINITE_ADELE_MATRIX_LAMBDA_EVAL] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `w:A->real` THEN
  REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `w:A->real`]
    CBDANN3_PLACE_EMBEDDING_EQ) THEN
  ASM_SIMP_TAC[INFINITE_PLACE_EMBEDDING]);;

(* One place: the Haar integral of a pure tensor is the Haar integral of     *)
(* the tensor with the bump at v times the integral of the factor at v.      *)
let CBDANN3_TENSOR_PEEL = prove
 (`!(k:A ring) (v:A->real) (hm:(complex^2^2)measure_space)
    (b:complex^2^2->real) (hh:(A->real)->complex^2^2->complex).
     number_field k /\
     v IN infinite_places k /\ ~(v IN real_infinite_places k) /\
     haar_measure (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean) hm /\
     continuous_map
       (general_linear_topology complex_ring euclidean,euclideanreal) b /\
     (?kb. compact_in (general_linear_topology complex_ring euclidean) kb /\
           !h. h IN group_carrier(general_linear_group complex_ring) /\
               ~(h IN kb)
               ==> b h = &0) /\
     measure_integral hm
       (\h. Cx(b(group_inv (general_linear_group complex_ring) h))) =
     Cx(&1) /\
     (!w. w IN infinite_places k
          ==> continuous_map
                (general_linear_topology complex_ring euclidean,euclidean)
                (hh w) /\
              ?kw. compact_in
                     (general_linear_topology complex_ring euclidean) kw /\
                   !x. x IN group_carrier(general_linear_group complex_ring) /\
                       ~(x IN kw)
                       ==> hh w x = Cx(&0))
     ==> measure_integral (arch_haar_gl2 k) (cbd_arch_pure_tensor k hh) =
         measure_integral (arch_haar_gl2 k)
           (cbd_arch_pure_tensor k
              (\w. if w = v then (\x. Cx(b x)) else hh w)) *
         measure_integral hm (hh v)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `hh:(A->real)->complex^2^2->complex`]
    CBDANN3_TENSOR_CONTINUOUS_COMPACT) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] CBDANN3_ARCH_INF_INCL_HOM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] CBDANN3_PLACE_FACTS) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CR_ARCH_HAAR_GL2) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CR_ARCH_HAAR_GL2_CARRIER) THEN
  SUBGOAL_THEN
   `second_countable
      (general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology k):
       (((A->complex)->complex)^2^2)topology) /\
    second_countable
      (general_linear_topology complex_ring euclidean:
       (complex^2^2)topology) /\
    right_invariant_measure (general_linear_group complex_ring)
      (hm:(complex^2^2)measure_space) /\
    measure_carrier hm = group_carrier(general_linear_group complex_ring)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT
     `(a /\ b) /\ (b ==> c /\ d) ==> a /\ b /\ c /\ d`) THEN
    CONJ_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY THEN
      ASM_SIMP_TAC[TOPSPACE_INFINITE_ADELE_TOPOLOGY; TOPSPACE_EUCLIDEAN;
                   COMPLEX_RING_CLAUSES; SECOND_COUNTABLE_EUCLIDEAN;
                   SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY];
      DISCH_TAC THEN
      MP_TAC(ISPECL
       [`complex_ring`;
        `general_linear_topology complex_ring euclidean:
         (complex^2^2)topology`;
        `hm:(complex^2^2)measure_space`]
       FIELD_GL2_HAAR_RIGHT_INV_INVARIANT) THEN
      ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
      SIMP_TAC[right_invariant_measure]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group(infinite_adele_ring (k:A ring)):
     (((A->complex)->complex)^2^2)group`;
    `general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology`;
    `arch_haar_gl2 (k:A ring)`;
    `general_linear_group complex_ring:(complex^2^2)group`;
    `general_linear_topology complex_ring euclidean:(complex^2^2)topology`;
    `hm:(complex^2^2)measure_space`;
    `arch_inf_gl_incl_at (k:A ring) v`;
    `ring_matrix_map
       (\z:(A->complex)->complex. z(infinite_place_embedding (k:A ring) v)):
     ((A->complex)->complex)^2^2->complex^2^2`;
    `b:complex^2^2->real`;
    `cbd_arch_pure_tensor (k:A ring) hh`]
   HAAR_MEASURE_INTEGRAL_SLICE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_SIMP_TAC[CBDANN3_EVAL_CONTINUOUS];
      REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
      MAP_EVERY X_GEN_TAC
       [`h:complex^2^2`; `y:((A->complex)->complex)^2^2`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `v:A->real`; `h:complex^2^2`;
        `y:((A->complex)->complex)^2^2`] CBDANN3_ARCH_INCL_MUL) THEN
      ASM_SIMP_TAC[CR_GL2C_DET_NZ]];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  GEN_REWRITE_TAC RAND_CONV [COMPLEX_MUL_SYM] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  MATCH_MP_TAC CBDANN3_MEASURE_INTEGRAL_EQ THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `measure_integral (hm:(complex^2^2)measure_space)
      (\h. cbd_arch_pure_tensor (k:A ring) hh
             (ring_matrix_mul (infinite_adele_ring k)
                (arch_inf_gl_incl_at k v h) y)) =
    measure_integral hm
      (\h. cproduct (infinite_places k DELETE v)
             (\w. hh w (ring_matrix_map
                          (\z. z(infinite_place_embedding k w)) y)) *
           hh v (ring_matrix_mul complex_ring h
                   (ring_matrix_map
                      (\z. z(infinite_place_embedding k v)) y)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CBDANN3_MEASURE_INTEGRAL_EQ THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `h:complex^2^2` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[CBDANN3_TENSOR_TRANSLATE] THEN
    MATCH_ACCEPT_TAC COMPLEX_MUL_SYM;
    ALL_TAC] THEN
  REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  MP_TAC(REWRITE_RULE[CONJUNCT2 GENERAL_LINEAR_GROUP] (ISPECL
   [`general_linear_group complex_ring:(complex^2^2)group`;
    `hm:(complex^2^2)measure_space`;
    `(hh:(A->real)->complex^2^2->complex) v`;
    `ring_matrix_map
       (\z:(A->complex)->complex. z(infinite_place_embedding (k:A ring) v))
       (y:((A->complex)->complex)^2^2):complex^2^2`]
   (INST_TYPE [`:2`,`:N`] CBDANN3_INTEGRAL_RIGHT_TRANSLATE))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CBDANN3_EVAL_GL THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`;
    `\w:A->real. if w = v then (\x:complex^2^2. Cx(b x)) else hh w`;
    `y:((A->complex)->complex)^2^2`] CBDANN3_TENSOR_FACTOR) THEN
  ASM_REWRITE_TAC[INFINITE_ADELE_MATRIX_LAMBDA_EVAL] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `cproduct (infinite_places (k:A ring) DELETE v)
      (\w. (if w = v then (\x:complex^2^2. Cx(b x)) else hh w)
           (ring_matrix_map (\z. z(infinite_place_embedding k w))
              (y:((A->complex)->complex)^2^2))) =
    cproduct (infinite_places k DELETE v)
      (\w. hh w (ring_matrix_map (\z. z(infinite_place_embedding k w)) y))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN SIMP_TAC[IN_DELETE]; ALL_TAC] THEN
  CONV_TAC COMPLEX_RING);;

(* All places of a finite set s, one after the other.                        *)
let CBDANN3_TENSOR_PEEL_SET = prove
 (`!(k:A ring) (hm:(complex^2^2)measure_space)
    (b:complex^2^2->real) (hh:(A->real)->complex^2^2->complex).
     number_field k /\ real_infinite_places k = {} /\
     haar_measure (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean) hm /\
     continuous_map
       (general_linear_topology complex_ring euclidean,euclideanreal) b /\
     (?kb. compact_in (general_linear_topology complex_ring euclidean) kb /\
           !h. h IN group_carrier(general_linear_group complex_ring) /\
               ~(h IN kb)
               ==> b h = &0) /\
     measure_integral hm
       (\h. Cx(b(group_inv (general_linear_group complex_ring) h))) =
     Cx(&1) /\
     (!w. w IN infinite_places k
          ==> continuous_map
                (general_linear_topology complex_ring euclidean,euclidean)
                (hh w) /\
              ?kw. compact_in
                     (general_linear_topology complex_ring euclidean) kw /\
                   !x. x IN group_carrier(general_linear_group complex_ring) /\
                       ~(x IN kw)
                       ==> hh w x = Cx(&0))
     ==> !s. FINITE s
             ==> s SUBSET infinite_places k
                 ==> measure_integral (arch_haar_gl2 k)
                       (cbd_arch_pure_tensor k hh) =
                     measure_integral (arch_haar_gl2 k)
                       (cbd_arch_pure_tensor k
                          (\w. if w IN s then (\x. Cx(b x)) else hh w)) *
                     cproduct s (\w. measure_integral hm (hh w))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[EMPTY_SUBSET; NOT_IN_EMPTY; CPRODUCT_CLAUSES;
                COMPLEX_MUL_RID; ETA_AX];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`v:A->real`; `s:(A->real)->bool`] THEN
  REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `hm:(complex^2^2)measure_space`;
    `b:complex^2^2->real`;
    `\w:A->real. if w IN s then (\x:complex^2^2. Cx(b x)) else hh w`]
   CBDANN3_TENSOR_PEEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN
    X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_CX THEN ASM_REWRITE_TAC[ETA_AX];
        FIRST_X_ASSUM(X_CHOOSE_THEN `kb:complex^2^2->bool` STRIP_ASSUME_TAC o
          check (is_exists o concl)) THEN
        EXISTS_TAC `kb:complex^2^2->bool` THEN ASM_SIMP_TAC[]];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(\w:A->real. if w = v then (\x:complex^2^2. Cx(b x))
                 else if w IN s then (\x. Cx(b x)) else hh w) =
    (\w. if w IN v INSERT s then (\x. Cx(b x)) else hh w)`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `w:A->real` THEN
    REWRITE_TAC[IN_INSERT] THEN
    ASM_CASES_TAC `w:A->real = v` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CPRODUCT_CLAUSES] THEN CONV_TAC COMPLEX_RING);;

let CBDANN3_TENSOR_EQ = prove
 (`!(k:A ring) (f1:(A->real)->complex^2^2->complex) f2.
     (!w. w IN infinite_places k ==> f1 w = f2 w)
     ==> cbd_arch_pure_tensor k f1 = cbd_arch_pure_tensor k f2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_arch_pure_tensor; FUN_EQ_THM] THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN ASM_SIMP_TAC[]);;

let CBDANN3_TENSOR_VALUE = prove
 (`!(k:A ring) (hh:(A->real)->complex^2^2->complex)
    (y:((A->complex)->complex)^2^2).
     y IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> cbd_arch_pure_tensor k hh y =
         cproduct (infinite_places k)
           (\w. hh w (ring_matrix_map
                        (\z. z(infinite_place_embedding k w)) y))`,
  SIMP_TAC[cbd_arch_pure_tensor; INFINITE_ADELE_MATRIX_LAMBDA_EVAL]);;

(* The product formula: the Haar integral of a pure tensor on GL2 of the     *)
(* infinite adeles is a constant times the product of the Haar integrals of  *)
(* its factors on GL2(C).                                                    *)
let CBDANN3_TENSOR_PRODUCT_FORMULA = prove
 (`!(k:A ring) (hm:(complex^2^2)measure_space).
     number_field k /\ real_infinite_places k = {} /\
     haar_measure (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean) hm
     ==> ?c0. !hh:(A->real)->complex^2^2->complex.
           (!w. w IN infinite_places k
                ==> continuous_map
                      (general_linear_topology complex_ring euclidean,
                       euclidean) (hh w) /\
                    ?kw. compact_in
                           (general_linear_topology complex_ring euclidean)
                           kw /\
                         !x. x IN group_carrier
                                    (general_linear_group complex_ring) /\
                             ~(x IN kw)
                             ==> hh w x = Cx(&0))
           ==> measure_integral (arch_haar_gl2 k)
                 (cbd_arch_pure_tensor k hh) =
               c0 * cproduct (infinite_places k)
                      (\w. measure_integral hm (hh w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`;
    `general_linear_topology complex_ring euclidean:(complex^2^2)topology`;
    `hm:(complex^2^2)measure_space`] FIELD_GL2_HAAR_RIGHT_INV_INVARIANT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY THEN
    REWRITE_TAC[TOPSPACE_EUCLIDEAN; COMPLEX_RING_CLAUSES;
                SECOND_COUNTABLE_EUCLIDEAN];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL
   [`general_linear_group complex_ring:(complex^2^2)group`;
    `general_linear_topology complex_ring euclidean:(complex^2^2)topology`;
    `hm:(complex^2^2)measure_space`] HAAR_MEASURE_BUMP_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:complex^2^2->real`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  EXISTS_TAC
   `measure_integral (arch_haar_gl2 (k:A ring))
      (cbd_arch_pure_tensor k (\w:A->real. (\x:complex^2^2. Cx(b x))))` THEN
  X_GEN_TAC `hh:(A->real)->complex^2^2->complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `hm:(complex^2^2)measure_space`; `b:complex^2^2->real`;
    `hh:(A->real)->complex^2^2->complex`] CBDANN3_TENSOR_PEEL_SET) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `infinite_places (k:A ring)`) THEN
  ASM_SIMP_TAC[FINITE_INFINITE_PLACES; SUBSET_REFL] THEN
  DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC CBDANN3_TENSOR_EQ THEN SIMP_TAC[]);;

(* The integrand of the convolution of two pure tensors is a pure tensor.    *)
let CBDANN3_TENSOR_CONV_INTEGRAND = prove
 (`!(k:A ring) (fw:(A->real)->complex^2^2->complex)
    (gw:(A->real)->complex^2^2->complex)
    (x:((A->complex)->complex)^2^2) (y:((A->complex)->complex)^2^2).
     number_field k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     y IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> cbd_arch_pure_tensor k fw y *
         cbd_arch_pure_tensor k gw
           (ring_matrix_mul (infinite_adele_ring k)
              (ring_matrix_inv (infinite_adele_ring k) y) x) =
         cbd_arch_pure_tensor k
           (\w u. fw w u *
                  gw w (ring_matrix_mul complex_ring
                          (ring_matrix_inv complex_ring u)
                          (ring_matrix_map
                             (\z. z(infinite_place_embedding k w)) x))) y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_INFINITE_PLACES) THEN
  SUBGOAL_THEN
   `ring_matrix_inv (infinite_adele_ring (k:A ring))
      (y:((A->complex)->complex)^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring k))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2
      GENERAL_LINEAR_GROUP)))] THEN
    MATCH_MP_TAC GROUP_INV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (infinite_adele_ring (k:A ring))
      (ring_matrix_inv (infinite_adele_ring k)
         (y:((A->complex)->complex)^2^2)) /\
    ring_matrix (infinite_adele_ring k)
      (x:((A->complex)->complex)^2^2)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[IN_GENERAL_LINEAR_GROUP]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CBDANN3_TENSOR_VALUE; RING_MATRIX_MUL_GENERAL_LINEAR_GROUP;
               GSYM CPRODUCT_MUL] THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[CBDANN3_MUL_COMPONENT; INFINITE_PLACE_EMBEDDING] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_MATRIX_MAP_INV THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_EVAL;
               INFINITE_PLACE_EMBEDDING]);;

(* The convolution of two pure tensors, at a point of GL2 of the infinite    *)
(* adeles: the constant of the product formula times the pure tensor of the  *)
(* convolutions on GL2(C).                                                   *)
let CBDANN3_TENSOR_CONVOLUTION = prove
 (`!(k:A ring) (hm:(complex^2^2)measure_space) (c0:complex)
    (fw:(A->real)->complex^2^2->complex)
    (gw:(A->real)->complex^2^2->complex)
    (x:((A->complex)->complex)^2^2).
     number_field k /\
     (!hh:(A->real)->complex^2^2->complex.
         (!w. w IN infinite_places k
              ==> continuous_map
                    (general_linear_topology complex_ring euclidean,
                     euclidean) (hh w) /\
                  ?kw. compact_in
                         (general_linear_topology complex_ring euclidean)
                         kw /\
                       !x. x IN group_carrier
                                  (general_linear_group complex_ring) /\
                           ~(x IN kw)
                           ==> hh w x = Cx(&0))
         ==> measure_integral (arch_haar_gl2 k)
               (cbd_arch_pure_tensor k hh) =
             c0 * cproduct (infinite_places k)
                    (\w. measure_integral hm (hh w))) /\
     (!w. w IN infinite_places k
          ==> smooth_compact_gl2c (fw w) /\ smooth_compact_gl2c (gw w)) /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> cbd_arch_convolution k
           (cbd_arch_pure_tensor k fw) (cbd_arch_pure_tensor k gw) x =
         c0 * cbd_arch_pure_tensor k
                (\w. cbd_real_gl2c_conv hm (fw w) (gw w)) x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pf")
    (CONJUNCTS_THEN2 (LABEL_TAC "cl") ASSUME_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_INFINITE_PLACES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CR_ARCH_HAAR_GL2_CARRIER) THEN
  ASM_REWRITE_TAC[cbd_arch_convolution] THEN
  REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  SUBGOAL_THEN
   `measure_integral (arch_haar_gl2 (k:A ring))
      (\y. cbd_arch_pure_tensor k fw y *
           cbd_arch_pure_tensor k gw
             (ring_matrix_mul (infinite_adele_ring k)
                (ring_matrix_inv (infinite_adele_ring k) y) x)) =
    measure_integral (arch_haar_gl2 k)
      (cbd_arch_pure_tensor k
         (\w u. fw w u *
                gw w (ring_matrix_mul complex_ring
                        (ring_matrix_inv complex_ring u)
                        (ring_matrix_map
                           (\z. z(infinite_place_embedding k w)) x))))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CBDANN3_MEASURE_INTEGRAL_EQ THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC CBDANN3_TENSOR_CONV_INTEGRAND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "pf" (MP_TAC o SPEC
   `\(w:A->real) (u:complex^2^2).
       (fw:(A->real)->complex^2^2->complex) w u *
       (gw:(A->real)->complex^2^2->complex) w
         (ring_matrix_mul complex_ring (ring_matrix_inv complex_ring u)
            (ring_matrix_map
               (\z. z(infinite_place_embedding (k:A ring) w))
               (x:((A->complex)->complex)^2^2)))`) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
    USE_THEN "cl" (MP_TAC o SPEC `w:A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CR_CONV_INTEGRAND_CONTINUOUS_C THEN
      ASM_REWRITE_TAC[ETA_AX];
      MP_TAC(ISPEC `(fw:(A->real)->complex^2^2->complex) w`
        CR_CONV_GL2C_SUPPORT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `kw:complex^2^2->bool` STRIP_ASSUME_TAC o
        CONJUNCT2) THEN
      EXISTS_TAC `kw:complex^2^2->bool` THEN
      ASM_SIMP_TAC[COMPLEX_MUL_LZERO]];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN
  ASM_REWRITE_TAC[cbd_arch_pure_tensor; cbd_real_gl2c_conv;
                  INFINITE_ADELE_MATRIX_LAMBDA_EVAL]);;


(* The integrand of the convolution of two pure tensors is integrable.       *)
let CBDANN3_TENSOR_CONV_INTEGRABLE = prove
 (`!(k:A ring) (fw:(A->real)->complex^2^2->complex)
    (gw:(A->real)->complex^2^2->complex)
    (x:((A->complex)->complex)^2^2).
     number_field k /\
     (!w. w IN infinite_places k
          ==> smooth_compact_gl2c (fw w) /\ smooth_compact_gl2c (gw w)) /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> measure_integrable (arch_haar_gl2 k)
           (\y. cbd_arch_pure_tensor k fw y *
                cbd_arch_pure_tensor k gw
                  (ring_matrix_mul (infinite_adele_ring k)
                     (ring_matrix_inv (infinite_adele_ring k) y) x))`,
  let ht =
   `\(w:A->real) (u:complex^2^2).
       (fw:(A->real)->complex^2^2->complex) w u *
       (gw:(A->real)->complex^2^2->complex) w
         (ring_matrix_mul complex_ring (ring_matrix_inv complex_ring u)
            (ring_matrix_map
               (\z. z(infinite_place_embedding (k:A ring) w))
               (x:((A->complex)->complex)^2^2)))` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "cl") ASSUME_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CR_ARCH_HAAR_GL2_CARRIER) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CR_ARCH_HAAR_GL2) THEN
  REWRITE_TAC[haar_measure] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; ht] CBDANN3_TENSOR_CONTINUOUS_COMPACT) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
    USE_THEN "cl" (MP_TAC o SPEC `w:A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CR_CONV_INTEGRAND_CONTINUOUS_C THEN
      ASM_REWRITE_TAC[ETA_AX];
      MP_TAC(ISPEC `(fw:(A->real)->complex^2^2->complex) w`
        CR_CONV_GL2C_SUPPORT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `kw:complex^2^2->bool` STRIP_ASSUME_TAC o
        CONJUNCT2) THEN
      EXISTS_TAC `kw:complex^2^2->bool` THEN
      ASM_SIMP_TAC[COMPLEX_MUL_LZERO]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `kt:((A->complex)->complex)^2^2->bool`
       STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`arch_haar_gl2 (k:A ring)`;
    `\y. cbd_arch_pure_tensor (k:A ring) fw y *
         cbd_arch_pure_tensor k gw
           (ring_matrix_mul (infinite_adele_ring k)
              (ring_matrix_inv (infinite_adele_ring k) y)
              (x:((A->complex)->complex)^2^2))`;
    mk_comb(`cbd_arch_pure_tensor (k:A ring)`,ht)]
   MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC CBDANN3_TENSOR_CONV_INTEGRAND THEN ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
  MATCH_MP_TAC RADON_MEASURE_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT THEN
  MAP_EVERY EXISTS_TAC
   [`general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology`;
    `kt:((A->complex)->complex)^2^2->bool`] THEN
  ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY]);;
(* The wave operator and the convolution depend only on the values of their  *)
(* arguments on GL2 of the infinite adeles.                                  *)
let CBDANN3_WAVE_AGREE = prove
 (`!(k:A ring) (v:A->real) (c:real) (r:real)
    (fa:((A->complex)->complex)^2^2->complex)
    (fb:((A->complex)->complex)^2^2->complex).
     v IN infinite_places k /\ ~(v IN real_infinite_places k) /\
     (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> fa y = fb y)
     ==> cbd_arch_wave k v c r fa = cbd_arch_wave k v c r fb`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN
  REWRITE_TAC[cbd_arch_wave] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `m:complex^2^2` THEN BETA_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC CBDANN3_SPLICE_IN_GL THEN ASM_REWRITE_TAC[]);;

let CBDANN3_CONVOLUTION_AGREE = prove
 (`!(k:A ring)
    (fa:((A->complex)->complex)^2^2->complex)
    (fa':((A->complex)->complex)^2^2->complex)
    (fb:((A->complex)->complex)^2^2->complex)
    (fb':((A->complex)->complex)^2^2->complex).
     number_field k /\
     (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> fa y = fa' y) /\
     (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> fb y = fb' y)
     ==> cbd_arch_convolution k fa fb = cbd_arch_convolution k fa' fb'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_arch_convolution; FUN_EQ_THM] THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC CBDANN3_MEASURE_INTEGRAL_EQ THEN
  ASM_SIMP_TAC[CR_ARCH_HAAR_GL2_CARRIER] THEN
  X_GEN_TAC `y:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]);;

(* An accepted factor agrees on GL2 of the infinite adeles with a finite sum *)
(* of pure tensors of functions of the class (one place: its slice at the    *)
(* identity).                                                                *)
let CBDANN3_ACCEPTED_REP = prove
 (`!(k:A ring) (fa:((A->complex)->complex)^2^2->complex).
     number_field k /\ real_infinite_places k = {} /\
     fa IN cbd_arch_accepted k
     ==> ?(n:num) fj.
           (!q w. q < n /\ w IN infinite_places k
                  ==> smooth_compact_gl2c (fj q w) /\
                      cbd_real_u2_bi_invariant (fj q w)) /\
           (!y. y IN group_carrier
                      (general_linear_group(infinite_adele_ring k))
                ==> fa y =
                    vsum {q | q < n}
                         (\q. cbd_arch_pure_tensor k (fj q) y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(fa:((A->complex)->complex)^2^2->complex) IN cbd_arch_accepted k`
  MP_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[cbd_arch_accepted; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN STRIP_TAC THENL
   [SUBGOAL_THEN
     `(w:A->real) IN infinite_places k /\ ~(w IN real_infinite_places k)`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_SING; NOT_IN_EMPTY]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_1 (infinite_adele_ring (k:A ring)):
      ((A->complex)->complex)^2^2 IN
      group_carrier(general_linear_group(infinite_adele_ring k))`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP));
                  GROUP_ID];
      ALL_TAC] THEN
    X_CHOOSE_THEN `sl:complex^2^2->complex` (LABEL_TAC "slice")
     (ISPECL
       [`k:A ring`; `w:A->real`;
        `fa:((A->complex)->complex)^2^2->complex`;
        `ring_matrix_1 (infinite_adele_ring (k:A ring)):
         ((A->complex)->complex)^2^2`] CBDANN3_SLICE_EXISTS) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `w:A->real`; `fa:((A->complex)->complex)^2^2->complex`;
      `ring_matrix_1 (infinite_adele_ring (k:A ring)):
       ((A->complex)->complex)^2^2`; `sl:complex^2^2->complex`]
     CBDANN3_SLICE_CLASS) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`1`; `\(q:num) (w':A->real). (sl:complex^2^2->complex)`] THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
    REWRITE_TAC[ARITH_RULE `q < 1 <=> q = 0`; SING_GSPEC; VSUM_SING] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP CBDANN3_TENSOR_VALUE th]) THEN
    SUBGOAL_THEN `infinite_places (k:A ring) = {w}`
     (fun th -> REWRITE_TAC[th; CPRODUCT_SING])
    THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC CBDANN3_SLICE_AT THEN
    EXISTS_TAC
     `ring_matrix_1 (infinite_adele_ring (k:A ring)):
      ((A->complex)->complex)^2^2` THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `s:A->complex` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `s:A->complex`] CBDANN3_EMBEDDING_PLACE) THEN
    ASM_REWRITE_TAC[IN_SING] THEN ASM_SMT_TAC[];
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [cbd_arch_tensors]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
    MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `fj:num->(A->real)->complex^2^2->complex` THEN SIMP_TAC[]]);;

let CBDANN3_DIVMOD_LT = prove
 (`!j n1 n2. j < n1 * n2 ==> j DIV n2 < n1 /\ j MOD n2 < n2`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `n2 = 0` THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; LT] THEN
  ASM_SIMP_TAC[RDIV_LT_EQ; MOD_LT_EQ] THEN ARITH_TAC);;

(* A constant goes into the factor of a pure tensor at one place.            *)
let CBDANN3_TENSOR_CMUL = prove
 (`!(k:A ring) (v0:A->real) (c0:complex)
    (hh:(A->real)->complex^2^2->complex)
    (x:((A->complex)->complex)^2^2).
     number_field k /\ v0 IN infinite_places k
     ==> c0 * cbd_arch_pure_tensor k hh x =
         cbd_arch_pure_tensor k
           (\w. if w = v0 then (\m. c0 * hh v0 m) else hh w) x`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC
   `(x:((A->complex)->complex)^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))`
  THENL
   [ALL_TAC; ASM_REWRITE_TAC[cbd_arch_pure_tensor; COMPLEX_MUL_RZERO]] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v0:A->real`; `hh:(A->real)->complex^2^2->complex`;
    `x:((A->complex)->complex)^2^2`] CBDANN3_TENSOR_FACTOR) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v0:A->real`;
    `\w:A->real.
        if w = v0
        then (\m:complex^2^2.
                (c0:complex) *
                (hh:(A->real)->complex^2^2->complex) v0 m)
        else hh w`;
    `x:((A->complex)->complex)^2^2`] CBDANN3_TENSOR_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN SIMP_TAC[IN_DELETE]);;

(* A number field has an infinite place.                                     *)
let CBDANN3_PLACE_EXISTS = prove
 (`!k:A ring. number_field k ==> ?v:A->real. v IN infinite_places k`,
  GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_NONEMPTY) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; infinite_places] THEN
  DISCH_THEN(X_CHOOSE_TAC `s:A->complex`) THEN
  EXISTS_TAC `(\em:A->complex. \x. norm(em x)) s` THEN
  MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]);;

(* The convolution of two finite sums of pure tensors is a finite sum of     *)
(* pure tensors: the convolutions on GL2(C) place by place, the constant of  *)
(* the product formula put into the factor at v0.                            *)
let CBDANN3_CONVOLUTION_SUMS = prove
 (`!(k:A ring) (hm:(complex^2^2)measure_space) (c0:complex) (v0:A->real)
    (n1:num) (n2:num)
    (f1:num->(A->real)->complex^2^2->complex)
    (f2:num->(A->real)->complex^2^2->complex).
     number_field k /\
     (!hh:(A->real)->complex^2^2->complex.
         (!w. w IN infinite_places k
              ==> continuous_map
                    (general_linear_topology complex_ring euclidean,
                     euclidean) (hh w) /\
                  ?kw. compact_in
                         (general_linear_topology complex_ring euclidean)
                         kw /\
                       !x. x IN group_carrier
                                  (general_linear_group complex_ring) /\
                           ~(x IN kw)
                           ==> hh w x = Cx(&0))
         ==> measure_integral (arch_haar_gl2 k)
               (cbd_arch_pure_tensor k hh) =
             c0 * cproduct (infinite_places k)
                    (\w. measure_integral hm (hh w))) /\
     v0 IN infinite_places k /\
     (!p w. p < n1 /\ w IN infinite_places k
            ==> smooth_compact_gl2c (f1 p w)) /\
     (!q w. q < n2 /\ w IN infinite_places k
            ==> smooth_compact_gl2c (f2 q w))
     ==> cbd_arch_convolution k
           (\y. vsum {p | p < n1} (\p. cbd_arch_pure_tensor k (f1 p) y))
           (\y. vsum {q | q < n2} (\q. cbd_arch_pure_tensor k (f2 q) y)) =
         (\x. vsum {j | j < n1 * n2}
                (\j. cbd_arch_pure_tensor k
                       (\w. if w = v0
                            then (\m. c0 *
                                      cbd_real_gl2c_conv hm
                                        (f1 (j DIV n2) v0)
                                        (f2 (j MOD n2) v0) m)
                            else cbd_real_gl2c_conv hm
                                   (f1 (j DIV n2) w) (f2 (j MOD n2) w))
                       x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pf")
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "c1") (LABEL_TAC "c2"))))) THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN
  ASM_CASES_TAC
   `(x:((A->complex)->complex)^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))`
  THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[cbd_arch_convolution; cbd_arch_pure_tensor;
                    GSYM COMPLEX_VEC_0; VSUM_0]] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CR_ARCH_HAAR_GL2_CARRIER) THEN
  ASM_REWRITE_TAC[cbd_arch_convolution] THEN
  REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  SUBGOAL_THEN
   `!y. vsum {p | p < n1} (\p. cbd_arch_pure_tensor (k:A ring) (f1 p) y) *
        vsum {q | q < n2}
          (\q. cbd_arch_pure_tensor k (f2 q)
                 (ring_matrix_mul (infinite_adele_ring k)
                    (ring_matrix_inv (infinite_adele_ring k) y)
                    (x:((A->complex)->complex)^2^2))) =
        vsum {j | j < n1 * n2}
          (\j. cbd_arch_pure_tensor k (f1 (j DIV n2)) y *
               cbd_arch_pure_tensor k (f2 (j MOD n2))
                 (ring_matrix_mul (infinite_adele_ring k)
                    (ring_matrix_inv (infinite_adele_ring k) y) x))`
  (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `y:((A->complex)->complex)^2^2` THEN
    MP_TAC(ISPECL
     [`\(p:num) (q:num).
          cbd_arch_pure_tensor (k:A ring) (f1 p)
            (y:((A->complex)->complex)^2^2) *
          cbd_arch_pure_tensor k (f2 q)
            (ring_matrix_mul (infinite_adele_ring k)
               (ring_matrix_inv (infinite_adele_ring k) y)
               (x:((A->complex)->complex)^2^2))`;
      `n2:num`; `n1:num`] VSUM_DOUBLE_LT) THEN
    REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SIMP_TAC[VSUM_COMPLEX_LMUL; VSUM_COMPLEX_RMUL; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`arch_haar_gl2 (k:A ring)`;
    `\(j:num) (y:((A->complex)->complex)^2^2).
        cbd_arch_pure_tensor (k:A ring) (f1 (j DIV n2)) y *
        cbd_arch_pure_tensor k (f2 (j MOD n2))
          (ring_matrix_mul (infinite_adele_ring k)
             (ring_matrix_inv (infinite_adele_ring k) y)
             (x:((A->complex)->complex)^2^2))`;
    `{j:num | j < n1 * n2}`] MEASURE_INTEGRAL_VSUM) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDANN3_DIVMOD_LT) THEN
    MATCH_MP_TAC CBDANN3_TENSOR_CONV_INTEGRABLE THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDANN3_DIVMOD_LT) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `hm:(complex^2^2)measure_space`; `c0:complex`;
    `(f1:num->(A->real)->complex^2^2->complex) (j DIV n2)`;
    `(f2:num->(A->real)->complex^2^2->complex) (j MOD n2)`;
    `x:((A->complex)->complex)^2^2`] CBDANN3_TENSOR_CONVOLUTION) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "pf" ACCEPT_TAC;
      X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[cbd_arch_convolution] THEN
  REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v0:A->real`; `c0:complex`;
    `\w:A->real.
        cbd_real_gl2c_conv hm
          ((f1:num->(A->real)->complex^2^2->complex) (j DIV n2) w)
          ((f2:num->(A->real)->complex^2^2->complex) (j MOD n2) w)`;
    `x:((A->complex)->complex)^2^2`] CBDANN3_TENSOR_CMUL) THEN
  ASM_REWRITE_TAC[]);;

(* A finite sum of pure tensors of functions of the class is an accepted     *)
(* factor (with LS_ARCH_TENSOR).                                             *)
let CBDANN3_TENSOR_SUM_ACCEPTED = prove
 (`!(k:A ring) (n:num) (gj:num->(A->real)->complex^2^2->complex).
     number_field k /\ real_infinite_places k = {} /\
     (!q w. q < n /\ w IN infinite_places k
            ==> smooth_compact_gl2c (gj q w) /\
                cbd_real_u2_bi_invariant (gj q w))
     ==> (\y. vsum {q | q < n} (\q. cbd_arch_pure_tensor k (gj q) y)) IN
         cbd_arch_accepted k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[cbd_arch_accepted; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `cbd_ktypes (k:A ring)`;
      `\q:num. cbd_arch_pure_tensor (k:A ring)
                 ((gj:num->(A->real)->complex^2^2->complex) q)`;
      `n:num`] CBDANN3_ARCH_ALGEBRA_VSUM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `(gj:num->(A->real)->complex^2^2->complex) q`]
     LS_ARCH_TENSOR) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`;
      `\q:num. cbd_arch_pure_tensor (k:A ring)
                 ((gj:num->(A->real)->complex^2^2->complex) q)`;
      `n:num`] CBDANN3_ARCH_BI_INVARIANT_VSUM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `(gj:num->(A->real)->complex^2^2->complex) q`]
     LS_ARCH_TENSOR) THEN
    ASM_SIMP_TAC[];
    DISJ2_TAC THEN REWRITE_TAC[cbd_arch_tensors; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC
     [`n:num`; `gj:num->(A->real)->complex^2^2->complex`] THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* PART 12. Dilations and convolutions on GL2(C); the two                    *)
(* statements on convolutions of accepted factors.                           *)
(* ========================================================================= *)

(* Scalar matrices: multiplication is the dilation of the entries, which     *)
(* commutes with multiplication on the left and with inversion.              *)
let CBDANN3_SCALAR_MUL = prove
 (`!(s:complex) (x:complex^2^2).
     ring_matrix_mul complex_ring (ring_mat2 s (Cx(&0)) (Cx(&0)) s) x =
     ring_matrix_map (\z. s * z) x`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; RING_MATRIX_MAP_MAT2;
              COMPLEX_RING_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC COMPLEX_RING);;

let CBDANN3_SCALE_MUL = prove
 (`!(s:complex) (a:complex^2^2) (m:complex^2^2).
     ring_matrix_mul complex_ring a (ring_matrix_map (\z. s * z) m) =
     ring_matrix_map (\z. s * z) (ring_matrix_mul complex_ring a m)`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; RING_MATRIX_MAP_MAT2;
              COMPLEX_RING_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC COMPLEX_RING);;

let CBDANN3_SCALE_INV_MUL = prove
 (`!(s:complex) (x:complex^2^2) (m:complex^2^2).
     ~(s = Cx(&0)) /\
     x IN group_carrier(general_linear_group complex_ring)
     ==> ring_matrix_mul complex_ring
           (ring_matrix_inv complex_ring (ring_matrix_map (\z. s * z) x))
           (ring_matrix_map (\z. s * z) m) =
         ring_matrix_mul complex_ring (ring_matrix_inv complex_ring x) m`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2;
              RING_MATRIX_MAP_MAT2; COMPLEX_RING_MATRIX_INV_MAT2;
              COMPLEX_RING_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
  REPEAT GEN_TAC THEN CONV_TAC COMPLEX_FIELD);;

(* A dilation of the argument of a convolution goes to the right factor      *)
(* (scalars are central) and to the left factor (left invariance).           *)
let CBDANN3_CONV_SCALE_RIGHT = prove
 (`!(hm:(complex^2^2)measure_space) (ph:complex^2^2->complex)
    (ps:complex^2^2->complex) (r:real) (m:complex^2^2).
     cbd_real_gl2c_conv hm ph ps ((lambda i j. Cx r * m$i$j):complex^2^2) =
     cbd_real_gl2c_conv hm ph
       (\u. ps((lambda i j. Cx r * u$i$j):complex^2^2)) m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_real_gl2c_conv; CBDANN3_SCALE_MAP] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `y:complex^2^2` THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[CBDANN3_SCALE_MUL]);;

let CBDANN3_CONV_SCALE_LEFT = prove
 (`!(hm:(complex^2^2)measure_space) (ph:complex^2^2->complex)
    (ps:complex^2^2->complex) (r:real) (m:complex^2^2).
     haar_measure (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean) hm /\ &0 < r
     ==> cbd_real_gl2c_conv hm ph ps
           ((lambda i j. Cx r * m$i$j):complex^2^2) =
         cbd_real_gl2c_conv hm
           (\u. ph((lambda i j. Cx r * u$i$j):complex^2^2)) ps m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[cbd_real_gl2c_conv; CBDANN3_SCALE_MAP] THEN
  MP_TAC(ISPECL
   [`general_linear_group complex_ring:(complex^2^2)group`;
    `general_linear_topology complex_ring euclidean:(complex^2^2)topology`;
    `hm:(complex^2^2)measure_space`;
    `\y:complex^2^2.
        (ph:complex^2^2->complex) y *
        (ps:complex^2^2->complex)
          (ring_matrix_mul complex_ring (ring_matrix_inv complex_ring y)
             (ring_matrix_map (\z. Cx r * z) (m:complex^2^2)))`;
    `ring_mat2 (Cx r) (Cx(&0)) (Cx(&0)) (Cx r):complex^2^2`]
   HAAR_MEASURE_INTEGRAL_LEFT_TRANSLATE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_COMPLEX_MAT2; COMPLEX_MUL_RZERO;
                    COMPLEX_SUB_RZERO; COMPLEX_ENTIRE; CX_INJ] THEN
    ASM_REAL_ARITH_TAC;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC CBDANN3_MEASURE_INTEGRAL_EQ THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
             CONJUNCT2) THEN
  REWRITE_TAC[left_invariant_measure] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  X_GEN_TAC `y:complex^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP; CBDANN3_SCALAR_MUL] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC CBDANN3_SCALE_INV_MUL THEN
  ASM_REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC);;

(* The convolution of two factors that agree on GL2 of the infinite adeles   *)
(* with finite sums of pure tensors.                                         *)
let CBDANN3_CONVOLUTION_REP = prove
 (`!(k:A ring) (hm:(complex^2^2)measure_space) (c0:complex) (v0:A->real)
    (n1:num) (n2:num)
    (f1:num->(A->real)->complex^2^2->complex)
    (f2:num->(A->real)->complex^2^2->complex)
    (fa:((A->complex)->complex)^2^2->complex)
    (fb:((A->complex)->complex)^2^2->complex).
     number_field k /\
     (!hh:(A->real)->complex^2^2->complex.
         (!w. w IN infinite_places k
              ==> continuous_map
                    (general_linear_topology complex_ring euclidean,
                     euclidean) (hh w) /\
                  ?kw. compact_in
                         (general_linear_topology complex_ring euclidean)
                         kw /\
                       !x. x IN group_carrier
                                  (general_linear_group complex_ring) /\
                           ~(x IN kw)
                           ==> hh w x = Cx(&0))
         ==> measure_integral (arch_haar_gl2 k)
               (cbd_arch_pure_tensor k hh) =
             c0 * cproduct (infinite_places k)
                    (\w. measure_integral hm (hh w))) /\
     v0 IN infinite_places k /\
     (!p w. p < n1 /\ w IN infinite_places k
            ==> smooth_compact_gl2c (f1 p w)) /\
     (!q w. q < n2 /\ w IN infinite_places k
            ==> smooth_compact_gl2c (f2 q w)) /\
     (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> fa y = vsum {p | p < n1}
                          (\p. cbd_arch_pure_tensor k (f1 p) y)) /\
     (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> fb y = vsum {q | q < n2}
                          (\q. cbd_arch_pure_tensor k (f2 q) y))
     ==> cbd_arch_convolution k fa fb =
         (\x. vsum {j | j < n1 * n2}
                (\j. cbd_arch_pure_tensor k
                       (\w. if w = v0
                            then (\m. c0 *
                                      cbd_real_gl2c_conv hm
                                        (f1 (j DIV n2) v0)
                                        (f2 (j MOD n2) v0) m)
                            else cbd_real_gl2c_conv hm
                                   (f1 (j DIV n2) w) (f2 (j MOD n2) w))
                       x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `fa:((A->complex)->complex)^2^2->complex`;
    `\y:((A->complex)->complex)^2^2.
        vsum {p | p < n1}
             (\p. cbd_arch_pure_tensor (k:A ring)
                    ((f1:num->(A->real)->complex^2^2->complex) p) y)`;
    `fb:((A->complex)->complex)^2^2->complex`;
    `\y:((A->complex)->complex)^2^2.
        vsum {q | q < n2}
             (\q. cbd_arch_pure_tensor (k:A ring)
                    ((f2:num->(A->real)->complex^2^2->complex) q) y)`]
   CBDANN3_CONVOLUTION_AGREE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC CBDANN3_CONVOLUTION_SUMS THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* The factors of the pure tensors of CBDANN3_CONVOLUTION_REP are in the     *)
(* class.                                                                    *)
let CBDANN3_CONV_FAMILY_CLASS = prove
 (`!(k:A ring) (hm:(complex^2^2)measure_space) (c0:complex) (v0:A->real)
    (n1:num) (n2:num)
    (f1:num->(A->real)->complex^2^2->complex)
    (f2:num->(A->real)->complex^2^2->complex).
     haar_measure (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean) hm /\
     (!p w. p < n1 /\ w IN infinite_places k
            ==> smooth_compact_gl2c (f1 p w) /\
                cbd_real_u2_bi_invariant (f1 p w)) /\
     (!q w. q < n2 /\ w IN infinite_places k
            ==> smooth_compact_gl2c (f2 q w) /\
                cbd_real_u2_bi_invariant (f2 q w))
     ==> !j w. j < n1 * n2 /\ w IN infinite_places k
               ==> smooth_compact_gl2c
                     (if w = v0
                      then (\m. c0 *
                                cbd_real_gl2c_conv hm
                                  (f1 (j DIV n2) v0) (f2 (j MOD n2) v0) m)
                      else cbd_real_gl2c_conv hm
                             (f1 (j DIV n2) w) (f2 (j MOD n2) w)) /\
                   cbd_real_u2_bi_invariant
                     (if w = v0
                      then (\m. c0 *
                                cbd_real_gl2c_conv hm
                                  (f1 (j DIV n2) v0) (f2 (j MOD n2) v0) m)
                      else cbd_real_gl2c_conv hm
                             (f1 (j DIV n2) w) (f2 (j MOD n2) w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `w:A->real`] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDANN3_DIVMOD_LT) THEN
  MP_TAC(ISPECL
   [`hm:(complex^2^2)measure_space`;
    `(f1:num->(A->real)->complex^2^2->complex) (j DIV n2) w`;
    `(f2:num->(A->real)->complex^2^2->complex) (j MOD n2) w`]
   CR_CONV_CLASS_C) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `w:A->real = v0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC CBDANN3_CLASS_CMUL THEN ASM_REWRITE_TAC[ETA_AX];
    ASM_REWRITE_TAC[]]);;

(* The convolution of two accepted factors is an accepted factor.            *)
let ANN_ARCH_CONVOLUTION_ACCEPTED = prove
 (`!(k:A ring) (fa:((A->complex)->complex)^2^2->complex)
    (fb:((A->complex)->complex)^2^2->complex).
     number_field k /\ real_infinite_places k = {} /\
     fa IN cbd_arch_accepted k /\ fb IN cbd_arch_accepted k
     ==> cbd_arch_convolution k fa fb IN cbd_arch_accepted k`,
  let bq =
   `\(j:num) (w:A->real).
       if w = v0
       then (\m:complex^2^2.
               c0 * cbd_real_gl2c_conv hm
                      ((f1:num->(A->real)->complex^2^2->complex)
                         (j DIV n2) v0)
                      ((f2:num->(A->real)->complex^2^2->complex)
                         (j MOD n2) v0) m)
       else cbd_real_gl2c_conv hm (f1 (j DIV n2) w) (f2 (j MOD n2) w)` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `fb:((A->complex)->complex)^2^2->complex`]
    CBDANN3_ACCEPTED_REP) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n2:num` (X_CHOOSE_THEN
    `f2:num->(A->real)->complex^2^2->complex`
    (CONJUNCTS_THEN2 (LABEL_TAC "c2") (LABEL_TAC "r2")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `fa:((A->complex)->complex)^2^2->complex`]
    CBDANN3_ACCEPTED_REP) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n1:num` (X_CHOOSE_THEN
    `f1:num->(A->real)->complex^2^2->complex`
    (CONJUNCTS_THEN2 (LABEL_TAC "c1") (LABEL_TAC "r1")))) THEN
  X_CHOOSE_TAC `hm:(complex^2^2)measure_space`
    EXISTS_HAAR_MEASURE_GL2_COMPLEX THEN
  MP_TAC(ISPECL [`k:A ring`; `hm:(complex^2^2)measure_space`]
    CBDANN3_TENSOR_PRODUCT_FORMULA) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:complex` (LABEL_TAC "pf")) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `v0:A->real` o MATCH_MP CBDANN3_PLACE_EXISTS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `hm:(complex^2^2)measure_space`; `c0:complex`; `v0:A->real`;
    `n1:num`; `n2:num`; `f1:num->(A->real)->complex^2^2->complex`;
    `f2:num->(A->real)->complex^2^2->complex`;
    `fa:((A->complex)->complex)^2^2->complex`;
    `fb:((A->complex)->complex)^2^2->complex`] CBDANN3_CONVOLUTION_REP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "pf" ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      USE_THEN "r1" ACCEPT_TAC;
      USE_THEN "r2" ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `(n1:num) * n2`; bq] CBDANN3_TENSOR_SUM_ACCEPTED) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC CBDANN3_CONV_FAMILY_CLASS THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "c1" ACCEPT_TAC;
      USE_THEN "c2" ACCEPT_TAC]]);;

(* The wave operator on a factor that agrees on GL2 of the infinite adeles   *)
(* with a finite sum of pure tensors; the new factors are in the class.      *)
let CBDANN3_WAVE_REP = prove
 (`!(k:A ring) (v:A->real) (c:real) (r:real) (n:num)
    (fj:num->(A->real)->complex^2^2->complex)
    (fa:((A->complex)->complex)^2^2->complex).
     number_field k /\ real_infinite_places k = {} /\
     v IN infinite_places k /\
     (!q w. q < n /\ w IN infinite_places k
            ==> smooth_compact_gl2c (fj q w) /\
                cbd_real_u2_bi_invariant (fj q w)) /\
     (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> fa y = vsum {q | q < n}
                          (\q. cbd_arch_pure_tensor k (fj q) y))
     ==> cbd_arch_wave k v c r fa =
         (\y. vsum {q | q < n}
                (\q. cbd_arch_pure_tensor k
                       (\w. if w = v
                            then (\m. cbd_real_wave c (fj q v)
                                        ((lambda i j. Cx r * m$i$j)
                                         :complex^2^2))
                            else fj q w) y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `c:real`; `r:real`;
    `fa:((A->complex)->complex)^2^2->complex`;
    `\y:((A->complex)->complex)^2^2.
        vsum {q | q < n}
             (\q. cbd_arch_pure_tensor (k:A ring)
                    ((fj:num->(A->real)->complex^2^2->complex) q) y)`]
   CBDANN3_WAVE_AGREE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[NOT_IN_EMPTY];
      REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `c:real`; `r:real`; `n:num`;
    `fj:num->(A->real)->complex^2^2->complex`;
    `\(q:num) (w:A->real).
        if w = v
        then (\m:complex^2^2.
                cbd_real_wave c
                  ((fj:num->(A->real)->complex^2^2->complex) q v)
                  ((lambda i j. Cx r * m$i$j):complex^2^2))
        else fj q w`;
    `\y:((A->complex)->complex)^2^2.
        vsum {q | q < n}
             (\q. cbd_arch_pure_tensor (k:A ring)
                    ((fj:num->(A->real)->complex^2^2->complex) q) y)`]
   CBDANN3_WAVE_TENSORS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let CBDANN3_WAVE_FAMILY_CLASS = prove
 (`!(k:A ring) (v:A->real) (c:real) (r:real) (n:num)
    (fj:num->(A->real)->complex^2^2->complex).
     &0 < r /\ v IN infinite_places k /\
     (!q w. q < n /\ w IN infinite_places k
            ==> smooth_compact_gl2c (fj q w) /\
                cbd_real_u2_bi_invariant (fj q w))
     ==> !q w. q < n /\ w IN infinite_places k
               ==> smooth_compact_gl2c
                     (if w = v
                      then (\m. cbd_real_wave c (fj q v)
                                  ((lambda i j. Cx r * m$i$j):complex^2^2))
                      else fj q w) /\
                   cbd_real_u2_bi_invariant
                     (if w = v
                      then (\m. cbd_real_wave c (fj q v)
                                  ((lambda i j. Cx r * m$i$j):complex^2^2))
                      else fj q w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `w:A->real`] THEN STRIP_TAC THEN
  COND_CASES_TAC THENL
   [MATCH_MP_TAC CBDANN3_SCALE_CLASS THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`c:real`; `(fj:num->(A->real)->complex^2^2->complex) q v`]
     CR_WAVE_CLASS) THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[]]);;

(* The factor at v of the wave of a convolution: the wave operator read at   *)
(* r times the argument goes to either factor of the convolution on GL2(C).  *)
let CBDANN3_WAVE_CONV_FACTOR = prove
 (`!(hm:(complex^2^2)measure_space) (c:real) (r:real) (c0:complex)
    (ph:complex^2^2->complex) (ps:complex^2^2->complex).
     haar_measure (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean) hm /\ &0 < r /\
     smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph /\
     smooth_compact_gl2c ps /\ cbd_real_u2_bi_invariant ps
     ==> (\m. cbd_real_wave c (\m. c0 * cbd_real_gl2c_conv hm ph ps m)
                ((lambda i j. Cx r * m$i$j):complex^2^2)) =
         (\m. c0 * cbd_real_gl2c_conv hm
                     (\m. cbd_real_wave c ph
                            ((lambda i j. Cx r * m$i$j):complex^2^2))
                     ps m) /\
         (\m. cbd_real_wave c (\m. c0 * cbd_real_gl2c_conv hm ph ps m)
                ((lambda i j. Cx r * m$i$j):complex^2^2)) =
         (\m. c0 * cbd_real_gl2c_conv hm ph
                     (\m. cbd_real_wave c ps
                            ((lambda i j. Cx r * m$i$j):complex^2^2))
                     m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`hm:(complex^2^2)measure_space`; `ph:complex^2^2->complex`;
    `ps:complex^2^2->complex`] CR_CONV_CLASS_C) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`c:real`;
    `cbd_real_gl2c_conv hm (ph:complex^2^2->complex)
       (ps:complex^2^2->complex)`; `c0:complex`] CBDANN3_WAVE_CMUL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`hm:(complex^2^2)measure_space`; `c:real`; `ph:complex^2^2->complex`;
    `ps:complex^2^2->complex`] CR_WAVE_CONVOLUTION) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "wl") (LABEL_TAC "wr"))] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN CONJ_TAC THEN
  X_GEN_TAC `m:complex^2^2` THEN AP_TERM_TAC THENL
   [USE_THEN "wl" SUBST1_TAC THEN
    MATCH_MP_TAC CBDANN3_CONV_SCALE_LEFT THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "wr" SUBST1_TAC THEN
    MATCH_ACCEPT_TAC CBDANN3_CONV_SCALE_RIGHT]);;

(* The wave operator on a convolution of accepted factors goes to either     *)
(* factor (the convolution algebra is commutative on these functions as far  *)
(* as the wave operator is concerned: CR_WAVE_CONVOLUTION place by place).   *)
let ANN_ARCH_WAVE_CONVOLUTION = prove
 (`!(k:A ring) (v:A->real) c r
    (fa:((A->complex)->complex)^2^2->complex)
    (fb:((A->complex)->complex)^2^2->complex) x.
     number_field k /\ real_infinite_places k = {} /\
     v IN infinite_places k /\ &0 < r /\
     fa IN cbd_arch_accepted k /\ fb IN cbd_arch_accepted k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> cbd_arch_wave k v c r (cbd_arch_convolution k fa fb) x =
         cbd_arch_convolution k (cbd_arch_wave k v c r fa) fb x /\
         cbd_arch_wave k v c r (cbd_arch_convolution k fa fb) x =
         cbd_arch_convolution k fa (cbd_arch_wave k v c r fb) x`,
  let bq =
   `\(j:num) (w:A->real).
       if w = v
       then (\m:complex^2^2.
               c0 * cbd_real_gl2c_conv hm
                      ((f1:num->(A->real)->complex^2^2->complex)
                         (j DIV n2) v)
                      ((f2:num->(A->real)->complex^2^2->complex)
                         (j MOD n2) v) m)
       else cbd_real_gl2c_conv hm (f1 (j DIV n2) w) (f2 (j MOD n2) w)`
  and wf =
   `\(p:num) (w:A->real).
       if w = v
       then (\m:complex^2^2.
               cbd_real_wave c
                 ((f1:num->(A->real)->complex^2^2->complex) p v)
                 ((lambda i j. Cx r * m$i$j):complex^2^2))
       else f1 p w`
  and wg =
   `\(q:num) (w:A->real).
       if w = v
       then (\m:complex^2^2.
               cbd_real_wave c
                 ((f2:num->(A->real)->complex^2^2->complex) q v)
                 ((lambda i j. Cx r * m$i$j):complex^2^2))
       else f2 q w` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `fb:((A->complex)->complex)^2^2->complex`]
    CBDANN3_ACCEPTED_REP) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n2:num` (X_CHOOSE_THEN
    `f2:num->(A->real)->complex^2^2->complex`
    (CONJUNCTS_THEN2 (LABEL_TAC "c2") (LABEL_TAC "r2")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `fa:((A->complex)->complex)^2^2->complex`]
    CBDANN3_ACCEPTED_REP) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n1:num` (X_CHOOSE_THEN
    `f1:num->(A->real)->complex^2^2->complex`
    (CONJUNCTS_THEN2 (LABEL_TAC "c1") (LABEL_TAC "r1")))) THEN
  X_CHOOSE_TAC `hm:(complex^2^2)measure_space`
    EXISTS_HAAR_MEASURE_GL2_COMPLEX THEN
  MP_TAC(ISPECL [`k:A ring`; `hm:(complex^2^2)measure_space`]
    CBDANN3_TENSOR_PRODUCT_FORMULA) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:complex` (LABEL_TAC "pf")) THEN
  (* The convolution of fa and fb, and its factors.                          *)
  MP_TAC(ISPECL
   [`k:A ring`; `hm:(complex^2^2)measure_space`; `c0:complex`; `v:A->real`;
    `n1:num`; `n2:num`; `f1:num->(A->real)->complex^2^2->complex`;
    `f2:num->(A->real)->complex^2^2->complex`;
    `fa:((A->complex)->complex)^2^2->complex`;
    `fb:((A->complex)->complex)^2^2->complex`] CBDANN3_CONVOLUTION_REP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "pf" ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      USE_THEN "r1" ACCEPT_TAC;
      USE_THEN "r2" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "e0")] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `hm:(complex^2^2)measure_space`; `c0:complex`; `v:A->real`;
    `n1:num`; `n2:num`; `f1:num->(A->real)->complex^2^2->complex`;
    `f2:num->(A->real)->complex^2^2->complex`] CBDANN3_CONV_FAMILY_CLASS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "c1" ACCEPT_TAC;
      USE_THEN "c2" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "clb")] THEN
  (* The wave of the convolution.                                            *)
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `c:real`; `r:real`; `(n1:num) * n2`; bq;
    `cbd_arch_convolution (k:A ring) fa fb`] CBDANN3_WAVE_REP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[] THEN USE_THEN "clb" ACCEPT_TAC;
      USE_THEN "e0" (fun th -> REWRITE_TAC[th])];
    REMOVE_THEN "e0" (K ALL_TAC) THEN REMOVE_THEN "clb" (K ALL_TAC) THEN
    REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "w0")] THEN
  (* The convolution of the wave of fa with fb.                              *)
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `c:real`; `r:real`; `n1:num`;
    `f1:num->(A->real)->complex^2^2->complex`;
    `fa:((A->complex)->complex)^2^2->complex`] CBDANN3_WAVE_REP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "c1" ACCEPT_TAC;
      USE_THEN "r1" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "wa")] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `c:real`; `r:real`; `n1:num`;
    `f1:num->(A->real)->complex^2^2->complex`]
   CBDANN3_WAVE_FAMILY_CLASS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "c1" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "cwa")] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `hm:(complex^2^2)measure_space`; `c0:complex`; `v:A->real`;
    `n1:num`; `n2:num`; wf; `f2:num->(A->real)->complex^2^2->complex`;
    `cbd_arch_wave (k:A ring) v c r fa`;
    `fb:((A->complex)->complex)^2^2->complex`] CBDANN3_CONVOLUTION_REP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "pf" ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`p:num`; `w:A->real`] THEN STRIP_TAC THEN
      USE_THEN "cwa" (MP_TAC o SPECL [`p:num`; `w:A->real`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      USE_THEN "wa" (fun th -> REWRITE_TAC[th]);
      USE_THEN "r2" ACCEPT_TAC];
    REMOVE_THEN "wa" (K ALL_TAC) THEN REMOVE_THEN "cwa" (K ALL_TAC) THEN
    REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "el")] THEN
  (* The convolution of fa with the wave of fb.                              *)
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `c:real`; `r:real`; `n2:num`;
    `f2:num->(A->real)->complex^2^2->complex`;
    `fb:((A->complex)->complex)^2^2->complex`] CBDANN3_WAVE_REP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "c2" ACCEPT_TAC;
      USE_THEN "r2" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "wb")] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `c:real`; `r:real`; `n2:num`;
    `f2:num->(A->real)->complex^2^2->complex`]
   CBDANN3_WAVE_FAMILY_CLASS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "c2" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "cwb")] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `hm:(complex^2^2)measure_space`; `c0:complex`; `v:A->real`;
    `n1:num`; `n2:num`; `f1:num->(A->real)->complex^2^2->complex`; wg;
    `fa:((A->complex)->complex)^2^2->complex`;
    `cbd_arch_wave (k:A ring) v c r fb`] CBDANN3_CONVOLUTION_REP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "pf" ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`q:num`; `w:A->real`] THEN STRIP_TAC THEN
      USE_THEN "cwb" (MP_TAC o SPECL [`q:num`; `w:A->real`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
      USE_THEN "r1" ACCEPT_TAC;
      USE_THEN "wb" (fun th -> REWRITE_TAC[th])];
    REMOVE_THEN "wb" (K ALL_TAC) THEN REMOVE_THEN "cwb" (K ALL_TAC) THEN
    REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "er")] THEN
  (* Term by term, place by place.                                           *)
  REMOVE_THEN "w0" (fun th -> REWRITE_TAC[th]) THEN
  REMOVE_THEN "el" (fun th -> REWRITE_TAC[th]) THEN
  REMOVE_THEN "er" (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDANN3_DIVMOD_LT) THEN
  AP_THM_TAC THEN MATCH_MP_TAC CBDANN3_TENSOR_EQ THEN
  X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  (ASM_CASES_TAC `w:A->real = v` THENL [ALL_TAC; ASM_REWRITE_TAC[]]) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`hm:(complex^2^2)measure_space`; `c:real`; `r:real`; `c0:complex`;
    `(f1:num->(A->real)->complex^2^2->complex) (j DIV n2) v`;
    `(f2:num->(A->real)->complex^2^2->complex) (j MOD n2) v`]
   CBDANN3_WAVE_CONV_FACTOR) THEN
  (ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THENL
   [DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]);;


the_interface := cbd_ann_complex_saved_interface;;
type_invention_error := cbd_ann_complex_saved_tie;;
