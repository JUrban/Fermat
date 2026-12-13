(* ========================================================================= *)
(* Langlands-Tunnell, the annihilator: KERNEL. The horocycle kernels         *)
(* cbd_horocycle k f x y (the integral of f(x^-1 n(t) y) over t in the       *)
(* adeles of the number field k, n(t) = [[1,t],[0,1]];                       *)
(* FLT/cbd_ann_defs.ml) of continuous functions f of compact support on      *)
(* GL2 of the adeles; annihilation by an element a of k (cbd_annihilated_by, *)
(* cbd_annihilated of FLT/cbd_defs.ml) as the vanishing of the sums of       *)
(* the kernel over the powers of diag(a,1); the annihilated functions are an *)
(* ideal for the convolution.                                                *)
(*                                                                           *)
(* The statements, for f, f1, f2 continuous of                               *)
(* compact support and x, y in GL2 of the adeles:                            *)
(*  ANN_HOROCYCLE_INVARIANT   the kernel is invariant under y -> n(t) y and  *)
(*                            under x -> n(t) x.                             *)
(*  ANN_HOROCYCLE_VSUM        the kernel of a finite linear combination.     *)
(*  ANN_HOROCYCLE_CONTINUOUS  y -> kernel(x,y) is continuous with compact    *)
(*                            support modulo the matrices n(t).              *)
(*  ANN_HOROCYCLE_DIAGONAL    the same for y -> kernel(x, d y), d diagonal.  *)
(*  ANN_HOROCYCLE_FLAT        the kernel of spectrum_flat k md f at (x,y)    *)
(*                            is |det x|^md |det y|^-md times the conjugate  *)
(*                            of the kernel of f at (y,x).                   *)
(*  ANN_HOROCYCLE_DIAGONAL_LEFT   kernel(d x, y) = |p|/|q| kernel(x, d^-1 y) *)
(*                            for d = diag(p,q).                             *)
(*  ANN_HOROCYCLE_CONVOLUTION the kernels of the two convolutions of f1 and  *)
(*                            f2 as integrals of translates of the kernel    *)
(*                            of f1 against f2.                              *)
(*  ANN_ANNIHILATED_BY_IFF    a not a root of unity: f is annihilated by a   *)
(*                            iff for all x, y the kernel at (x, diag(a,1)^i *)
(*                            y), i an integer, has finite support in i and  *)
(*                            sum 0.                                         *)
(*  ANN_ANNIHILATED_BY_TORSION_IFF   a^n = 1: iff the sum over i < n of the  *)
(*                            kernel at (x, diag(a,1)^i y) is 0.             *)
(*  ANN_IDEAL                 the two convolutions of an annihilated test    *)
(*                            function with a test function are annihilated. *)
(*                                                                           *)
(* ANN_IDEAL uses GPS_CONVOLUTION_CONTINUOUS_COMPACT                         *)
(* (FLT/cbd_gps_kernel_folded.ml), GPS_FLAT_CONTINUOUS_COMPACT               *)
(* (FLT/cbd_gps_kernel.ml) and STF_TEST_FN_CONTINUOUS_COMPACT                *)
(* (FLT/cbd_stf_testfn.ml).                                                  *)
(*                                                                           *)
(* Method. PART 0: integrals over a Radon measure of continuous functions of *)
(* compact support by restriction to a compact set (continuity of parametric *)
(* integrals, Fubini); sums over the integers (telescoping, shift); diagonal *)
(* and                                                                       *)
(* unipotent matrices of GL2 of a ring; the idele norm of an inverse and of  *)
(* -1. PART 1: the setting (topologies, Haar measures of GL2 of the adeles   *)
(* and of the adeles; the affine change of variables MEASURE_INTEGRAL_ADELE_ *)
(* HAAR_AFFINE of FLT/adelehaarscale.ml). PART 2: the slices t ->            *)
(* f(g1 n(t) g2): uniform compact support (the (1,2) entry), continuity,     *)
(* integrability. PART 3 to 7: the invariances, linearity, continuity        *)
(* (CONTINUOUS_MAP_LOCALLY and a parametric integral over a compact set),    *)
(* diagonal translations (scaling of the Haar measure of the adeles), the    *)
(* flat function. PART 8: the convolutions, by Fubini on compact sets and    *)
(* the invariance of the Haar measure of GL2 of the adeles under inversion   *)
(* (ADELE_GL2_HAAR_RIGHT_INVARIANT of FLT/gl2_unimodular.ml). PART 9:        *)
(* a not a root of unity. The powers a^i in the adeles leave every compact   *)
(* set (ADELE_MAP_FINITE_IN_COMPACT), so only finitely many i contribute on  *)
(* compact sets of (x,y); if the kernel is B(x, diag(a,1) y) - B(x,y) the    *)
(* sums telescope; conversely B(x,y) = the sum over i < 0 of the kernel at   *)
(* (x, diag(a,1)^i y). PART 10: a^n = 1, with B(x,y) = (1/n) times the sum   *)
(* over i < n of i times the kernel at (x, diag(a,1)^i y). PART 11: the      *)
(* ideal, from PART 8 to 10 and spectrum_flat (f1 * f2) = spectrum_flat f2   *)
(* * spectrum_flat f1.                                                       *)
(* ========================================================================= *)
(* Pruned for this repository: 29 of the 73 theorems of this file are kept.  *)

let cbd_ann_kernel_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_ann_defs.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspintegral.ml";;
type_invention_error := false;;
needs "FLT/adelehaarscale.ml";;
(* GPS_FLAT_CONTINUOUS_COMPACT and MEASURE_INTEGRABLE_RADON_COMPACT_SUPPORT  *)
(* (cbd_gps_kernel.ml); GPS_CONVOLUTION_CONTINUOUS_COMPACT in the constants  *)
(* of FLT/cbd_defs.ml (cbd_gps_kernel_folded.ml).                            *)
type_invention_error := false;;
needs "FLT/cbd_gps_kernel.ml";;
type_invention_error := false;;
needs "FLT/cbd_gps_kernel_folded.ml";;
(* STF_TEST_FN_CONTINUOUS_COMPACT.                                           *)
type_invention_error := false;;
needs "FLT/cbd_stf_testfn.ml";;
(* MEASURE_INTEGRAL_CNJ (conjugation under the integral).                    *)
type_invention_error := false;;
needs "FLT/cbd_hs_kernel.ml";;
type_invention_error := true;;

let cbd_ann_kernel_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* The type of the adeles of k:A ring (parsing only; removed at the end).    *)

new_type_abbrev("cbdann1_ad",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;

(* ========================================================================= *)
(* PART 0. General lemmas (measures, integrals, sums, matrices) that         *)
(* do not mention the objects of this file.                                  *)
(* ========================================================================= *)

(* The integral over a restricted measure of a function that vanishes off    *)
(* the set is the integral over the whole space.                             *)

let MEASURE_INTEGRAL_RESTRICT_ZERO_OFF = prove
 (`!(m:A measure_space) e (h:A->real^N).
        e IN measure_sets m /\
        (!x. x IN measure_carrier m /\ ~(x IN e) ==> h x = vec 0)
        ==> (measure_integrable (restrict_measure m e) h <=>
             measure_integrable m h) /\
            measure_integral (restrict_measure m e) h = measure_integral m h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE_INTEGRAL_EQ] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

(* The restriction of a Radon measure to a closed compact set: a finite      *)
(* measure on the set for which the relatively open sets are measurable.     *)

let RADON_MEASURE_RESTRICT_CLOSED_COMPACT = prove
 (`!(top:A topology) (m:A measure_space) c.
        radon_measure top m /\ closed_in top c /\ compact_in top c
        ==> c IN measure_sets m /\
            measure_carrier (restrict_measure m c) = c /\
            c IN measure_finite (restrict_measure m c) /\
            (!u. open_in top u
                 ==> {x | x IN c /\ x IN u} IN
                     measure_sets (restrict_measure m c)) /\
            (!u. open_in (subtopology top c) u
                 ==> u IN measure_sets (restrict_measure m c))`,
  REWRITE_TAC[radon_measure] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `borel_in (top:A topology) c` ASSUME_TAC THENL
   [MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(c:A->bool) IN measure_sets m` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `c:A->bool`] RESTRICT_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET_REFL] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    X_GEN_TAC `u:A->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM INTER; INTER_SUBSET] THEN
    ASM_SIMP_TAC[BOREL_IN_INTER; OPEN_IMP_BOREL_IN];
    X_GEN_TAC `u:A->bool` THEN REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:A->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    REWRITE_TAC[INTER_SUBSET] THEN
    ASM_SIMP_TAC[BOREL_IN_INTER; OPEN_IMP_BOREL_IN]]);;

(* Continuity in a parameter of the integral of a continuous function that   *)
(* vanishes off one closed compact set, for a Radon measure.                 *)

let CONTINUOUS_MAP_PARAMETRIC_INTEGRAL_COMPACT_SUPPORT = prove
 (`!(top:A topology) (top':B topology) (m:B measure_space)
    (f:A#B->complex) c.
        radon_measure top' m /\ closed_in top' c /\ compact_in top' c /\
        continuous_map (prod_topology top top',euclidean) f /\
        (!x y. x IN topspace top /\ y IN topspace top' /\ ~(y IN c)
               ==> f(x,y) = Cx(&0))
        ==> continuous_map (top,euclidean)
              (\x. measure_integral m (\y. f(x,y)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`top':B topology`; `m:B measure_space`; `c:B->bool`]
    RADON_MEASURE_RESTRICT_CLOSED_COMPACT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `measure_carrier (m:B measure_space) = topspace top'`
  ASSUME_TAC THENL
   [UNDISCH_TAC `radon_measure top' (m:B measure_space)` THEN
    SIMP_TAC[radon_measure];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `\x:A. measure_integral (restrict_measure (m:B measure_space) c)
            (\y. (f:A#B->complex)(x,y))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`m:B measure_space`; `c:B->bool`;
                   `\y:B. (f:A#B->complex)(x,y)`]
      MEASURE_INTEGRAL_RESTRICT_ZERO_OFF) THEN
    ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; SIMP_TAC[]];
    MATCH_MP_TAC CONTINUOUS_MAP_PARAMETRIC_INTEGRAL_COMPACT_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`top':B topology`; `c:B->bool`] THEN
    ASM_REWRITE_TAC[SUBSET_REFL]]);;

(* Diagonal elements of GL2 of a ring, and the two commutation rules with    *)
(* the upper unipotent matrices.                                             *)

let GENERAL_LINEAR_GROUP_MAT2_DIAGONAL_EXISTS = prove
 (`!(r:A ring) (d:A^2^2).
        d IN group_carrier(general_linear_group r) /\
        d$1$2 = ring_0 r /\ d$2$1 = ring_0 r
        ==> ?p q. ring_unit r p /\ ring_unit r q /\
                  d = ring_mat2 p (ring_0 r) (ring_0 r) q`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT;
              IN_GENERAL_LINEAR_GROUP_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `e:A`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`a:A`; `e:A`] THEN
  UNDISCH_TAC
   `ring_unit r (ring_sub r (ring_mul r (a:A) e) (ring_mul r b c))` THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_0; RING_SUB_RZERO; RING_MUL;
               RING_UNIT_MUL_EQ] THEN
  SIMP_TAC[]);;

let RING_MATRIX_MUL_MAT2_DIAGONAL_UNIPOTENT = prove
 (`!(r:A ring) p q t.
        ring_unit r p /\ ring_unit r q /\ t IN ring_carrier r
        ==> ring_matrix_mul r
              (ring_mat2 p (ring_0 r) (ring_0 r) q)
              (ring_mat2 (ring_1 r) t (ring_0 r) (ring_1 r)) =
            ring_matrix_mul r
              (ring_mat2 (ring_1 r)
                 (ring_mul r p (ring_mul r t (ring_inv r q)))
                 (ring_0 r) (ring_1 r))
              (ring_mat2 p (ring_0 r) (ring_0 r) q) /\
            ring_matrix_mul r
              (ring_mat2 (ring_1 r) t (ring_0 r) (ring_1 r))
              (ring_mat2 p (ring_0 r) (ring_0 r) q) =
            ring_matrix_mul r
              (ring_mat2 p (ring_0 r) (ring_0 r) q)
              (ring_mat2 (ring_1 r)
                 (ring_mul r (ring_inv r p) (ring_mul r t q))
                 (ring_0 r) (ring_1 r))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(p:A) IN ring_carrier r /\ q IN ring_carrier r /\
    ring_inv r p IN ring_carrier r /\ ring_inv r q IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL;
               RING_MAT2_EQ] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL_LID; RING_MUL_RID;
               RING_ADD_LZERO; RING_ADD_RZERO; RING_MUL; RING_0; RING_1] THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL; RING_MUL_LINV; RING_MUL_RID] THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL; RING_MUL_RINV; RING_MUL_LID] THEN
  ASM_SIMP_TAC[RING_ADD_LZERO; RING_ADD_RZERO; RING_MUL]);;

(* The idele norm of an inverse and of -1. (The first is the local lemma     *)
(* AHA_IDELE_NORM_INV of FLT/adelehaarscale.ml.)                             *)

let IDELE_NORM_RING_INV = prove
 (`!(k:A ring) x.
        number_field k /\ ring_unit (adele_ring k) x
        ==> idele_norm k (ring_inv (adele_ring k) x) = inv(idele_norm k x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `idele_norm (k:A ring)
      (ring_mul (adele_ring k) x (ring_inv (adele_ring k) x)) =
    idele_norm k x * idele_norm k (ring_inv (adele_ring k) x)`
  MP_TAC THENL
   [MATCH_MP_TAC IDELE_NORM_MUL THEN ASM_SIMP_TAC[RING_UNIT_INV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_RINV; IDELE_NORM_RING_1] THEN
  SUBGOAL_THEN `&0 < idele_norm (k:A ring) x` MP_TAC THENL
   [MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

let IDELE_NORM_RING_NEG_1 = prove
 (`!k:A ring.
        number_field k
        ==> idele_norm k (ring_neg (adele_ring k) (ring_1(adele_ring k))) =
            &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (k:A ring))
      (ring_neg (adele_ring k) (ring_1(adele_ring k)))`
  ASSUME_TAC THENL [SIMP_TAC[RING_UNIT_NEG; RING_UNIT_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `idele_norm (k:A ring) (ring_neg (adele_ring k) (ring_1(adele_ring k))) *
    idele_norm k (ring_neg (adele_ring k) (ring_1(adele_ring k))) = &1`
  MP_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `ring_neg (adele_ring (k:A ring)) (ring_1(adele_ring k))`;
      `ring_neg (adele_ring (k:A ring)) (ring_1(adele_ring k))`]
     IDELE_NORM_MUL) THEN
    ASM_SIMP_TAC[RING_MUL_LNEG; RING_MUL_RNEG; RING_NEG_NEG; RING_MUL_LID;
                 RING_NEG; RING_1; IDELE_NORM_RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_neg (adele_ring (k:A ring)) (ring_1(adele_ring k))`]
   IDELE_NORM_POS) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`idele_norm (k:A ring)
              (ring_neg (adele_ring k) (ring_1(adele_ring k)))`,`n:real`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REAL_RING
   `n * n = &1 ==> (n - &1) * (n + &1) = &0`)) THEN
  REWRITE_TAC[REAL_ENTIRE] THEN ASM_REAL_ARITH_TAC);;

(* ========================================================================= *)
(* PART 1. The setting: GL2 of the adeles as a group and as a space, the     *)
(* unipotent matrices, the two Haar measures.                                *)
(* ========================================================================= *)

(* The upper unipotent matrices of GL2 of a ring: a subgroup isomorphic to   *)
(* the additive group.                                                       *)

let CBDANN1_UNIPOTENT = prove
 (`!(r:A ring) s t.
        s IN ring_carrier r /\ t IN ring_carrier r
        ==> ring_mat2 (ring_1 r) s (ring_0 r) (ring_1 r) IN
            group_carrier(general_linear_group r) /\
            group_mul (general_linear_group r)
              (ring_mat2 (ring_1 r) s (ring_0 r) (ring_1 r))
              (ring_mat2 (ring_1 r) t (ring_0 r) (ring_1 r)) =
            ring_mat2 (ring_1 r) (ring_add r s t) (ring_0 r) (ring_1 r) /\
            group_inv (general_linear_group r)
              (ring_mat2 (ring_1 r) s (ring_0 r) (ring_1 r)) =
            ring_mat2 (ring_1 r) (ring_neg r s) (ring_0 r) (ring_1 r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[CONJUNCT2 RING_MATRIX_MUL_MAT2_UNIPOTENT; RING_0; RING_1;
                 RING_MUL_LID; RING_MUL_LZERO; RING_ADD_LZERO;
                 RING_MAT2_EQ] THEN
    MATCH_MP_TAC RING_ADD_SYM THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[RING_MATRIX_INV_MAT2_DET_1; RING_0; RING_1; RING_MUL_LID;
                 RING_MUL_RZERO; RING_SUB_RZERO; RING_NEG_0]]);;

(* The topologies of GL2 of the adeles and of the adeles.                    *)

let CBDANN1_TOP_FACTS = prove
 (`!k:A ring.
     number_field k
     ==> topological_group
           (general_linear_group(adele_ring k):(cbdann1_ad^2^2)group)
           (general_linear_topology (adele_ring k) (adele_topology k)) /\
         locally_compact_space
           (general_linear_topology (adele_ring k) (adele_topology k)
            :(cbdann1_ad^2^2)topology) /\
         second_countable
           (general_linear_topology (adele_ring k) (adele_topology k)
            :(cbdann1_ad^2^2)topology) /\
         hausdorff_space
           (general_linear_topology (adele_ring k) (adele_topology k)
            :(cbdann1_ad^2^2)topology) /\
         topspace
           (general_linear_topology (adele_ring k) (adele_topology k)
            :(cbdann1_ad^2^2)topology) =
         group_carrier(general_linear_group(adele_ring k)) /\
         topspace (adele_topology k) = ring_carrier(adele_ring k) /\
         second_countable (adele_topology k) /\
         hausdorff_space (adele_topology k) /\
         continuous_map
           (adele_topology k,
            general_linear_topology (adele_ring k) (adele_topology k))
           (\t. ring_mat2 (ring_1(adele_ring k)) t (ring_0(adele_ring k))
                          (ring_1(adele_ring k)):cbdann1_ad^2^2) /\
         continuous_map
           (general_linear_topology (adele_ring k) (adele_topology k),
            adele_topology k)
           (\w:cbdann1_ad^2^2. w$1$1) /\
         continuous_map
           (general_linear_topology (adele_ring k) (adele_topology k),
            adele_topology k)
           (\w:cbdann1_ad^2^2. w$1$2)`,
  GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[TOPOLOGICAL_GROUP_GL2_ADELE_RING;
               LOCALLY_COMPACT_SPACE_GENERAL_LINEAR_ADELE_TOPOLOGY;
               SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY;
               HAUSDORFF_SPACE_GENERAL_LINEAR_ADELE_TOPOLOGY;
               TOPSPACE_GENERAL_LINEAR_TOPOLOGY; TOPSPACE_ADELE_TOPOLOGY;
               SECOND_COUNTABLE_ADELE_TOPOLOGY;
               HAUSDORFF_SPACE_ADELE_TOPOLOGY;
               CONTINUOUS_MAP_ADELE_UNIPOTENT_GL2] THEN
  CONJ_TAC THENL
   [MP_TAC(INST_TYPE [`:2`,`:N`] (ISPECL
     [`adele_ring (k:A ring)`; `adele_topology (k:A ring)`; `1`; `1`]
     CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY));
    MP_TAC(INST_TYPE [`:2`,`:N`] (ISPECL
     [`adele_ring (k:A ring)`; `adele_topology (k:A ring)`; `1`; `2`]
     CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY))] THEN
  ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY; DIMINDEX_2; ARITH]);;

(* The Haar measure of the adeles chosen by @ (the measure of the horocycle  *)
(* kernel): the affine change of variables t |-> a t + b                     *)
(* (MEASURE_INTEGRAL_ADELE_HAAR_AFFINE of FLT/adelehaarscale.ml).            *)

let CBDANN1_HAAR_ADELE_FACTS = prove
 (`!k:A ring.
     number_field k
     ==> haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
           (@m. haar_measure (ring_additive_group(adele_ring k))
                  (adele_topology k) m) /\
         radon_measure (adele_topology k)
           (@m. haar_measure (ring_additive_group(adele_ring k))
                  (adele_topology k) m) /\
         measure_carrier
           (@m. haar_measure (ring_additive_group(adele_ring k))
                  (adele_topology k) m) =
         ring_carrier(adele_ring k) /\
         (!a b (h:cbdann1_ad->complex).
            ring_unit (adele_ring k) a /\ b IN ring_carrier(adele_ring k)
            ==> measure_integral
                  (@m. haar_measure (ring_additive_group(adele_ring k))
                         (adele_topology k) m)
                  (\t. h(ring_add (adele_ring k)
                           (ring_mul (adele_ring k) a t) b)) =
                Cx(inv(idele_norm k a)) *
                measure_integral
                  (@m. haar_measure (ring_additive_group(adele_ring k))
                         (adele_topology k) m) h)`,
  GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC
   `ma = @m. haar_measure (ring_additive_group(adele_ring (k:A ring)))
               (adele_topology k) m` THEN
  SUBGOAL_THEN
   `haar_measure (ring_additive_group(adele_ring (k:A ring)))
      (adele_topology k) ma`
  ASSUME_TAC THENL
   [EXPAND_TAC "ma" THEN CONV_TAC SELECT_CONV THEN
    MATCH_MP_TAC ADELE_RING_HAAR_EXISTS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[RING_ADDITIVE_GROUP] o
    GEN_REWRITE_RULE I [left_invariant_measure]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ma:cbdann1_ad measure_space`; `a:cbdann1_ad`;
    `b:cbdann1_ad`; `h:cbdann1_ad->complex`]
   MEASURE_INTEGRAL_ADELE_HAAR_AFFINE) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* The horocycle kernel in the language of the group.                        *)

let CBDANN1_HOROCYCLE = prove
 (`!(k:A ring) (f:cbdann1_ad^2^2->complex) x y.
     cbd_horocycle k f x y =
     measure_integral
       (@m. haar_measure (ring_additive_group(adele_ring k))
              (adele_topology k) m)
       (\t. f(group_mul (general_linear_group(adele_ring k))
               (group_mul (general_linear_group(adele_ring k))
                  (group_inv (general_linear_group(adele_ring k)) x)
                  (ring_mat2 (ring_1(adele_ring k)) t (ring_0(adele_ring k))
                             (ring_1(adele_ring k))))
               y))`,
  REWRITE_TAC[cbd_horocycle; GPSK_GL]);;

(* ========================================================================= *)
(* PART 2. Slices t |-> f(g1 n(t) g2) of a continuous function of compact    *)
(* support: uniform compact support, integrability.                          *)
(* ========================================================================= *)

(* For g1, g2 in compact sets the parameters t with g1 n(t) g2 in a compact  *)
(* set lie in ONE compact set of the adeles: t is the entry (1,2) of n(t),   *)
(* and n(t) lies in c1^-1 c c2^-1.                                           *)

let CBDANN1_SLICE_SUPPORT = prove
 (`!(k:A ring) (c1:cbdann1_ad^2^2->bool) c2 c.
     number_field k /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k))
                c1 /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k))
                c2 /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k))
                c
     ==> ?kc. compact_in (adele_topology k) kc /\
              !x1 x2 t.
                 x1 IN c1 /\ x2 IN c2 /\ t IN ring_carrier(adele_ring k) /\
                 group_mul (general_linear_group(adele_ring k))
                   (group_mul (general_linear_group(adele_ring k)) x1
                      (ring_mat2 (ring_1(adele_ring k)) t
                         (ring_0(adele_ring k)) (ring_1(adele_ring k))))
                   x2 IN c
                 ==> t IN kc`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDANN1_TOP_FACTS) THEN
  EXISTS_TAC
   `IMAGE (\w:cbdann1_ad^2^2. w$1$2)
      (group_setmul (general_linear_group(adele_ring (k:A ring)))
         (group_setmul (general_linear_group(adele_ring k))
            (IMAGE (group_inv (general_linear_group(adele_ring k))) c1) c)
         (IMAGE (group_inv (general_linear_group(adele_ring k))) c2))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC
     `general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
      (cbdann1_ad^2^2)topology` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC COMPACT_IN_GROUP_SETMUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC COMPACT_IN_GROUP_SETMUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC
     `general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
      (cbdann1_ad^2^2)topology` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [topological_group]);
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`x1:cbdann1_ad^2^2`; `x2:cbdann1_ad^2^2`; `t:cbdann1_ad`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(x1:cbdann1_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring))) /\
    (x2:cbdann1_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    ring_mat2 (ring_1(adele_ring k)) t (ring_0(adele_ring k))
              (ring_1(adele_ring k)) IN
    group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MAT2_UNIPOTENT_IN_GENERAL_LINEAR_GROUP] THEN
    CONJ_TAC THEN MATCH_MP_TAC GPSK_COMPACT_IN_CARRIER THENL
     [EXISTS_TAC `c1:cbdann1_ad^2^2->bool`;
      EXISTS_TAC `c2:cbdann1_ad^2^2->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC
   `ring_mat2 (ring_1(adele_ring (k:A ring))) t (ring_0(adele_ring k))
              (ring_1(adele_ring k)):cbdann1_ad^2^2` THEN
  REWRITE_TAC[RING_MAT2_COMPONENT] THEN
  ONCE_REWRITE_TAC[IN_GROUP_SETMUL] THEN
  MAP_EVERY EXISTS_TAC
   [`group_mul (general_linear_group(adele_ring (k:A ring)))
       (group_inv (general_linear_group(adele_ring k)) x1)
       (group_mul (general_linear_group(adele_ring k))
          (group_mul (general_linear_group(adele_ring k)) x1
             (ring_mat2 (ring_1(adele_ring k)) t (ring_0(adele_ring k))
                        (ring_1(adele_ring k))))
          x2):cbdann1_ad^2^2`;
    `group_inv (general_linear_group(adele_ring (k:A ring)))
       (x2:cbdann1_ad^2^2)`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_GROUP_SETMUL] THEN
    MAP_EVERY EXISTS_TAC
     [`group_inv (general_linear_group(adele_ring (k:A ring)))
         (x1:cbdann1_ad^2^2)`;
      `group_mul (general_linear_group(adele_ring (k:A ring)))
         (group_mul (general_linear_group(adele_ring k)) x1
            (ring_mat2 (ring_1(adele_ring k)) t (ring_0(adele_ring k))
                       (ring_1(adele_ring k))))
         x2:cbdann1_ad^2^2`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC(GROUP_RULE
     `(a:B) =
      group_mul G
        (group_mul G (group_inv G x) (group_mul G (group_mul G x a) y))
        (group_inv G y)`) THEN
    ASM_REWRITE_TAC[]]);;

(* Continuity of w |-> f(a(w) n(u(w)) b(w)) along continuous maps a, b into  *)
(* GL2 of the adeles and u into the adeles.                                  *)

let CBDANN1_SLICE_CONTINUOUS = prove
 (`!(k:A ring) (f:cbdann1_ad^2^2->complex) (top0:Z topology) a u b.
     number_field k /\
     continuous_map
       (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
       f /\
     continuous_map
       (top0,general_linear_topology (adele_ring k) (adele_topology k)) a /\
     continuous_map (top0,adele_topology k) u /\
     continuous_map
       (top0,general_linear_topology (adele_ring k) (adele_topology k)) b
     ==> continuous_map (top0,euclidean)
           (\w. f(group_mul (general_linear_group(adele_ring k))
                   (group_mul (general_linear_group(adele_ring k)) (a w)
                      (ring_mat2 (ring_1(adele_ring k)) (u w)
                         (ring_0(adele_ring k)) (ring_1(adele_ring k))))
                   (b w)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDANN1_TOP_FACTS) THEN
  SUBGOAL_THEN
   `(\w:Z. (f:cbdann1_ad^2^2->complex)
           (group_mul (general_linear_group(adele_ring (k:A ring)))
              (group_mul (general_linear_group(adele_ring k)) (a w)
                 (ring_mat2 (ring_1(adele_ring k)) (u w)
                    (ring_0(adele_ring k)) (ring_1(adele_ring k))))
              (b w))) =
    f o (\w. group_mul (general_linear_group(adele_ring k))
              (group_mul (general_linear_group(adele_ring k)) (a w)
                 (ring_mat2 (ring_1(adele_ring k)) (u w)
                    (ring_0(adele_ring k)) (ring_1(adele_ring k))))
              (b w))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC
   `general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
    (cbdann1_ad^2^2)topology` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
  SUBGOAL_THEN
   `(\w:Z. ring_mat2 (ring_1(adele_ring (k:A ring))) (u w)
             (ring_0(adele_ring k)) (ring_1(adele_ring k)):cbdann1_ad^2^2) =
    (\t. ring_mat2 (ring_1(adele_ring k)) t
           (ring_0(adele_ring k)) (ring_1(adele_ring k))) o u`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `adele_topology (k:A ring)` THEN ASM_REWRITE_TAC[]);;

(* The slice of a continuous function of compact support is integrable.      *)

let CBDANN1_SLICE_INTEGRABLE = prove
 (`!(k:A ring) (f:cbdann1_ad^2^2->complex) x1 x2.
     number_field k /\
     continuous_map
       (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
       f /\
     (?c. compact_in
            (general_linear_topology (adele_ring k) (adele_topology k)) c /\
          !w. ~(w IN c) ==> f w = Cx(&0)) /\
     x1 IN group_carrier(general_linear_group(adele_ring k)) /\
     x2 IN group_carrier(general_linear_group(adele_ring k))
     ==> measure_integrable
           (@m. haar_measure (ring_additive_group(adele_ring k))
                  (adele_topology k) m)
           (\t. f(group_mul (general_linear_group(adele_ring k))
                   (group_mul (general_linear_group(adele_ring k)) x1
                      (ring_mat2 (ring_1(adele_ring k)) t
                         (ring_0(adele_ring k)) (ring_1(adele_ring k))))
                   x2))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `c:cbdann1_ad^2^2->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fz")))
     STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDANN1_TOP_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDANN1_HAAR_ADELE_FACTS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `{x1:cbdann1_ad^2^2}`; `{x2:cbdann1_ad^2^2}`;
    `c:cbdann1_ad^2^2->bool`] CBDANN1_SLICE_SUPPORT) THEN
  ASM_REWRITE_TAC[COMPACT_IN_SING] THEN
  DISCH_THEN(X_CHOOSE_THEN `kc:cbdann1_ad->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "supp"))) THEN
  MATCH_MP_TAC MEASURE_INTEGRABLE_RADON_COMPACT_SUPPORT THEN
  MAP_EVERY EXISTS_TAC
   [`adele_topology (k:A ring)`; `kc:cbdann1_ad->bool`] THEN
  ASM_SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `f:cbdann1_ad^2^2->complex`; `adele_topology (k:A ring)`;
      `\t:cbdann1_ad. (x1:cbdann1_ad^2^2)`; `\t:cbdann1_ad. t`;
      `\t:cbdann1_ad. (x2:cbdann1_ad^2^2)`] CBDANN1_SLICE_CONTINUOUS) THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID];
    X_GEN_TAC `t:cbdann1_ad` THEN STRIP_TAC THEN
    USE_THEN "fz" MATCH_MP_TAC THEN DISCH_TAC THEN
    REMOVE_THEN "supp" (MP_TAC o SPECL
     [`x1:cbdann1_ad^2^2`; `x2:cbdann1_ad^2^2`; `t:cbdann1_ad`]) THEN
    ASM_REWRITE_TAC[IN_SING]]);;

(* ========================================================================= *)
(* PART 3. Invariance of the horocycle kernel under the unipotent matrices   *)
(* in both variables (ANN_HOROCYCLE_INVARIANT). No continuity is used: the   *)
(* integral over the adeles is translation invariant for every function.     *)
(* ========================================================================= *)

let CBDANN1_UNIPOTENT_ADD = prove
 (`!(r:A ring) s t.
        s IN ring_carrier r /\ t IN ring_carrier r
        ==> ring_mat2 (ring_1 r) (ring_add r s t) (ring_0 r) (ring_1 r) =
            group_mul (general_linear_group r)
              (ring_mat2 (ring_1 r) s (ring_0 r) (ring_1 r))
              (ring_mat2 (ring_1 r) t (ring_0 r) (ring_1 r))`,
  SIMP_TAC[CBDANN1_UNIPOTENT]);;

let CBDANN1_UNIPOTENT_NEG = prove
 (`!(r:A ring) s.
        s IN ring_carrier r
        ==> ring_mat2 (ring_1 r) (ring_neg r s) (ring_0 r) (ring_1 r) =
            group_inv (general_linear_group r)
              (ring_mat2 (ring_1 r) s (ring_0 r) (ring_1 r))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A`; `s:A`] CBDANN1_UNIPOTENT) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let CBDANN1_HOROCYCLE_UNIPOTENT_RIGHT = prove
 (`!(k:A ring) (f:cbdann1_ad^2^2->complex) x y s.
     number_field k /\
     x IN group_carrier(general_linear_group(adele_ring k)) /\
     y IN group_carrier(general_linear_group(adele_ring k)) /\
     s IN ring_carrier(adele_ring k)
     ==> cbd_horocycle k f x
           (group_mul (general_linear_group(adele_ring k))
              (ring_mat2 (ring_1(adele_ring k)) s (ring_0(adele_ring k))
                         (ring_1(adele_ring k))) y) =
         cbd_horocycle k f x y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDANN1_HAAR_ADELE_FACTS) THEN
  REWRITE_TAC[CBDANN1_HOROCYCLE] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`ring_1(adele_ring (k:A ring))`; `s:cbdann1_ad`;
    `\u:cbdann1_ad. (f:cbdann1_ad^2^2->complex)
        (group_mul (general_linear_group(adele_ring (k:A ring)))
           (group_mul (general_linear_group(adele_ring k))
              (group_inv (general_linear_group(adele_ring k)) x)
              (ring_mat2 (ring_1(adele_ring k)) u (ring_0(adele_ring k))
                         (ring_1(adele_ring k))))
           y)`]) THEN
  ASM_SIMP_TAC[RING_UNIT_1; IDELE_NORM_RING_1; REAL_INV_1;
               COMPLEX_MUL_LID] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:cbdann1_ad` THEN DISCH_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[RING_MUL_LID; CBDANN1_UNIPOTENT_ADD] THEN
  MATCH_MP_TAC(GROUP_RULE
   `group_mul G (group_mul G a b) (group_mul G c y) =
    group_mul G (group_mul G a (group_mul G b c)) (y:B)`) THEN
  ASM_SIMP_TAC[GROUP_INV; RING_MAT2_UNIPOTENT_IN_GENERAL_LINEAR_GROUP]);;

let CBDANN1_HOROCYCLE_UNIPOTENT_LEFT = prove
 (`!(k:A ring) (f:cbdann1_ad^2^2->complex) x y s.
     number_field k /\
     x IN group_carrier(general_linear_group(adele_ring k)) /\
     y IN group_carrier(general_linear_group(adele_ring k)) /\
     s IN ring_carrier(adele_ring k)
     ==> cbd_horocycle k f
           (group_mul (general_linear_group(adele_ring k))
              (ring_mat2 (ring_1(adele_ring k)) s (ring_0(adele_ring k))
                         (ring_1(adele_ring k))) x) y =
         cbd_horocycle k f x y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDANN1_HAAR_ADELE_FACTS) THEN
  REWRITE_TAC[CBDANN1_HOROCYCLE] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`ring_1(adele_ring (k:A ring))`;
    `ring_neg (adele_ring (k:A ring)) (s:cbdann1_ad)`;
    `\u:cbdann1_ad. (f:cbdann1_ad^2^2->complex)
        (group_mul (general_linear_group(adele_ring (k:A ring)))
           (group_mul (general_linear_group(adele_ring k))
              (group_inv (general_linear_group(adele_ring k)) x)
              (ring_mat2 (ring_1(adele_ring k)) u (ring_0(adele_ring k))
                         (ring_1(adele_ring k))))
           y)`]) THEN
  ASM_SIMP_TAC[RING_UNIT_1; IDELE_NORM_RING_1; REAL_INV_1;
               COMPLEX_MUL_LID; RING_NEG] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:cbdann1_ad` THEN DISCH_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `ring_add (adele_ring (k:A ring))
      (ring_mul (adele_ring k) (ring_1(adele_ring k)) t)
      (ring_neg (adele_ring k) s) =
    ring_add (adele_ring k) (ring_neg (adele_ring k) s) t`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_LID] THEN MATCH_MP_TAC RING_ADD_SYM THEN
    ASM_SIMP_TAC[RING_NEG];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CBDANN1_UNIPOTENT_ADD; CBDANN1_UNIPOTENT_NEG; RING_NEG] THEN
  MATCH_MP_TAC(GROUP_RULE
   `group_mul G (group_mul G (group_inv G (group_mul G a x)) b) y =
    group_mul G
      (group_mul G (group_inv G x) (group_mul G (group_inv G a) b))
      (y:B)`) THEN
  ASM_SIMP_TAC[RING_MAT2_UNIPOTENT_IN_GENERAL_LINEAR_GROUP]);;

let ANN_HOROCYCLE_INVARIANT = prove
 (`!(k:A ring) (f:cbdann1_ad^2^2->complex) x y t. number_field k /\
   (continuous_map (general_linear_topology (adele_ring k) (adele_topology
      k),euclidean) (f) /\ (?c. compact_in (general_linear_topology
      (adele_ring k) (adele_topology k)) c /\ !g. ~(g IN c) ==> (f) g =
     Cx(&0))) /\ x IN group_carrier(general_linear_group(adele_ring k)) /\ y
   IN group_carrier(general_linear_group(adele_ring k)) /\ t IN
   ring_carrier(adele_ring k) ==> cbd_horocycle k f x (ring_matrix_mul
    (adele_ring k) ((ring_mat2 (ring_1(adele_ring k)) (t) (ring_0(adele_ring
        k)) (ring_1(adele_ring k)))) (y)) = cbd_horocycle k f x y /\
   cbd_horocycle k f (ring_matrix_mul (adele_ring k) ((ring_mat2
      (ring_1(adele_ring k)) (t) (ring_0(adele_ring k)) (ring_1(adele_ring
        k)))) (x)) y = cbd_horocycle k f x y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GPSK_GL] THEN
  ASM_SIMP_TAC[CBDANN1_HOROCYCLE_UNIPOTENT_RIGHT;
               CBDANN1_HOROCYCLE_UNIPOTENT_LEFT]);;

(* ========================================================================= *)
(* PART 4. Linearity of the kernel over finite sums (ANN_HOROCYCLE_VSUM).    *)
(* ========================================================================= *)

let ANN_HOROCYCLE_VSUM = prove
 (`!(k:A ring) (m:num) (c:num->complex) (fj:num->cbdann1_ad^2^2->complex) x y.
   number_field k /\ (!j. j < m ==> continuous_map (general_linear_topology
     (adele_ring k) (adele_topology k), euclidean) (fj j) /\ (?cpt.
     compact_in (general_linear_topology (adele_ring k) (adele_topology k))
     cpt /\ !g. ~(g IN cpt) ==> fj j g = Cx(&0))) /\ x IN
   group_carrier(general_linear_group(adele_ring k)) /\ y IN
   group_carrier(general_linear_group(adele_ring k)) ==> cbd_horocycle k (\g.
    vsum {j | j < m} (\j. c j * fj j g)) x y = vsum {j | j < m} (\j. c j *
    cbd_horocycle k (fj j) x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[CBDANN1_HOROCYCLE] THEN
  MP_TAC(ISPECL
   [`(@m. haar_measure (ring_additive_group(adele_ring (k:A ring)))
            (adele_topology k) m)`;
    `\(j:num) (t:cbdann1_ad).
        (c:num->complex) j *
        (fj:num->cbdann1_ad^2^2->complex) j
          (group_mul (general_linear_group(adele_ring (k:A ring)))
             (group_mul (general_linear_group(adele_ring k))
                (group_inv (general_linear_group(adele_ring k)) x)
                (ring_mat2 (ring_1(adele_ring k)) t (ring_0(adele_ring k))
                           (ring_1(adele_ring k))))
             y)`;
    `{j:num | j < m}`] MEASURE_INTEGRAL_VSUM) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_COMPLEX_LMUL]
     `!m (f:Z->complex) a.
        measure_integrable m f ==> measure_integrable m (\x. a * f x)`) THEN
    MATCH_MP_TAC CBDANN1_SLICE_INTEGRABLE THEN ASM_SIMP_TAC[GROUP_INV];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN]);;

(* ========================================================================= *)
(* PART 5. Continuity and support of the kernel in its second variable       *)
(* (ANN_HOROCYCLE_CONTINUOUS): near y0 the slices vanish off one compact     *)
(* set of the adeles, and the integral of a continuous function over a       *)
(* compact set depends continuously on parameters.                           *)
(* ========================================================================= *)

(* Where the kernel is not 0, some point of the horocycle is in the support. *)

let CBDANN1_HOROCYCLE_NONZERO = prove
 (`!(k:A ring) (f:cbdann1_ad^2^2->complex) x y.
     number_field k /\ ~(cbd_horocycle k f x y = Cx(&0))
     ==> ?t. t IN ring_carrier(adele_ring k) /\
             ~(f(group_mul (general_linear_group(adele_ring k))
                  (group_mul (general_linear_group(adele_ring k))
                     (group_inv (general_linear_group(adele_ring k)) x)
                     (ring_mat2 (ring_1(adele_ring k)) t
                        (ring_0(adele_ring k)) (ring_1(adele_ring k))))
                  y) = Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDANN1_HAAR_ADELE_FACTS) THEN
  REWRITE_TAC[CBDANN1_HOROCYCLE; GSYM COMPLEX_VEC_0] THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_ZERO_ON]
   `!m (f:Z->complex).
        (!x. x IN measure_carrier m ==> f x = vec 0)
        ==> measure_integral m f = vec 0`) THEN
  ASM_REWRITE_TAC[COMPLEX_VEC_0]);;

let CBDANN1_HOROCYCLE_CONTINUOUS = prove
 (`!(k:A ring) (f:cbdann1_ad^2^2->complex) x.
     number_field k /\
     continuous_map
       (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
       f /\
     (?c. compact_in
            (general_linear_topology (adele_ring k) (adele_topology k)) c /\
          !w. ~(w IN c) ==> f w = Cx(&0)) /\
     x IN group_carrier(general_linear_group(adele_ring k))
     ==> continuous_map
           (general_linear_topology (adele_ring k) (adele_topology k),
            euclidean)
           (cbd_horocycle k f x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `c:cbdann1_ad^2^2->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fz")))
     ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDANN1_TOP_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDANN1_HAAR_ADELE_FACTS) THEN
  SUBGOAL_THEN
   `cbd_horocycle k (f:cbdann1_ad^2^2->complex) x =
    (\y. measure_integral
           (@m. haar_measure (ring_additive_group(adele_ring (k:A ring)))
                  (adele_topology k) m)
           (\t. f(group_mul (general_linear_group(adele_ring k))
                   (group_mul (general_linear_group(adele_ring k))
                      (group_inv (general_linear_group(adele_ring k)) x)
                      (ring_mat2 (ring_1(adele_ring k)) t
                         (ring_0(adele_ring k)) (ring_1(adele_ring k))))
                   y)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; CBDANN1_HOROCYCLE]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_LOCALLY THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y0:cbdann1_ad^2^2` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `y0:cbdann1_ad^2^2` o
    GEN_REWRITE_RULE I [locally_compact_space]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:cbdann1_ad^2^2->bool`
   (X_CHOOSE_THEN `kc:cbdann1_ad^2^2->bool` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `u:cbdann1_ad^2^2->bool` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `{group_inv (general_linear_group(adele_ring (k:A ring)))
        (x:cbdann1_ad^2^2)}`;
    `kc:cbdann1_ad^2^2->bool`; `c:cbdann1_ad^2^2->bool`]
   CBDANN1_SLICE_SUPPORT) THEN
  ASM_SIMP_TAC[COMPACT_IN_SING; GROUP_INV] THEN
  DISCH_THEN(X_CHOOSE_THEN `ka:cbdann1_ad->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "supp"))) THEN
  MP_TAC(ISPECL
   [`subtopology
       (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
       (u:cbdann1_ad^2^2->bool)`;
    `adele_topology (k:A ring)`;
    `(@m. haar_measure (ring_additive_group(adele_ring (k:A ring)))
            (adele_topology k) m)`;
    `\p:cbdann1_ad^2^2#cbdann1_ad.
        (f:cbdann1_ad^2^2->complex)
        (group_mul (general_linear_group(adele_ring (k:A ring)))
           (group_mul (general_linear_group(adele_ring k))
              (group_inv (general_linear_group(adele_ring k)) x)
              (ring_mat2 (ring_1(adele_ring k)) (SND p)
                 (ring_0(adele_ring k)) (ring_1(adele_ring k))))
           (FST p))`;
    `ka:cbdann1_ad->bool`]
   CONTINUOUS_MAP_PARAMETRIC_INTEGRAL_COMPACT_SUPPORT) THEN
  REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN; TOPSPACE_SUBTOPOLOGY; IN_INTER] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `f:cbdann1_ad^2^2->complex`;
      `prod_topology
        (subtopology
          (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
          (u:cbdann1_ad^2^2->bool))
        (adele_topology k)`;
      `\p:cbdann1_ad^2^2#cbdann1_ad.
          group_inv (general_linear_group(adele_ring (k:A ring)))
                    (x:cbdann1_ad^2^2)`;
      `SND:cbdann1_ad^2^2#cbdann1_ad->cbdann1_ad`;
      `FST:cbdann1_ad^2^2#cbdann1_ad->cbdann1_ad^2^2`]
     CBDANN1_SLICE_CONTINUOUS) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_CONST; GROUP_INV; CONTINUOUS_MAP_SND] THEN
    MP_TAC(ISPECL
     [`subtopology
        (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
        (u:cbdann1_ad^2^2->bool)`;
      `adele_topology (k:A ring)`] CONTINUOUS_MAP_FST) THEN
    REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`y:cbdann1_ad^2^2`; `t:cbdann1_ad`] THEN
    STRIP_TAC THEN USE_THEN "fz" MATCH_MP_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:cbdann1_ad^2^2) IN kc` ASSUME_TAC THENL
     [UNDISCH_TAC `(u:cbdann1_ad^2^2->bool) SUBSET kc` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "supp" (MP_TAC o SPECL
     [`group_inv (general_linear_group(adele_ring (k:A ring)))
         (x:cbdann1_ad^2^2)`;
      `y:cbdann1_ad^2^2`; `t:cbdann1_ad`]) THEN
    ASM_REWRITE_TAC[IN_SING]]);;

let ANN_HOROCYCLE_CONTINUOUS = prove
 (`!(k:A ring) (f:cbdann1_ad^2^2->complex) x. number_field k /\
   (continuous_map (general_linear_topology (adele_ring k) (adele_topology
      k),euclidean) (f) /\ (?c. compact_in (general_linear_topology
      (adele_ring k) (adele_topology k)) c /\ !g. ~(g IN c) ==> (f) g =
     Cx(&0))) /\ x IN group_carrier(general_linear_group(adele_ring k)) ==>
   continuous_map ((general_linear_topology (adele_ring k) (adele_topology
      k)),euclidean) (cbd_horocycle k f x) /\ ?c. compact_in
   (general_linear_topology (adele_ring k) (adele_topology k)) c /\ !y. y IN
   group_carrier(general_linear_group(adele_ring k)) /\ ~(cbd_horocycle k f x
    y = Cx(&0)) ==> ?t. t IN ring_carrier(adele_ring k) /\ (ring_matrix_mul
    (adele_ring k) ((ring_mat2 (ring_1(adele_ring k)) (t) (ring_0(adele_ring
        k)) (ring_1(adele_ring k)))) (y)) IN c`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `c:cbdann1_ad^2^2->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fz"))))
   ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDANN1_TOP_FACTS) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CBDANN1_HOROCYCLE_CONTINUOUS THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `c:cbdann1_ad^2^2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `IMAGE (\w:cbdann1_ad^2^2.
             group_mul (general_linear_group(adele_ring (k:A ring))) x w)
          c` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC
     `general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
      (cbdann1_ad^2^2)topology` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID];
    ALL_TAC] THEN
  X_GEN_TAC `y:cbdann1_ad^2^2` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:cbdann1_ad^2^2->complex`; `x:cbdann1_ad^2^2`;
    `y:cbdann1_ad^2^2`] CBDANN1_HOROCYCLE_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:cbdann1_ad`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nz"))) THEN
  EXISTS_TAC `t:cbdann1_ad` THEN ASM_REWRITE_TAC[GPSK_GL; IN_IMAGE] THEN
  EXISTS_TAC
   `group_mul (general_linear_group(adele_ring (k:A ring)))
      (group_mul (general_linear_group(adele_ring k))
         (group_inv (general_linear_group(adele_ring k)) x)
         (ring_mat2 (ring_1(adele_ring k)) t (ring_0(adele_ring k))
                    (ring_1(adele_ring k))))
      (y:cbdann1_ad^2^2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(GROUP_RULE
     `group_mul G b y =
      group_mul G x (group_mul G (group_mul G (group_inv G x) b) (y:B))`) THEN
    ASM_SIMP_TAC[RING_MAT2_UNIPOTENT_IN_GENERAL_LINEAR_GROUP];
    USE_THEN "nz" MP_TAC THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[] THEN USE_THEN "fz" MATCH_ACCEPT_TAC]);;

(* ========================================================================= *)
(* PART 6. Translation of the second variable by a diagonal element          *)
(* (ANN_HOROCYCLE_DIAGONAL): a diagonal element normalizes the unipotent     *)
(* matrices.                                                                 *)
(* ========================================================================= *)

let CBDANN1_DIAGONAL_SWAP = prove
 (`!(r:A ring) (d:A^2^2) t.
        d IN group_carrier(general_linear_group r) /\
        d$1$2 = ring_0 r /\ d$2$1 = ring_0 r /\ t IN ring_carrier r
        ==> (?s. s IN ring_carrier r /\
                 group_mul (general_linear_group r) d
                   (ring_mat2 (ring_1 r) t (ring_0 r) (ring_1 r)) =
                 group_mul (general_linear_group r)
                   (ring_mat2 (ring_1 r) s (ring_0 r) (ring_1 r)) d) /\
            (?s. s IN ring_carrier r /\
                 group_mul (general_linear_group r)
                   (ring_mat2 (ring_1 r) t (ring_0 r) (ring_1 r)) d =
                 group_mul (general_linear_group r) d
                   (ring_mat2 (ring_1 r) s (ring_0 r) (ring_1 r)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `d:A^2^2`]
    GENERAL_LINEAR_GROUP_MAT2_DIAGONAL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:A` (X_CHOOSE_THEN `q:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     SUBST_ALL_TAC)))) THEN
  SUBGOAL_THEN
   `(p:A) IN ring_carrier r /\ q IN ring_carrier r /\
    ring_inv r p IN ring_carrier r /\ ring_inv r q IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A`; `q:A`; `t:A`]
    RING_MATRIX_MUL_MAT2_DIAGONAL_UNIPOTENT) THEN
  ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN STRIP_TAC THEN CONJ_TAC THENL
   [EXISTS_TAC `ring_mul r p (ring_mul r t (ring_inv r q)):A`;
    EXISTS_TAC `ring_mul r (ring_inv r p) (ring_mul r t q):A`] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL]);;

let ANN_HOROCYCLE_DIAGONAL = prove
 (`!(k:A ring) (f:cbdann1_ad^2^2->complex) x (d:cbdann1_ad^2^2). number_field
   k /\ (continuous_map (general_linear_topology (adele_ring k)
     (adele_topology k),euclidean) (f) /\ (?c. compact_in
     (general_linear_topology (adele_ring k) (adele_topology k)) c /\ !g. ~(g
      IN c) ==> (f) g = Cx(&0))) /\ x IN
   group_carrier(general_linear_group(adele_ring k)) /\ d IN
   group_carrier(general_linear_group(adele_ring k)) /\ d$1$2 =
   ring_0(adele_ring k) /\ d$2$1 = ring_0(adele_ring k) ==> (!t y. t IN
    ring_carrier(adele_ring k) /\ y IN
    group_carrier(general_linear_group(adele_ring k)) ==> cbd_horocycle k f x
    (ring_matrix_mul (adele_ring k) (d) ((ring_matrix_mul (adele_ring k)
       ((ring_mat2 (ring_1(adele_ring k)) (t) (ring_0(adele_ring k))
         (ring_1(adele_ring k)))) (y)))) = cbd_horocycle k f x
    (ring_matrix_mul (adele_ring k) (d) (y))) /\ continuous_map
   ((general_linear_topology (adele_ring k) (adele_topology k)),euclidean)
   (\y. cbd_horocycle k f x (ring_matrix_mul (adele_ring k) (d) (y))) /\ ?c.
   compact_in (general_linear_topology (adele_ring k) (adele_topology k)) c
   /\ !y. y IN group_carrier(general_linear_group(adele_ring k)) /\
   ~(cbd_horocycle k f x (ring_matrix_mul (adele_ring k) (d) (y)) = Cx(&0))
   ==> ?t. t IN ring_carrier(adele_ring k) /\ (ring_matrix_mul (adele_ring k)
    ((ring_mat2 (ring_1(adele_ring k)) (t) (ring_0(adele_ring k))
      (ring_1(adele_ring k)))) (y)) IN c`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ex")) STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDANN1_TOP_FACTS) THEN
  REWRITE_TAC[GPSK_GL] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`t:cbdann1_ad`; `y:cbdann1_ad^2^2`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`adele_ring (k:A ring)`; `d:cbdann1_ad^2^2`; `t:cbdann1_ad`]
     CBDANN1_DIAGONAL_SWAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:cbdann1_ad` STRIP_ASSUME_TAC o
      CONJUNCT1) THEN
    SUBGOAL_THEN
     `group_mul (general_linear_group(adele_ring (k:A ring))) d
        (group_mul (general_linear_group(adele_ring k))
           (ring_mat2 (ring_1(adele_ring k)) t (ring_0(adele_ring k))
                      (ring_1(adele_ring k))) y) =
      group_mul (general_linear_group(adele_ring k))
        (ring_mat2 (ring_1(adele_ring k)) s (ring_0(adele_ring k))
                   (ring_1(adele_ring k)))
        (group_mul (general_linear_group(adele_ring k)) d
           (y:cbdann1_ad^2^2))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC;
                   RING_MAT2_UNIPOTENT_IN_GENERAL_LINEAR_GROUP];
      MATCH_MP_TAC CBDANN1_HOROCYCLE_UNIPOTENT_RIGHT THEN
      ASM_SIMP_TAC[GROUP_MUL]];
    SUBGOAL_THEN
     `(\y:cbdann1_ad^2^2.
         cbd_horocycle k (f:cbdann1_ad^2^2->complex) x
           (group_mul (general_linear_group(adele_ring (k:A ring))) d y)) =
      cbd_horocycle k f x o
      (\y. group_mul (general_linear_group(adele_ring k)) d y)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC
     `general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
      (cbdann1_ad^2^2)topology` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID];
      MATCH_MP_TAC CBDANN1_HOROCYCLE_CONTINUOUS THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:cbdann1_ad^2^2->complex`; `x:cbdann1_ad^2^2`]
   ANN_HOROCYCLE_CONTINUOUS) THEN
  ASM_REWRITE_TAC[GPSK_GL] THEN
  DISCH_THEN(X_CHOOSE_THEN `cx:cbdann1_ad^2^2->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hx")) o CONJUNCT2) THEN
  EXISTS_TAC
   `IMAGE (\w:cbdann1_ad^2^2.
             group_mul (general_linear_group(adele_ring (k:A ring)))
               (group_inv (general_linear_group(adele_ring k)) d) w)
          cx` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC
     `general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
      (cbdann1_ad^2^2)topology` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID; GROUP_INV];
    ALL_TAC] THEN
  X_GEN_TAC `y:cbdann1_ad^2^2` THEN STRIP_TAC THEN
  REMOVE_THEN "hx" (MP_TAC o SPEC
   `group_mul (general_linear_group(adele_ring (k:A ring))) d
      (y:cbdann1_ad^2^2)`) THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:cbdann1_ad` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `d:cbdann1_ad^2^2`; `t:cbdann1_ad`]
   CBDANN1_DIAGONAL_SWAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:cbdann1_ad` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  EXISTS_TAC `s:cbdann1_ad` THEN ASM_REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC
   `group_mul (general_linear_group(adele_ring (k:A ring)))
      (ring_mat2 (ring_1(adele_ring k)) t (ring_0(adele_ring k))
                 (ring_1(adele_ring k)))
      (group_mul (general_linear_group(adele_ring k)) d
         (y:cbdann1_ad^2^2))` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group(adele_ring (k:A ring)))
      (ring_mat2 (ring_1(adele_ring k)) t (ring_0(adele_ring k))
                 (ring_1(adele_ring k)))
      (group_mul (general_linear_group(adele_ring k)) d y) =
    group_mul (general_linear_group(adele_ring k)) d
      (group_mul (general_linear_group(adele_ring k))
         (ring_mat2 (ring_1(adele_ring k)) s (ring_0(adele_ring k))
                    (ring_1(adele_ring k)))
         (y:cbdann1_ad^2^2))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_ASSOC;
                 RING_MAT2_UNIPOTENT_IN_GENERAL_LINEAR_GROUP];
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV; GROUP_MUL_LINV;
                 GROUP_MUL_LID;
                 RING_MAT2_UNIPOTENT_IN_GENERAL_LINEAR_GROUP]]);;

(* ========================================================================= *)
(* PART 7. The kernel of the flat function (ANN_HOROCYCLE_FLAT) and the      *)
(* translation of the first variable by a diagonal element (ANN_HOROCYCLE_   *)
(* DIAGONAL_LEFT): the changes of variables t |-> -t and t |-> a t.          *)
(* ========================================================================= *)

(* The idele norm of the determinant along a horocycle.                      *)

let CBDANN1_ADET_HOROCYCLE = prove
 (`!(k:A ring) (x:cbdann1_ad^2^2) y t.
     number_field k /\
     x IN group_carrier(general_linear_group(adele_ring k)) /\
     y IN group_carrier(general_linear_group(adele_ring k)) /\
     t IN ring_carrier(adele_ring k)
     ==> idele_norm k (ring_matrix_det (adele_ring k)
           (group_mul (general_linear_group(adele_ring k))
              (group_mul (general_linear_group(adele_ring k))
                 (group_inv (general_linear_group(adele_ring k)) x)
                 (ring_mat2 (ring_1(adele_ring k)) t (ring_0(adele_ring k))
                            (ring_1(adele_ring k))))
              y)) =
         inv(idele_norm k (ring_matrix_det (adele_ring k) x)) *
         idele_norm k (ring_matrix_det (adele_ring k) y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `idele_norm (k:A ring) (ring_matrix_det (adele_ring k)
      (ring_mat2 (ring_1(adele_ring k)) t (ring_0(adele_ring k))
                 (ring_1(adele_ring k)):cbdann1_ad^2^2)) = &1`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_0; RING_1; RING_MUL_LID;
                 RING_MUL_RZERO; RING_SUB_RZERO; IDELE_NORM_RING_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GPSK_ADET_MUL; GROUP_MUL; GROUP_INV; GPSK_ADET_INV_EQ;
               RING_MAT2_UNIPOTENT_IN_GENERAL_LINEAR_GROUP; REAL_MUL_RID]);;

let CBDANN1_RPOW_INV_MUL = prove
 (`!a b md. (inv a * b) rpow (--md) = a rpow md * b rpow (--md)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RPOW_MUL] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[RPOW_INV; RPOW_NEG; REAL_INV_INV]);;

let ANN_HOROCYCLE_FLAT = prove
 (`!(k:A ring) md (f:cbdann1_ad^2^2->complex) x y. number_field k /\
   continuous_map (general_linear_topology (adele_ring k) (adele_topology
     k),euclidean) f /\ (?cpt. compact_in (general_linear_topology
     (adele_ring k) (adele_topology k)) cpt /\ !g. ~(g IN cpt) ==> f g =
    Cx(&0)) /\ x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN
   group_carrier(general_linear_group(adele_ring k)) ==> cbd_horocycle k
   (spectrum_flat k md f) x y = Cx(idele_norm k (ring_matrix_det (adele_ring
      k) x) rpow md) * Cx(idele_norm k (ring_matrix_det (adele_ring k) y)
    rpow (--md)) * cnj(cbd_horocycle k f y x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDANN1_HAAR_ADELE_FACTS) THEN
  REWRITE_TAC[CBDANN1_HOROCYCLE] THEN
  TRANS_TAC EQ_TRANS
   `measure_integral
      (@m. haar_measure (ring_additive_group(adele_ring (k:A ring)))
             (adele_topology k) m)
      (\t. (Cx(idele_norm k (ring_matrix_det (adele_ring k)
                  (x:cbdann1_ad^2^2)) rpow md) *
            Cx(idele_norm k (ring_matrix_det (adele_ring k)
                  (y:cbdann1_ad^2^2)) rpow (--md))) *
           cnj((f:cbdann1_ad^2^2->complex)
               (group_mul (general_linear_group(adele_ring k))
                  (group_mul (general_linear_group(adele_ring k))
                     (group_inv (general_linear_group(adele_ring k)) y)
                     (ring_mat2 (ring_1(adele_ring k))
                        (ring_add (adele_ring k)
                           (ring_mul (adele_ring k)
                              (ring_neg (adele_ring k)
                                 (ring_1(adele_ring k))) t)
                           (ring_0(adele_ring k)))
                        (ring_0(adele_ring k)) (ring_1(adele_ring k))))
                  x)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `t:cbdann1_ad` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_add (adele_ring (k:A ring))
        (ring_mul (adele_ring k)
           (ring_neg (adele_ring k) (ring_1(adele_ring k))) t)
        (ring_0(adele_ring k)) =
      ring_neg (adele_ring k) t`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_LNEG; RING_MUL_LID; RING_ADD_RZERO; RING_NEG;
                   RING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (general_linear_group(adele_ring (k:A ring)))
        (group_mul (general_linear_group(adele_ring k))
           (group_inv (general_linear_group(adele_ring k)) x)
           (ring_mat2 (ring_1(adele_ring k)) t (ring_0(adele_ring k))
                      (ring_1(adele_ring k))))
        (y:cbdann1_ad^2^2) IN
      group_carrier(general_linear_group(adele_ring k))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV;
                   RING_MAT2_UNIPOTENT_IN_GENERAL_LINEAR_GROUP];
      ALL_TAC] THEN
    ASM_SIMP_TAC[spectrum_flat; CBDANN1_ADET_HOROCYCLE;
                 CBDANN1_RPOW_INV_MUL; CBDANN1_UNIPOTENT_NEG; CX_MUL] THEN
    GEN_REWRITE_TAC LAND_CONV [COMPLEX_MUL_SYM] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC(GROUP_RULE
     `group_inv G (group_mul G (group_mul G (group_inv G x) b) y) =
      group_mul G (group_mul G (group_inv G y) (group_inv G b)) (x:B)`) THEN
    ASM_SIMP_TAC[RING_MAT2_UNIPOTENT_IN_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`ring_neg (adele_ring (k:A ring)) (ring_1(adele_ring k))`;
    `ring_0(adele_ring (k:A ring))`;
    `\u:cbdann1_ad.
        cnj((f:cbdann1_ad^2^2->complex)
            (group_mul (general_linear_group(adele_ring (k:A ring)))
               (group_mul (general_linear_group(adele_ring k))
                  (group_inv (general_linear_group(adele_ring k)) y)
                  (ring_mat2 (ring_1(adele_ring k)) u
                     (ring_0(adele_ring k)) (ring_1(adele_ring k))))
               x))`]) THEN
  ASM_SIMP_TAC[RING_UNIT_NEG; RING_UNIT_1; RING_0; IDELE_NORM_RING_NEG_1;
               REAL_INV_1; COMPLEX_MUL_LID] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[MEASURE_INTEGRAL_CNJ; COMPLEX_MUL_ASSOC]);;

let ANN_HOROCYCLE_DIAGONAL_LEFT = prove
 (`!(k:A ring) (f:cbdann1_ad^2^2->complex) x y (d:cbdann1_ad^2^2).
   number_field k /\ continuous_map (general_linear_topology (adele_ring k)
    (adele_topology k),euclidean) f /\ (?cpt. compact_in
    (general_linear_topology (adele_ring k) (adele_topology k)) cpt /\ !g.
    ~(g IN cpt) ==> f g = Cx(&0)) /\ x IN
   group_carrier(general_linear_group(adele_ring k)) /\ y IN
   group_carrier(general_linear_group(adele_ring k)) /\ d IN
   group_carrier(general_linear_group(adele_ring k)) /\ d$1$2 =
   ring_0(adele_ring k) /\ d$2$1 = ring_0(adele_ring k) ==> cbd_horocycle k f
   (ring_matrix_mul (adele_ring k) d x) y = Cx(idele_norm k (d$1$1) /
    idele_norm k (d$2$2)) * cbd_horocycle k f x (ring_matrix_mul (adele_ring
     k) (group_inv (general_linear_group(adele_ring k)) d) y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDANN1_HAAR_ADELE_FACTS) THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; `d:cbdann1_ad^2^2`]
    GENERAL_LINEAR_GROUP_MAT2_DIAGONAL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:cbdann1_ad` (X_CHOOSE_THEN `q:cbdann1_ad`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     SUBST_ALL_TAC)))) THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; GPSK_GL; CBDANN1_HOROCYCLE] THEN
  SUBGOAL_THEN
   `(p:cbdann1_ad) IN ring_carrier(adele_ring (k:A ring)) /\
    q IN ring_carrier(adele_ring k) /\
    ring_inv (adele_ring k) p IN ring_carrier(adele_ring k) /\
    ring_unit (adele_ring k) (ring_inv (adele_ring k) p) /\
    ring_unit (adele_ring k)
      (ring_mul (adele_ring k) (ring_inv (adele_ring k) p) q)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV; RING_UNIT_INV;
                 RING_UNIT_MUL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`ring_mul (adele_ring (k:A ring)) (ring_inv (adele_ring k) p)
       (q:cbdann1_ad)`;
    `ring_0(adele_ring (k:A ring))`;
    `\u:cbdann1_ad.
        (f:cbdann1_ad^2^2->complex)
        (group_mul (general_linear_group(adele_ring (k:A ring)))
           (group_mul (general_linear_group(adele_ring k))
              (group_inv (general_linear_group(adele_ring k)) x)
              (ring_mat2 (ring_1(adele_ring k)) u (ring_0(adele_ring k))
                         (ring_1(adele_ring k))))
           (group_mul (general_linear_group(adele_ring k))
              (group_inv (general_linear_group(adele_ring k))
                 (ring_mat2 p (ring_0(adele_ring k)) (ring_0(adele_ring k))
                            q))
              y))`]) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  SUBGOAL_THEN
   `inv(idele_norm (k:A ring)
         (ring_mul (adele_ring k) (ring_inv (adele_ring k) p) q)) =
    idele_norm k p / idele_norm k q`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[IDELE_NORM_MUL; IDELE_NORM_RING_INV] THEN
    REWRITE_TAC[REAL_INV_MUL; REAL_INV_INV; real_div];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:cbdann1_ad` THEN DISCH_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `ring_add (adele_ring (k:A ring))
      (ring_mul (adele_ring k)
         (ring_mul (adele_ring k) (ring_inv (adele_ring k) p) q) t)
      (ring_0(adele_ring k)) =
    ring_mul (adele_ring k) (ring_inv (adele_ring k) p)
      (ring_mul (adele_ring k) t q)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_ADD_RZERO; RING_MUL; GSYM RING_MUL_ASSOC] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `p:cbdann1_ad`; `q:cbdann1_ad`;
    `t:cbdann1_ad`] RING_MATRIX_MUL_MAT2_DIAGONAL_UNIPOTENT) THEN
  ASM_REWRITE_TAC[GPSK_GL] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  ABBREV_TAC
   `s = ring_mul (adele_ring (k:A ring)) (ring_inv (adele_ring k) p)
          (ring_mul (adele_ring k) t q)` THEN
  SUBGOAL_THEN `(s:cbdann1_ad) IN ring_carrier(adele_ring (k:A ring))`
  ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  ABBREV_TAC
   `dd0:cbdann1_ad^2^2 =
    ring_mat2 p (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring k)) q` THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group(adele_ring (k:A ring)))
      (group_inv (general_linear_group(adele_ring k)) dd0)
      (ring_mat2 (ring_1(adele_ring k)) t (ring_0(adele_ring k))
                 (ring_1(adele_ring k))) =
    group_mul (general_linear_group(adele_ring k))
      (ring_mat2 (ring_1(adele_ring k)) s (ring_0(adele_ring k))
                 (ring_1(adele_ring k)))
      (group_inv (general_linear_group(adele_ring k))
         (dd0:cbdann1_ad^2^2))`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `group_mul (general_linear_group(adele_ring (k:A ring)))
        (group_mul (general_linear_group(adele_ring k))
           (group_inv (general_linear_group(adele_ring k)) dd0)
           (group_mul (general_linear_group(adele_ring k))
              (ring_mat2 (ring_1(adele_ring k)) t (ring_0(adele_ring k))
                         (ring_1(adele_ring k)))
              dd0))
        (group_inv (general_linear_group(adele_ring k))
           (dd0:cbdann1_ad^2^2))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(GROUP_RULE
       `group_mul G (group_inv G e) b =
        group_mul G (group_mul G (group_inv G e) (group_mul G b e))
                    (group_inv G (e:B))`);
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(GROUP_RULE
       `group_mul G (group_mul G (group_inv G e) (group_mul G e b))
                    (group_inv G e) =
        group_mul G b (group_inv G (e:B))`)] THEN
    ASM_SIMP_TAC[RING_MAT2_UNIPOTENT_IN_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group(adele_ring (k:A ring)))
      (group_mul (general_linear_group(adele_ring k))
         (group_inv (general_linear_group(adele_ring k))
            (group_mul (general_linear_group(adele_ring k)) dd0 x))
         (ring_mat2 (ring_1(adele_ring k)) t (ring_0(adele_ring k))
                    (ring_1(adele_ring k))))
      (y:cbdann1_ad^2^2) =
    group_mul (general_linear_group(adele_ring k))
      (group_mul (general_linear_group(adele_ring k))
         (group_inv (general_linear_group(adele_ring k)) x)
         (group_mul (general_linear_group(adele_ring k))
            (group_inv (general_linear_group(adele_ring k)) dd0)
            (ring_mat2 (ring_1(adele_ring k)) t (ring_0(adele_ring k))
                       (ring_1(adele_ring k)))))
      y`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(GROUP_RULE
     `group_mul G (group_mul G (group_inv G (group_mul G e x)) b) y =
      group_mul G
        (group_mul G (group_inv G x) (group_mul G (group_inv G e) b))
        (y:B)`) THEN
    ASM_SIMP_TAC[RING_MAT2_UNIPOTENT_IN_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(GROUP_RULE
   `group_mul G (group_mul G a (group_mul G b e)) y =
    group_mul G (group_mul G a b) (group_mul G e (y:B))`) THEN
  ASM_SIMP_TAC[GROUP_INV; RING_MAT2_UNIPOTENT_IN_GENERAL_LINEAR_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* The interface of the start of the file is restored.                       *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "cbdann1_ad";;
the_interface := cbd_ann_kernel_saved_interface;;
type_invention_error := cbd_ann_kernel_saved_tie;;
