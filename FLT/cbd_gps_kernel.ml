(* ========================================================================= *)
(* The kernel of a test function with central character on GL2 of the        *)
(* adeles of a number field k (the simple trace formula, Langlands-Tunnell). *)
(*                                                                           *)
(* For f continuous of compact support on G = GL2(A_k), a Hecke character xc *)
(* and a fundamental domain omega of the ideles modulo the principal ideles  *)
(* (measure nuz), the kernel is                                              *)
(*                                                                           *)
(*   KER(x,y) = INT_omega xc z * adelic_kernel k f x (z y) d nuz(z),         *)
(*   adelic_kernel k f x y = SUM over q in GL2(k) of f(x^-1 q y).            *)
(*                                                                           *)
(* What is proved. This file does not load FLT/cbd_defs.ml, so the           *)
(* kernel with central character, the                                        *)
(* measure data, the central volume and the convolution are written out in   *)
(* its statements. Twelve of them have the suffix _EXPLICIT: the names       *)
(* without the suffix are bound in FLT/cbd_gps_kernel_folded.ml to the       *)
(* same statements in terms of cbd_kernel, cbd_measure_data,                 *)
(* cbd_central_volume and cbd_convolution. The other five                    *)
(* statements do not mention these and                                       *)
(* have one form.                                                            *)
(*  (1) GPS_GLOBAL_POINTS_COMPACT_FINITE: finitely many global points q with *)
(*      x^-1 q y in a compact set, uniformly for x, y in compact sets;       *)
(*  (2) GPS_IDELE_BAND_FINITE: the band of omega has finite measure;         *)
(*  (3) GPS_KERNEL_INTEGRABLE_EXPLICIT;                                      *)
(*  (4) GPS_KERNEL_LINEAR_EXPLICIT, GPS_KERNEL_VSUM_EXPLICIT;                *)
(*  (5) GPS_KERNEL_PARTS (central, unipotent, hyperbolic, elliptic cells);   *)
(*  (6) GPS_KERNEL_CONTINUOUS_EXPLICIT, GPS_KERNEL_EQUIVARIANT_EXPLICIT,     *)
(*      GPS_KERNEL_OMEGA_EXPLICIT;                                           *)
(*  (7) GPS_VOLUME_UNFOLD_EXPLICIT: the integral over a slab domain s0 of    *)
(*      the kernel of hh at (1, z y) is vol * INT_G hh (hh continuous of     *)
(*      compact support);                                                    *)
(*  (8) GPS_KERNEL_CONV_OP_EXPLICIT (the kernel represents conv_op on        *)
(*      functions with central character), GPS_CONVOLUTION_CONTINUOUS_       *)
(*      COMPACT_EXPLICIT, GPS_KERNEL_COMPOSE_EXPLICIT (kernel of a           *)
(*      convolution = composition);                                          *)
(*  (9) GPS_FLAT_CONTINUOUS_COMPACT, GPS_FLAT_FLAT, GPS_KERNEL_FLAT_         *)
(*      EXPLICIT;                                                            *)
(*  and the addendum STF_CONVOLUTION_VSUM_EXPLICIT (cbd_convolution written  *)
(*  out).                                                                    *)
(*                                                                           *)
(* How: the kernel is a finite sum near every point (1), so it is continuous *)
(* and vanishes outside a band of |z| (determinants); integrals over omega   *)
(* of continuous band-limited functions invariant under the principal ideles *)
(* exist, do not depend on omega, are translation and inversion invariant    *)
(* and depend continuously on parameters.  (7) is proved for nonnegative     *)
(* functions in the real calculus (Tonelli twice, a translation by a scalar  *)
(* matrix, and the unfolding of a nonnegative integral over the slab along   *)
(* GL2(k), FLT/fundomain.ml) and extended by linearity; (8) is (7) at the    *)
(* shifted test function y |-> f(x^-1 y) v(y) and a Fubini argument.         *)
(*                                                                           *)
(* The general lemmas come first (library-style names); names GPSK_* are     *)
(* local lemmas, a few of them copies of lemmas of files that are not on     *)
(* this chain (said in the comments).                                        *)
(* ========================================================================= *)
(* Pruned for this repository: 146 of 147 theorems of this file are kept.    *)

let cbd_gps_kernel_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/spectralcuspliftconv.ml";;
type_invention_error := false;;
needs "FLT/adelickernel.ml";;
type_invention_error := false;;
needs "FLT/idelefundomain.ml";;
type_invention_error := true;;

let cbd_gps_kernel_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* The type of the adeles of k:A ring (parsing only; removed at the end).    *)
new_type_abbrev("gpsk_ad",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;

(* Introduction of the hypotheses of a statement as separate assumptions,    *)
(* without opening the existential "compact support" clauses.                *)
let GPSK_INTRO_TAC =
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC);;


(* ========================================================================= *)
(* GENERAL LEMMAS (groups, sums, topology, measures and integrals) that do   *)
(* not mention the objects of this file.                                     *)
(* ========================================================================= *)

let GROUP_SETMUL_IN = prove
 (`!G s t (x:A) y.
     x IN s /\ y IN t ==> group_mul G x y IN group_setmul G s t`,
  REWRITE_TAC[IN_GROUP_SETMUL] THEN MESON_TAC[]);;

let GROUP_COMMUTING_LEFT_SWAP = prove
 (`!(G:A group) a b y.
     a IN group_carrier G /\ b IN group_carrier G /\ y IN group_carrier G /\
     group_mul G a b = group_mul G b a
     ==> group_mul G a (group_mul G b y) = group_mul G b (group_mul G a y)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL_ASSOC]);;

let VSUM_COMPLEX_ADDITIVE = prove
 (`!(fw:complex->complex) (t:A->complex) u.
        FINITE u /\ fw(Cx(&0)) = Cx(&0) /\
        (!w1 w2. fw(w1 + w2) = fw w1 + fw w2)
        ==> fw(vsum u t) = vsum u (\c. fw(t c))`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[TAUT `p /\ q /\ r ==> s <=> q /\ r ==> p ==> s`] THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[VSUM_CLAUSES; COMPLEX_VEC_0]);;

let CONTINUOUS_MAP_FST_SND_SUBTOPOLOGY = prove
 (`!(ta:A topology) (tb:B topology) u v.
     continuous_map
       (prod_topology (subtopology ta u) (subtopology tb v),ta) FST /\
     continuous_map
       (prod_topology (subtopology ta u) (subtopology tb v),tb) SND`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`subtopology (ta:A topology) u`;
                 `subtopology (tb:B topology) v`] CONTINUOUS_MAP_FST) THEN
  MP_TAC(ISPECL [`subtopology (ta:A topology) u`;
                 `subtopology (tb:B topology) v`] CONTINUOUS_MAP_SND) THEN
  REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN SIMP_TAC[]);;

let CLOSED_IN_PROD_TOPOLOGY_REAL_BAND = prove
 (`!(tpa:A topology) (tpb:B topology) (f:A->real) (f':B->real) a b.
     continuous_map (tpa,euclideanreal) f /\
     continuous_map (tpb,euclideanreal) f'
     ==> closed_in (prod_topology tpa tpb)
          {p | p IN topspace (prod_topology tpa tpb) /\
               a * f' (SND p) <= f (FST p) /\ f (FST p) <= b * f' (SND p)}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{p:A#B | p IN topspace (prod_topology tpa tpb) /\
             a * f' (SND p) <= f (FST p) /\ f (FST p) <= b * f' (SND p)} =
    {p | p IN topspace (prod_topology tpa tpb) /\
         (\p. f (FST p) - a * f' (SND p)) p IN {t | t >= &0}} INTER
    {p | p IN topspace (prod_topology tpa tpb) /\
         (\p. b * f' (SND p) - f (FST p)) p IN {t | t >= &0}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `q:A#B` THEN
    ASM_CASES_TAC `(q:A#B) IN topspace (prod_topology tpa tpb)` THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC CLOSED_IN_INTER THEN CONJ_TAC THEN
  MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
  EXISTS_TAC `euclideanreal` THEN
  REWRITE_TAC[GSYM REAL_CLOSED_IN; REAL_CLOSED_HALFSPACE_GE] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN CONJ_TAC THEN
  TRY(MATCH_MP_TAC CONTINUOUS_MAP_REAL_LMUL) THEN
  REWRITE_TAC[CONTINUOUS_MAP_OF_FST; CONTINUOUS_MAP_OF_SND] THEN
  ASM_REWRITE_TAC[]);;

let CONTINUOUS_MAP_RE_IM = prove
 (`!(top:A topology) (f:A->complex).
     continuous_map (top,euclidean) f
     ==> continuous_map (top,euclideanreal) (\x. Re(f x)) /\
         continuous_map (top,euclideanreal) (\x. Im(f x))`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [CONTINUOUS_MAP_COMPONENTWISE_REAL] THEN
  REWRITE_TAC[DIMINDEX_2; FORALL_2; RE_DEF; IM_DEF]);;

let MEASURE_MEASURABLE_RE = prove
 (`!(m:A measure_space) (f:A->complex).
     measure_measurable m f
     ==> measure_measurable m (lift o (\x. Re(f x)))`,
  REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [MEASURE_MEASURABLE_COMPONENTWISE] THEN
  DISCH_THEN(fun th -> X_GEN_TAC `t:real` THEN
    MP_TAC(SPECL [`1`; `t:real`] th)) THEN
  REWRITE_TAC[RE_DEF; DIMINDEX_2; ARITH]);;

let MEASURE_INTEGRAL_COMPLEX_LINEAR = prove
 (`!(m:A measure_space) (f1:A->complex) f2 c1 c2.
     measure_integrable m f1 /\ measure_integrable m f2
     ==> measure_integrable m (\x. c1 * f1 x + c2 * f2 x) /\
         measure_integral m (\x. c1 * f1 x + c2 * f2 x) =
         c1 * measure_integral m f1 + c2 * measure_integral m f2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m:A measure_space`; `\x:A. c1 * (f1 x:complex)`;
    `\x:A. c2 * (f2 x:complex)`] MEASURE_INTEGRAL_ADD) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_COMPLEX_LMUL]
     `!m (f:A->complex) a.
        measure_integrable m f ==> measure_integrable m (\x. a * f x)`) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(fun th ->
      REWRITE_TAC[th; MEASURE_INTEGRAL_COMPLEX_LMUL_GEN])]);;

let MEASURE_INTEGRABLE_RADON_COMPACT_SUPPORT = prove
 (`!(top:A topology) (m:A measure_space) (f:A->complex) c.
     radon_measure top m /\ closed_in top c /\ compact_in top c /\
     continuous_map (top,euclidean) f /\
     (!x. x IN topspace top /\ ~(x IN c) ==> f x = Cx(&0))
     ==> measure_integrable m f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`top:A topology`; `f:A->complex`] CONTINUOUS_MAP_RE_IM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REWRITE_TAC[measure_integrable; DIMINDEX_2; FORALL_2; GSYM RE_DEF;
              GSYM IM_DEF] THEN
  CONJ_TAC THEN MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_RADON_COMPACT_SUPPORT THEN
  MAP_EVERY EXISTS_TAC [`top:A topology`; `c:A->bool`] THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_CX; RE_CX; IM_CX]);;

let RESTRICT_MEASURE_SUBTOPOLOGY_SPACE = prove
 (`!(top:A topology) m s.
     second_countable top /\ sigma_finite_measure m /\
     measure_carrier m = topspace top /\
     (!u. open_in top u ==> u IN measure_sets m) /\ s IN measure_sets m
     ==> second_countable (subtopology top s) /\
         sigma_finite_measure (restrict_measure m s) /\
         measure_carrier (restrict_measure m s) =
         topspace (subtopology top s) /\
         (!v. open_in (subtopology top s) v
              ==> v IN measure_sets (restrict_measure m s)) /\
         topspace (subtopology top s) = s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(s:A->bool) SUBSET topspace top` ASSUME_TAC THENL
   [ASM_MESON_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY; SIGMA_FINITE_MEASURE_RESTRICT]
      THEN
  MP_TAC(ISPECL [`top:A topology`; `m:A measure_space`; `s:A->bool`]
    RESTRICT_MEASURE_SUBTOPOLOGY_OPEN_SETS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN
  UNDISCH_TAC `(s:A->bool) SUBSET topspace top` THEN SET_TAC[]);;

let PROD_TONELLI_ITERATED_SWAP = prove
 (`!(m1:A measure_space) (m2:B measure_space) (h:A#B->real).
     sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
     measure_measurable (prod_measure m1 m2) (lift o h) /\
     (!p. p IN measure_carrier (prod_measure m1 m2) ==> &0 <= h p) /\
     measure_ae m1 (\x. measure_real_integrable m2 (\y. h(x,y))) /\
     measure_real_integrable m1 (\x. measure_real_integral m2 (\y. h(x,y)))
     ==> measure_real_integrable m2
           (\y. measure_real_integral m1 (\x. h(x,y))) /\
         measure_real_integral m2
           (\y. measure_real_integral m1 (\x. h(x,y))) =
         measure_real_integral m1
           (\x. measure_real_integral m2 (\y. h(x,y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`; `h:A#B->real`]
    PROD_TONELLI_IFF) THEN
  ASM_REWRITE_TAC[] THEN SMT_TAC[]);;

let PROD_FUBINI_ITERATED_SWAP = prove
 (`!(m1:A measure_space) (m2:B measure_space) (h:A#B->complex).
     sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
     measure_measurable (prod_measure m1 m2) h /\
     measure_ae m1 (\x. measure_real_integrable m2 (\y. norm(h(x,y)))) /\
     measure_real_integrable m1
       (\x. measure_real_integral m2 (\y. norm(h(x,y))))
     ==> measure_integrable m1 (\x. measure_integral m2 (\y. h(x,y))) /\
         measure_integrable m2 (\y. measure_integral m1 (\x. h(x,y))) /\
         measure_integral m1 (\x. measure_integral m2 (\y. h(x,y))) =
         measure_integral m2 (\y. measure_integral m1 (\x. h(x,y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_integrable (prod_measure m1 m2) (h:A#B->complex)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_INTEGRABLE_OF_NORM_INTEGRABLE THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`m1:A measure_space`; `m2:B measure_space`;
      `\p:A#B. norm((h:A#B->complex) p)`] PROD_TONELLI_IFF) THEN
    ASM_REWRITE_TAC[NORM_POS_LE] THEN ANTS_TAC THENL
     [SUBGOAL_THEN
       `lift o (\p:A#B. norm((h:A#B->complex) p)) = (lift o norm) o h`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
      ASM_REWRITE_TAC[CONTINUOUS_AT_LIFT_NORM];
      SMT_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                 `h:A#B->complex`] PROD_FUBINI_VECTOR) THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                 `h:A#B->complex`] PROD_FUBINI_VECTOR_SWAP) THEN
  ASM_REWRITE_TAC[] THEN SMT_TAC[]);;

let LEFT_INVARIANT_MEASURE_INTEGRAL_TRANSLATE = prove
 (`!(G:A group) (m:A measure_space) a (h:A->real^N).
     left_invariant_measure G m /\ a IN group_carrier G
     ==> (measure_integrable m (\x. h(group_mul G a x)) <=>
          measure_integrable m h) /\
         measure_integral m (\x. h(group_mul G a x)) = measure_integral m h`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  REWRITE_TAC[left_invariant_measure] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`group_mul G (a:A)`; `group_carrier (G:A group)`; `m:A measure_space`;
    `h:A->real^N`] MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `pushforward_measure (group_mul G (a:A)) (group_carrier G) m = m`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* Two general lemmas that other files prove under library names, with the   *)
(* same statements (MEASURE_INTEGRABLE_CX, FUNDAMENTAL_DOMAIN_ACTION_EQ).    *)
(* They carry the prefix of this file so that every name stays free.         *)
(* ------------------------------------------------------------------------- *)

let GPSK_INTEGRABLE_CX = prove
 (`!(m:A measure_space) (r:A->real).
     measure_integrable m (\x. Cx(r x)) <=> measure_real_integrable m r`,
  REWRITE_TAC[measure_integrable; DIMINDEX_2; FORALL_2; GSYM RE_DEF;
              GSYM IM_DEF; RE_CX; IM_CX; ETA_AX;
              MEASURE_REAL_INTEGRAL_ZERO]);;

let GPSK_FD_ACTION_EQ = prove
 (`!(h:B->bool) (act:B->A->A) act' (m:A measure_space) s.
     (!z x. z IN h /\ x IN measure_carrier m ==> act' z x = act z x) /\
     fundamental_domain h act m s
     ==> fundamental_domain h act' m s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[fundamental_domain] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MEASURE_SETS_SUBSET_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC `\x:A. ?z:B. z IN h /\ (act:B->A->A) z x IN s` THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    MAP_EVERY X_GEN_TAC [`z:B`; `w:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `IMAGE ((act':B->A->A) z) s = IMAGE (act z) s /\
      IMAGE (act' w) s = IMAGE (act w) s`
     (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN MATCH_MP_TAC(SET_RULE
       `(!x. x IN s ==> (f:A->A) x = f' x) ==> IMAGE f s = IMAGE f' s`) THEN
      ASM_SMT_TAC[SUBSET];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;


(* ------------------------------------------------------------------------- *)
(* The kernel as a finite sum: any finite set of global points that contains *)
(* the support of the summand computes adelic_kernel_on.                     *)
(* ------------------------------------------------------------------------- *)

let GPSK_KERNEL_ON_VSUM = prove
 (`!(k:A ring) s (f:gpsk_ad^2^2->complex) x y u.
        FINITE u /\
        (!c. c IN u
             ==> c IN s /\ c IN group_carrier(general_linear_group k)) /\
        (!c. c IN s /\ c IN group_carrier(general_linear_group k) /\
             ~(f(ring_matrix_mul (adele_ring k)
                  (ring_matrix_mul (adele_ring k)
                     (group_inv (general_linear_group(adele_ring k)) x)
                     (ring_matrix_map (adele_map k) c)) y) = Cx(&0))
             ==> c IN u)
        ==> adelic_kernel_on k s f x y =
            vsum u (\c. f(ring_matrix_mul (adele_ring k)
                           (ring_matrix_mul (adele_ring k)
                              (group_inv (general_linear_group(adele_ring k))
                                         x)
                              (ring_matrix_map (adele_map k) c)) y))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[adelic_kernel_on; LET_DEF; LET_END_DEF] THEN
  MATCH_MP_TAC(MESON[]
   `!p (a:complex) b c. p /\ a = c ==> (if p then a else b) = c`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `u:A^2^2->bool` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_SUPERSET THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; COMPLEX_VEC_0] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_MESON_TAC[]]]);;


(* ------------------------------------------------------------------------- *)
(* GL2 of the adeles as an abstract group: the matrix operations are the     *)
(* group operations (rewriting with GPSK_GL puts a statement into the form   *)
(* in which GROUP_RULE applies); global points, scalar matrices.             *)
(* ------------------------------------------------------------------------- *)

let GPSK_GL = prove
 (`!k:A ring.
     ring_matrix_mul (adele_ring k) =
     group_mul (general_linear_group(adele_ring k):(gpsk_ad^2^2)group) /\
     ring_matrix_inv (adele_ring k) =
     group_inv (general_linear_group(adele_ring k):(gpsk_ad^2^2)group) /\
     ring_matrix_1 (adele_ring k) =
     group_id (general_linear_group(adele_ring k):(gpsk_ad^2^2)group)`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP]);;

let GPSK_GLOBAL_HOM = prove
 (`!k:A ring.
     number_field k
     ==> group_monomorphism
          (general_linear_group k:(A^2^2)group,
           general_linear_group(adele_ring k):(gpsk_ad^2^2)group)
          (ring_matrix_map (adele_map k))`,
  REWRITE_TAC[GROUP_MONOMORPHISM_ADELE_MATRIX_MAP]);;

let GPSK_GLOBAL_POINT = prove
 (`!(k:A ring) (q:A^2^2).
     number_field k /\ q IN group_carrier(general_linear_group k)
     ==> ring_matrix_map (adele_map k) q IN
         group_carrier(general_linear_group(adele_ring k))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GPSK_GLOBAL_HOM) THEN
  REWRITE_TAC[group_monomorphism; group_homomorphism; SUBSET;
              FORALL_IN_IMAGE] THEN
  ASM_MESON_TAC[]);;

let GPSK_COMPACT_IN_CARRIER = prove
 (`!(k:A ring) c (x:gpsk_ad^2^2).
     compact_in (general_linear_topology (adele_ring k) (adele_topology k))
                c /\
     x IN c
     ==> x IN group_carrier(general_linear_group(adele_ring k))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* K0: the global points q with x^-1 q y in a compact set, uniformly for x   *)
(* and y in compact sets (ADELE_GL2_GLOBAL_POINTS_COMPACT_FINITE at x = y =  *)
(* 1 and the compact set c1 c c2^-1).                                        *)
(* ------------------------------------------------------------------------- *)

let GPS_GLOBAL_POINTS_COMPACT_FINITE = prove
 (`!(k:A ring) (c1:gpsk_ad^2^2->bool) (c2:gpsk_ad^2^2->bool)
    (c:gpsk_ad^2^2->bool).
   number_field k /\
   compact_in (general_linear_topology (adele_ring k) (adele_topology k)) c1 /\
   compact_in (general_linear_topology (adele_ring k) (adele_topology k)) c2 /\
   compact_in (general_linear_topology (adele_ring k) (adele_topology k)) c
   ==> FINITE {q | q IN group_carrier(general_linear_group k) /\
                   ?x y. x IN c1 /\ y IN c2 /\
                         ring_matrix_mul (adele_ring k)
                          (ring_matrix_mul (adele_ring k)
                            (group_inv (general_linear_group(adele_ring k)) x)
                            (ring_matrix_map (adele_map k) q)) y IN c}`,
  REWRITE_TAC[GPSK_GL] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TOPOLOGICAL_GROUP_GL2_ADELE_RING) THEN
  SUBGOAL_THEN
   `compact_in (general_linear_topology (adele_ring k) (adele_topology k))
      (group_setmul (general_linear_group(adele_ring (k:A ring)))
         (c1:gpsk_ad^2^2->bool)
         (group_setmul (general_linear_group(adele_ring k)) c
            (IMAGE (group_inv (general_linear_group(adele_ring k))) c2)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COMPACT_IN_GROUP_SETMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC COMPACT_IN_GROUP_SETMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `general_linear_topology (adele_ring (k:A ring))
                  (adele_topology k):(gpsk_ad^2^2)topology` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[topological_group];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `group_setmul (general_linear_group(adele_ring (k:A ring)))
         (c1:gpsk_ad^2^2->bool)
         (group_setmul (general_linear_group(adele_ring k)) c
            (IMAGE (group_inv (general_linear_group(adele_ring k))) c2))`;
    `group_id (general_linear_group(adele_ring (k:A ring))):gpsk_ad^2^2`;
    `group_id (general_linear_group(adele_ring (k:A ring))):gpsk_ad^2^2`]
   ADELE_GL2_GLOBAL_POINTS_COMPACT_FINITE) THEN
  ASM_REWRITE_TAC[GROUP_ID; GPSK_GL] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `q:A^2^2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:gpsk_ad^2^2`
   (X_CHOOSE_THEN `y:gpsk_ad^2^2` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(x:gpsk_ad^2^2) IN group_carrier(general_linear_group(adele_ring k)) /\
    (y:gpsk_ad^2^2) IN group_carrier(general_linear_group(adele_ring k)) /\
    ring_matrix_map (adele_map (k:A ring)) (q:A^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GPSK_COMPACT_IN_CARRIER; GPSK_GLOBAL_POINT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group(adele_ring k))
      (group_mul (general_linear_group(adele_ring k))
         (group_inv (general_linear_group(adele_ring k))
            (group_id (general_linear_group(adele_ring k))))
         (ring_matrix_map (adele_map (k:A ring)) (q:A^2^2)))
      (group_id (general_linear_group(adele_ring k))) =
    group_mul (general_linear_group(adele_ring k)) (x:gpsk_ad^2^2)
      (group_mul (general_linear_group(adele_ring k))
         (group_mul (general_linear_group(adele_ring k))
            (group_mul (general_linear_group(adele_ring k))
               (group_inv (general_linear_group(adele_ring k)) x)
               (ring_matrix_map (adele_map k) q)) y)
         (group_inv (general_linear_group(adele_ring k)) y))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(GROUP_RULE
     `group_mul (G:B group)
        (group_mul G (group_inv G (group_id G)) a) (group_id G) =
      group_mul G x
       (group_mul G (group_mul G (group_mul G (group_inv G x) a) y)
                    (group_inv G y))`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC GROUP_SETMUL_IN THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC GROUP_SETMUL_IN THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* Reindexing the kernel: a bijection h of the index set under which the     *)
(* summands correspond through an additive map fw with trivial kernel.      *)
(* ------------------------------------------------------------------------- *)

let GPSK_KERNEL_ON_REINDEX = prove
 (`!(k:A ring) s (f:gpsk_ad^2^2->complex) (f':gpsk_ad^2^2->complex) x y x' y'
    (h:A^2^2->A^2^2) (h':A^2^2->A^2^2) (fw:complex->complex) u.
     FINITE u /\
     (!c. c IN u ==> c IN s /\ c IN group_carrier(general_linear_group k)) /\
     (!c. c IN s /\ c IN group_carrier(general_linear_group k) /\
         ~(f(ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k)
             (group_inv (general_linear_group(adele_ring k)) x)
                 (ring_matrix_map (adele_map k) c)) y) = Cx(&0)) ==> c IN u) /\
     (!c. c IN s /\ c IN group_carrier(general_linear_group k)
          ==> h c IN s /\ h c IN group_carrier(general_linear_group k) /\ h' c
              IN s /\ h' c IN group_carrier(general_linear_group k) /\
              h'(h c) = c /\ h(h' c) = c) /\
     fw(Cx(&0)) = Cx(&0) /\
     (!w1 w2. fw(w1 + w2) = fw w1 + fw w2) /\
     (!c. c IN s /\ c IN group_carrier(general_linear_group k)
          ==> f'(ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k)
              (group_inv (general_linear_group(adele_ring k)) x')
                  (ring_matrix_map (adele_map k) (h c))) y') =
                      fw(f(ring_matrix_mul (adele_ring k) (ring_matrix_mul
                          (adele_ring k) (group_inv
                              (general_linear_group(adele_ring k)) x)
                                  (ring_matrix_map (adele_map k) c)) y)))
     ==> adelic_kernel_on k s f' x' y' = fw(adelic_kernel_on k s f x y)`,
  INTRO_TAC "!k s f f' x y x' y' h h' fw u; fin usub supp bij fw0 fwadd rel"
  THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:A^2^2->bool`; `f:gpsk_ad^2^2->complex`; `x:gpsk_ad^2^2`;
       `y:gpsk_ad^2^2`;
    `u:A^2^2->bool`] GPSK_KERNEL_ON_VSUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:A^2^2->bool`; `f':gpsk_ad^2^2->complex`; `x':gpsk_ad^2^2`;
       `y':gpsk_ad^2^2`;
    `IMAGE (h:A^2^2->A^2^2) u`] GPSK_KERNEL_ON_VSUM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `c:A^2^2` THEN STRIP_TAC THEN
    USE_THEN "bij" (MP_TAC o SPEC `c:A^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `(h':A^2^2->A^2^2) c` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "supp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "rel" (MP_TAC o SPEC `(h':A^2^2->A^2^2) c`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!c1 c2:A^2^2. c1 IN u /\ c2 IN u /\ (h:A^2^2->A^2^2) c1 = h c2
                  ==> c1 = c2`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`h:A^2^2->A^2^2`; `\c:A^2^2. (f':gpsk_ad^2^2->complex)(ring_matrix_mul
       (adele_ring k) (ring_matrix_mul (adele_ring k) (group_inv
           (general_linear_group(adele_ring k)) x') (ring_matrix_map (adele_map
               k) c)) y')`;
    `u:A^2^2->bool`] VSUM_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_ADDITIVE] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `c:A^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN USE_THEN "rel" MATCH_MP_TAC THEN
  ASM_SMT_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* The topology of GL2 of the adeles at the type of this file; the kernel of *)
(* a function with compact support on compact sets of pairs is ONE finite    *)
(* sum; the kernel is continuous on pairs.                                   *)
(* ------------------------------------------------------------------------- *)

let GPSK_TOP_FACTS = prove
 (`!k:A ring.
     number_field k
     ==> topological_group (general_linear_group(adele_ring
         k):(gpsk_ad^2^2)group) (general_linear_topology (adele_ring k)
             (adele_topology k)) /\
         locally_compact_space (general_linear_topology (adele_ring k)
             (adele_topology k):(gpsk_ad^2^2)topology) /\
         second_countable (general_linear_topology (adele_ring k)
             (adele_topology k):(gpsk_ad^2^2)topology) /\
         hausdorff_space (general_linear_topology (adele_ring k)
             (adele_topology k):(gpsk_ad^2^2)topology) /\
         topspace (general_linear_topology (adele_ring k) (adele_topology
             k):(gpsk_ad^2^2)topology) =
                 group_carrier(general_linear_group(adele_ring k))`,
  SIMP_TAC[TOPOLOGICAL_GROUP_GL2_ADELE_RING;
           LOCALLY_COMPACT_SPACE_GENERAL_LINEAR_ADELE_TOPOLOGY;
           SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY;
           HAUSDORFF_SPACE_GENERAL_LINEAR_ADELE_TOPOLOGY;
           TOPSPACE_GENERAL_LINEAR_TOPOLOGY]);;

let GPSK_KERNEL_ON_COMPACT = prove
 (`!(k:A ring) (f:gpsk_ad^2^2->complex) cpt c1 c2.
     number_field k /\ compact_in (general_linear_topology (adele_ring k)
         (adele_topology k)) cpt /\ (!pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k)) c1
         /\ compact_in (general_linear_topology (adele_ring k) (adele_topology
             k)) c2
     ==> ?u. FINITE u /\ (!c. c IN u ==> c IN
         group_carrier(general_linear_group k)) /\
             !s x y. x IN c1 /\ y IN c2
                     ==> adelic_kernel_on k s f x y =
                         vsum {c | c IN u /\ c IN s} (\c. f(ring_matrix_mul
                             (adele_ring k) (ring_matrix_mul (adele_ring k)
                                 (group_inv (general_linear_group(adele_ring
                                     k)) x) (ring_matrix_map (adele_map k) c))
                                        y))`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `{q:A^2^2 | q IN group_carrier(general_linear_group k) /\
               ?x y. x IN c1 /\ y IN c2 /\ ring_matrix_mul (adele_ring k)
                   (ring_matrix_mul (adele_ring k) (group_inv
                       (general_linear_group(adele_ring k)) x) (ring_matrix_map
                           (adele_map k) q)) y IN (cpt:gpsk_ad^2^2->bool)}`
  THEN
  ASM_SIMP_TAC[GPS_GLOBAL_POINTS_COMPACT_FINITE] THEN
  CONJ_TAC THENL [SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GPSK_KERNEL_ON_VSUM THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_RESTRICT THEN
    ASM_SIMP_TAC[GPS_GLOBAL_POINTS_COMPACT_FINITE];
    SIMP_TAC[IN_ELIM_THM];
    X_GEN_TAC `c:A^2^2` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`x:gpsk_ad^2^2`; `y:gpsk_ad^2^2`] THEN
        ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[]]);;

let GPSK_KERNEL_ON_CONTINUOUS = prove
 (`!(k:A ring) s (f:gpsk_ad^2^2->complex).
     number_field k /\ continuous_map (general_linear_topology (adele_ring k)
         (adele_topology k),euclidean) f /\ (?cpt. compact_in
             (general_linear_topology (adele_ring k) (adele_topology k)) cpt /\
                 !pt. ~(pt IN cpt) ==> f pt = Cx(&0))
     ==> continuous_map (prod_topology (general_linear_topology (adele_ring k)
         (adele_topology k)) (general_linear_topology (adele_ring k)
             (adele_topology k)),euclidean)
           (\p. adelic_kernel_on k s f (FST p) (SND p))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GPSK_TOP_FACTS) THEN
  MATCH_MP_TAC CONTINUOUS_MAP_LOCALLY THEN
  GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
  ASM_REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY; IN_CROSS] THEN
  MAP_EVERY X_GEN_TAC [`x0:gpsk_ad^2^2`; `y0:gpsk_ad^2^2`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [locally_compact_space]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `x0:gpsk_ad^2^2` th) THEN MP_TAC(SPEC `y0:gpsk_ad^2^2` th))
        THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u2:gpsk_ad^2^2->bool`
   (X_CHOOSE_THEN `c2:gpsk_ad^2^2->bool` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `u1:gpsk_ad^2^2->bool`
   (X_CHOOSE_THEN `c1:gpsk_ad^2^2->bool` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `(u1:gpsk_ad^2^2->bool) CROSS (u2:gpsk_ad^2^2->bool)` THEN
  ASM_REWRITE_TAC[OPEN_IN_CROSS; IN_CROSS] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:gpsk_ad^2^2->complex`; `cpt:gpsk_ad^2^2->bool`;
       `c1:gpsk_ad^2^2->bool`;
    `c2:gpsk_ad^2^2->bool`] GPSK_KERNEL_ON_COMPACT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A^2^2->bool` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `\p:gpsk_ad^2^2#gpsk_ad^2^2. vsum {c:A^2^2 | c IN w /\ c IN s}
                    (\c. (f:gpsk_ad^2^2->complex)(ring_matrix_mul (adele_ring
                        k) (ring_matrix_mul (adele_ring k) (group_inv
                            (general_linear_group(adele_ring k)) (FST p))
                                (ring_matrix_map (adele_map k) c)) (SND p)))`
                                    THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
    REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER; IN_CROSS] THEN
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
  MATCH_MP_TAC CONTINUOUS_MAP_VSUM THEN ASM_SIMP_TAC[FINITE_RESTRICT] THEN
  X_GEN_TAC `c:A^2^2` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\p:gpsk_ad^2^2#gpsk_ad^2^2. (f:gpsk_ad^2^2->complex)(ring_matrix_mul
       (adele_ring k) (ring_matrix_mul (adele_ring k) (group_inv
           (general_linear_group(adele_ring k)) (FST p)) (ring_matrix_map
               (adele_map k) c)) (SND p))) =
    f o (\p. ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k)
        (group_inv (general_linear_group(adele_ring k)) (FST p))
            (ring_matrix_map (adele_map k) c)) (SND p))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `general_linear_topology (adele_ring k) (adele_topology
      k):(gpsk_ad^2^2)topology` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GPSK_GL] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_SND; ETA_AX] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_FST; ETA_AX];
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN DISJ2_TAC THEN
    ASM_SMT_TAC[GPSK_GLOBAL_POINT]]);;


(* ------------------------------------------------------------------------- *)
(* Scalar matrices: the inverse, continuity of z |-> scalar z from the       *)
(* ideles (the two local lemmas of EXISTS_HAS_MODULUS_OF_IS_AUTOMORPHIC_FN_  *)
(* AT_OF_CONTINUOUS of FLT/spectralcuspops.ml, proofs copied; the named      *)
(* copies of FLT/ltheckechar.ml are not on this chain), the scalar matrix    *)
(* of a principal idele as a global point, and the kernel at (a t, c t . b   *)
(* t) for continuous a, b, c.                                                *)
(* ------------------------------------------------------------------------- *)

let GPSK_SCALAR_INV = prove
 (`!(r:A ring) (c:A).
     ring_unit r c
     ==> ring_matrix_inv r (ring_matrix_scalar r c:A^N^N) =
         ring_matrix_scalar r (ring_inv r c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`general_linear_group (r:A ring):(A^N^N)group`;
                 `ring_matrix_scalar r (c:A):A^N^N`;
                 `ring_matrix_scalar r (ring_inv r (c:A)):A^N^N`]
         GROUP_RINV_EQ) THEN
  ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR; RING_UNIT_INV;
               GENERAL_LINEAR_GROUP; RING_MATRIX_SCALAR_MUL;
               RING_UNIT_IN_CARRIER; RING_INV; RING_MUL_LINV;
               RING_MATRIX_SCALAR_1]);;

let GPSK_CONTINUOUS_MAP_SCALAR = prove
 (`!k:A ring.
     number_field k
     ==> continuous_map (idele_topology k,(general_linear_topology (adele_ring
         k) (adele_topology k):(gpsk_ad^2^2)topology))
                        (ring_matrix_scalar (adele_ring k))`,
  GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY;
               TOPSPACE_ADELE_TOPOLOGY; TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM;
               IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_SCALAR_COMPONENT] THEN
    ASM_CASES_TAC `i:num = j` THEN ASM_REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_INCLUSION; CONTINUOUS_MAP_CONST;
                 TOPSPACE_ADELE_TOPOLOGY; RING_0];
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC `\x. (ring_matrix_scalar (adele_ring k)
                      (ring_inv (adele_ring (k:A ring)) x):gpsk_ad^2^2)$i$j`
                          THEN
    ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM; GPSK_SCALAR_INV;
                 RING_MATRIX_SCALAR_COMPONENT] THEN
    ASM_CASES_TAC `i:num = j` THEN ASM_REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_ADELE_TOPOLOGY; RING_0] THEN
    SUBGOAL_THEN
     `continuous_map (idele_topology k,adele_topology k)
        ((\x:gpsk_ad. x) o
         (\x. group_inv (unit_group(adele_ring (k:A ring))) x))`
    MP_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `idele_topology (k:A ring)` THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_INCLUSION] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
      ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES; CONTINUOUS_MAP_ID];
      REWRITE_TAC[o_DEF; UNIT_GROUP; ETA_AX]]]);;

let GPSK_SC_IN = prove
 (`!(k:A ring) z.
     ring_unit (adele_ring k) z ==> (ring_matrix_scalar (adele_ring k)
         z:gpsk_ad^2^2) IN group_carrier(general_linear_group(adele_ring k))`,
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR]);;

let GPSK_SC_CENTRAL = prove
 (`!(k:A ring) z (x:gpsk_ad^2^2).
     ring_unit (adele_ring k) z /\ x IN
         group_carrier(general_linear_group(adele_ring k))
     ==> group_mul (general_linear_group(adele_ring k)) (ring_matrix_scalar
         (adele_ring k) z) x = group_mul (general_linear_group(adele_ring k)) x
             (ring_matrix_scalar (adele_ring k) z)`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]);;

let GPSK_SC_MUL = prove
 (`!(k:A ring) z w.
     ring_unit (adele_ring k) z /\ ring_unit (adele_ring k) w
     ==> group_mul (general_linear_group(adele_ring k)) (ring_matrix_scalar
         (adele_ring k) z) (ring_matrix_scalar (adele_ring k) w) =
         (ring_matrix_scalar (adele_ring k) (ring_mul (adele_ring k) z
             w):gpsk_ad^2^2)`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RING_MATRIX_SCALAR_MUL THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]);;

let GPSK_SC_INV = prove
 (`!(k:A ring) z.
     ring_unit (adele_ring k) z
     ==> group_inv (general_linear_group(adele_ring k)) (ring_matrix_scalar
         (adele_ring k) z) =
         (ring_matrix_scalar (adele_ring k) (ring_inv (adele_ring k)
             z):gpsk_ad^2^2)`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC GPSK_SCALAR_INV THEN ASM_REWRITE_TAC[]);;

let GPSK_PRINCIPAL_SCALAR = prove
 (`!(k:A ring) p.
     number_field k /\ p IN principal_ideles k
     ==> ring_unit (adele_ring k) p /\
         ?q:A^2^2. q IN group_carrier(general_linear_group k) /\
             (ring_matrix_scalar (adele_ring k) p:gpsk_ad^2^2) =
                 ring_matrix_map (adele_map k) q`,
  REWRITE_TAC[principal_ideles; IN_IMAGE; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
  ASM_SIMP_TAC[RING_UNIT_ADELE_MAP] THEN
  EXISTS_TAC `ring_matrix_scalar k (a:A):A^2^2` THEN
  ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MAP_SCALAR THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_ADELE_MAP;
               RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

let GPSK_KERNEL_ZY_CONTINUOUS = prove
 (`!(k:A ring) s (f:gpsk_ad^2^2->complex) (top0:Z topology) a b c.
     number_field k /\ continuous_map (general_linear_topology (adele_ring k)
         (adele_topology k),euclidean) f /\ (?cpt. compact_in
             (general_linear_topology (adele_ring k) (adele_topology k)) cpt /\
                 !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
     continuous_map (top0,general_linear_topology (adele_ring k)
         (adele_topology k)) a /\ continuous_map (top0,general_linear_topology
             (adele_ring k) (adele_topology k)) b /\
     continuous_map (top0,idele_topology k) c
     ==> continuous_map (top0,euclidean)
           (\t. adelic_kernel_on k s f (a t) (ring_matrix_mul (adele_ring k)
               (ring_matrix_scalar (adele_ring k) (c t)) (b t)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\t:Z. adelic_kernel_on k s (f:gpsk_ad^2^2->complex) (a t) (ring_matrix_mul
       (adele_ring k) (ring_matrix_scalar (adele_ring k) (c t)) (b t))) =
    (\p. adelic_kernel_on k s f (FST p) (SND p)) o
    (\t. a t,ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k)
        (c t)) (b t))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `prod_topology (general_linear_topology (adele_ring k)
      (adele_topology k):(gpsk_ad^2^2)topology) (general_linear_topology
          (adele_ring k) (adele_topology k):(gpsk_ad^2^2)topology)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC GPSK_KERNEL_ON_CONTINUOUS THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[]] THEN
  REWRITE_TAC[CONTINUOUS_MAP_PAIRED; GPSK_GL] THEN
  ASM_REWRITE_TAC[ETA_AX] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
  ASM_SIMP_TAC[GPSK_TOP_FACTS; ETA_AX] THEN
  SUBGOAL_THEN
   `(\t:Z. ring_matrix_scalar (adele_ring k) (c t):gpsk_ad^2^2) =
       ring_matrix_scalar (adele_ring k) o c`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `idele_topology (k:A ring)` THEN
  ASM_SIMP_TAC[GPSK_CONTINUOUS_MAP_SCALAR]);;


(* ------------------------------------------------------------------------- *)
(* The idele norm of the determinant, and the band: for x and y in compact   *)
(* sets the ideles z with kernel(x, z.y) not 0 have norm in one band.        *)
(* ------------------------------------------------------------------------- *)

let GPSK_ADET_MUL = REWRITE_RULE[GPSK_GL] IDELE_NORM_DET_RING_MATRIX_MUL;;

let GPSK_ADET_POS = prove
 (`!(k:A ring) (x:gpsk_ad^2^2).
     number_field k /\ x IN group_carrier(general_linear_group(adele_ring k))
         ==> &0 < idele_norm k (ring_matrix_det (adele_ring k) x)`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  MESON_TAC[IDELE_NORM_POS]);;

let GPSK_ADET_SCALAR = prove
 (`!(k:A ring) z.
     number_field k /\ ring_unit (adele_ring k) z
     ==> idele_norm k (ring_matrix_det (adele_ring k) (ring_matrix_scalar
         (adele_ring k) z:gpsk_ad^2^2)) = idele_norm k z pow 2`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_SCALAR; DIMINDEX_2; RING_POW_2;
               IDELE_NORM_MUL; REAL_POW_2]);;

let GPSK_ADET_INV = prove
 (`!(k:A ring) (x:gpsk_ad^2^2).
     number_field k /\ x IN group_carrier(general_linear_group(adele_ring k))
     ==> idele_norm k (ring_matrix_det (adele_ring k) (group_inv
         (general_linear_group(adele_ring k)) x)) * idele_norm k
             (ring_matrix_det (adele_ring k) x) = &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `group_inv (general_linear_group(adele_ring k))
      (x:gpsk_ad^2^2)`; `x:gpsk_ad^2^2`]
    GPSK_ADET_MUL) THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_LINV; IDELE_NORM_DET_GROUP_ID] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

let GPSK_ADET_KA = prove
 (`!(k:A ring) (x:gpsk_ad^2^2) (y:gpsk_ad^2^2) (q:A^2^2) z.
     number_field k /\ x IN group_carrier(general_linear_group(adele_ring k))
         /\ y IN group_carrier(general_linear_group(adele_ring k)) /\ q IN
             group_carrier(general_linear_group k) /\
     ring_unit (adele_ring k) z
     ==> idele_norm k (ring_matrix_det (adele_ring k) (ring_matrix_mul
         (adele_ring k) (ring_matrix_mul (adele_ring k) (group_inv
             (general_linear_group(adele_ring k)) x) (ring_matrix_map
                 (adele_map k) q)) (ring_matrix_mul (adele_ring k)
                     (ring_matrix_scalar (adele_ring k) z) y))) * idele_norm k
                         (ring_matrix_det (adele_ring k) x) =
         idele_norm k z pow 2 * idele_norm k (ring_matrix_det (adele_ring k)
             y)`,
  REWRITE_TAC[GPSK_GL] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `group_inv (general_linear_group(adele_ring k)) (x:gpsk_ad^2^2) IN
       group_carrier(general_linear_group(adele_ring k)) /\
    ring_matrix_map (adele_map k) (q:A^2^2) IN
        group_carrier(general_linear_group(adele_ring k)) /\
            (ring_matrix_scalar (adele_ring k) z:gpsk_ad^2^2) IN
                group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV; GPSK_GLOBAL_POINT;
                 IN_GENERAL_LINEAR_GROUP_SCALAR];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GPSK_ADET_MUL; GROUP_MUL; IDELE_NORM_DET_GLOBAL_POINTS;
               GPSK_ADET_SCALAR] THEN
  MP_TAC(SPECL [`k:A ring`; `x:gpsk_ad^2^2`] GPSK_ADET_INV) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING);;

let GPSK_DET_BOUNDS = prove
 (`!(k:A ring) (c:gpsk_ad^2^2->bool).
     number_field k /\ compact_in (general_linear_topology (adele_ring k)
         (adele_topology k)) c
     ==> ?m M. &0 < m /\ m <= M /\
               !x. x IN c ==> m <= idele_norm k (ring_matrix_det (adele_ring k)
                   x) /\ idele_norm k (ring_matrix_det (adele_ring k) x) <= M`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `c:gpsk_ad^2^2->bool = {}` THENL
   [MAP_EVERY EXISTS_TAC [`&1`; `&1`] THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `real_compact (IMAGE (\x:gpsk_ad^2^2. idele_norm k (ring_matrix_det
       (adele_ring k) x)) c) /\
    ~(IMAGE (\x:gpsk_ad^2^2. idele_norm k (ring_matrix_det (adele_ring k) x)) c
        = {})`
  MP_TAC THENL
   [ASM_REWRITE_TAC[IMAGE_EQ_EMPTY; real_compact_def] THEN
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `general_linear_topology (adele_ring k) (adele_topology
        k):(gpsk_ad^2^2)topology` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_NORM_DET];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP REAL_COMPACT_ATTAINS_SUP th) THEN
    MP_TAC(MATCH_MP REAL_COMPACT_ATTAINS_INF th)) THEN
  REWRITE_TAC[EXISTS_IN_IMAGE; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:gpsk_ad^2^2` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `x2:gpsk_ad^2^2` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`idele_norm k (ring_matrix_det (adele_ring k)
      (x1:gpsk_ad^2^2))`; `idele_norm k (ring_matrix_det (adele_ring k)
          (x2:gpsk_ad^2^2))`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GPSK_ADET_POS THEN ASM_MESON_TAC[GPSK_COMPACT_IN_CARRIER];
    ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;

let GPSK_BAND_ARITH = prove
 (`!m M m1 M1 m2 M2 dw dx dy n:real.
     &0 < m /\ m <= dw /\ dw <= M /\
     &0 < m1 /\ m1 <= dx /\ dx <= M1 /\
     &0 < m2 /\ m2 <= dy /\ dy <= M2 /\
     &0 <= n /\ dw * dx = n * dy
     ==> (m * m1) / M2 <= n /\ n <= (M * M1) / m2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < M2 /\ &0 < dy /\ &0 < dx /\ &0 < dw` STRIP_ASSUME_TAC
  THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ] THEN CONJ_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `n * dy:real` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REAL_ARITH_TAC]);;

let GPSK_KERNEL_ON_NONZERO = prove
 (`!(k:A ring) s (f:gpsk_ad^2^2->complex) x y.
     ~(adelic_kernel_on k s f x y = Cx(&0))
     ==> ?c. c IN s /\ c IN group_carrier(general_linear_group k) /\
         ~(f(ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k)
             (group_inv (general_linear_group(adele_ring k)) x)
                 (ring_matrix_map (adele_map k) c)) y) = Cx(&0))`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(TAUT `(~q ==> p) ==> (~p ==> q)`) THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:A^2^2->bool`; `f:gpsk_ad^2^2->complex`; `x:gpsk_ad^2^2`;
       `y:gpsk_ad^2^2`;
    `{}:A^2^2->bool`] GPSK_KERNEL_ON_VSUM) THEN
  REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY; VSUM_CLAUSES; COMPLEX_VEC_0] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let GPSK_KERNEL_BAND = prove
 (`!(k:A ring) (f:gpsk_ad^2^2->complex) c1 c2.
     number_field k /\ (?cpt. compact_in (general_linear_topology (adele_ring
         k) (adele_topology k)) cpt /\ !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
             compact_in (general_linear_topology (adele_ring k) (adele_topology
                 k)) c1 /\ compact_in (general_linear_topology (adele_ring k)
                     (adele_topology k)) c2
     ==> ?a b. &0 < a /\
               !s x y z.
                  x IN c1 /\ y IN c2 /\ ring_unit (adele_ring k) z /\
                  ~(adelic_kernel_on k s f x (ring_matrix_mul (adele_ring k)
                      (ring_matrix_scalar (adele_ring k) z) y) = Cx(&0))
                  ==> a <= idele_norm k z pow 2 /\
                      idele_norm k z pow 2 <= b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `cpt:gpsk_ad^2^2->bool`] GPSK_DET_BOUNDS) THEN
  MP_TAC(ISPECL [`k:A ring`; `c1:gpsk_ad^2^2->bool`] GPSK_DET_BOUNDS) THEN
  MP_TAC(ISPECL [`k:A ring`; `c2:gpsk_ad^2^2->bool`] GPSK_DET_BOUNDS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`m2:real`; `M2:real`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`m1:real`; `M1:real`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`m:real`; `M:real`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`(m * m1) / M2`; `(M * M1) / m2`] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_SIMP_TAC[REAL_LT_MUL] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `q:A^2^2` STRIP_ASSUME_TAC o
    MATCH_MP GPSK_KERNEL_ON_NONZERO) THEN
  SUBGOAL_THEN
   `(x:gpsk_ad^2^2) IN group_carrier(general_linear_group(adele_ring k)) /\
       (y:gpsk_ad^2^2) IN group_carrier(general_linear_group(adele_ring k)) /\
    ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k) (group_inv
        (general_linear_group(adele_ring k)) x) (ring_matrix_map (adele_map k)
            (q:A^2^2))) (ring_matrix_mul (adele_ring k) (ring_matrix_scalar
                (adele_ring k) z) y) IN (cpt:gpsk_ad^2^2->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GPSK_COMPACT_IN_CARRIER]; ALL_TAC] THEN
  MATCH_MP_TAC(SPECL
   [`m:real`; `M:real`; `m1:real`; `M1:real`; `m2:real`; `M2:real`;
    `idele_norm k (ring_matrix_det (adele_ring k) (ring_matrix_mul (adele_ring
        k) (ring_matrix_mul (adele_ring k) (group_inv
            (general_linear_group(adele_ring k)) x) (ring_matrix_map (adele_map
                k) (q:A^2^2))) (ring_matrix_mul (adele_ring k)
                    (ring_matrix_scalar (adele_ring k) z) y)))`;
    `idele_norm k (ring_matrix_det (adele_ring k) (x:gpsk_ad^2^2))`;
        `idele_norm k (ring_matrix_det (adele_ring k) (y:gpsk_ad^2^2))`;
            `idele_norm (k:A ring) z pow 2`]
   GPSK_BAND_ARITH) THEN
  ASM_SIMP_TAC[REAL_LE_POW_2; GPSK_ADET_KA]);;


(* ------------------------------------------------------------------------- *)
(* A band of ideles is covered by the translates of ONE compact set under    *)
(* the principal ideles (the argument of the local lemma IDELE_NORM_BAND_    *)
(* CLASS_COMPACT of FLT/idelefundomain.ml, kept on the level of the ideles:  *)
(* the compact cover of the norm one ideles and the continuous section of    *)
(* the norm).                                                                *)
(* ------------------------------------------------------------------------- *)

let GPSK_RING_UNIT_REARRANGE = prove
 (`!r u v x:B.
        ring_unit r u /\ ring_unit r v /\ x IN ring_carrier r
        ==> ring_mul r (ring_mul r (ring_inv r v) x) v = x /\
            ring_mul r (ring_inv r u)
              (ring_mul r v (ring_mul r u (ring_mul r (ring_inv r v) x))) =
            x`,
  let th1 = RING_RULE
   `!r a b x:B. a IN ring_carrier r /\ b IN ring_carrier r /\
                x IN ring_carrier r
                ==> ring_mul r (ring_mul r a x) b =
                    ring_mul r (ring_mul r a b) x`
  and th2 = RING_RULE
   `!r a b c d x:B.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
        d IN ring_carrier r /\ x IN ring_carrier r
        ==> ring_mul r a (ring_mul r b (ring_mul r c (ring_mul r d x))) =
            ring_mul r (ring_mul r a c) (ring_mul r (ring_mul r d b) x)` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(u:B) IN ring_carrier r /\ v IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS `ring_mul r (ring_mul r (ring_inv r v) v) x:B` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC th1 THEN ASM_SIMP_TAC[RING_INV];
      ASM_SIMP_TAC[RING_MUL_LINV; RING_MUL_LID]];
    TRANS_TAC EQ_TRANS
     `ring_mul r (ring_mul r (ring_inv r u) u)
                 (ring_mul r (ring_mul r (ring_inv r v) v) x):B` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC th2 THEN ASM_SIMP_TAC[RING_INV];
      ASM_SIMP_TAC[RING_MUL_LINV; RING_MUL_LID]]]);;

let GPSK_IDELE_BAND_COVER = prove
 (`!(k:A ring) a b.
     number_field k /\ &0 < a
     ==> ?c0. compact_in (idele_topology k) c0 /\
              !z. ring_unit (adele_ring k) z /\
                  a <= idele_norm k z /\ idele_norm k z <= b
                  ==> ?p z0. p IN principal_ideles k /\ z0 IN c0 /\
                             z = ring_mul (adele_ring k) p z0`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `w:gpsk_ad->bool` STRIP_ASSUME_TAC o
    MATCH_MP NORM_ONE_IDELE_COMPACT_COVER) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `s:real->gpsk_ad` STRIP_ASSUME_TAC o
    MATCH_MP IDELE_NORM_CONTINUOUS_SECTION) THEN
  SUBGOAL_THEN
   `!r. &0 < r ==> ring_unit (adele_ring k) ((s:real->gpsk_ad) r)`
  ASSUME_TAC THENL
   [X_GEN_TAC `r:real` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism])
    THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; UNIT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
    ASM_SIMP_TAC[UNIT_GROUP; SUBSET; IN_ELIM_THM; FIELD_UNIT; FIELD_REAL_RING;
                 REAL_RING_CLAUSES; IN_UNIV; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  EXISTS_TAC
   `group_setmul (unit_group(adele_ring k))
      (IMAGE (s:real->gpsk_ad) (real_interval[a,b])) w` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC COMPACT_IN_GROUP_SETMUL THEN
    ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES] THEN
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `subtopology euclideanreal {x:real | &0 < x}` THEN
    ASM_REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY;
                    COMPACT_IN_EUCLIDEANREAL_INTERVAL] THEN
    REWRITE_TAC[SUBSET; IN_REAL_INTERVAL; IN_ELIM_THM] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `x:gpsk_ad` THEN STRIP_TAC THEN
  ABBREV_TAC `t = idele_norm k (x:gpsk_ad)` THEN
  SUBGOAL_THEN `&0 < (t:real)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `y = ring_mul (adele_ring k)
          (ring_inv (adele_ring k) ((s:real->gpsk_ad) t)) x` THEN
  SUBGOAL_THEN `(x:gpsk_ad) IN ring_carrier(adele_ring k)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_unit]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring k) (y:gpsk_ad) /\ idele_norm k y = &1`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_unit (adele_ring k) (y:gpsk_ad)` ASSUME_TAC THENL
     [EXPAND_TAC "y" THEN ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV];
      ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN
     `ring_mul (adele_ring k) y ((s:real->gpsk_ad) t) = x`
    ASSUME_TAC THENL
     [EXPAND_TAC "y" THEN
      MP_TAC(ISPECL
       [`adele_ring(k:A ring)`; `(s:real->gpsk_ad) t`;
        `(s:real->gpsk_ad) t`; `x:gpsk_ad`] GPSK_RING_UNIT_REARRANGE) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `y:gpsk_ad`; `(s:real->gpsk_ad) t`]
      IDELE_NORM_MUL) THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `&0 < (t:real)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:gpsk_ad`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `adele_map k (q:A) IN principal_ideles k` ASSUME_TAC THENL
   [REWRITE_TAC[principal_ideles; IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` PRINCIPAL_IDELES_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_unit (adele_ring k) (adele_map k (q:A))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_ADELE_MAP]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_inv (adele_ring k) (adele_map k (q:A))`;
    `ring_mul (adele_ring k) ((s:real->gpsk_ad) t)
       (ring_mul (adele_ring k) (adele_map k (q:A)) y)`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [subgroup_of]) THEN
    REWRITE_TAC[UNIT_GROUP] THEN ASM_SMT_TAC[];
    REWRITE_TAC[group_setmul; UNIT_GROUP; IN_ELIM_THM; IN_IMAGE;
                IN_REAL_INTERVAL] THEN
    ASM_SMT_TAC[];
    EXPAND_TAC "y" THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`adele_ring(k:A ring)`; `adele_map k (q:A)`; `(s:real->gpsk_ad) t`;
      `x:gpsk_ad`] GPSK_RING_UNIT_REARRANGE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]]);;


(* ------------------------------------------------------------------------- *)
(* Integrals over a fundamental domain omega of the principal ideles:        *)
(* a continuous function on the ideles that is invariant under the principal *)
(* ideles and vanishes off a band a <= |z| <= b, 0 < a, is bounded and       *)
(* integrable on omega.                                                      *)
(* ------------------------------------------------------------------------- *)

let GPSK_NUZ_FACTS = prove
 (`!(k:A ring) nuz omega.
     number_field k /\ haar_measure (unit_group(adele_ring k)) (idele_topology
         k) nuz /\ fundamental_domain (principal_ideles k) (ring_mul
             (adele_ring k)) nuz omega
     ==> radon_measure (idele_topology k) nuz /\
         left_invariant_measure (unit_group(adele_ring k)) nuz /\
         measure_carrier nuz = {z | ring_unit (adele_ring k) z} /\
         omega IN measure_sets nuz /\
         (!z. z IN omega ==> ring_unit (adele_ring k) z) /\
         measure_carrier (restrict_measure nuz omega) = omega`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `measure_carrier nuz = {z:gpsk_ad | ring_unit (adele_ring k) z}`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [left_invariant_measure]) THEN
    REWRITE_TAC[UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `(omega:gpsk_ad->bool) IN measure_sets nuz` ASSUME_TAC THENL
   [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MEASURE_SETS_SUBSET_CARRIER) THEN
  ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM]);;

let GPSK_BAND_BOUNDED = prove
 (`!(k:A ring) (h:gpsk_ad->complex) a b.
     number_field k /\ continuous_map (idele_topology k,euclidean) h /\ (!p z.
         p IN principal_ideles k /\ ring_unit (adele_ring k) z ==> h(ring_mul
             (adele_ring k) p z) = h z) /\ &0 < a /\ (!z. ring_unit (adele_ring
                 k) z /\ ~(h z = Cx(&0)) ==> a <= idele_norm k z /\ idele_norm
                     k z <= b)
     ==> ?bd. &0 < bd /\ !z. ring_unit (adele_ring k) z ==> norm(h z) <= bd`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:real`; `b:real`] GPSK_IDELE_BAND_COVER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:gpsk_ad->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `bounded (IMAGE (h:gpsk_ad->complex) c0)` MP_TAC THENL
   [MATCH_MP_TAC COMPACT_IMP_BOUNDED THEN
    REWRITE_TAC[GSYM COMPACT_IN_EUCLIDEAN] THEN
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `idele_topology (k:A ring)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `bd:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:gpsk_ad` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(h:gpsk_ad->complex) z = Cx(&0)` THENL
   [ASM_REWRITE_TAC[COMPLEX_NORM_0] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `?p z0. p IN principal_ideles k /\ z0 IN c0 /\
           (z:gpsk_ad) = ring_mul (adele_ring k) p z0`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (adele_ring k) (z0:gpsk_ad)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`idele_topology (k:A ring)`; `c0:gpsk_ad->bool`]
      COMPACT_IN_SUBSET_TOPSPACE) THEN
    ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

let GPSK_OMEGA_INTEGRABLE = prove
 (`!(k:A ring) nuz omega (h:gpsk_ad->complex) a b.
     number_field k /\ haar_measure (unit_group(adele_ring k)) (idele_topology
         k) nuz /\ fundamental_domain (principal_ideles k) (ring_mul
             (adele_ring k)) nuz omega /\
     continuous_map (idele_topology k,euclidean) h /\ (!p z. p IN
         principal_ideles k /\ ring_unit (adele_ring k) z ==> h(ring_mul
             (adele_ring k) p z) = h z) /\ &0 < a /\ (!z. ring_unit (adele_ring
                 k) z /\ ~(h z = Cx(&0)) ==> a <= idele_norm k z /\ idele_norm
                     k z <= b)
     ==> measure_integrable (restrict_measure nuz omega) h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `nuz:gpsk_ad measure_space`;
                 `omega:gpsk_ad->bool`] GPSK_NUZ_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:gpsk_ad->complex`; `a:real`; `b:real`]
    GPSK_BAND_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bd:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC MEASURE_INTEGRABLE_OF_NORM_INTEGRABLE THEN CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_RESTRICT_MEASURE THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RADON_MEASURE_MEASURABLE_CONTINUOUS_MAP THEN
    EXISTS_TAC `idele_topology (k:A ring)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_DOMINATED THEN
  EXISTS_TAC
   `\z:gpsk_ad.
      if z IN omega INTER
              {x | ring_unit (adele_ring k) x /\
                   a <= idele_norm k x /\ idele_norm k x <= b}
      then bd else &0` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_RESTRICT_MEASURE THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RADON_MEASURE_MEASURABLE_CONTINUOUS_MAP THEN
    EXISTS_TAC `idele_topology (k:A ring)` THEN
    ASM_REWRITE_TAC[GSYM CONTINUOUS_MAP_EQ_LIFT] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC(MESON[MEASURE_REAL_INTEGRAL_INDICATOR_CONST]
     `!m s (c:real).
        s IN measure_finite m
        ==> measure_real_integrable m (\x:Z. if x IN s then c else &0)`) THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM; INTER_SUBSET] THEN
    MATCH_MP_TAC IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_FINITE THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[NORM_POS_LE; IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `z:gpsk_ad` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_unit (adele_ring k) (z:gpsk_ad)` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(h:gpsk_ad->complex) z = Cx(&0)` THENL
     [ASM_REWRITE_TAC[COMPLEX_NORM_0] THEN COND_CASES_TAC THEN
      ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN
       `a <= idele_norm k (z:gpsk_ad) /\ idele_norm k z <= b`
       (fun th -> REWRITE_TAC[th]) THENL
       [ASM_SMT_TAC[]; ASM_SIMP_TAC[]]]]);;


(* ------------------------------------------------------------------------- *)
(* The integral over omega of a function that is invariant under the         *)
(* principal ideles does not depend on omega and is invariant under          *)
(* translation of the variable by an idele.                                  *)
(* ------------------------------------------------------------------------- *)

let GPSK_OMEGA_INDEPENDENT = prove
 (`!(k:A ring) nuz omega omega' (h:gpsk_ad->complex).
     number_field k /\ haar_measure (unit_group(adele_ring k)) (idele_topology
         k) nuz /\ fundamental_domain (principal_ideles k) (ring_mul
             (adele_ring k)) nuz omega /\ fundamental_domain (principal_ideles
                 k) (ring_mul (adele_ring k)) nuz omega' /\
     measure_measurable nuz h /\ (!p z. p IN principal_ideles k /\ ring_unit
         (adele_ring k) z ==> h(ring_mul (adele_ring k) p z) = h z)
     ==> (measure_integrable (restrict_measure nuz omega) h <=>
          measure_integrable (restrict_measure nuz omega') h) /\
         measure_integral (restrict_measure nuz omega) h =
         measure_integral (restrict_measure nuz omega') h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `nuz:gpsk_ad measure_space`;
                 `omega:gpsk_ad->bool`] GPSK_NUZ_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRINCIPAL_IDELES_SUBGROUP) THEN
  MATCH_MP_TAC(ISPECL
   [`subgroup_generated (unit_group(adele_ring k))
                        (principal_ideles (k:A ring))`;
    `ring_mul (adele_ring (k:A ring))`; `nuz:gpsk_ad measure_space`;
    `omega:gpsk_ad->bool`; `omega':gpsk_ad->bool`; `h:gpsk_ad->complex`]
   FUNDAMENTAL_DOMAIN_INTEGRAL_INVARIANT_EQ) THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`unit_group(adele_ring (k:A ring))`;
      `group_carrier(unit_group(adele_ring (k:A ring)))`;
      `principal_ideles (k:A ring)`]
     GROUP_ACTION_SUBGROUP_TRANSLATION_SUBGROUP) THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN REWRITE_TAC[UNIT_GROUP] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subgroup_of]) THEN
    REWRITE_TAC[UNIT_GROUP];
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 COUNTABLE_PRINCIPAL_IDELES];
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    X_GEN_TAC `p:gpsk_ad` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [left_invariant_measure]) THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[GPSK_PRINCIPAL_SCALAR];
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; IN_ELIM_THM]]);;

let GPSK_OMEGA_TRANSLATE = prove
 (`!(k:A ring) nuz omega (h:gpsk_ad->complex) w.
     number_field k /\ haar_measure (unit_group(adele_ring k)) (idele_topology
         k) nuz /\ fundamental_domain (principal_ideles k) (ring_mul
             (adele_ring k)) nuz omega /\
     measure_measurable nuz h /\ (!p z. p IN principal_ideles k /\ ring_unit
         (adele_ring k) z ==> h(ring_mul (adele_ring k) p z) = h z) /\
             ring_unit (adele_ring k) w
     ==> (measure_integrable (restrict_measure nuz omega)
            (\z. h(ring_mul (adele_ring k) w z)) <=>
          measure_integrable (restrict_measure nuz omega) h) /\
         measure_integral (restrict_measure nuz omega) (\z. h(ring_mul
             (adele_ring k) w z)) =
         measure_integral (restrict_measure nuz omega) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `nuz:gpsk_ad measure_space`;
                 `omega:gpsk_ad->bool`] GPSK_NUZ_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRINCIPAL_IDELES_SUBGROUP) THEN
  SUBGOAL_THEN
   `fundamental_domain (principal_ideles k) (ring_mul (adele_ring k)) nuz
      (left_coset (unit_group(adele_ring (k:A ring))) w omega)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`unit_group(adele_ring (k:A ring))`; `principal_ideles (k:A ring)`;
      `nuz:gpsk_ad measure_space`; `omega:gpsk_ad->bool`; `w:gpsk_ad`]
     FUNDAMENTAL_DOMAIN_LEFT_COSET) THEN
    REWRITE_TAC[UNIT_GROUP; ABELIAN_UNIT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subgroup_of]) THEN
    REWRITE_TAC[UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `left_coset (unit_group(adele_ring (k:A ring))) w (omega:gpsk_ad->bool)
    IN measure_sets nuz`
  ASSUME_TAC THENL [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. ring_unit (adele_ring k) x
        ==> (ring_mul (adele_ring k) w x IN
             left_coset (unit_group(adele_ring (k:A ring))) w omega <=>
             x IN omega)`
  ASSUME_TAC THENL
   [REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE; UNIT_GROUP] THEN
    X_GEN_TAC `x:gpsk_ad` THEN DISCH_TAC THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x':gpsk_ad` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `x:gpsk_ad = x'` (fun th -> ASM_REWRITE_TAC[th]) THEN
      MP_TAC(ISPECL
       [`unit_group(adele_ring (k:A ring))`; `w:gpsk_ad`; `x:gpsk_ad`;
        `x':gpsk_ad`] GROUP_MUL_LCANCEL) THEN
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      DISCH_TAC THEN EXISTS_TAC `x:gpsk_ad` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`unit_group(adele_ring (k:A ring))`; `nuz:gpsk_ad measure_space`;
    `w:gpsk_ad`;
    `left_coset (unit_group(adele_ring (k:A ring))) w
                (omega:gpsk_ad->bool)`;
    `omega:gpsk_ad->bool`; `h:gpsk_ad->complex`]
   LEFT_INVARIANT_RESTRICT_INTEGRAL_TRANSLATE) THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC GPSK_OMEGA_INDEPENDENT THEN EXISTS_TAC `k:A ring` THEN
  ASM_REWRITE_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* Copies: the integral over a restricted measure as the integral of the     *)
(* function cut off outside the set; an integrable function is integrable    *)
(* on a measurable subset (the two lemmas                                    *)
(* MEASURE_INTEGRAL_RESTRICT_MEASURE_IF and                                  *)
(* MEASURE_INTEGRABLE_RESTRICT_MEASURE_OF_INTEGRABLE of FLT/cuspunfold.ml,   *)
(* which is not on this chain: proofs copied); a function that vanishes on   *)
(* s outside d has the same integral over d and over s.                      *)
(* ------------------------------------------------------------------------- *)

let GPSK_INTEGRAL_RESTRICT_IF = prove
 (`!(m:Z measure_space) (e:Z->bool) (h:Z->real^N).
        e IN measure_sets m
        ==> (measure_integrable (restrict_measure m e) h <=>
             measure_integrable m (\x. if x IN e then h x else vec 0)) /\
            measure_integral (restrict_measure m e) h =
            measure_integral m (\x. if x IN e then h x else vec 0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[measure_integrable; measure_integral] THEN
  ASM_SIMP_TAC[COND_COMPONENT; VEC_COMPONENT;
      MEASURE_REAL_INTEGRAL_RESTRICT]);;

let GPSK_INTEGRABLE_RESTRICT = prove
 (`!(m:Z measure_space) (e:Z->bool) (h:Z->real^N).
        e IN measure_sets m /\ measure_integrable m h
        ==> measure_integrable (restrict_measure m e) h`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GPSK_INTEGRAL_RESTRICT_IF] THEN
  POP_ASSUM MP_TAC THEN
  REWRITE_TAC[measure_integrable; COND_COMPONENT; VEC_COMPONENT] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `i:num` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o BETA_RULE o
    GEN_REWRITE_RULE I [MEASURE_REAL_INTEGRABLE_ABS_EQ]) THEN
  ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_CASES_ZERO] THEN
  MP_TAC(ISPECL
   [`m:Z measure_space`;
    `\x:Z. abs(if x IN e then (h:Z->real^N) x$i else &0)`;
    `\x:Z. abs((h:Z->real^N) x$i)`] MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_REAL_ABS THEN
    ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_CASES_ZERO];
    X_GEN_TAC `x:Z` THEN DISCH_TAC THEN COND_CASES_TAC THEN REAL_ARITH_TAC]);;

let GPSK_INTEGRAL_RESTRICT_SUPPORT = prove
 (`!(m:Z measure_space) s d (h:Z->complex).
        s IN measure_sets m /\ d IN measure_sets m /\ d SUBSET s /\
        (!x. x IN s /\ ~(x IN d) ==> h x = Cx(&0))
        ==> (measure_integrable (restrict_measure m d) h <=>
             measure_integrable (restrict_measure m s) h) /\
            measure_integral (restrict_measure m d) h =
            measure_integral (restrict_measure m s) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GPSK_INTEGRAL_RESTRICT_IF] THEN
  SUBGOAL_THEN
   `(\x:Z. if x IN d then (h:Z->complex) x else vec 0) =
    (\x. if x IN s then h x else vec 0)`
   (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[FUN_EQ_THM; COMPLEX_VEC_0] THEN X_GEN_TAC `x:Z` THEN
  ASM_CASES_TAC `(x:Z) IN d` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `(x:Z) IN s` (fun th -> REWRITE_TAC[th]) THEN
    ASM SET_TAC[];
    COND_CASES_TAC THEN ASM_SIMP_TAC[]]);;

(* The arithmetic of the choice of e in a continuity proof (the local lemma  *)
(* of CONTINUOUS_MAP_PARAMETRIC_INTEGRAL_COMPACT_CARRIER of work/            *)
(* spectralcuspintegral.ml).                                                 *)
let GPSK_EPS_BOUND = prove
 (`!r b. &0 < r
         ==> &0 < r / (&2 * (abs b + &1)) /\
             &2 * (r / (&2 * (abs b + &1))) * b < r`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &2 * (abs (b:real) + &1)` ASSUME_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN `&2 * (r / (&2 * (abs b + &1))) * b = (r * b) / (abs b + &1)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < &2 * (abs (b:real) + &1)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_ARITH `&0 < abs (b:real) + &1`] THEN
  ASM_SIMP_TAC[REAL_LT_LMUL_EQ] THEN REAL_ARITH_TAC);;


(* ------------------------------------------------------------------------- *)
(* Continuity in a parameter t of the integral over omega of h(t,z), for h   *)
(* continuous on the product, invariant under the principal ideles in z and  *)
(* 0 off ONE band: on the band h(t,z) - h(t0,z) is small for t near t0,      *)
(* uniformly in z (tube lemma on the compact cover), and the band of omega   *)
(* has finite measure.                                                       *)
(* ------------------------------------------------------------------------- *)

let GPSK_OMEGA_CONTINUOUS = prove
 (`!(k:A ring) nuz omega (ptop:Z topology) (h:Z#gpsk_ad->complex) a b.
     number_field k /\ haar_measure (unit_group(adele_ring k)) (idele_topology
         k) nuz /\ fundamental_domain (principal_ideles k) (ring_mul
             (adele_ring k)) nuz omega /\
     continuous_map (prod_topology ptop (idele_topology k),euclidean) h /\
     (!t p z. t IN topspace ptop /\ p IN principal_ideles k /\ ring_unit
         (adele_ring k) z
              ==> h(t,ring_mul (adele_ring k) p z) = h(t,z)) /\
     &0 < a /\
     (!t z. t IN topspace ptop /\ ring_unit (adele_ring k) z /\ ~(h(t,z) =
         Cx(&0))
            ==> a <= idele_norm k z /\ idele_norm k z <= b)
     ==> continuous_map (ptop,euclidean)
           (\t. measure_integral (restrict_measure nuz omega) (\z. h(t,z)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `nuz:gpsk_ad measure_space`;
                 `omega:gpsk_ad->bool`] GPSK_NUZ_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `d = omega INTER
        {x:gpsk_ad | ring_unit (adele_ring k) x /\
                     a <= idele_norm k x /\ idele_norm k x <= b}` THEN
  SUBGOAL_THEN `(d:gpsk_ad->bool) IN measure_finite nuz /\ d SUBSET omega`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN REWRITE_TAC[INTER_SUBSET] THEN
    MATCH_MP_TAC IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_FINITE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(d:gpsk_ad->bool) IN measure_sets nuz` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:Z. t IN topspace ptop
          ==> continuous_map (idele_topology k,euclidean)
                (\z. (h:Z#gpsk_ad->complex)(t,z))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(\z:gpsk_ad. (h:Z#gpsk_ad->complex)(t,z)) = h o (\z. (t,z))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `prod_topology (ptop:Z topology) (idele_topology (k:A ring))`
    THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_ID;
                    CONTINUOUS_MAP_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:Z. t IN topspace ptop
          ==> measure_integrable (restrict_measure nuz d)
                (\z. (h:Z#gpsk_ad->complex)(t,z)) /\
              measure_integral (restrict_measure nuz omega) (\z. h(t,z)) =
              measure_integral (restrict_measure nuz d) (\z. h(t,z))`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:Z` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`nuz:gpsk_ad measure_space`; `omega:gpsk_ad->bool`;
      `d:gpsk_ad->bool`; `\z:gpsk_ad. (h:Z#gpsk_ad->complex)(t,z)`]
     GPSK_INTEGRAL_RESTRICT_SUPPORT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:gpsk_ad` THEN EXPAND_TAC "d" THEN
      REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC GPSK_OMEGA_INTEGRABLE THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `a:real`; `b:real`] THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:real`; `b:real`] GPSK_IDELE_BAND_COVER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:gpsk_ad->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!z:gpsk_ad. z IN c0 ==> ring_unit (adele_ring k) z`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`idele_topology (k:A ring)`; `c0:gpsk_ad->bool`]
      COMPACT_IN_SUBSET_TOPSPACE) THEN
    ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM MTOPOLOGY_EUCLIDEAN_METRIC; CONTINUOUS_MAP_TO_METRIC] THEN
  X_GEN_TAC `t0:Z` THEN DISCH_TAC THEN X_GEN_TAC `r:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`r:real`; `measure_value nuz (d:gpsk_ad->bool)`]
    GPSK_EPS_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `e = r / (&2 * (abs(measure_value nuz (d:gpsk_ad->bool)) + &1))` THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `tb = {q:Z#gpsk_ad |
          q IN topspace(prod_topology ptop (idele_topology k)) /\
          (h q - h(t0,SND q):complex) IN ball(vec 0,e)}` THEN
  SUBGOAL_THEN
   `open_in (prod_topology ptop (idele_topology k)) (tb:Z#gpsk_ad->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "tb" THEN MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `euclidean:complex topology` THEN
    REWRITE_TAC[OPEN_IN_EUCLIDEAN; OPEN_BALL] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB THEN ASM_REWRITE_TAC[ETA_AX] THEN
    SUBGOAL_THEN
     `(\q:Z#gpsk_ad. (h:Z#gpsk_ad->complex)(t0,SND q)) =
      (\z. h(t0,z)) o SND`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `idele_topology (k:A ring)` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_SND];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ptop:Z topology`; `idele_topology (k:A ring)`; `t0:Z`;
    `c0:gpsk_ad->bool`; `tb:Z#gpsk_ad->bool`] TUBE_LEMMA_RIGHT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "tb" THEN
    REWRITE_TAC[SUBSET] THEN GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
    REWRITE_TAC[IN_CROSS; IN_SING; IN_ELIM_THM; TOPSPACE_PROD_TOPOLOGY] THEN
    MAP_EVERY X_GEN_TAC [`t:Z`; `z:gpsk_ad`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
    ASM_REWRITE_TAC[VECTOR_SUB_REFL; CENTRE_IN_BALL] THEN
    ASM_SMT_TAC[COMPACT_IN_SUBSET_TOPSPACE; SUBSET];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:Z->bool`
   (X_CHOOSE_THEN `v:gpsk_ad->bool` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `u:Z->bool` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:Z` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(t:Z) IN topspace ptop` ASSUME_TAC THENL
   [ASM_SMT_TAC[OPEN_IN_SUBSET; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[MBALL_EUCLIDEAN; IN_BALL; dist] THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL
   [`restrict_measure nuz (d:gpsk_ad->bool)`;
    `\z:gpsk_ad. (h:Z#gpsk_ad->complex)(t0,z)`;
    `\z:gpsk_ad. (h:Z#gpsk_ad->complex)(t,z)`] MEASURE_INTEGRAL_SUB) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC `&2 * e * measure_value nuz (d:gpsk_ad->bool)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`restrict_measure nuz (d:gpsk_ad->bool)`;
    `\x:gpsk_ad. (h:Z#gpsk_ad->complex)(t0,x) - h(t,x)`; `e:real`]
   MEASURE_INTEGRAL_NORM_BOUND) THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM; SUBSET_REFL] THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `x:gpsk_ad` THEN
  EXPAND_TAC "d" THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?p z0. p IN principal_ideles k /\ z0 IN c0 /\
           (x:gpsk_ad) = ring_mul (adele_ring k) p z0`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(t:Z,z0:gpsk_ad) IN tb` MP_TAC THENL
   [UNDISCH_TAC `(u:Z->bool) CROSS (v:gpsk_ad->bool) SUBSET tb` THEN
    REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(MP_TAC o SPEC `(t:Z,z0:gpsk_ad)`) THEN
    REWRITE_TAC[IN_CROSS] THEN DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  EXPAND_TAC "tb" THEN REWRITE_TAC[IN_ELIM_THM; IN_BALL_0] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[] THEN
  MESON_TAC[NORM_SUB; REAL_LT_IMP_LE]);;


(* ------------------------------------------------------------------------- *)
(* Statement (2): the band of the SQUARE of the norm in a fundamental        *)
(* domain of the principal ideles has finite measure (IDELE_FUNDAMENTAL_     *)
(* DOMAIN_NORM_BAND_FINITE of FLT/idelefundomain.ml: square roots; omega     *)
(* consists of ideles). The band of the kernel in terms of the norm.         *)
(* ------------------------------------------------------------------------- *)

let GPSK_SQ_BAND = prove
 (`!n a b. &0 <= n /\ &0 < a /\ &0 <= b
           ==> (a <= n pow 2 /\ n pow 2 <= b <=>
                sqrt a <= n /\ n <= sqrt b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`sqrt a`; `n:real`] REAL_LE_SQUARE_ABS) THEN
  MP_TAC(SPECL [`n:real`; `sqrt b`] REAL_LE_SQUARE_ABS) THEN
  SUBGOAL_THEN `&0 <= a /\ &0 <= sqrt a /\ &0 <= sqrt b` STRIP_ASSUME_TAC
  THENL [ASM_SIMP_TAC[SQRT_POS_LE; REAL_LT_IMP_LE]; ALL_TAC] THEN
  ASM_SIMP_TAC[SQRT_POW_2; REAL_ARITH `&0 <= x ==> abs x = x`] THEN
  MESON_TAC[]);;

let GPS_IDELE_BAND_FINITE = prove
 (`!(k:A ring) nuz omega a b.
     number_field k /\ haar_measure (unit_group(adele_ring k)) (idele_topology
         k) nuz /\ fundamental_domain (principal_ideles k) (ring_mul
             (adele_ring k)) nuz omega /\ &0 < a
     ==> omega INTER
         {z | a <= idele_norm k z pow 2 /\ idele_norm k z pow 2 <= b}
         IN measure_finite nuz`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `nuz:gpsk_ad measure_space`;
                 `omega:gpsk_ad->bool`] GPSK_NUZ_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `&0 <= b` THENL
   [SUBGOAL_THEN
     `omega INTER
      {z:gpsk_ad | a <= idele_norm k z pow 2 /\ idele_norm k z pow 2 <= b} =
      omega INTER
      {x | ring_unit (adele_ring k) x /\
           sqrt a <= idele_norm k x /\ idele_norm k x <= sqrt b}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
      X_GEN_TAC `z:gpsk_ad` THEN
      ASM_CASES_TAC `(z:gpsk_ad) IN omega` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_unit (adele_ring k) (z:gpsk_ad)` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GPSK_SQ_BAND THEN
      ASM_SIMP_TAC[IDELE_NORM_POS; REAL_LT_IMP_LE];
      MATCH_MP_TAC IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_FINITE THEN
      ASM_REWRITE_TAC[SQRT_LT_0]];
    SUBGOAL_THEN
     `omega INTER
      {z:gpsk_ad | a <= idele_norm k z pow 2 /\ idele_norm k z pow 2 <= b} =
      {}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; NOT_IN_EMPTY] THEN
      X_GEN_TAC `z:gpsk_ad` THEN STRIP_TAC THEN
      MP_TAC(SPEC `idele_norm k (z:gpsk_ad)` REAL_LE_POW_2) THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[MEASURE_FINITE_EMPTY]]]);;

let GPSK_KERNEL_BAND1 = prove
 (`!(k:A ring) (f:gpsk_ad^2^2->complex) c1 c2.
     number_field k /\ (?cpt. compact_in (general_linear_topology (adele_ring
         k) (adele_topology k)) cpt /\ !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
             compact_in (general_linear_topology (adele_ring k) (adele_topology
                 k)) c1 /\ compact_in (general_linear_topology (adele_ring k)
                     (adele_topology k)) c2
     ==> ?a b. &0 < a /\
               !s x y z.
                  x IN c1 /\ y IN c2 /\ ring_unit (adele_ring k) z /\
                  ~(adelic_kernel_on k s f x (ring_matrix_mul (adele_ring k)
                      (ring_matrix_scalar (adele_ring k) z) y) = Cx(&0))
                  ==> a <= idele_norm k z /\ idele_norm k z <= b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsk_ad^2^2->complex`; `c1:gpsk_ad^2^2->bool`;
      `c2:gpsk_ad^2^2->bool`]
    GPSK_KERNEL_BAND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `cpt:gpsk_ad^2^2->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:real`
   (X_CHOOSE_THEN `b0:real` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`sqrt a0`; `sqrt b0`] THEN
  ASM_REWRITE_TAC[SQRT_LT_0] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`s:A^2^2->bool`; `x:gpsk_ad^2^2`; `y:gpsk_ad^2^2`; `z:gpsk_ad`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`idele_norm k (z:gpsk_ad)`; `a0:real`; `b0:real`]
    GPSK_SQ_BAND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_SIMP_TAC[IDELE_NORM_POS];
      MP_TAC(SPEC `idele_norm k (z:gpsk_ad)` REAL_LE_POW_2) THEN
      ASM_REAL_ARITH_TAC];
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;


(* ------------------------------------------------------------------------- *)
(* Invariance of the kernel: under the global points in each variable        *)
(* (reindexing), and the passage of a scalar matrix from one variable to     *)
(* the other (termwise).                                                     *)
(* ------------------------------------------------------------------------- *)

let GPSK_SUPPORT_FINITE = prove
 (`!(k:A ring) (cpt:gpsk_ad^2^2->bool) x y.
     number_field k /\ compact_in (general_linear_topology (adele_ring k)
         (adele_topology k)) cpt /\ x IN
             group_carrier(general_linear_group(adele_ring k)) /\ y IN
                 group_carrier(general_linear_group(adele_ring k))
     ==> FINITE {c | c IN group_carrier(general_linear_group k) /\
         ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k)
             (group_inv (general_linear_group(adele_ring k)) x)
                 (ring_matrix_map (adele_map k) c)) y IN cpt}`,
  REWRITE_TAC[GPSK_GL] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[GPSK_GL] ADELE_GL2_GLOBAL_POINTS_COMPACT_FINITE)
  THEN ASM_REWRITE_TAC[]);;

let GPSK_GLOBAL_MUL = prove
 (`!(k:A ring) (q:A^2^2) (c:A^2^2).
     number_field k /\ q IN group_carrier(general_linear_group k) /\ c IN
         group_carrier(general_linear_group k)
     ==> ring_matrix_map (adele_map k) (group_mul (general_linear_group k) q c)
         =
         group_mul (general_linear_group(adele_ring k)) (ring_matrix_map
             (adele_map k) q) (ring_matrix_map (adele_map k) c)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GPSK_GLOBAL_HOM) THEN
  REWRITE_TAC[group_monomorphism; group_homomorphism] THEN
  ASM_MESON_TAC[]);;

let GPSK_GLOBAL_INV = prove
 (`!(k:A ring) (q:A^2^2).
     number_field k /\ q IN group_carrier(general_linear_group k)
     ==> ring_matrix_map (adele_map k) (group_inv (general_linear_group k) q) =
         group_inv (general_linear_group(adele_ring k)) (ring_matrix_map
             (adele_map k) q)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GPSK_GLOBAL_HOM) THEN
  REWRITE_TAC[group_monomorphism; group_homomorphism] THEN
  ASM_MESON_TAC[]);;

let GPSK_KERNEL_ON_EQ = prove
 (`!(k:A ring) s (f1:gpsk_ad^2^2->complex) (f2:gpsk_ad^2^2->complex) x1 y1 x2
     y2.
     (!c. c IN s /\ c IN group_carrier(general_linear_group k)
          ==> f1(ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k)
              (group_inv (general_linear_group(adele_ring k)) x1)
                  (ring_matrix_map (adele_map k) c)) y1) = f2(ring_matrix_mul
                      (adele_ring k) (ring_matrix_mul (adele_ring k) (group_inv
                          (general_linear_group(adele_ring k)) x2)
                              (ring_matrix_map (adele_map k) c)) y2))
     ==> adelic_kernel_on k s f1 x1 y1 = adelic_kernel_on k s f2 x2 y2`,
  let lemma = prove
   (`!(u1:C->bool) u2 (t1:C->complex) t2.
        u1 = u2 /\ (!c. c IN u2 ==> t1 c = t2 c)
        ==> (if FINITE u1 then vsum u1 t1 else Cx(&0)) =
            (if FINITE u2 then vsum u2 t2 else Cx(&0))`,
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC VSUM_EQ THEN ASM_REWRITE_TAC[]) in
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[adelic_kernel_on; LET_DEF; LET_END_DEF] THEN
  MATCH_MP_TAC lemma THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[]);;

let GPSK_KERNEL_LEFT_INVARIANT = prove
 (`!(k:A ring) (f:gpsk_ad^2^2->complex) x y (q:A^2^2).
     number_field k /\ (?cpt. compact_in (general_linear_topology (adele_ring
         k) (adele_topology k)) cpt /\ !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
             x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN
                 group_carrier(general_linear_group(adele_ring k)) /\ q IN
                     group_carrier(general_linear_group k)
     ==> adelic_kernel k f (ring_matrix_mul (adele_ring k) (ring_matrix_map
         (adele_map k) q) x) y = adelic_kernel k f x y`,
  REWRITE_TAC[adelic_kernel] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `group_carrier(general_linear_group k):A^2^2->bool`;
       `f:gpsk_ad^2^2->complex`; `f:gpsk_ad^2^2->complex`; `x:gpsk_ad^2^2`;
           `y:gpsk_ad^2^2`;
    `ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map k) (q:A^2^2))
        (x:gpsk_ad^2^2)`; `y:gpsk_ad^2^2`;
    `\c:A^2^2. group_mul (general_linear_group k) q c`;
    `\c:A^2^2. group_mul (general_linear_group k)
                 (group_inv (general_linear_group k) q) c`;
    `\w:complex. w`;
    `{c:A^2^2 | c IN group_carrier(general_linear_group k) /\ ring_matrix_mul
        (adele_ring k) (ring_matrix_mul (adele_ring k) (group_inv
            (general_linear_group(adele_ring k)) x) (ring_matrix_map (adele_map
                k) c)) y IN (cpt:gpsk_ad^2^2->bool)}`]
   GPSK_KERNEL_ON_REINDEX) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GPSK_SUPPORT_FINITE THEN ASM_REWRITE_TAC[];
    SIMP_TAC[IN_ELIM_THM];
    X_GEN_TAC `c:A^2^2` THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
    X_GEN_TAC `c:A^2^2` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_LINV;
                 GROUP_MUL_RINV; GROUP_MUL_LID];
    X_GEN_TAC `c:A^2^2` THEN STRIP_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[GPSK_GLOBAL_MUL] THEN REWRITE_TAC[GPSK_GL] THEN
    MATCH_MP_TAC(GROUP_RULE
     `group_mul (G:B group)
        (group_mul G (group_inv G (group_mul G a x)) (group_mul G a b)) y =
      group_mul G (group_mul G (group_inv G x) b) y`) THEN
    ASM_SIMP_TAC[GPSK_GLOBAL_POINT]]);;

let GPSK_KERNEL_RIGHT_INVARIANT = prove
 (`!(k:A ring) (f:gpsk_ad^2^2->complex) x y (q:A^2^2).
     number_field k /\ (?cpt. compact_in (general_linear_topology (adele_ring
         k) (adele_topology k)) cpt /\ !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
             x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN
                 group_carrier(general_linear_group(adele_ring k)) /\ q IN
                     group_carrier(general_linear_group k)
     ==> adelic_kernel k f x (ring_matrix_mul (adele_ring k) (ring_matrix_map
         (adele_map k) q) y) = adelic_kernel k f x y`,
  REWRITE_TAC[adelic_kernel] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `group_carrier(general_linear_group k):A^2^2->bool`;
       `f:gpsk_ad^2^2->complex`; `f:gpsk_ad^2^2->complex`; `x:gpsk_ad^2^2`;
           `y:gpsk_ad^2^2`;
    `x:gpsk_ad^2^2`; `ring_matrix_mul (adele_ring k) (ring_matrix_map
        (adele_map k) (q:A^2^2)) (y:gpsk_ad^2^2)`;
    `\c:A^2^2. group_mul (general_linear_group k) c
                 (group_inv (general_linear_group k) q)`;
    `\c:A^2^2. group_mul (general_linear_group k) c q`;
    `\w:complex. w`;
    `{c:A^2^2 | c IN group_carrier(general_linear_group k) /\ ring_matrix_mul
        (adele_ring k) (ring_matrix_mul (adele_ring k) (group_inv
            (general_linear_group(adele_ring k)) x) (ring_matrix_map (adele_map
                k) c)) y IN (cpt:gpsk_ad^2^2->bool)}`]
   GPSK_KERNEL_ON_REINDEX) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GPSK_SUPPORT_FINITE THEN ASM_REWRITE_TAC[];
    SIMP_TAC[IN_ELIM_THM];
    X_GEN_TAC `c:A^2^2` THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
    X_GEN_TAC `c:A^2^2` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GSYM GROUP_MUL_ASSOC; GROUP_MUL_LINV;
                 GROUP_MUL_RINV; GROUP_MUL_RID];
    X_GEN_TAC `c:A^2^2` THEN STRIP_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[GPSK_GLOBAL_MUL; GPSK_GLOBAL_INV; GROUP_INV] THEN
    REWRITE_TAC[GPSK_GL] THEN
    MATCH_MP_TAC(GROUP_RULE
     `group_mul (G:B group)
        (group_mul G (group_inv G x) (group_mul G b (group_inv G a)))
        (group_mul G a y) =
      group_mul G (group_mul G (group_inv G x) b) y`) THEN
    ASM_SIMP_TAC[GPSK_GLOBAL_POINT]]);;


(* ------------------------------------------------------------------------- *)
(* Scalars in the kernel: a scalar matrix passes from the first variable to  *)
(* the second (inverted); the kernel at (x, z.y) is invariant under the      *)
(* principal ideles in z; Hecke characters unfolded.                         *)
(* ------------------------------------------------------------------------- *)

let GPSK_HECKE = prove
 (`!(k:A ring) xc.
     hecke_character k xc
     ==> (!z. ring_unit (adele_ring k) z ==> ~(xc z = Cx(&0))) /\
         (!z w. ring_unit (adele_ring k) z /\ ring_unit (adele_ring k) w ==>
             xc(ring_mul (adele_ring k) z w) = xc z * xc w) /\
         (!p. p IN principal_ideles k ==> xc p = Cx(&1)) /\
         continuous_map (idele_topology k,euclidean) xc`,
  REWRITE_TAC[HECKE_CHARACTER; UNIT_GROUP; IN_ELIM_THM] THEN SIMP_TAC[]);;

let GPSK_HECKE_MUL = prove
 (`!(k:A ring) xc z w.
     hecke_character k xc /\ ring_unit (adele_ring k) z /\ ring_unit
         (adele_ring k) w
     ==> xc(ring_mul (adele_ring k) z w) = xc z * xc w`,
  MESON_TAC[GPSK_HECKE]);;

let GPSK_HECKE_NZ = prove
 (`!(k:A ring) xc z.
     hecke_character k xc /\ ring_unit (adele_ring k) z ==> ~(xc z = Cx(&0))`,
  MESON_TAC[GPSK_HECKE]);;

let GPSK_HECKE_PRINCIPAL = prove
 (`!(k:A ring) xc p.
     hecke_character k xc /\ p IN principal_ideles k ==> xc p = Cx(&1)`,
  MESON_TAC[GPSK_HECKE]);;

let GPSK_HECKE_CONT = prove
 (`!(k:A ring) xc.
     hecke_character k xc
     ==> continuous_map (idele_topology k,euclidean) xc`,
  MESON_TAC[GPSK_HECKE]);;

let GPSK_GROUP_CENTRAL_SHIFT = prove
 (`!(G:B group) a x b y.
     a IN group_carrier G /\ x IN group_carrier G /\
     b IN group_carrier G /\ y IN group_carrier G /\
     group_mul G a b = group_mul G b a
     ==> group_mul G (group_mul G (group_inv G (group_mul G a x)) b) y =
         group_mul G (group_mul G (group_inv G x) b)
                     (group_mul G (group_inv G a) y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `group_mul G (group_inv G a) b:B = group_mul G b (group_inv G a)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_COMMUTES_INV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_mul G (group_mul G (group_inv G x)
                    (group_mul G (group_inv G a) b)) y:B` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(GROUP_RULE
     `group_mul (G:B group)
        (group_mul G (group_inv G (group_mul G a x)) b) y =
      group_mul G (group_mul G (group_inv G x)
                     (group_mul G (group_inv G a) b)) y`) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(GROUP_RULE
     `group_mul (G:B group)
        (group_mul G (group_inv G x) (group_mul G b (group_inv G a))) y =
      group_mul G (group_mul G (group_inv G x) b)
                  (group_mul G (group_inv G a) y)`) THEN
    ASM_REWRITE_TAC[]]);;

let GPSK_KERNEL_SCALAR_SHIFT = prove
 (`!(k:A ring) s (f:gpsk_ad^2^2->complex) x y w.
     number_field k /\ x IN group_carrier(general_linear_group(adele_ring k))
         /\ y IN group_carrier(general_linear_group(adele_ring k)) /\ ring_unit
             (adele_ring k) w
     ==> adelic_kernel_on k s f (ring_matrix_mul (adele_ring k)
         (ring_matrix_scalar (adele_ring k) w) x) y =
         adelic_kernel_on k s f x (ring_matrix_mul (adele_ring k)
             (ring_matrix_scalar (adele_ring k) (ring_inv (adele_ring k) w))
                 y)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GPSK_KERNEL_ON_EQ THEN
  X_GEN_TAC `c:A^2^2` THEN STRIP_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GPSK_GL] THEN ASM_SIMP_TAC[GSYM GPSK_SC_INV] THEN
  MATCH_MP_TAC GPSK_GROUP_CENTRAL_SHIFT THEN
  ASM_SIMP_TAC[GPSK_GLOBAL_POINT; GPSK_SC_IN] THEN
  MATCH_MP_TAC GPSK_SC_CENTRAL THEN ASM_SIMP_TAC[GPSK_GLOBAL_POINT]);;

let GPSK_ZY_IN = prove
 (`!(k:A ring) z (y:gpsk_ad^2^2).
     ring_unit (adele_ring k) z /\ y IN
         group_carrier(general_linear_group(adele_ring k)) ==> ring_matrix_mul
             (adele_ring k) (ring_matrix_scalar (adele_ring k) z) y IN
                 group_carrier(general_linear_group(adele_ring k))`,
  REWRITE_TAC[GPSK_GL] THEN SIMP_TAC[GROUP_MUL; GPSK_SC_IN]);;

let GPSK_ZY_ZY = prove
 (`!(k:A ring) z w (y:gpsk_ad^2^2).
     ring_unit (adele_ring k) z /\ ring_unit (adele_ring k) w /\ y IN
         group_carrier(general_linear_group(adele_ring k))
     ==> ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
         (ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k) w)
             y) = ring_matrix_mul (adele_ring k) (ring_matrix_scalar
                 (adele_ring k) (ring_mul (adele_ring k) z w)) y`,
  REWRITE_TAC[GPSK_GL] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM GPSK_SC_MUL] THEN
  MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_SIMP_TAC[GPSK_SC_IN]);;

let GPSK_KERNEL_PRINCIPAL = prove
 (`!(k:A ring) (f:gpsk_ad^2^2->complex) x y p z.
     number_field k /\ (?cpt. compact_in (general_linear_topology (adele_ring
         k) (adele_topology k)) cpt /\ !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
             x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN
                 group_carrier(general_linear_group(adele_ring k)) /\
     p IN principal_ideles k /\ ring_unit (adele_ring k) z
     ==> adelic_kernel k f x (ring_matrix_mul (adele_ring k)
         (ring_matrix_scalar (adele_ring k) (ring_mul (adele_ring k) p z)) y) =
         adelic_kernel k f x (ring_matrix_mul (adele_ring k)
             (ring_matrix_scalar (adele_ring k) z) y)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:gpsk_ad`] GPSK_PRINCIPAL_SCALAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `q:A^2^2` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:gpsk_ad`; `z:gpsk_ad`; `y:gpsk_ad^2^2`]
    GPSK_ZY_ZY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC GPSK_KERNEL_RIGHT_INVARIANT THEN
  ASM_SIMP_TAC[GPSK_ZY_IN]);;


(* ------------------------------------------------------------------------- *)
(* The integrand of the kernel with central character: z |-> xc z *          *)
(* kernel(x, z.y) is continuous on the ideles, invariant under the principal *)
(* ideles and 0 off a band. Statement (3): it is integrable on omega.        *)
(* ------------------------------------------------------------------------- *)

let GPSK_INTEGRAND = prove
 (`!(k:A ring) xc (f:gpsk_ad^2^2->complex) x y.
     number_field k /\ hecke_character k xc /\ continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
             f /\ (?cpt. compact_in (general_linear_topology (adele_ring k)
                 (adele_topology k)) cpt /\ !pt. ~(pt IN cpt) ==> f pt =
                     Cx(&0)) /\
     x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN
         group_carrier(general_linear_group(adele_ring k))
     ==> continuous_map (idele_topology k,euclidean)
           (\z. xc z * adelic_kernel k f x (ring_matrix_mul (adele_ring k)
               (ring_matrix_scalar (adele_ring k) z) y)) /\
         (!p z. p IN principal_ideles k /\ ring_unit (adele_ring k) z
                ==> xc(ring_mul (adele_ring k) p z) *
                    adelic_kernel k f x (ring_matrix_mul (adele_ring k)
                        (ring_matrix_scalar (adele_ring k) (ring_mul
                            (adele_ring k) p z)) y) =
                    xc z * adelic_kernel k f x (ring_matrix_mul (adele_ring k)
                        (ring_matrix_scalar (adele_ring k) z) y)) /\
         ?a b. &0 < a /\
               !z. ring_unit (adele_ring k) z /\
                   ~(xc z * adelic_kernel k f x (ring_matrix_mul (adele_ring k)
                       (ring_matrix_scalar (adele_ring k) z) y) = Cx(&0))
                   ==> a <= idele_norm k z /\ idele_norm k z <= b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GPSK_HECKE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GPSK_TOP_FACTS) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
    REWRITE_TAC[adelic_kernel] THEN
    MATCH_MP_TAC GPSK_KERNEL_ZY_CONTINUOUS THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID] THEN
    EXISTS_TAC `cpt:gpsk_ad^2^2->bool` THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`p:gpsk_ad`; `z:gpsk_ad`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_unit (adele_ring k) (p:gpsk_ad)` ASSUME_TAC THENL
     [ASM_SMT_TAC[GPSK_PRINCIPAL_SCALAR]; ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LID] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC GPSK_KERNEL_PRINCIPAL THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `cpt:gpsk_ad^2^2->bool` THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `f:gpsk_ad^2^2->complex`; `{x:gpsk_ad^2^2}`;
        `{y:gpsk_ad^2^2}`]
      GPSK_KERNEL_BAND1) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[COMPACT_IN_SING] THEN EXISTS_TAC `cpt:gpsk_ad^2^2->bool`
         THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:real` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:real` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[COMPLEX_ENTIRE; DE_MORGAN_THM] THEN
    X_GEN_TAC `z:gpsk_ad` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`group_carrier(general_linear_group (k:A ring)):A^2^2->bool`;
      `x:gpsk_ad^2^2`; `y:gpsk_ad^2^2`] THEN
    ASM_REWRITE_TAC[IN_SING; GSYM adelic_kernel]]);;

let GPS_KERNEL_INTEGRABLE_EXPLICIT = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc (f:gpsk_ad^2^2->complex) x y.
     number_field k /\ (is_slab_fundamental_domain k alpha beta s0 /\
         haar_measure (unit_group(adele_ring k)) (idele_topology k) nuz /\
             fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                 nuz omega) /\ hecke_character k xc /\ continuous_map
                     (general_linear_topology (adele_ring k) (adele_topology
                         k),euclidean) f /\ (?cpt. compact_in
                             (general_linear_topology (adele_ring k)
                                 (adele_topology k)) cpt /\ !pt. ~(pt IN cpt)
                                     ==> f pt = Cx(&0)) /\
     x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN
         group_carrier(general_linear_group(adele_ring k))
     ==> measure_integrable (restrict_measure nuz omega)
           (\z. xc z * adelic_kernel k f x (ring_matrix_mul (adele_ring k)
               (ring_matrix_scalar (adele_ring k) z) y))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `xc:gpsk_ad->complex`; `f:gpsk_ad^2^2->complex`;
      `x:gpsk_ad^2^2`;
                 `y:gpsk_ad^2^2`] GPSK_INTEGRAND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `cpt:gpsk_ad^2^2->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `a:real` (X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC)))) THEN
  MATCH_MP_TAC GPSK_OMEGA_INTEGRABLE THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `a:real`; `b:real`] THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* Statement (4): the kernel, and the kernel with central character, are     *)
(* linear in the function (finite sums; every linear step with its           *)
(* integrability).                                                           *)
(* ------------------------------------------------------------------------- *)

let GPSK_CSUPP_LINEAR = prove
 (`!(k:A ring) (f1:gpsk_ad^2^2->complex) (f2:gpsk_ad^2^2->complex) c1 c2.
     (?cpt. compact_in (general_linear_topology (adele_ring k) (adele_topology
         k)) cpt /\ !pt. ~(pt IN cpt) ==> f1 pt = Cx(&0)) /\ (?cpt. compact_in
             (general_linear_topology (adele_ring k) (adele_topology k)) cpt /\
                 !pt. ~(pt IN cpt) ==> f2 pt = Cx(&0))
     ==> ?cpt. compact_in (general_linear_topology (adele_ring k)
         (adele_topology k)) cpt /\
               !pt. ~(pt IN cpt) ==> c1 * f1 pt + c2 * f2 pt = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `(cpt:gpsk_ad^2^2->bool) UNION cpt'` THEN
  ASM_SIMP_TAC[COMPACT_IN_UNION; IN_UNION; DE_MORGAN_THM; COMPLEX_MUL_RZERO;
               COMPLEX_ADD_LID]);;

let GPSK_KERNEL_ON_LINEAR = prove
 (`!(k:A ring) s (f1:gpsk_ad^2^2->complex) (f2:gpsk_ad^2^2->complex) c1 c2 x y.
     number_field k /\ (?cpt. compact_in (general_linear_topology (adele_ring
         k) (adele_topology k)) cpt /\ !pt. ~(pt IN cpt) ==> f1 pt = Cx(&0)) /\
             (?cpt. compact_in (general_linear_topology (adele_ring k)
                 (adele_topology k)) cpt /\ !pt. ~(pt IN cpt) ==> f2 pt =
                     Cx(&0)) /\ x IN
                         group_carrier(general_linear_group(adele_ring k)) /\ y
                             IN group_carrier(general_linear_group(adele_ring
                                 k))
     ==> adelic_kernel_on k s (\r. c1 * f1 r + c2 * f2 r) x y =
         c1 * adelic_kernel_on k s f1 x y +
         c2 * adelic_kernel_on k s f2 x y`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `u = {c:A^2^2 | c IN s /\ c IN group_carrier(general_linear_group k) /\
                   (ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring
                       k) (group_inv (general_linear_group(adele_ring k)) x)
                           (ring_matrix_map (adele_map k) c)) y IN
                               (cpt:gpsk_ad^2^2->bool) \/
                    ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring
                        k) (group_inv (general_linear_group(adele_ring k)) x)
                            (ring_matrix_map (adele_map k) c)) y IN
                                (cpt':gpsk_ad^2^2->bool))}` THEN
  SUBGOAL_THEN `FINITE (u:A^2^2->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{c:A^2^2 | c IN group_carrier(general_linear_group k) /\ ring_matrix_mul
         (adele_ring k) (ring_matrix_mul (adele_ring k) (group_inv
             (general_linear_group(adele_ring k)) x) (ring_matrix_map
                 (adele_map k) c)) y IN (cpt:gpsk_ad^2^2->bool)} UNION
      {c:A^2^2 | c IN group_carrier(general_linear_group k) /\ ring_matrix_mul
          (adele_ring k) (ring_matrix_mul (adele_ring k) (group_inv
              (general_linear_group(adele_ring k)) x) (ring_matrix_map
                  (adele_map k) c)) y IN (cpt':gpsk_ad^2^2->bool)}` THEN
    ASM_SIMP_TAC[FINITE_UNION; GPSK_SUPPORT_FINITE] THEN EXPAND_TAC "u" THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c:A^2^2. c IN u ==> c IN s /\ c IN
      group_carrier(general_linear_group k)` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:A^2^2. c IN s /\ c IN group_carrier(general_linear_group k) /\ ~(c IN u)
              ==> (f1:gpsk_ad^2^2->complex)(ring_matrix_mul (adele_ring k)
                  (ring_matrix_mul (adele_ring k) (group_inv
                      (general_linear_group(adele_ring k)) x) (ring_matrix_map
                          (adele_map k) c)) y) = Cx(&0) /\
                  (f2:gpsk_ad^2^2->complex)(ring_matrix_mul (adele_ring k)
                      (ring_matrix_mul (adele_ring k) (group_inv
                          (general_linear_group(adele_ring k)) x)
                              (ring_matrix_map (adele_map k) c)) y) = Cx(&0)`
  ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:A^2^2->bool`; `f1:gpsk_ad^2^2->complex`; `x:gpsk_ad^2^2`;
       `y:gpsk_ad^2^2`;
    `u:A^2^2->bool`] GPSK_KERNEL_ON_VSUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:A^2^2->bool`; `f2:gpsk_ad^2^2->complex`; `x:gpsk_ad^2^2`;
       `y:gpsk_ad^2^2`;
    `u:A^2^2->bool`] GPSK_KERNEL_ON_VSUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:A^2^2->bool`;
    `\r:gpsk_ad^2^2. c1 * (f1:gpsk_ad^2^2->complex) r + c2 *
        (f2:gpsk_ad^2^2->complex) r`; `x:gpsk_ad^2^2`; `y:gpsk_ad^2^2`;
    `u:A^2^2->bool`] GPSK_KERNEL_ON_VSUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:A^2^2` THEN
    ASM_CASES_TAC `(c:A^2^2) IN u` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(c:A^2^2) IN s` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(c:A^2^2) IN group_carrier(general_linear_group k)` THEN
        ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_LID];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN ASM_SIMP_TAC[VSUM_ADD; VSUM_COMPLEX_LMUL]);;

let GPS_KERNEL_LINEAR_EXPLICIT = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc (f1:gpsk_ad^2^2->complex)
     (f2:gpsk_ad^2^2->complex) c1 c2 x y.
     number_field k /\ (is_slab_fundamental_domain k alpha beta s0 /\
         haar_measure (unit_group(adele_ring k)) (idele_topology k) nuz /\
             fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                 nuz omega) /\ hecke_character k xc /\ continuous_map
                     (general_linear_topology (adele_ring k) (adele_topology
                         k),euclidean) f1 /\ (?cpt. compact_in
                             (general_linear_topology (adele_ring k)
                                 (adele_topology k)) cpt /\ !pt. ~(pt IN cpt)
                                     ==> f1 pt = Cx(&0)) /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) f2 /\ (?cpt. compact_in (general_linear_topology
             (adele_ring k) (adele_topology k)) cpt /\ !pt. ~(pt IN cpt) ==> f2
                 pt = Cx(&0)) /\ x IN
                     group_carrier(general_linear_group(adele_ring k)) /\ y IN
                         group_carrier(general_linear_group(adele_ring k))
     ==> (measure_integral (restrict_measure nuz omega) (\z. xc z *
         adelic_kernel k (\r. c1 * f1 r + c2 * f2 r) x (ring_matrix_mul
             (adele_ring k) (ring_matrix_scalar (adele_ring k) z) y))) =
         c1 * (measure_integral (restrict_measure nuz omega) (\z. xc z *
             adelic_kernel k f1 x (ring_matrix_mul (adele_ring k)
                 (ring_matrix_scalar (adele_ring k) z) y))) + c2 *
                     (measure_integral (restrict_measure nuz omega) (\z. xc z *
                         adelic_kernel k f2 x (ring_matrix_mul (adele_ring k)
                             (ring_matrix_scalar (adele_ring k) z) y)))`,
  GPSK_INTRO_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `nuz:gpsk_ad measure_space`;
                 `omega:gpsk_ad->bool`] GPSK_NUZ_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_integrable (restrict_measure nuz omega)
      (\z. xc z * adelic_kernel k (f1:gpsk_ad^2^2->complex) x (ring_matrix_mul
          (adele_ring k) (ring_matrix_scalar (adele_ring k) z) y)) /\
    measure_integrable (restrict_measure nuz omega)
      (\z. xc z * adelic_kernel k (f2:gpsk_ad^2^2->complex) x (ring_matrix_mul
          (adele_ring k) (ring_matrix_scalar (adele_ring k) z) y))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC GPS_KERNEL_INTEGRABLE_EXPLICIT THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`; `s0:gpsk_ad^2^2->bool`]
        THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `g1 = \z:gpsk_ad. xc z * adelic_kernel k (f1:gpsk_ad^2^2->complex) x
       (ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
           y)` THEN
  ABBREV_TAC
   `g2 = \z:gpsk_ad. xc z * adelic_kernel k (f2:gpsk_ad^2^2->complex) x
       (ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
           y)` THEN
  SUBGOAL_THEN
   `measure_integral (restrict_measure nuz omega)
      (\z. xc z *
           adelic_kernel k (\r. c1 * (f1:gpsk_ad^2^2->complex) r + c2 *
               (f2:gpsk_ad^2^2->complex) r) x
             (ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k)
                 z) y)) =
    measure_integral (restrict_measure nuz omega)
      (\z:gpsk_ad. c1 * g1 z + c2 * (g2 z:complex))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!m (f:Z->complex) f'.
        (!x. x IN measure_carrier m ==> f x = f' x)
        ==> measure_integral m f = measure_integral m f'`) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:gpsk_ad` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["g1"; "g2"] THEN REWRITE_TAC[adelic_kernel] THEN
    ASM_SIMP_TAC[GPSK_KERNEL_ON_LINEAR; GPSK_ZY_IN] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`restrict_measure nuz (omega:gpsk_ad->bool)`;
    `\z:gpsk_ad. c1 * (g1 z:complex)`; `\z:gpsk_ad. c2 * (g2 z:complex)`]
   MEASURE_INTEGRAL_ADD) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_COMPLEX_LMUL]
     `!m (f:Z->complex) a.
        measure_integrable m f ==> measure_integrable m (\x. a * f x)`) THEN
    ASM_REWRITE_TAC[ETA_AX];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN; ETA_AX]]);;


(* ------------------------------------------------------------------------- *)
(* Finite sums of functions with compact support: the support, the kernel,   *)
(* and the kernel with central character (the second half of statement (4)). *)
(* ------------------------------------------------------------------------- *)

let GPSK_CSUPP_VSUM = prove
 (`!(k:A ring) (fj:J->gpsk_ad^2^2->complex) t.
     FINITE t /\ (!j. j IN t ==> (?cpt. compact_in (general_linear_topology
         (adele_ring k) (adele_topology k)) cpt /\ !pt. ~(pt IN cpt) ==> (fj j)
             pt = Cx(&0)))
     ==> ?cpt. compact_in (general_linear_topology (adele_ring k)
         (adele_topology k)) cpt /\
               !pt. ~(pt IN cpt) ==> vsum t (\j. fj j pt) = Cx(&0)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[VSUM_CLAUSES; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `{}:gpsk_ad^2^2->bool` THEN
    REWRITE_TAC[COMPACT_IN_EMPTY; COMPLEX_VEC_0];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j0:J`; `t:J->bool`] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cp1:gpsk_ad^2^2->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(cpt:gpsk_ad^2^2->bool) UNION cp1` THEN
  ASM_SIMP_TAC[COMPACT_IN_UNION; IN_UNION; DE_MORGAN_THM; VSUM_CLAUSES;
               COMPLEX_ADD_LID]);;

let GPSK_KERNEL_ON_ZERO = prove
 (`!(k:A ring) s x y.
     adelic_kernel_on k s (\r:gpsk_ad^2^2. Cx(&0)) x y = Cx(&0)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:A^2^2->bool`; `\r:gpsk_ad^2^2. Cx(&0)`; `x:gpsk_ad^2^2`;
       `y:gpsk_ad^2^2`;
    `{}:A^2^2->bool`] GPSK_KERNEL_ON_VSUM) THEN
  REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY; VSUM_CLAUSES; COMPLEX_VEC_0]);;

let GPSK_KERNEL_ON_VSUM_FN = prove
 (`!(k:A ring) s (fj:J->gpsk_ad^2^2->complex) x y t.
     FINITE t
     ==> number_field k /\ (!j. j IN t ==> (?cpt. compact_in
         (general_linear_topology (adele_ring k) (adele_topology k)) cpt /\
             !pt. ~(pt IN cpt) ==> (fj j) pt = Cx(&0))) /\
         x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN
             group_carrier(general_linear_group(adele_ring k))
         ==> adelic_kernel_on k s (\r. vsum t (\j. fj j r)) x y =
             vsum t (\j. adelic_kernel_on k s (fj j) x y)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0; GPSK_KERNEL_ON_ZERO;
              FORALL_IN_INSERT] THEN
  MAP_EVERY X_GEN_TAC [`j0:J`; `t:J->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(\r:gpsk_ad^2^2. vsum (j0 INSERT t) (\j:J. (fj:J->gpsk_ad^2^2->complex) j
       r)) =
    (\r. fj j0 r + vsum t (\j. fj j r))`
  SUBST1_TAC THENL [ASM_SIMP_TAC[FUN_EQ_THM; VSUM_CLAUSES]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:A^2^2->bool`; `(fj:J->gpsk_ad^2^2->complex) j0`;
    `\r:gpsk_ad^2^2. vsum t (\j:J. (fj:J->gpsk_ad^2^2->complex) j r)`;
        `Cx(&1)`; `Cx(&1)`;
    `x:gpsk_ad^2^2`; `y:gpsk_ad^2^2`] GPSK_KERNEL_ON_LINEAR) THEN
  REWRITE_TAC[COMPLEX_MUL_LID] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GPSK_CSUPP_VSUM THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[VSUM_CLAUSES]);;

let GPS_KERNEL_VSUM_EXPLICIT = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc (m:num)
     (fj:num->gpsk_ad^2^2->complex) x y.
     number_field k /\ (is_slab_fundamental_domain k alpha beta s0 /\
         haar_measure (unit_group(adele_ring k)) (idele_topology k) nuz /\
             fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                 nuz omega) /\ hecke_character k xc /\
     (!j. j < m ==> continuous_map (general_linear_topology (adele_ring k)
         (adele_topology k),euclidean) (fj j) /\ (?cpt. compact_in
             (general_linear_topology (adele_ring k) (adele_topology k)) cpt /\
                 !pt. ~(pt IN cpt) ==> (fj j) pt = Cx(&0))) /\ x IN
                     group_carrier(general_linear_group(adele_ring k)) /\ y IN
                         group_carrier(general_linear_group(adele_ring k))
     ==> (measure_integral (restrict_measure nuz omega) (\z. xc z *
         adelic_kernel k (\r. vsum {j | j < m} (\j. fj j r)) x (ring_matrix_mul
             (adele_ring k) (ring_matrix_scalar (adele_ring k) z) y))) =
         vsum {j | j < m} (\j. (measure_integral (restrict_measure nuz omega)
             (\z. xc z * adelic_kernel k (fj j) x (ring_matrix_mul (adele_ring
                 k) (ring_matrix_scalar (adele_ring k) z) y))))`,
  GPSK_INTRO_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `nuz:gpsk_ad measure_space`;
                 `omega:gpsk_ad->bool`] GPSK_NUZ_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j:num. j IN {j | j < m}
            ==> measure_integrable (restrict_measure nuz omega)
                  (\z. xc z * adelic_kernel k ((fj:num->gpsk_ad^2^2->complex)
                      j) x
                                (ring_matrix_mul (adele_ring k)
                                    (ring_matrix_scalar (adele_ring k) z) y))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GPS_KERNEL_INTEGRABLE_EXPLICIT THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`; `s0:gpsk_ad^2^2->bool`]
        THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integral (restrict_measure nuz omega)
      (\z. xc z *
           adelic_kernel k (\r. vsum {j | j < m} (\j.
               (fj:num->gpsk_ad^2^2->complex) j r)) x
             (ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k)
                 z) y)) =
    measure_integral (restrict_measure nuz omega)
      (\z. vsum {j | j < m}
             (\j. xc z * adelic_kernel k ((fj:num->gpsk_ad^2^2->complex) j) x
                           (ring_matrix_mul (adele_ring k) (ring_matrix_scalar
                               (adele_ring k) z) y)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!m (f:Z->complex) f'.
        (!x. x IN measure_carrier m ==> f x = f' x)
        ==> measure_integral m f = measure_integral m f'`) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:gpsk_ad` THEN DISCH_TAC THEN
    REWRITE_TAC[adelic_kernel] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `group_carrier(general_linear_group k):A^2^2->bool`;
         `fj:num->gpsk_ad^2^2->complex`; `x:gpsk_ad^2^2`;
      `ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k)
          (z:gpsk_ad)) (y:gpsk_ad^2^2)`; `{j:num | j < m}`]
     GPSK_KERNEL_ON_VSUM_FN) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GPSK_ZY_IN]; DISCH_THEN SUBST1_TAC] THEN
    SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`restrict_measure nuz (omega:gpsk_ad->bool)`;
    `\j z. xc z * adelic_kernel k ((fj:num->gpsk_ad^2^2->complex) j) x
        (ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
            y)`;
    `{j:num | j < m}`] MEASURE_INTEGRAL_VSUM) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REWRITE_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* Statement (5): the kernel is the sum of its four parts (the cells of      *)
(* FLT/gl2conjcells.ml partition GL2 of a field).                            *)
(* ------------------------------------------------------------------------- *)

let GPSK_VSUM_PARTITION4 = prove
 (`!(t:C->complex) u p0 p1 p2 p3 p4.
     FINITE u /\
     (!c. c IN p0 <=> c IN p1 \/ c IN p2 \/ c IN p3 \/ c IN p4) /\
     (!c. ~(c IN p1 /\ c IN p2) /\ ~(c IN p1 /\ c IN p3) /\
          ~(c IN p1 /\ c IN p4) /\ ~(c IN p2 /\ c IN p3) /\
          ~(c IN p2 /\ c IN p4) /\ ~(c IN p3 /\ c IN p4))
     ==> vsum {c | c IN u /\ c IN p0} t =
         vsum {c | c IN u /\ c IN p1} t + vsum {c | c IN u /\ c IN p2} t +
         vsum {c | c IN u /\ c IN p3} t + vsum {c | c IN u /\ c IN p4} t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VSUM_RESTRICT_SET] THEN
  ASM_SIMP_TAC[GSYM VSUM_ADD] THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `c:C` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:C`) THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY ASM_CASES_TAC
   [`(c:C) IN p1`; `(c:C) IN p2`; `(c:C) IN p3`; `(c:C) IN p4`] THEN
  ASM_REWRITE_TAC[VECTOR_ADD_LID; VECTOR_ADD_RID]);;

let GPSK_GL2_CELLS = prove
 (`!(k:A ring).
     field k
     ==> (!q:A^2^2.
            q IN group_carrier(general_linear_group k) <=>
            q IN gl2_central_cell k \/ q IN gl2_unipotent_cell k \/
            q IN gl2_hyperbolic_cell k \/ q IN gl2_elliptic_cell k) /\
         (!q:A^2^2.
            ~(q IN gl2_central_cell k /\ q IN gl2_unipotent_cell k) /\
            ~(q IN gl2_central_cell k /\ q IN gl2_hyperbolic_cell k) /\
            ~(q IN gl2_central_cell k /\ q IN gl2_elliptic_cell k) /\
            ~(q IN gl2_unipotent_cell k /\ q IN gl2_hyperbolic_cell k) /\
            ~(q IN gl2_unipotent_cell k /\ q IN gl2_elliptic_cell k) /\
            ~(q IN gl2_hyperbolic_cell k /\ q IN gl2_elliptic_cell k))`,
  let lemma = INTEGRAL_DOMAIN_RULE
   `!k a x y:A.
        integral_domain k /\ a IN ring_carrier k /\
        x IN ring_carrier k /\ y IN ring_carrier k /\
        ring_add k x y = ring_add k a a /\
        ring_mul k x y = ring_mul k a a
        ==> x = y` in
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier k
          ==> ring_matrix_trace k (ring_matrix_scalar k a:A^2^2) =
              ring_add k a a /\
              ring_matrix_det k (ring_matrix_scalar k a:A^2^2) =
              ring_mul k a a`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_SCALAR_EQ_MAT2; RING_MATRIX_TRACE_MAT2];
      ASM_SIMP_TAC[RING_MATRIX_DET_SCALAR; DIMINDEX_2; RING_POW_2]];
    ALL_TAC] THEN
  REWRITE_TAC[gl2_central_cell; gl2_unipotent_cell; gl2_hyperbolic_cell;
              gl2_elliptic_cell; IN_ELIM_THM] THEN
  CONJ_TAC THEN X_GEN_TAC `q:A^2^2` THENL
   [SMT_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MESON_TAC[];
    STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    ASM_MESON_TAC[lemma];
    STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    ASM_MESON_TAC[];
    STRIP_TAC THEN ASM_MESON_TAC[lemma];
    MESON_TAC[];
    MESON_TAC[]]);;

let GPSK_KERNEL_ON_SUPPORT_VSUM = prove
 (`!(k:A ring) (f:gpsk_ad^2^2->complex) cpt x y.
     number_field k /\ compact_in (general_linear_topology (adele_ring k)
         (adele_topology k)) cpt /\ (!pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
     x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN
         group_carrier(general_linear_group(adele_ring k))
     ==> !s. adelic_kernel_on k s f x y =
             vsum {c | c IN {c | c IN group_carrier(general_linear_group k) /\
                 ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k)
                     (group_inv (general_linear_group(adele_ring k)) x)
                         (ring_matrix_map (adele_map k) c)) y IN cpt} /\
                       c IN s}
                  (\c. f(ring_matrix_mul (adele_ring k) (ring_matrix_mul
                      (adele_ring k) (group_inv
                          (general_linear_group(adele_ring k)) x)
                              (ring_matrix_map (adele_map k) c)) y))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GPSK_KERNEL_ON_VSUM THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_RESTRICT THEN MATCH_MP_TAC GPSK_SUPPORT_FINITE THEN
    ASM_REWRITE_TAC[];
    SIMP_TAC[IN_ELIM_THM];
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]]);;

let GPS_KERNEL_PARTS = prove
 (`!(k:A ring) (f:gpsk_ad^2^2->complex) x y.
     number_field k /\ continuous_map (general_linear_topology (adele_ring k)
         (adele_topology k),euclidean) f /\ (?cpt. compact_in
             (general_linear_topology (adele_ring k) (adele_topology k)) cpt /\
                 !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\ x IN
                     group_carrier(general_linear_group(adele_ring k)) /\ y IN
                         group_carrier(general_linear_group(adele_ring k))
     ==> adelic_kernel k f x y =
         adelic_kernel_central_part k f x y +
         adelic_kernel_unipotent_part k f x y +
         adelic_kernel_hyperbolic_part k f x y +
         adelic_kernel_elliptic_part k f x y`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[adelic_kernel; adelic_kernel_central_part;
              adelic_kernel_unipotent_part; adelic_kernel_hyperbolic_part;
              adelic_kernel_elliptic_part] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsk_ad^2^2->complex`; `cpt:gpsk_ad^2^2->bool`;
      `x:gpsk_ad^2^2`; `y:gpsk_ad^2^2`]
    GPSK_KERNEL_ON_SUPPORT_VSUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC GPSK_VSUM_PARTITION4 THEN
  ASM_SIMP_TAC[GPSK_SUPPORT_FINITE] THEN
  MATCH_MP_TAC GPSK_GL2_CELLS THEN ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]);;


(* ------------------------------------------------------------------------- *)
(* Statement (6), first part: the kernel with central character does not     *)
(* depend on omega (GPS_KERNEL_OMEGA_EXPLICIT), is invariant under the       *)
(* global points in each variable and has the central character xc in the    *)
(* first, inv xc in the second variable (GPS_KERNEL_EQUIVARIANT_EXPLICIT).   *)
(* ------------------------------------------------------------------------- *)

let GPSK_ZY_GLOBAL = prove
 (`!(k:A ring) z (y:gpsk_ad^2^2) (q:A^2^2).
     number_field k /\ ring_unit (adele_ring k) z /\ y IN
         group_carrier(general_linear_group(adele_ring k)) /\ q IN
             group_carrier(general_linear_group k)
     ==> ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
         (ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map k) q) y) =
             ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map k) q)
                 (ring_matrix_mul (adele_ring k) (ring_matrix_scalar
                     (adele_ring k) z) y)`,
  REWRITE_TAC[GPSK_GL] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC GROUP_COMMUTING_LEFT_SWAP THEN
  ASM_SIMP_TAC[GPSK_SC_IN; GPSK_GLOBAL_POINT] THEN
  MATCH_MP_TAC GPSK_SC_CENTRAL THEN ASM_SIMP_TAC[GPSK_GLOBAL_POINT]);;

let GPSK_INTEGRAL_EQ_ON_OMEGA = prove
 (`!(k:A ring) nuz omega (g1:gpsk_ad->complex) g2.
     number_field k /\ haar_measure (unit_group(adele_ring k)) (idele_topology
         k) nuz /\ fundamental_domain (principal_ideles k) (ring_mul
             (adele_ring k)) nuz omega /\
     (!z. z IN omega /\ ring_unit (adele_ring k) z ==> g1 z = g2 z)
     ==> measure_integral (restrict_measure nuz omega) g1 =
         measure_integral (restrict_measure nuz omega) g2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `nuz:gpsk_ad measure_space`;
                 `omega:gpsk_ad->bool`] GPSK_NUZ_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `!m (f:Z->complex) f'.
      (!x. x IN measure_carrier m ==> f x = f' x)
      ==> measure_integral m f = measure_integral m f'`) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let GPS_KERNEL_OMEGA_EXPLICIT = prove
 (`!(k:A ring) alpha beta s0 nuz omega omega' xc (f:gpsk_ad^2^2->complex) x y.
     number_field k /\ (is_slab_fundamental_domain k alpha beta s0 /\
         haar_measure (unit_group(adele_ring k)) (idele_topology k) nuz /\
             fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                 nuz omega) /\ fundamental_domain (principal_ideles k)
                     (ring_mul (adele_ring k)) nuz omega' /\ hecke_character k
                         xc /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) f /\ (?cpt. compact_in (general_linear_topology
             (adele_ring k) (adele_topology k)) cpt /\ !pt. ~(pt IN cpt) ==> f
                 pt = Cx(&0)) /\ x IN
                     group_carrier(general_linear_group(adele_ring k)) /\ y IN
                         group_carrier(general_linear_group(adele_ring k))
     ==> (measure_integral (restrict_measure nuz omega) (\z. xc z *
         adelic_kernel k f x (ring_matrix_mul (adele_ring k)
             (ring_matrix_scalar (adele_ring k) z) y))) = (measure_integral
                 (restrict_measure nuz omega') (\z. xc z * adelic_kernel k f x
                     (ring_matrix_mul (adele_ring k) (ring_matrix_scalar
                         (adele_ring k) z) y)))`,
  GPSK_INTRO_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `xc:gpsk_ad->complex`; `f:gpsk_ad^2^2->complex`;
      `x:gpsk_ad^2^2`;
                 `y:gpsk_ad^2^2`] GPSK_INTEGRAND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `nuz:gpsk_ad measure_space`;
                 `omega:gpsk_ad->bool`] GPSK_NUZ_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `nuz:gpsk_ad measure_space`; `omega:gpsk_ad->bool`;
    `omega':gpsk_ad->bool`;
    `\z:gpsk_ad. xc z * adelic_kernel k (f:gpsk_ad^2^2->complex) x
        (ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
            y)`]
   GPSK_OMEGA_INDEPENDENT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RADON_MEASURE_MEASURABLE_CONTINUOUS_MAP THEN
    EXISTS_TAC `idele_topology (k:A ring)` THEN ASM_REWRITE_TAC[];
    SIMP_TAC[]]);;

let GPSK_KER_TRANSLATE = prove
 (`!(k:A ring) nuz omega xc (f:gpsk_ad^2^2->complex) x y w.
     number_field k /\ haar_measure (unit_group(adele_ring k)) (idele_topology
         k) nuz /\ fundamental_domain (principal_ideles k) (ring_mul
             (adele_ring k)) nuz omega /\ hecke_character k xc /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) f /\ (?cpt. compact_in (general_linear_topology
             (adele_ring k) (adele_topology k)) cpt /\ !pt. ~(pt IN cpt) ==> f
                 pt = Cx(&0)) /\ x IN
                     group_carrier(general_linear_group(adele_ring k)) /\ y IN
                         group_carrier(general_linear_group(adele_ring k)) /\
                             ring_unit (adele_ring k) w
     ==> measure_integral (restrict_measure nuz omega)
           (\z. xc(ring_mul (adele_ring k) w z) *
                adelic_kernel k f x (ring_matrix_mul (adele_ring k)
                    (ring_matrix_scalar (adele_ring k) (ring_mul (adele_ring k)
                        w z)) y)) =
         (measure_integral (restrict_measure nuz omega) (\z. xc z *
             adelic_kernel k f x (ring_matrix_mul (adele_ring k)
                 (ring_matrix_scalar (adele_ring k) z) y)))`,
  GPSK_INTRO_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `xc:gpsk_ad->complex`; `f:gpsk_ad^2^2->complex`;
      `x:gpsk_ad^2^2`;
                 `y:gpsk_ad^2^2`] GPSK_INTEGRAND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `nuz:gpsk_ad measure_space`;
                 `omega:gpsk_ad->bool`] GPSK_NUZ_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `nuz:gpsk_ad measure_space`; `omega:gpsk_ad->bool`;
    `\z:gpsk_ad. xc z * adelic_kernel k (f:gpsk_ad^2^2->complex) x
        (ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
            y)`;
    `w:gpsk_ad`] GPSK_OMEGA_TRANSLATE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RADON_MEASURE_MEASURABLE_CONTINUOUS_MAP THEN
    EXISTS_TAC `idele_topology (k:A ring)` THEN ASM_REWRITE_TAC[];
    SIMP_TAC[]]);;


let GPSK_KER_LEFT_GLOBAL = prove
 (`!(k:A ring) nuz omega xc (f:gpsk_ad^2^2->complex) x y (q:A^2^2).
     number_field k /\ haar_measure (unit_group(adele_ring k)) (idele_topology
         k) nuz /\ fundamental_domain (principal_ideles k) (ring_mul
             (adele_ring k)) nuz omega /\ hecke_character k xc /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) f /\ (?cpt. compact_in (general_linear_topology
             (adele_ring k) (adele_topology k)) cpt /\ !pt. ~(pt IN cpt) ==> f
                 pt = Cx(&0)) /\ x IN
                     group_carrier(general_linear_group(adele_ring k)) /\ y IN
                         group_carrier(general_linear_group(adele_ring k)) /\ q
                             IN group_carrier(general_linear_group k)
     ==> (measure_integral (restrict_measure nuz omega) (\z. xc z *
         adelic_kernel k f (ring_matrix_mul (adele_ring k) (ring_matrix_map
             (adele_map k) q) x) (ring_matrix_mul (adele_ring k)
                 (ring_matrix_scalar (adele_ring k) z) y))) = (measure_integral
                     (restrict_measure nuz omega) (\z. xc z * adelic_kernel k f
                         x (ring_matrix_mul (adele_ring k) (ring_matrix_scalar
                             (adele_ring k) z) y)))`,
  GPSK_INTRO_TAC THEN MATCH_MP_TAC GPSK_INTEGRAL_EQ_ON_OMEGA THEN
  EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:gpsk_ad` THEN STRIP_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC GPSK_KERNEL_LEFT_INVARIANT THEN ASM_SIMP_TAC[GPSK_ZY_IN]);;

let GPSK_KER_RIGHT_GLOBAL = prove
 (`!(k:A ring) nuz omega xc (f:gpsk_ad^2^2->complex) x y (q:A^2^2).
     number_field k /\ haar_measure (unit_group(adele_ring k)) (idele_topology
         k) nuz /\ fundamental_domain (principal_ideles k) (ring_mul
             (adele_ring k)) nuz omega /\ hecke_character k xc /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) f /\ (?cpt. compact_in (general_linear_topology
             (adele_ring k) (adele_topology k)) cpt /\ !pt. ~(pt IN cpt) ==> f
                 pt = Cx(&0)) /\ x IN
                     group_carrier(general_linear_group(adele_ring k)) /\ y IN
                         group_carrier(general_linear_group(adele_ring k)) /\ q
                             IN group_carrier(general_linear_group k)
     ==> (measure_integral (restrict_measure nuz omega) (\z. xc z *
         adelic_kernel k f x (ring_matrix_mul (adele_ring k)
             (ring_matrix_scalar (adele_ring k) z) (ring_matrix_mul (adele_ring
                 k) (ring_matrix_map (adele_map k) q) y)))) = (measure_integral
                     (restrict_measure nuz omega) (\z. xc z * adelic_kernel k f
                         x (ring_matrix_mul (adele_ring k) (ring_matrix_scalar
                             (adele_ring k) z) y)))`,
  GPSK_INTRO_TAC THEN MATCH_MP_TAC GPSK_INTEGRAL_EQ_ON_OMEGA THEN
  EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:gpsk_ad` THEN STRIP_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[GPSK_ZY_GLOBAL] THEN
  MATCH_MP_TAC GPSK_KERNEL_RIGHT_INVARIANT THEN ASM_SIMP_TAC[GPSK_ZY_IN]);;

let GPSK_KER_LEFT_SCALAR = prove
 (`!(k:A ring) nuz omega xc (f:gpsk_ad^2^2->complex) x y w.
     number_field k /\ haar_measure (unit_group(adele_ring k)) (idele_topology
         k) nuz /\ fundamental_domain (principal_ideles k) (ring_mul
             (adele_ring k)) nuz omega /\ hecke_character k xc /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) f /\ (?cpt. compact_in (general_linear_topology
             (adele_ring k) (adele_topology k)) cpt /\ !pt. ~(pt IN cpt) ==> f
                 pt = Cx(&0)) /\ x IN
                     group_carrier(general_linear_group(adele_ring k)) /\ y IN
                         group_carrier(general_linear_group(adele_ring k)) /\
                             ring_unit (adele_ring k) w
     ==> (measure_integral (restrict_measure nuz omega) (\z. xc z *
         adelic_kernel k f (ring_matrix_mul (adele_ring k) (ring_matrix_scalar
             (adele_ring k) w) x) (ring_matrix_mul (adele_ring k)
                 (ring_matrix_scalar (adele_ring k) z) y))) = xc w *
                     (measure_integral (restrict_measure nuz omega) (\z. xc z *
                         adelic_kernel k f x (ring_matrix_mul (adele_ring k)
                             (ring_matrix_scalar (adele_ring k) z) y)))`,
  GPSK_INTRO_TAC THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring k) (ring_inv (adele_ring k) w:gpsk_ad) /\
    (w:gpsk_ad) IN ring_carrier(adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_INV; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `measure_integral (restrict_measure nuz omega)
      (\z. xc w *
           (xc(ring_mul (adele_ring k) (ring_inv (adele_ring k) w) z) *
            adelic_kernel k (f:gpsk_ad^2^2->complex) x
              (ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring
                  k) (ring_mul (adele_ring k) (ring_inv (adele_ring k) w) z))
                      y)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GPSK_INTEGRAL_EQ_ON_OMEGA THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:gpsk_ad` THEN STRIP_TAC THEN
    REWRITE_TAC[adelic_kernel] THEN
    ASM_SIMP_TAC[GPSK_KERNEL_SCALAR_SHIFT; GPSK_ZY_IN; GPSK_ZY_ZY] THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `ring_mul (adele_ring k) w (ring_mul (adele_ring k) (ring_inv (adele_ring
         k) w) z) = (z:gpsk_ad)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_RINV; RING_MUL_LID; RING_INV;
                   RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `xc:gpsk_ad->complex`; `w:gpsk_ad`;
      `ring_mul (adele_ring k) (ring_inv (adele_ring k) w) (z:gpsk_ad)`]
          GPSK_HECKE_MUL) THEN
    ASM_SIMP_TAC[RING_UNIT_MUL];
    REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC GPSK_KER_TRANSLATE THEN ASM_REWRITE_TAC[]]);;

let GPSK_KER_RIGHT_SCALAR = prove
 (`!(k:A ring) nuz omega xc (f:gpsk_ad^2^2->complex) x y w.
     number_field k /\ haar_measure (unit_group(adele_ring k)) (idele_topology
         k) nuz /\ fundamental_domain (principal_ideles k) (ring_mul
             (adele_ring k)) nuz omega /\ hecke_character k xc /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) f /\ (?cpt. compact_in (general_linear_topology
             (adele_ring k) (adele_topology k)) cpt /\ !pt. ~(pt IN cpt) ==> f
                 pt = Cx(&0)) /\ x IN
                     group_carrier(general_linear_group(adele_ring k)) /\ y IN
                         group_carrier(general_linear_group(adele_ring k)) /\
                             ring_unit (adele_ring k) w
     ==> (measure_integral (restrict_measure nuz omega) (\z. xc z *
         adelic_kernel k f x (ring_matrix_mul (adele_ring k)
             (ring_matrix_scalar (adele_ring k) z) (ring_matrix_mul (adele_ring
                 k) (ring_matrix_scalar (adele_ring k) w) y)))) = inv(xc w) *
                     (measure_integral (restrict_measure nuz omega) (\z. xc z *
                         adelic_kernel k f x (ring_matrix_mul (adele_ring k)
                             (ring_matrix_scalar (adele_ring k) z) y)))`,
  GPSK_INTRO_TAC THEN
  TRANS_TAC EQ_TRANS
   `measure_integral (restrict_measure nuz omega)
      (\z. inv(xc w) *
           (xc(ring_mul (adele_ring k) w z) *
            adelic_kernel k (f:gpsk_ad^2^2->complex) x (ring_matrix_mul
                (adele_ring k) (ring_matrix_scalar (adele_ring k) (ring_mul
                    (adele_ring k) w z)) y)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GPSK_INTEGRAL_EQ_ON_OMEGA THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:gpsk_ad` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GPSK_ZY_ZY] THEN
    SUBGOAL_THEN `ring_mul (adele_ring k) z w = ring_mul (adele_ring k) w
        (z:gpsk_ad)` SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GPSK_HECKE_MUL] THEN
    MP_TAC(ISPECL [`k:A ring`; `xc:gpsk_ad->complex`; `w:gpsk_ad`]
      GPSK_HECKE_NZ) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD;
    REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC GPSK_KER_TRANSLATE THEN ASM_REWRITE_TAC[]]);;

let GPS_KERNEL_EQUIVARIANT_EXPLICIT = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc (f:gpsk_ad^2^2->complex) x y.
     number_field k /\ (is_slab_fundamental_domain k alpha beta s0 /\
         haar_measure (unit_group(adele_ring k)) (idele_topology k) nuz /\
             fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                 nuz omega) /\ hecke_character k xc /\ continuous_map
                     (general_linear_topology (adele_ring k) (adele_topology
                         k),euclidean) f /\ (?cpt. compact_in
                             (general_linear_topology (adele_ring k)
                                 (adele_topology k)) cpt /\ !pt. ~(pt IN cpt)
                                     ==> f pt = Cx(&0)) /\
     x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN
         group_carrier(general_linear_group(adele_ring k))
     ==> (!q. q IN group_carrier(general_linear_group k)
              ==> (measure_integral (restrict_measure nuz omega) (\z. xc z *
                  adelic_kernel k f (ring_matrix_mul (adele_ring k)
                      (ring_matrix_map (adele_map k) q) x) (ring_matrix_mul
                          (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
                              y))) =
                  (measure_integral (restrict_measure nuz omega) (\z. xc z *
                      adelic_kernel k f x (ring_matrix_mul (adele_ring k)
                          (ring_matrix_scalar (adele_ring k) z) y))) /\
                  (measure_integral (restrict_measure nuz omega) (\z. xc z *
                      adelic_kernel k f x (ring_matrix_mul (adele_ring k)
                          (ring_matrix_scalar (adele_ring k) z)
                              (ring_matrix_mul (adele_ring k) (ring_matrix_map
                                  (adele_map k) q) y)))) =
                  (measure_integral (restrict_measure nuz omega) (\z. xc z *
                      adelic_kernel k f x (ring_matrix_mul (adele_ring k)
                          (ring_matrix_scalar (adele_ring k) z) y)))) /\
         (!w. ring_unit (adele_ring k) w
              ==> (measure_integral (restrict_measure nuz omega) (\z. xc z *
                  adelic_kernel k f (ring_matrix_mul (adele_ring k)
                      (ring_matrix_scalar (adele_ring k) w) x) (ring_matrix_mul
                          (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
                              y))) =
                  xc w * (measure_integral (restrict_measure nuz omega) (\z. xc
                      z * adelic_kernel k f x (ring_matrix_mul (adele_ring k)
                          (ring_matrix_scalar (adele_ring k) z) y))) /\
                  (measure_integral (restrict_measure nuz omega) (\z. xc z *
                      adelic_kernel k f x (ring_matrix_mul (adele_ring k)
                          (ring_matrix_scalar (adele_ring k) z)
                              (ring_matrix_mul (adele_ring k)
                                  (ring_matrix_scalar (adele_ring k) w) y)))) =
                  inv(xc w) * (measure_integral (restrict_measure nuz omega)
                      (\z. xc z * adelic_kernel k f x (ring_matrix_mul
                          (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
                              y))))`,
  GPSK_INTRO_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `q:A^2^2` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC GPSK_KER_LEFT_GLOBAL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC GPSK_KER_RIGHT_GLOBAL THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `w:gpsk_ad` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC GPSK_KER_LEFT_SCALAR THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC GPSK_KER_RIGHT_SCALAR THEN ASM_REWRITE_TAC[]]]);;


(* ------------------------------------------------------------------------- *)
(* Statement (6), second part: the kernel with central character is          *)
(* continuous on pairs (locally in (x,y) the band is one band:               *)
(* GPSK_OMEGA_CONTINUOUS on a product of open sets with compact hulls).      *)
(* ------------------------------------------------------------------------- *)

let GPS_KERNEL_CONTINUOUS_EXPLICIT = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc (f:gpsk_ad^2^2->complex).
     number_field k /\ (is_slab_fundamental_domain k alpha beta s0 /\
         haar_measure (unit_group(adele_ring k)) (idele_topology k) nuz /\
             fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                 nuz omega) /\ hecke_character k xc /\ continuous_map
                     (general_linear_topology (adele_ring k) (adele_topology
                         k),euclidean) f /\ (?cpt. compact_in
                             (general_linear_topology (adele_ring k)
                                 (adele_topology k)) cpt /\ !pt. ~(pt IN cpt)
                                     ==> f pt = Cx(&0))
     ==> continuous_map (prod_topology (general_linear_topology (adele_ring k)
         (adele_topology k)) (general_linear_topology (adele_ring k)
             (adele_topology k)),euclidean)
           (\p. (measure_integral (restrict_measure nuz omega) (\z. xc z *
               adelic_kernel k f (FST p) (ring_matrix_mul (adele_ring k)
                   (ring_matrix_scalar (adele_ring k) z) (SND p)))))`,
  GPSK_INTRO_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GPSK_TOP_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GPSK_HECKE_CONT) THEN
  MATCH_MP_TAC CONTINUOUS_MAP_LOCALLY THEN
  GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
  ASM_REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY; IN_CROSS] THEN
  MAP_EVERY X_GEN_TAC [`x0:gpsk_ad^2^2`; `y0:gpsk_ad^2^2`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [locally_compact_space]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `x0:gpsk_ad^2^2` th) THEN MP_TAC(SPEC `y0:gpsk_ad^2^2` th))
        THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u2:gpsk_ad^2^2->bool`
   (X_CHOOSE_THEN `c2:gpsk_ad^2^2->bool` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `u1:gpsk_ad^2^2->bool`
   (X_CHOOSE_THEN `c1:gpsk_ad^2^2->bool` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `(u1:gpsk_ad^2^2->bool) CROSS (u2:gpsk_ad^2^2->bool)` THEN
  ASM_REWRITE_TAC[OPEN_IN_CROSS; IN_CROSS] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsk_ad^2^2->complex`; `c1:gpsk_ad^2^2->bool`;
      `c2:gpsk_ad^2^2->bool`]
    GPSK_KERNEL_BAND1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real`
   (X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `nuz:gpsk_ad measure_space`; `omega:gpsk_ad->bool`;
    `subtopology (prod_topology (general_linear_topology (adele_ring k)
        (adele_topology k)) (general_linear_topology (adele_ring k)
            (adele_topology k)))
                 ((u1:gpsk_ad^2^2->bool) CROSS (u2:gpsk_ad^2^2->bool))`;
    `\t:(gpsk_ad^2^2#gpsk_ad^2^2)#gpsk_ad.
        xc(SND t) *
        adelic_kernel k (f:gpsk_ad^2^2->complex) (FST(FST t))
          (ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k)
              (SND t)) (SND(FST t)))`;
    `a:real`; `b:real`] GPSK_OMEGA_CONTINUOUS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\t:(gpsk_ad^2^2#gpsk_ad^2^2)#gpsk_ad. (xc:gpsk_ad->complex)(SND t)) =
           xc o SND`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `idele_topology (k:A ring)` THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_SND];
      ALL_TAC] THEN
    REWRITE_TAC[adelic_kernel] THEN
    MATCH_MP_TAC GPSK_KERNEL_ZY_CONTINUOUS THEN
    ASM_REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_SND] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\t:(gpsk_ad^2^2#gpsk_ad^2^2)#gpsk_ad. FST(FST t)) = FST o FST`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC
       `subtopology (prod_topology (general_linear_topology (adele_ring k)
           (adele_topology k)) (general_linear_topology (adele_ring k)
               (adele_topology k)))
                    ((u1:gpsk_ad^2^2->bool) CROSS (u2:gpsk_ad^2^2->bool))` THEN
      REWRITE_TAC[CONTINUOUS_MAP_FST] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      REWRITE_TAC[CONTINUOUS_MAP_FST];
      SUBGOAL_THEN
       `(\t:(gpsk_ad^2^2#gpsk_ad^2^2)#gpsk_ad. SND(FST t)) = SND o FST`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC
       `subtopology (prod_topology (general_linear_topology (adele_ring k)
           (adele_topology k)) (general_linear_topology (adele_ring k)
               (adele_topology k)))
                    ((u1:gpsk_ad^2^2->bool) CROSS (u2:gpsk_ad^2^2->bool))` THEN
      REWRITE_TAC[CONTINUOUS_MAP_FST] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      REWRITE_TAC[CONTINUOUS_MAP_SND]];
    GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
    REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; TOPSPACE_PROD_TOPOLOGY; IN_INTER;
                IN_CROSS] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC
     [`x:gpsk_ad^2^2`; `y:gpsk_ad^2^2`; `p:gpsk_ad`; `z:gpsk_ad`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `xc:gpsk_ad->complex`; `f:gpsk_ad^2^2->complex`;
        `x:gpsk_ad^2^2`;
                   `y:gpsk_ad^2^2`] GPSK_INTEGRAND) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
    REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; TOPSPACE_PROD_TOPOLOGY; IN_INTER;
                IN_CROSS] THEN
    ASM_REWRITE_TAC[COMPLEX_ENTIRE; DE_MORGAN_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:gpsk_ad^2^2`; `y:gpsk_ad^2^2`; `z:gpsk_ad`] THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`group_carrier(general_linear_group (k:A ring)):A^2^2->bool`;
      `x:gpsk_ad^2^2`; `y:gpsk_ad^2^2`] THEN
    ASM_REWRITE_TAC[GSYM adelic_kernel] THEN ASM SET_TAC[]]);;


(* ------------------------------------------------------------------------- *)
(* The Haar measure of GL2 of the adeles chosen by @ (the measure of         *)
(* conv_op): its basic properties.                                           *)
(* ------------------------------------------------------------------------- *)

let GPSK_HAAR_FACTS = prove
 (`!k:A ring.
     number_field k
     ==> haar_measure (general_linear_group(adele_ring k))
         (general_linear_topology (adele_ring k) (adele_topology k)) ((@m.
             haar_measure (general_linear_group(adele_ring k))
                 (general_linear_topology (adele_ring k) (adele_topology k))
                     m):(gpsk_ad^2^2)measure_space) /\
         radon_measure (general_linear_topology (adele_ring k) (adele_topology
             k)) ((@m. haar_measure (general_linear_group(adele_ring k))
                 (general_linear_topology (adele_ring k) (adele_topology k))
                     m):(gpsk_ad^2^2)measure_space) /\
         left_invariant_measure (general_linear_group(adele_ring k)) ((@m.
             haar_measure (general_linear_group(adele_ring k))
                 (general_linear_topology (adele_ring k) (adele_topology k))
                     m):(gpsk_ad^2^2)measure_space) /\
         measure_carrier ((@m. haar_measure (general_linear_group(adele_ring
             k)) (general_linear_topology (adele_ring k) (adele_topology k))
                 m):(gpsk_ad^2^2)measure_space) =
                     group_carrier(general_linear_group(adele_ring k)) /\
         sigma_finite_measure ((@m. haar_measure
             (general_linear_group(adele_ring k)) (general_linear_topology
                 (adele_ring k) (adele_topology k))
                     m):(gpsk_ad^2^2)measure_space) /\
         (!u. open_in (general_linear_topology (adele_ring k) (adele_topology
             k)) u
              ==> u IN measure_sets ((@m. haar_measure
                  (general_linear_group(adele_ring k)) (general_linear_topology
                      (adele_ring k) (adele_topology k))
                          m):(gpsk_ad^2^2)measure_space))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GPSK_TOP_FACTS) THEN
  SUBGOAL_THEN
   `haar_measure (general_linear_group(adele_ring k)) (general_linear_topology
       (adele_ring k) (adele_topology k)) ((@m. haar_measure
           (general_linear_group(adele_ring k)) (general_linear_topology
               (adele_ring k) (adele_topology k))
                   m):(gpsk_ad^2^2)measure_space)`
  ASSUME_TAC THENL
   [CONV_TAC SELECT_CONV THEN
    MATCH_MP_TAC EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[left_invariant_measure];
    MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN
    MAP_EVERY EXISTS_TAC
     [`general_linear_group(adele_ring k):(gpsk_ad^2^2)group`;
         `general_linear_topology (adele_ring k) (adele_topology
             k):(gpsk_ad^2^2)topology`] THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [radon_measure]) THEN
    ASM_SIMP_TAC[OPEN_IMP_BOREL_IN]]);;


(* ------------------------------------------------------------------------- *)
(* An injective enumeration e of GL2(k) on a set ix of numbers, with all     *)
(* values in GL2(k); the kernel at x = 1 of a real function rho with compact *)
(* support is the series over ix of rho((e i) y).                            *)
(* ------------------------------------------------------------------------- *)

let GPSK_GLK_ENUMERATION = prove
 (`!k:A ring.
     number_field k
     ==> ?(e:num->A^2^2) ix.
           (!i. e i IN group_carrier(general_linear_group k)) /\ IMAGE e ix =
               group_carrier(general_linear_group k) /\
           (!i j. i IN ix /\ j IN ix /\ e i = e j ==> i = j)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COUNTABLE_GL2_NUMBER_FIELD) THEN
  GEN_REWRITE_TAC LAND_CONV [COUNTABLE_AS_INJECTIVE_IMAGE_SUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `e0:num->A^2^2`
   (X_CHOOSE_THEN `ix:num->bool` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC
   `\i:num. if i IN ix then (e0:num->A^2^2) i
            else group_id(general_linear_group (k:A ring)):A^2^2` THEN
  EXISTS_TAC `ix:num->bool` THEN REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN REWRITE_TAC[GROUP_ID] THEN
    ASM SET_TAC[];
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(SET_RULE
     `(!x. x IN s ==> (f:num->A^2^2) x = f' x) ==> IMAGE f s = IMAGE f' s`)
         THEN
    SIMP_TAC[];
    REPEAT GEN_TAC THEN ASM_CASES_TAC `(i:num) IN ix` THEN
    ASM_CASES_TAC `(j:num) IN ix` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[]]);;

let GPSK_REAL_INTEGRABLE_RESTRICT = prove
 (`!(m:Z measure_space) e (f:Z->real).
     e IN measure_sets m /\ measure_real_integrable m f
     ==> measure_real_integrable (restrict_measure m e) f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM GPSK_INTEGRABLE_CX] THEN
  MATCH_MP_TAC GPSK_INTEGRABLE_RESTRICT THEN
  ASM_REWRITE_TAC[GPSK_INTEGRABLE_CX]);;

let GPSK_KERNEL_REAL_INFSUM = prove
 (`!(k:A ring) (rho:gpsk_ad^2^2->real) cpt (e:num->A^2^2) ix y.
     number_field k /\ compact_in (general_linear_topology (adele_ring k)
         (adele_topology k)) cpt /\ (!pt. ~(pt IN cpt) ==> rho pt = &0) /\
     (!pt. &0 <= rho pt) /\
     (!i. e i IN group_carrier(general_linear_group k)) /\ IMAGE e ix =
         group_carrier(general_linear_group k) /\
     (!i j. i IN ix /\ j IN ix /\ e i = e j ==> i = j) /\
     y IN group_carrier(general_linear_group(adele_ring k))
     ==> real_summable ix (\i. rho(group_mul (general_linear_group(adele_ring
         k)) (ring_matrix_map (adele_map k) (e i)) y)) /\
         &0 <= real_infsum ix (\i. rho(group_mul
             (general_linear_group(adele_ring k)) (ring_matrix_map (adele_map
                 k) (e i)) y)) /\
         Cx(real_infsum ix (\i. rho(group_mul (general_linear_group(adele_ring
             k)) (ring_matrix_map (adele_map k) (e i)) y))) =
         adelic_kernel k (\r. Cx(rho r)) (group_id
             (general_linear_group(adele_ring k))) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!q:A^2^2. q IN group_carrier(general_linear_group k)
              ==> group_mul (general_linear_group(adele_ring k))
                  (ring_matrix_map (adele_map k) q) (y:gpsk_ad^2^2) =
                  ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring
                      k) (group_inv (general_linear_group(adele_ring k))
                          (group_id (general_linear_group(adele_ring k))))
                              (ring_matrix_map (adele_map k) q)) y`
  ASSUME_TAC THENL
   [REWRITE_TAC[GPSK_GL] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID; GPSK_GLOBAL_POINT];
    ALL_TAC] THEN
  ABBREV_TAC
   `u0 = {q:A^2^2 | q IN group_carrier(general_linear_group k) /\
                    ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring
                        k) (group_inv (general_linear_group(adele_ring k))
                            (group_id (general_linear_group(adele_ring k))))
                                (ring_matrix_map (adele_map k) q)) y IN
                                    (cpt:gpsk_ad^2^2->bool)}` THEN
  SUBGOAL_THEN `FINITE (u0:A^2^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "u0" THEN MATCH_MP_TAC GPSK_SUPPORT_FINITE THEN
    ASM_REWRITE_TAC[GROUP_ID];
    ALL_TAC] THEN
  ABBREV_TAC `jx = {i:num | i IN ix /\ (e:num->A^2^2) i IN u0}` THEN
  SUBGOAL_THEN
   `!i j:num. i IN jx /\ j IN jx /\ (e:num->A^2^2) i = e j ==> i = j`
  ASSUME_TAC THENL
   [EXPAND_TAC "jx" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (jx:num->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`e:num->A^2^2`; `jx:num->bool`] FINITE_IMAGE_INJ_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `u0:A^2^2->bool` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "jx" THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:num. i IN ix /\ ~(i IN jx)
            ==> (rho:gpsk_ad^2^2->real)(group_mul
                (general_linear_group(adele_ring k)) (ring_matrix_map
                    (adele_map k) (e i)) y) = &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN EXPAND_TAC "jx" THEN EXPAND_TAC "u0" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\i:num. (rho:gpsk_ad^2^2->real)(group_mul
       (general_linear_group(adele_ring k)) (ring_matrix_map (adele_map k) (e
           i)) y)) real_sums
     (sum jx (\i. rho(group_mul (general_linear_group(adele_ring k))
         (ring_matrix_map (adele_map k) (e i)) y)))) ix`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_SUMS_EQ THEN
    EXISTS_TAC
     `\i:num. if i IN ix then (rho:gpsk_ad^2^2->real)(group_mul
         (general_linear_group(adele_ring k)) (ring_matrix_map (adele_map k) (e
             i)) y)
              else &0` THEN
    CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\i:num. if i IN ix then (rho:gpsk_ad^2^2->real)(group_mul
         (general_linear_group(adele_ring k)) (ring_matrix_map (adele_map k) (e
             i)) y)
               else &0`;
      `jx:num->bool`; `ix:num->bool`] REAL_SERIES_FINITE_SUPPORT) THEN
    SUBGOAL_THEN `jx INTER ix = (jx:num->bool)` SUBST1_TAC THENL
     [EXPAND_TAC "jx" THEN SET_TAC[]; ALL_TAC] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC SUM_EQ THEN EXPAND_TAC "jx" THEN SIMP_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[REAL_SUMS_SUMMABLE]; ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INFSUM_UNIQUE) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_POS_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[adelic_kernel] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `group_carrier(general_linear_group k):A^2^2->bool`;
       `\r:gpsk_ad^2^2. Cx(rho r)`;
    `group_id (general_linear_group(adele_ring k)):gpsk_ad^2^2`;
        `y:gpsk_ad^2^2`; `IMAGE (e:num->A^2^2) jx`]
   GPSK_KERNEL_ON_VSUM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `c:A^2^2` THEN REWRITE_TAC[CX_INJ] THEN STRIP_TAC THEN
    SUBGOAL_THEN `?i:num. i IN ix /\ c = (e:num->A^2^2) i`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "jx" THEN EXPAND_TAC "u0" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`e:num->A^2^2`;
    `\c:A^2^2. Cx((rho:gpsk_ad^2^2->real)(ring_matrix_mul (adele_ring k)
        (ring_matrix_mul (adele_ring k) (group_inv
            (general_linear_group(adele_ring k)) (group_id
                (general_linear_group(adele_ring k)))) (ring_matrix_map
                    (adele_map k) c)) y))`;
    `jx:num->bool`] VSUM_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM VSUM_CX] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* The unfolding on the slab: for a slab domain s0 and an enumeration e of   *)
(* GL2(k), the translates (e i)^-1 s0 fill the slab up to a null set, and    *)
(* the integral over their union of a nonnegative function is the integral   *)
(* over s0 of the series of its translates (FUNDAMENTAL_DOMAIN_SETLINTEGRAL_ *)
(* IUNION_INV_SMUL_EQ_AND_SETINTEGRAL_EQ and FUNDAMENTAL_DOMAIN_IUNION_INV_  *)
(* SMUL of FLT/fundomain.ml with H2 = {1}, R i = ((e i)A)^-1).               *)
(* ------------------------------------------------------------------------- *)

let GPSK_SLAB_ACTION = prove
 (`!(k:A ring) alpha beta s0 (e:num->A^2^2) ix.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     (!i. e i IN group_carrier(general_linear_group k)) /\ IMAGE e ix =
         group_carrier(general_linear_group k) /\
     (!i j. i IN ix /\ j IN ix /\ e i = e j ==> i = j)
     ==> det_norm_slab k alpha beta IN
         measure_sets ((@m. haar_measure (general_linear_group(adele_ring k))
             (general_linear_topology (adele_ring k) (adele_topology k))
                 m):(gpsk_ad^2^2)measure_space) /\
         (!x. x IN det_norm_slab k alpha beta ==> x IN
             group_carrier(general_linear_group(adele_ring k))) /\
         s0 IN measure_sets ((@m. haar_measure (general_linear_group(adele_ring
             k)) (general_linear_topology (adele_ring k) (adele_topology k))
                 m):(gpsk_ad^2^2)measure_space) /\
         s0 SUBSET det_norm_slab k alpha beta /\
         ?uu. uu IN measure_sets
                (restrict_measure (@m. haar_measure
                    (general_linear_group(adele_ring k))
                        (general_linear_topology (adele_ring k) (adele_topology
                            k)) m) (det_norm_slab k alpha beta)) /\
              measure_ae
                (restrict_measure (@m. haar_measure
                    (general_linear_group(adele_ring k))
                        (general_linear_topology (adele_ring k) (adele_topology
                            k)) m) (det_norm_slab k alpha beta))
                (\x. x IN uu) /\
              !f. measure_measurable
                    (restrict_measure (@m. haar_measure
                        (general_linear_group(adele_ring k))
                            (general_linear_topology (adele_ring k)
                                (adele_topology k)) m) (det_norm_slab k alpha
                                    beta))
                    (lift o f) /\
                  (!x. &0 <= f x) /\
                  measure_real_integrable
                    (restrict_measure
                      (restrict_measure (@m. haar_measure
                          (general_linear_group(adele_ring k))
                              (general_linear_topology (adele_ring k)
                                  (adele_topology k)) m) (det_norm_slab k alpha
                                      beta))
                      uu) f
                  ==> measure_real_integrable (restrict_measure (@m.
                      haar_measure (general_linear_group(adele_ring k))
                          (general_linear_topology (adele_ring k)
                              (adele_topology k)) m) s0)
                        (\y. real_infsum ix
                               (\i. f(group_mul
                                   (general_linear_group(adele_ring k))
                                       (ring_matrix_map (adele_map k) (e i))
                                        y))) /\
                      measure_real_integral (restrict_measure (@m. haar_measure
                          (general_linear_group(adele_ring k))
                              (general_linear_topology (adele_ring k)
                                  (adele_topology k)) m) s0)
                        (\y. real_infsum ix
                               (\i. f(group_mul
                                   (general_linear_group(adele_ring k))
                                       (ring_matrix_map (adele_map k) (e i))
                                        y))) =
                      measure_real_integral
                        (restrict_measure
                          (restrict_measure (@m. haar_measure
                              (general_linear_group(adele_ring k))
                                  (general_linear_topology (adele_ring k)
                                      (adele_topology k)) m)
                             (det_norm_slab k alpha beta)) uu) f`,
  let sg = CONJUNCT2 SUBGROUP_GENERATED in
  let ants =
    ASM_SIMP_TAC[RESTRICT_MEASURE; CARRIER_SUBGROUP_GENERATED_SUBGROUP; sg;
                 IN_SING; GROUP_INV_INV; GPSK_GLOBAL_POINT] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsk_ad^2^2->bool`]
    GL2_GLOBAL_POINTS_SLAB_GROUP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `gam = IMAGE (ring_matrix_map (adele_map (k:A ring)))
                (group_carrier(general_linear_group k):A^2^2->bool)` THEN
  ABBREV_TAC `hm:(gpsk_ad^2^2)measure_space = (@m. haar_measure
      (general_linear_group(adele_ring k)) (general_linear_topology (adele_ring
          k) (adele_topology k)) m)` THEN
  ABBREV_TAC `sl = det_norm_slab (k:A ring) alpha beta` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `measure_carrier (hm:(gpsk_ad^2^2)measure_space) =
       group_carrier(general_linear_group(adele_ring k)) /\
    (!a. a IN group_carrier(general_linear_group(adele_ring k))
         ==> pushforward_measure (group_mul (general_linear_group(adele_ring
             k)) a) (group_carrier(general_linear_group(adele_ring k))) hm =
             (hm:(gpsk_ad^2^2)measure_space))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[left_invariant_measure]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:gpsk_ad^2^2. x IN sl ==> x IN
      group_carrier(general_linear_group(adele_ring k))` ASSUME_TAC THENL
   [EXPAND_TAC "sl" THEN SIMP_TAC[det_norm_slab; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z:gpsk_ad^2^2. z IN gam ==> z IN
       group_carrier(general_linear_group(adele_ring k))) /\
    (!z:gpsk_ad^2^2. z IN gam ==> group_inv (general_linear_group(adele_ring
        k)) z IN gam) /\
    group_id (general_linear_group(adele_ring k)) IN (gam:gpsk_ad^2^2->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(z:gpsk_ad^2^2) x. z IN gam /\ x IN sl ==> group_mul
       (general_linear_group(adele_ring k)) z x IN sl`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "gam" THEN EXPAND_TAC "sl" THEN
    REWRITE_TAC[IN_IMAGE; det_norm_slab; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `q:A^2^2` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[GROUP_MUL; GPSK_GLOBAL_POINT; GPSK_ADET_MUL;
                 IDELE_NORM_DET_GLOBAL_POINTS; REAL_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(s0:gpsk_ad^2^2->bool) IN measure_sets hm /\ s0 SUBSET sl`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [fundamental_domain]) THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_action (subgroup_generated (general_linear_group(adele_ring k)) gam)
       (sl:gpsk_ad^2^2->bool)
                 (group_mul (general_linear_group(adele_ring k)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_action] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[sg] THEN ASM_SIMP_TAC[GROUP_MUL_LID] THEN
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:gpsk_ad^2^2. z IN gam
        ==> pushforward_measure (group_mul (general_linear_group(adele_ring k))
            z) sl
              (restrict_measure hm sl) =
            restrict_measure hm (sl:gpsk_ad^2^2->bool)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:gpsk_ad^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`hm:(gpsk_ad^2^2)measure_space`; `hm:(gpsk_ad^2^2)measure_space`;
      `group_mul (general_linear_group(adele_ring k)) (z:gpsk_ad^2^2)`;
          `sl:gpsk_ad^2^2->bool`]
     PUSHFORWARD_RESTRICT_MEASURE_PREIMAGE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:gpsk_ad^2^2` THEN EQ_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC]
        THEN
    SUBGOAL_THEN
     `x:gpsk_ad^2^2 = group_mul (general_linear_group(adele_ring k)) (group_inv
         (general_linear_group(adele_ring k)) z) (group_mul
             (general_linear_group(adele_ring k)) z x)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID;
                   GROUP_INV];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(gam:gpsk_ad^2^2->bool) subgroup_of subgroup_generated
       (general_linear_group(adele_ring k)) gam /\
    {group_id (general_linear_group(adele_ring k)):gpsk_ad^2^2} subgroup_of
        subgroup_generated (general_linear_group(adele_ring k)) gam /\
    {group_id (general_linear_group(adele_ring k)):gpsk_ad^2^2} SUBSET gam`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPEC `subgroup_generated (general_linear_group(adele_ring k))
         (gam:gpsk_ad^2^2->bool)`
        CARRIER_SUBGROUP_OF) THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      MP_TAC(ISPEC `subgroup_generated (general_linear_group(adele_ring k))
          (gam:gpsk_ad^2^2->bool)`
        TRIVIAL_SUBGROUP_OF) THEN
      REWRITE_TAC[sg];
      ASM_REWRITE_TAC[SING_SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:num. i IN ix
            ==> group_inv (general_linear_group(adele_ring k)) (ring_matrix_map
                (adele_map k) ((e:num->A^2^2) i)) IN
                (gam:gpsk_ad^2^2->bool)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_matrix_map (adele_map k) ((e:num->A^2^2) i) IN
        (gam:gpsk_ad^2^2->bool)`
    ASSUME_TAC THENL
     [EXPAND_TAC "gam" THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:gpsk_ad^2^2. z IN gam
        ==> ?!i:num. i IN ix /\
                     group_mul (general_linear_group(adele_ring k))
                         (ring_matrix_map (adele_map k) ((e:num->A^2^2) i)) z =
                     group_id (general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:gpsk_ad^2^2` THEN EXPAND_TAC "gam" THEN REWRITE_TAC[IN_IMAGE]
       THEN
    DISCH_THEN(X_CHOOSE_THEN `q:A^2^2`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `group_inv (general_linear_group k) (q:A^2^2) IN
        IMAGE (e:num->A^2^2) ix`
      MP_TAC THENL
       [ASM_SIMP_TAC[GROUP_INV]; REWRITE_TAC[IN_IMAGE]] THEN
      DISCH_THEN(X_CHOOSE_THEN `i:num`
       (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
      EXISTS_TAC `i:num` THEN
      ASM_SIMP_TAC[GPSK_GLOBAL_INV; GROUP_MUL_LINV; GPSK_GLOBAL_POINT];
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPEC `k:A ring` GPSK_GLOBAL_HOM) THEN
      ASM_REWRITE_TAC[group_monomorphism] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`general_linear_group(adele_ring k):(gpsk_ad^2^2)group`;
           `ring_matrix_map (adele_map k) ((e:num->A^2^2) i):gpsk_ad^2^2`;
        `ring_matrix_map (adele_map k) ((e:num->A^2^2) j):gpsk_ad^2^2`;
            `ring_matrix_map (adele_map k) (q:A^2^2):gpsk_ad^2^2`]
       GROUP_MUL_RCANCEL) THEN
      ASM_SIMP_TAC[GPSK_GLOBAL_POINT]];
    ALL_TAC] THEN
  ABBREV_TAC
   `rr = \i:num. group_inv (general_linear_group(adele_ring k))
       (ring_matrix_map (adele_map k) ((e:num->A^2^2) i)):gpsk_ad^2^2` THEN
  SUBGOAL_THEN
   `!i:num. (rr:num->gpsk_ad^2^2) i = group_inv
       (general_linear_group(adele_ring k)) (ring_matrix_map (adele_map k)
           ((e:num->A^2^2) i))`
  ASSUME_TAC THENL [EXPAND_TAC "rr" THEN REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `uu = UNIONS {IMAGE (group_mul (general_linear_group(adele_ring k))
                   (group_inv (subgroup_generated
                       (general_linear_group(adele_ring k)) gam)
                              ((rr:num->gpsk_ad^2^2) i)))
                 (s0:gpsk_ad^2^2->bool) | i IN ix}` THEN
  MP_TAC(ISPECL
   [`subgroup_generated (general_linear_group(adele_ring k))
       (gam:gpsk_ad^2^2->bool)`; `group_mul (general_linear_group(adele_ring
           k)):gpsk_ad^2^2->gpsk_ad^2^2->gpsk_ad^2^2`;
    `restrict_measure hm (sl:gpsk_ad^2^2->bool)`; `gam:gpsk_ad^2^2->bool`;
    `{group_id (general_linear_group(adele_ring k)):gpsk_ad^2^2}`;
        `s0:gpsk_ad^2^2->bool`; `ix:num->bool`;
    `rr:num->gpsk_ad^2^2`] FUNDAMENTAL_DOMAIN_IUNION_INV_SMUL) THEN
  ANTS_TAC THENL [ants; ASM_REWRITE_TAC[]] THEN
  GEN_REWRITE_TAC LAND_CONV [fundamental_domain] THEN STRIP_TAC THEN
  EXISTS_TAC `uu:gpsk_ad^2^2->bool` THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC
     `\x:gpsk_ad^2^2. ?z. z IN {group_id (general_linear_group(adele_ring k))}
         /\
                   group_mul (general_linear_group(adele_ring k)) z x IN
                       (uu:gpsk_ad^2^2->bool)` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE; IN_SING] THEN
    X_GEN_TAC `x:gpsk_ad^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    REWRITE_TAC[UNWIND_THM2] THEN ASM_SIMP_TAC[GROUP_MUL_LID];
    X_GEN_TAC `f:gpsk_ad^2^2->real` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`subgroup_generated (general_linear_group(adele_ring k))
         (gam:gpsk_ad^2^2->bool)`; `group_mul (general_linear_group(adele_ring
             k)):gpsk_ad^2^2->gpsk_ad^2^2->gpsk_ad^2^2`;
      `restrict_measure hm (sl:gpsk_ad^2^2->bool)`; `gam:gpsk_ad^2^2->bool`;
      `{group_id (general_linear_group(adele_ring k)):gpsk_ad^2^2}`;
          `s0:gpsk_ad^2^2->bool`; `ix:num->bool`;
      `rr:num->gpsk_ad^2^2`]
     FUNDAMENTAL_DOMAIN_SETLINTEGRAL_IUNION_INV_SMUL_EQ_AND_SETINTEGRAL_EQ)
    THEN
    ANTS_TAC THENL [ants; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `f:gpsk_ad^2^2->real` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[sg; GROUP_INV_INV; GPSK_GLOBAL_POINT;
                 RESTRICT_MEASURE_RESTRICT_MEASURE_SUBSET] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o CONJUNCT2)
     (SUBST1_TAC o SYM)) THEN
    ASM_REWRITE_TAC[]]);;


(* ------------------------------------------------------------------------- *)
(* The unfolding on the slab for a nonnegative integrable function.          *)
(* ------------------------------------------------------------------------- *)

let GPSK_SLAB_UNFOLD = prove
 (`!(k:A ring) alpha beta s0 (e:num->A^2^2) ix (f:gpsk_ad^2^2->real).
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     (!i. e i IN group_carrier(general_linear_group k)) /\ IMAGE e ix =
         group_carrier(general_linear_group k) /\
     (!i j. i IN ix /\ j IN ix /\ e i = e j ==> i = j) /\
     measure_real_integrable
       (restrict_measure (@m. haar_measure (general_linear_group(adele_ring k))
           (general_linear_topology (adele_ring k) (adele_topology k)) m)
               (det_norm_slab k alpha beta)) f /\
     (!x. &0 <= f x)
     ==> measure_real_integrable (restrict_measure (@m. haar_measure
         (general_linear_group(adele_ring k)) (general_linear_topology
             (adele_ring k) (adele_topology k)) m) s0)
           (\y. real_infsum ix (\i. f(group_mul
               (general_linear_group(adele_ring k)) (ring_matrix_map (adele_map
                   k) (e i)) y))) /\
         measure_real_integral (restrict_measure (@m. haar_measure
             (general_linear_group(adele_ring k)) (general_linear_topology
                 (adele_ring k) (adele_topology k)) m) s0)
           (\y. real_infsum ix (\i. f(group_mul
               (general_linear_group(adele_ring k)) (ring_matrix_map (adele_map
                   k) (e i)) y))) =
         measure_real_integral
           (restrict_measure (@m. haar_measure (general_linear_group(adele_ring
               k)) (general_linear_topology (adele_ring k) (adele_topology k))
                   m) (det_norm_slab k alpha beta)) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsk_ad^2^2->bool`;
    `e:num->A^2^2`; `ix:num->bool`] GPSK_SLAB_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `ms:(gpsk_ad^2^2)measure_space =
    restrict_measure (@m. haar_measure (general_linear_group(adele_ring k))
        (general_linear_topology (adele_ring k) (adele_topology k)) m)
            (det_norm_slab (k:A ring) alpha beta)` THEN
  DISCH_THEN(X_CHOOSE_THEN `uu:gpsk_ad^2^2->bool` STRIP_ASSUME_TAC o
    last o CONJUNCTS) THEN
  SUBGOAL_THEN
   `measure_real_integrable (restrict_measure ms uu) (f:gpsk_ad^2^2->real) /\
    measure_real_integral (restrict_measure ms uu) f =
    measure_real_integral ms f`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_RESTRICT] THEN
    MATCH_MP_TAC MEASURE_REAL_INTEGRAL_AE_EQ THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC `\x:gpsk_ad^2^2. x IN (uu:gpsk_ad^2^2->bool)` THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_measurable ms (lift o (f:gpsk_ad^2^2->real))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `f:gpsk_ad^2^2->real`) THEN ASM_REWRITE_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* Step R2 of the volume identity: for a unit idele z and rho >= 0           *)
(* continuous of compact support, the integral over s0 of the kernel of rho  *)
(* at (1, z y) is the integral of rho over the slab scaled by |z|^2.         *)
(* ------------------------------------------------------------------------- *)

let GPSK_RHO_INTEGRABLE = prove
 (`!(k:A ring) (rho:gpsk_ad^2^2->real) cpt.
     number_field k /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) (\r. Cx(rho r)) /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k)) cpt
         /\ (!pt. ~(pt IN cpt) ==> rho pt = &0)
     ==> measure_real_integrable ((@m. haar_measure
         (general_linear_group(adele_ring k)) (general_linear_topology
             (adele_ring k) (adele_topology k)) m)) rho`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GPSK_TOP_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GPSK_HAAR_FACTS) THEN
  MP_TAC(ISPECL
   [`general_linear_topology (adele_ring k) (adele_topology
       k):(gpsk_ad^2^2)topology`; `(@m. haar_measure
           (general_linear_group(adele_ring k)) (general_linear_topology
               (adele_ring k) (adele_topology k))
                   m):(gpsk_ad^2^2)measure_space`;
    `rho:gpsk_ad^2^2->real`; `cpt:gpsk_ad^2^2->bool`]
   MEASURE_REAL_INTEGRABLE_RADON_COMPACT_SUPPORT) THEN
  ASM_SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN]);;

let GPSK_SCALE_ARITH = prove
 (`!a b d n.
     &0 < n ==> (a * n <= n * d /\ n * d <= b * n <=> a <= d /\ d <= b)`,
  REPEAT STRIP_TAC THEN SUBST1_TAC(REAL_ARITH `n * d:real = d * n`) THEN
  ASM_SIMP_TAC[REAL_LE_RMUL_EQ]);;

let GPSK_SLAB_SCALE = prove
 (`!(k:A ring) alpha beta z (x:gpsk_ad^2^2).
     number_field k /\ ring_unit (adele_ring k) z /\ x IN
         group_carrier(general_linear_group(adele_ring k))
     ==> (group_mul (general_linear_group(adele_ring k)) (ring_matrix_scalar
         (adele_ring k) z) x IN
          det_norm_slab k (alpha * idele_norm k z pow 2)
                          (beta * idele_norm k z pow 2) <=>
          x IN det_norm_slab k alpha beta)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[det_norm_slab; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[GROUP_MUL; GPSK_SC_IN; GPSK_ADET_MUL; GPSK_ADET_SCALAR] THEN
  MATCH_MP_TAC GPSK_SCALE_ARITH THEN MATCH_MP_TAC REAL_POW_LT THEN
  MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[]);;

let GPSK_SCALAR_SLAB_UNFOLD = prove
 (`!(k:A ring) alpha beta s0 (e:num->A^2^2) ix (rho:gpsk_ad^2^2->real) cpt z.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     (!i. e i IN group_carrier(general_linear_group k)) /\ IMAGE e ix =
         group_carrier(general_linear_group k) /\
     (!i j. i IN ix /\ j IN ix /\ e i = e j ==> i = j) /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) (\r. Cx(rho r)) /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k)) cpt
         /\ (!pt. ~(pt IN cpt) ==> rho pt = &0) /\
     (!pt. &0 <= rho pt) /\ ring_unit (adele_ring k) z
     ==> measure_real_integrable (restrict_measure (@m. haar_measure
         (general_linear_group(adele_ring k)) (general_linear_topology
             (adele_ring k) (adele_topology k)) m) s0)
           (\y. Re(adelic_kernel k (\r. Cx(rho r)) (group_id
               (general_linear_group(adele_ring k)))
                     (ring_matrix_mul (adele_ring k) (ring_matrix_scalar
                         (adele_ring k) z) y))) /\
         measure_real_integral (restrict_measure (@m. haar_measure
             (general_linear_group(adele_ring k)) (general_linear_topology
                 (adele_ring k) (adele_topology k)) m) s0)
           (\y. Re(adelic_kernel k (\r. Cx(rho r)) (group_id
               (general_linear_group(adele_ring k)))
                     (ring_matrix_mul (adele_ring k) (ring_matrix_scalar
                         (adele_ring k) z) y))) =
         measure_real_integral
           (restrict_measure (@m. haar_measure (general_linear_group(adele_ring
               k)) (general_linear_topology (adele_ring k) (adele_topology k))
                   m)
             (det_norm_slab k (alpha * idele_norm k z pow 2)
                              (beta * idele_norm k z pow 2))) rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GPSK_HAAR_FACTS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsk_ad^2^2->bool`;
    `e:num->A^2^2`; `ix:num->bool`] GPSK_SLAB_ACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(el 0 ths) THEN ASSUME_TAC(el 1 ths) THEN
    ASSUME_TAC(el 2 ths) THEN ASSUME_TAC(el 3 ths)) THEN
  SUBGOAL_THEN
   `!y:gpsk_ad^2^2. y IN measure_carrier (restrict_measure (@m. haar_measure
       (general_linear_group(adele_ring k)) (general_linear_topology
           (adele_ring k) (adele_topology k)) m) s0)
        ==> Re(adelic_kernel k (\r. Cx(rho r)) (group_id
            (general_linear_group(adele_ring k)))
                 (ring_matrix_mul (adele_ring k) (ring_matrix_scalar
                     (adele_ring k) z) y)) =
            real_infsum ix
             (\i. rho(group_mul (general_linear_group(adele_ring k))
                 (ring_matrix_scalar (adele_ring k) z) (group_mul
                     (general_linear_group(adele_ring k)) (ring_matrix_map
                         (adele_map k) ((e:num->A^2^2) i)) y)))`
  (fun th -> REWRITE_TAC[MATCH_MP MEASURE_REAL_INTEGRAL_EQ_ON th]) THENL
   [ASM_SIMP_TAC[RESTRICT_MEASURE] THEN X_GEN_TAC `y:gpsk_ad^2^2` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(y:gpsk_ad^2^2) IN
        group_carrier(general_linear_group(adele_ring k))` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `rho:gpsk_ad^2^2->real`; `cpt:gpsk_ad^2^2->bool`;
         `e:num->A^2^2`;
      `ix:num->bool`; `ring_matrix_mul (adele_ring k) (ring_matrix_scalar
          (adele_ring k) z) y:gpsk_ad^2^2`] GPSK_KERNEL_REAL_INFSUM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[GPSK_ZY_IN]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `Re` o SYM o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[RE_CX] THEN DISCH_THEN SUBST1_TAC THEN
    AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `z:gpsk_ad`; `y:gpsk_ad^2^2`; `(e:num->A^2^2) i`]
     GPSK_ZY_GLOBAL) THEN
    ASM_REWRITE_TAC[GPSK_GL] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_real_integrable ((@m. haar_measure
      (general_linear_group(adele_ring k)) (general_linear_topology (adele_ring
          k) (adele_topology k)) m)) (rho:gpsk_ad^2^2->real)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GPSK_RHO_INTEGRABLE THEN EXISTS_TAC `cpt:gpsk_ad^2^2->bool`
       THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `det_norm_slab k (alpha * idele_norm (k:A ring) z pow 2)
                    (beta * idele_norm k z pow 2) IN
    measure_sets ((@m. haar_measure (general_linear_group(adele_ring k))
        (general_linear_topology (adele_ring k) (adele_topology k))
            m):(gpsk_ad^2^2)measure_space)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DET_NORM_SLAB_HAAR_MEASURABLE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring k):(gpsk_ad^2^2)group`; `(@m. haar_measure
       (general_linear_group(adele_ring k)) (general_linear_topology
           (adele_ring k) (adele_topology k)) m):(gpsk_ad^2^2)measure_space`;
               `ring_matrix_scalar (adele_ring k) z:gpsk_ad^2^2`;
    `det_norm_slab k (alpha * idele_norm (k:A ring) z pow 2)
                     (beta * idele_norm k z pow 2)`;
    `det_norm_slab (k:A ring) alpha beta`; `rho:gpsk_ad^2^2->real`]
   LEFT_INVARIANT_RESTRICT_REAL_INTEGRAL_TRANSLATE) THEN
  ASM_SIMP_TAC[GPSK_SC_IN; GPSK_SLAB_SCALE; GPSK_REAL_INTEGRABLE_RESTRICT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsk_ad^2^2->bool`;
    `e:num->A^2^2`; `ix:num->bool`;
    `\x:gpsk_ad^2^2. (rho:gpsk_ad^2^2->real)(group_mul
        (general_linear_group(adele_ring k)) (ring_matrix_scalar (adele_ring k)
            z) x)`] GPSK_SLAB_UNFOLD) THEN
  ASM_REWRITE_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* Product measurability for step R1: restricted measures on subtopologies,  *)
(* the closed band set in a product, and the measurable band function.       *)
(* ------------------------------------------------------------------------- *)

let GPSK_OMEGA_SPACE = prove
 (`!(k:A ring) nuz omega.
     number_field k /\ haar_measure (unit_group(adele_ring k)) (idele_topology
         k) nuz /\ fundamental_domain (principal_ideles k) (ring_mul
             (adele_ring k)) nuz omega
     ==> second_countable (subtopology (idele_topology k) omega) /\
         sigma_finite_measure (restrict_measure nuz omega) /\
         measure_carrier (restrict_measure nuz omega) =
         topspace (subtopology (idele_topology k) omega) /\
         (!v. open_in (subtopology (idele_topology k) omega) v
              ==> v IN measure_sets (restrict_measure nuz omega)) /\
         topspace (subtopology (idele_topology k) omega) = omega`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `nuz:gpsk_ad measure_space`;
                 `omega:gpsk_ad->bool`] GPSK_NUZ_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MATCH_MP_TAC RESTRICT_MEASURE_SUBTOPOLOGY_SPACE THEN
  ASM_SIMP_TAC[SECOND_COUNTABLE_IDELE_TOPOLOGY; TOPSPACE_IDELE_TOPOLOGY] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN
    MAP_EVERY EXISTS_TAC
     [`unit_group(adele_ring (k:A ring))`; `idele_topology (k:A ring)`] THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_IDELE_TOPOLOGY];
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [radon_measure]) THEN
    ASM_SIMP_TAC[OPEN_IMP_BOREL_IN]]);;

let GPSK_BAND_MEASURABLE = prove
 (`!(tpa:X topology) (tpb:Y topology) m1 m2 (r:X->real) (f:X->real)
    (f':Y->real) a b.
     second_countable tpa /\ second_countable tpb /\
     sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
     measure_carrier m1 = topspace tpa /\
     measure_carrier m2 = topspace tpb /\
     (!u. open_in tpa u ==> u IN measure_sets m1) /\
     (!v. open_in tpb v ==> v IN measure_sets m2) /\
     continuous_map (tpa,euclidean) (\x. Cx(r x)) /\
     continuous_map (tpa,euclideanreal) f /\
     continuous_map (tpb,euclideanreal) f'
     ==> measure_measurable (prod_measure m1 m2)
          (lift o
           (\p. if p IN {p | p IN topspace (prod_topology tpa tpb) /\
                             a * f' (SND p) <= f (FST p) /\
                             f (FST p) <= b * f' (SND p)}
                then r (FST p) else &0))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MEASURE_MEASURABLE_REAL_CASES_ZERO THEN CONJ_TAC THENL
   [MATCH_MP_TAC BOREL_IN_PROD_MEASURE_SETS THEN
    MAP_EVERY EXISTS_TAC [`tpa:X topology`; `tpb:Y topology`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
    MATCH_MP_TAC CLOSED_IN_PROD_TOPOLOGY_REAL_BAND THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MEASURE_MEASURABLE_CX_LIFT THEN
    MATCH_MP_TAC PROD_MEASURE_MEASURABLE_CONTINUOUS_MAP THEN
    MAP_EVERY EXISTS_TAC [`tpa:X topology`; `tpb:Y topology`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`euclidean:complex topology`; `tpa:X topology`; `tpb:Y topology`;
      `\x:X. Cx(r x)`] CONTINUOUS_MAP_OF_FST) THEN
    ASM_REWRITE_TAC[]]);;


(* ------------------------------------------------------------------------- *)
(* The idele slice of the band set: for x in GL2(A_k) the set of z in omega  *)
(* with alpha |z|^2 <= |det x| <= beta |z|^2 has the measure of the band     *)
(* alpha <= |z|^2 <= beta (EXISTS_IDELE_FUNDAMENTAL_DOMAIN_NORM_SQ_BAND_     *)
(* CONST of FLT/idelefundomain.ml).                                          *)
(* ------------------------------------------------------------------------- *)

let GPSK_BAND_SHIFT_ARITH = prove
 (`!a b d n.
     &0 < a /\ &0 < b /\ &0 < d
     ==> (a <= n * ((a * b) / d) /\ n * ((a * b) / d) <= b <=>
          a * n <= d /\ d <= b * n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `n * ((a * b) / d) = (n * a * b) / d` SUBST1_TAC THENL
   [REWRITE_TAC[real_div; REAL_MUL_ASSOC]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ] THEN
  MATCH_MP_TAC(TAUT `(p <=> s) /\ (q <=> r) ==> (p /\ q <=> r /\ s)`) THEN
  CONJ_TAC THENL
   [SUBST1_TAC(REAL_ARITH `n * a * b:real = a * (b * n)`);
    SUBST1_TAC(REAL_ARITH `n * a * b:real = b * (a * n)`)] THEN
  ASM_SIMP_TAC[REAL_LE_LMUL_EQ]);;

let GPSK_BAND_SLICE = prove
 (`!(k:A ring) alpha beta nuz omega (x:gpsk_ad^2^2) c.
     number_field k /\ &0 < alpha /\ alpha < beta /\ haar_measure
         (unit_group(adele_ring k)) (idele_topology k) nuz /\
             fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                 nuz omega /\
     x IN group_carrier(general_linear_group(adele_ring k))
     ==> measure_real_integrable (restrict_measure nuz omega)
           (\z. if alpha * idele_norm k z pow 2 <= idele_norm k
               (ring_matrix_det (adele_ring k) x) /\
                   idele_norm k (ring_matrix_det (adele_ring k) x) <= beta *
                       idele_norm k z pow 2
                then c else &0) /\
         measure_real_integral (restrict_measure nuz omega)
           (\z. if alpha * idele_norm k z pow 2 <= idele_norm k
               (ring_matrix_det (adele_ring k) x) /\
                   idele_norm k (ring_matrix_det (adele_ring k) x) <= beta *
                       idele_norm k z pow 2
                then c else &0) =
         c * (measure_value nuz (omega INTER {z | alpha <= idele_norm k z pow 2
             /\ idele_norm k z pow 2 <= beta}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `nuz:gpsk_ad measure_space`;
                 `omega:gpsk_ad->bool`] GPSK_NUZ_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `omega INTER {z | ring_unit (adele_ring (k:A ring)) z /\
                     alpha <= idele_norm k z pow 2 /\
                     idele_norm k z pow 2 <= beta} =
    omega INTER {z | alpha <= idele_norm k z pow 2 /\
                     idele_norm k z pow 2 <= beta}`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `z:gpsk_ad` THEN
    ASM_CASES_TAC `(z:gpsk_ad) IN omega` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < idele_norm k (ring_matrix_det (adele_ring k)
      (x:gpsk_ad^2^2))` ASSUME_TAC THENL
   [MATCH_MP_TAC GPSK_ADET_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `d = idele_norm k (ring_matrix_det (adele_ring k)
      (x:gpsk_ad^2^2))` THEN
  SUBGOAL_THEN `&0 < beta` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (alpha * beta) / d` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_MUL]; ALL_TAC] THEN
  ABBREV_TAC
   `bz = omega INTER
         {z | ring_unit (adele_ring (k:A ring)) z /\
              alpha <= idele_norm k z pow 2 * ((alpha * beta) / d) /\
              idele_norm k z pow 2 * ((alpha * beta) / d) <= beta}` THEN
  SUBGOAL_THEN `(bz:gpsk_ad->bool) SUBSET omega` ASSUME_TAC THENL
   [EXPAND_TAC "bz" THEN REWRITE_TAC[INTER_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(bz:gpsk_ad->bool) IN measure_finite nuz /\
    measure_value nuz bz = (measure_value nuz (omega INTER {z | alpha <=
        idele_norm k z pow 2 /\ idele_norm k z pow 2 <= beta}))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `nuz:gpsk_ad measure_space`; `omega:gpsk_ad->bool`;
      `alpha:real`; `beta:real`]
     EXISTS_IDELE_FUNDAMENTAL_DOMAIN_NORM_SQ_BAND_CONST) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `cst:real` (MP_TAC o CONJUNCT2)) THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPEC `(alpha * beta) / d` th) THEN MP_TAC(SPEC `&1` th)) THEN
    ASM_REWRITE_TAC[REAL_LT_01; REAL_MUL_RID] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:gpsk_ad.
       z IN measure_carrier (restrict_measure nuz omega)
       ==> (if alpha * idele_norm (k:A ring) z pow 2 <= d /\
               d <= beta * idele_norm k z pow 2
            then c else &0) =
           (if z IN bz then c:real else &0)`
  (fun th -> REWRITE_TAC[MATCH_MP MEASURE_REAL_INTEGRAL_EQ_ON th]) THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:gpsk_ad` THEN DISCH_TAC THEN
    EXPAND_TAC "bz" THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GPSK_BAND_SHIFT_ARITH];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`restrict_measure nuz (omega:gpsk_ad->bool)`; `bz:gpsk_ad->bool`;
    `c:real`] MEASURE_REAL_INTEGRAL_INDICATOR_CONST) THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM]);;


(* ------------------------------------------------------------------------- *)
(* The band set in GL2(A_k) x omega and its measurable band function.        *)
(* ------------------------------------------------------------------------- *)

let GPSK_BAND_SET = prove
 (`!(k:A ring) alpha beta nuz omega (rho:gpsk_ad^2^2->real).
     number_field k /\ haar_measure (unit_group(adele_ring k)) (idele_topology
         k) nuz /\ fundamental_domain (principal_ideles k) (ring_mul
             (adele_ring k)) nuz omega /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) (\r. Cx(rho r))
     ==> ?eb. measure_measurable
               (prod_measure ((@m. haar_measure
                   (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k) (adele_topology
                           k)) m)) (restrict_measure nuz omega))
               (lift o (\p. if p IN eb then rho (FST p) else &0)) /\
              (!x z. x IN group_carrier(general_linear_group(adele_ring k)) /\
                  z IN omega
                     ==> ((x,z) IN eb <=>
                          alpha * idele_norm k z pow 2 <= idele_norm k
                              (ring_matrix_det (adele_ring k) x) /\
                          idele_norm k (ring_matrix_det (adele_ring k) x) <=
                              beta * idele_norm k z pow 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GPSK_TOP_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GPSK_HAAR_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `nuz:gpsk_ad measure_space`;
                 `omega:gpsk_ad->bool`] GPSK_OMEGA_SPACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  EXISTS_TAC
   `{p:gpsk_ad^2^2#gpsk_ad |
     p IN topspace (prod_topology (general_linear_topology (adele_ring k)
         (adele_topology k))
                      (subtopology (idele_topology (k:A ring)) omega)) /\
     alpha * idele_norm k (SND p) pow 2 <= idele_norm k (ring_matrix_det
         (adele_ring k) (FST p)) /\
     idele_norm k (ring_matrix_det (adele_ring k) (FST p)) <= beta * idele_norm
         k (SND p) pow 2}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GPSK_BAND_MEASURABLE THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_IDELE_NORM_DET THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_POW THEN REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      MATCH_MP_TAC CONTINUOUS_MAP_IDELE_NORM THEN ASM_REWRITE_TAC[]];
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[IN_ELIM_THM; TOPSPACE_PROD_TOPOLOGY; IN_CROSS] THEN
    ASM_REWRITE_TAC[]]);;


(* ------------------------------------------------------------------------- *)
(* Step R1 of the volume identity: Tonelli on GL2(A_k) x omega for the band  *)
(* function of rho >= 0.                                                     *)
(* ------------------------------------------------------------------------- *)

let GPSK_BAND_TONELLI = prove
 (`!(k:A ring) alpha beta nuz omega (rho:gpsk_ad^2^2->real) cpt.
     number_field k /\ &0 < alpha /\ alpha < beta /\ haar_measure
         (unit_group(adele_ring k)) (idele_topology k) nuz /\
             fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                 nuz omega /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) (\r. Cx(rho r)) /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k)) cpt
         /\ (!pt. ~(pt IN cpt) ==> rho pt = &0) /\
     (!pt. &0 <= rho pt)
     ==> measure_real_integrable (restrict_measure nuz omega)
           (\z. measure_real_integral
                 (restrict_measure (@m. haar_measure
                     (general_linear_group(adele_ring k))
                         (general_linear_topology (adele_ring k)
                             (adele_topology k)) m)
                   (det_norm_slab k (alpha * idele_norm k z pow 2)
                                    (beta * idele_norm k z pow 2))) rho) /\
         measure_real_integral (restrict_measure nuz omega)
           (\z. measure_real_integral
                 (restrict_measure (@m. haar_measure
                     (general_linear_group(adele_ring k))
                         (general_linear_topology (adele_ring k)
                             (adele_topology k)) m)
                   (det_norm_slab k (alpha * idele_norm k z pow 2)
                                    (beta * idele_norm k z pow 2))) rho) =
         (measure_value nuz (omega INTER {z | alpha <= idele_norm k z pow 2 /\
             idele_norm k z pow 2 <= beta})) * measure_real_integral ((@m.
                 haar_measure (general_linear_group(adele_ring k))
                     (general_linear_topology (adele_ring k) (adele_topology
                         k)) m)) rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GPSK_HAAR_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `nuz:gpsk_ad measure_space`;
                 `omega:gpsk_ad->bool`] GPSK_OMEGA_SPACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `measure_real_integrable ((@m. haar_measure
      (general_linear_group(adele_ring k)) (general_linear_topology (adele_ring
          k) (adele_topology k)) m)) (rho:gpsk_ad^2^2->real)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GPSK_RHO_INTEGRABLE THEN EXISTS_TAC `cpt:gpsk_ad^2^2->bool`
       THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `nuz:gpsk_ad measure_space`;
    `omega:gpsk_ad->bool`; `rho:gpsk_ad^2^2->real`] GPSK_BAND_SET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `eb:gpsk_ad^2^2#gpsk_ad->bool` STRIP_ASSUME_TAC)
      THEN
  ABBREV_TAC
   `vl = measure_value (nuz:gpsk_ad measure_space)
          (omega INTER {z | alpha <= idele_norm (k:A ring) z pow 2 /\
                            idele_norm k z pow 2 <= beta})` THEN
  ABBREV_TAC
   `m2:gpsk_ad measure_space = restrict_measure nuz omega` THEN
  SUBGOAL_THEN
   `!z:gpsk_ad.
       z IN measure_carrier m2
       ==> measure_real_integral
            (restrict_measure (@m. haar_measure
                (general_linear_group(adele_ring k)) (general_linear_topology
                    (adele_ring k) (adele_topology k)) m)
              (det_norm_slab (k:A ring) (alpha * idele_norm k z pow 2)
                                        (beta * idele_norm k z pow 2))) rho =
           measure_real_integral ((@m. haar_measure
               (general_linear_group(adele_ring k)) (general_linear_topology
                   (adele_ring k) (adele_topology k)) m))
            (\x:gpsk_ad^2^2. if (x,z) IN eb then rho x else &0)`
  (fun th -> REWRITE_TAC[MATCH_MP MEASURE_REAL_INTEGRAL_EQ_ON th]) THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:gpsk_ad` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `det_norm_slab (k:A ring) (alpha * idele_norm k z pow 2)
                               (beta * idele_norm k z pow 2) IN
      measure_sets ((@m. haar_measure (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k))
              m):(gpsk_ad^2^2)measure_space)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC DET_NORM_SLAB_HAAR_MEASURABLE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_RESTRICT] THEN
    MATCH_MP_TAC(MESON[MEASURE_REAL_INTEGRAL_EQ_ON]
     `!m (f:Z->real) f'.
        (!x. x IN measure_carrier m ==> f x = f' x)
        ==> measure_real_integral m f = measure_real_integral m f'`) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:gpsk_ad^2^2` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[det_norm_slab; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:gpsk_ad^2^2.
       x IN group_carrier(general_linear_group(adele_ring k))
       ==> measure_real_integrable m2
            (\z:gpsk_ad. if (x,z) IN eb then (rho:gpsk_ad^2^2->real) x else &0)
                /\
           measure_real_integral m2
            (\z:gpsk_ad. if (x,z) IN eb then rho x else &0) = vl * rho x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:gpsk_ad^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!z:gpsk_ad.
         z IN measure_carrier m2
         ==> (if (x,z) IN eb then (rho:gpsk_ad^2^2->real) x else &0) =
             (if alpha * idele_norm (k:A ring) z pow 2 <= idele_norm k
                 (ring_matrix_det (adele_ring k) x) /\
                 idele_norm k (ring_matrix_det (adele_ring k) x) <= beta *
                     idele_norm k z pow 2
              then rho x else &0)`
    (fun th -> REWRITE_TAC[MATCH_MP MEASURE_REAL_INTEGRAL_EQ_ON th]) THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; `nuz:gpsk_ad measure_space`;
      `omega:gpsk_ad->bool`; `x:gpsk_ad^2^2`; `(rho:gpsk_ad^2^2->real) x`]
     GPSK_BAND_SLICE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    ASM_REWRITE_TAC[] THEN MATCH_ACCEPT_TAC REAL_MUL_SYM;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable ((@m. haar_measure (general_linear_group(adele_ring
       k)) (general_linear_topology (adele_ring k) (adele_topology k)) m))
     (\x:gpsk_ad^2^2. measure_real_integral m2
        (\z:gpsk_ad. if (x,z) IN eb then (rho:gpsk_ad^2^2->real) x else &0)) /\
    measure_real_integral ((@m. haar_measure (general_linear_group(adele_ring
        k)) (general_linear_topology (adele_ring k) (adele_topology k)) m))
     (\x:gpsk_ad^2^2. measure_real_integral m2
        (\z:gpsk_ad. if (x,z) IN eb then rho x else &0)) =
    vl * measure_real_integral ((@m. haar_measure
        (general_linear_group(adele_ring k)) (general_linear_topology
            (adele_ring k) (adele_topology k)) m)) rho`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`(@m. haar_measure (general_linear_group(adele_ring k))
         (general_linear_topology (adele_ring k) (adele_topology k))
             m):(gpsk_ad^2^2)measure_space`; `rho:gpsk_ad^2^2->real`;
                 `vl:real`]
     MEASURE_REAL_INTEGRAL_LMUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    MP_TAC(ISPECL
     [`(@m. haar_measure (general_linear_group(adele_ring k))
         (general_linear_topology (adele_ring k) (adele_topology k))
             m):(gpsk_ad^2^2)measure_space`;
      `\x:gpsk_ad^2^2. measure_real_integral m2
         (\z:gpsk_ad. if (x,z) IN eb then (rho:gpsk_ad^2^2->real) x else &0)`;
      `\x:gpsk_ad^2^2. vl * (rho:gpsk_ad^2^2->real) x`]
     MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(@m. haar_measure (general_linear_group(adele_ring k))
       (general_linear_topology (adele_ring k) (adele_topology k))
           m):(gpsk_ad^2^2)measure_space`; `m2:gpsk_ad measure_space`;
    `\p:gpsk_ad^2^2#gpsk_ad. if p IN eb then (rho:gpsk_ad^2^2->real) (FST p)
        else &0`]
   PROD_TONELLI_ITERATED_SWAP) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[REAL_LE_REFL];
      MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_SIMP_TAC[]];
    REWRITE_TAC[]]);;


(* ------------------------------------------------------------------------- *)
(* Helpers for the volume identity: real parts of measurable functions,      *)
(* projections on a product of subtopologies, the kernel of a nonnegative    *)
(* function is real and nonnegative, facts on a slab domain, and step R2     *)
(* without the enumeration.                                                  *)
(* ------------------------------------------------------------------------- *)

let GPSK_KERNEL_RE = prove
 (`!(k:A ring) (rho:gpsk_ad^2^2->real) cpt y.
     number_field k /\ compact_in (general_linear_topology (adele_ring k)
         (adele_topology k)) cpt /\ (!pt. ~(pt IN cpt) ==> rho pt = &0) /\
     (!pt. &0 <= rho pt) /\ y IN group_carrier(general_linear_group(adele_ring
         k))
     ==> adelic_kernel k (\r. Cx(rho r)) (group_id
         (general_linear_group(adele_ring k))) y =
         Cx(Re(adelic_kernel k (\r. Cx(rho r)) (group_id
             (general_linear_group(adele_ring k))) y)) /\
         &0 <= Re(adelic_kernel k (\r. Cx(rho r)) (group_id
             (general_linear_group(adele_ring k))) y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `e:num->A^2^2`
   (X_CHOOSE_THEN `ix:num->bool` STRIP_ASSUME_TAC) o
   MATCH_MP GPSK_GLK_ENUMERATION) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `rho:gpsk_ad^2^2->real`; `cpt:gpsk_ad^2^2->bool`;
       `e:num->A^2^2`;
    `ix:num->bool`; `y:gpsk_ad^2^2`] GPSK_KERNEL_REAL_INFSUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
  ASM_REWRITE_TAC[RE_CX]);;

let GPSK_SLAB_FACTS = prove
 (`!(k:A ring) alpha beta s0.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0
     ==> &0 < alpha /\ alpha < beta /\
         s0 IN measure_sets ((@m. haar_measure (general_linear_group(adele_ring
             k)) (general_linear_topology (adele_ring k) (adele_topology k))
                 m):(gpsk_ad^2^2)measure_space) /\
         s0 SUBSET det_norm_slab k alpha beta /\
         (!y. y IN s0 ==> y IN group_carrier(general_linear_group(adele_ring
             k))) /\
         det_norm_slab k alpha beta IN
         measure_sets ((@m. haar_measure (general_linear_group(adele_ring k))
             (general_linear_topology (adele_ring k) (adele_topology k))
                 m):(gpsk_ad^2^2)measure_space)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    let th' = GEN_REWRITE_RULE I [is_slab_fundamental_domain] th in
    ASSUME_TAC(CONJUNCT1 th') THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th'))) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `e:num->A^2^2`
   (X_CHOOSE_THEN `ix:num->bool` STRIP_ASSUME_TAC) o
   MATCH_MP GPSK_GLK_ENUMERATION) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsk_ad^2^2->bool`;
    `e:num->A^2^2`; `ix:num->bool`] GPSK_SLAB_ACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(el 0 ths) THEN ASSUME_TAC(el 1 ths) THEN
    ASSUME_TAC(el 2 ths) THEN ASSUME_TAC(el 3 ths)) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:gpsk_ad^2^2` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  ASM_REWRITE_TAC[]);;

let GPSK_SCALAR_SLAB = prove
 (`!(k:A ring) alpha beta s0 (rho:gpsk_ad^2^2->real) cpt z.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) (\r. Cx(rho r)) /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k)) cpt
         /\ (!pt. ~(pt IN cpt) ==> rho pt = &0) /\
     (!pt. &0 <= rho pt) /\ ring_unit (adele_ring k) z
     ==> measure_real_integrable (restrict_measure (@m. haar_measure
         (general_linear_group(adele_ring k)) (general_linear_topology
             (adele_ring k) (adele_topology k)) m) (s0:gpsk_ad^2^2->bool)) (\y.
                 Re(adelic_kernel k (\r. Cx(rho r)) (group_id
                     (general_linear_group(adele_ring k))) (ring_matrix_mul
                         (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
                             y))) /\
         measure_real_integral (restrict_measure (@m. haar_measure
             (general_linear_group(adele_ring k)) (general_linear_topology
                 (adele_ring k) (adele_topology k)) m) (s0:gpsk_ad^2^2->bool))
                     (\y. Re(adelic_kernel k (\r. Cx(rho r)) (group_id
                         (general_linear_group(adele_ring k))) (ring_matrix_mul
                             (adele_ring k) (ring_matrix_scalar (adele_ring k)
                                 z) y))) =
         measure_real_integral (restrict_measure (@m. haar_measure
             (general_linear_group(adele_ring k)) (general_linear_topology
                 (adele_ring k) (adele_topology k)) m) (det_norm_slab k (alpha
                     * idele_norm k z pow 2) (beta * idele_norm k z pow 2)))
                         rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `e:num->A^2^2`
   (X_CHOOSE_THEN `ix:num->bool` STRIP_ASSUME_TAC) o
   MATCH_MP GPSK_GLK_ENUMERATION) THEN
  MATCH_MP_TAC GPSK_SCALAR_SLAB_UNFOLD THEN
  MAP_EVERY EXISTS_TAC
   [`e:num->A^2^2`; `ix:num->bool`; `cpt:gpsk_ad^2^2->bool`] THEN
  ASM_REWRITE_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* The volume identity for the kernel of a nonnegative continuous function   *)
(* of compact support (steps R1, R2, R3 put together).                       *)
(* ------------------------------------------------------------------------- *)

let GPSK_VOLUME_POS = prove
 (`!(k:A ring) alpha beta s0 nuz omega (rho:gpsk_ad^2^2->real) cpt.
     number_field k /\ (is_slab_fundamental_domain k alpha beta s0 /\
         haar_measure (unit_group(adele_ring k)) (idele_topology k) nuz /\
             fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                 nuz omega) /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) (\r. Cx(rho r)) /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k)) cpt
         /\ (!pt. ~(pt IN cpt) ==> rho pt = &0) /\
     (!pt. &0 <= rho pt)
     ==> measure_integrable (restrict_measure (@m. haar_measure
         (general_linear_group(adele_ring k)) (general_linear_topology
             (adele_ring k) (adele_topology k)) m) (s0:gpsk_ad^2^2->bool))
           (\y. measure_integral (restrict_measure (nuz:gpsk_ad measure_space)
               omega) (\z. adelic_kernel k (\r. Cx(rho r)) (group_id
                   (general_linear_group(adele_ring k))) (ring_matrix_mul
                       (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
                           y))) /\
         measure_integral (restrict_measure (@m. haar_measure
             (general_linear_group(adele_ring k)) (general_linear_topology
                 (adele_ring k) (adele_topology k)) m) (s0:gpsk_ad^2^2->bool))
           (\y. measure_integral (restrict_measure (nuz:gpsk_ad measure_space)
               omega) (\z. adelic_kernel k (\r. Cx(rho r)) (group_id
                   (general_linear_group(adele_ring k))) (ring_matrix_mul
                       (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
                           y))) =
         Cx((measure_value nuz (omega INTER {z | alpha <= idele_norm k z pow 2
             /\ idele_norm k z pow 2 <= beta}))) * measure_integral ((@m.
                 haar_measure (general_linear_group(adele_ring k))
                     (general_linear_topology (adele_ring k) (adele_topology
                         k)) m)) (\r. Cx(rho r))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GPSK_TOP_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GPSK_HAAR_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsk_ad^2^2->bool`]
    GPSK_SLAB_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `nuz:gpsk_ad measure_space`;
                 `omega:gpsk_ad->bool`] GPSK_NUZ_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `nuz:gpsk_ad measure_space`;
                 `omega:gpsk_ad->bool`] GPSK_OMEGA_SPACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`general_linear_topology (adele_ring k) (adele_topology
      k):(gpsk_ad^2^2)topology`; `(@m. haar_measure
          (general_linear_group(adele_ring k)) (general_linear_topology
              (adele_ring k) (adele_topology k))
                  m):(gpsk_ad^2^2)measure_space`;
                 `s0:gpsk_ad^2^2->bool`] RESTRICT_MEASURE_SUBTOPOLOGY_SPACE)
                     THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `!z (y:gpsk_ad^2^2).
       z IN omega /\ y IN s0
       ==> adelic_kernel k (\r. Cx(rho r)) (group_id
           (general_linear_group(adele_ring k))) (ring_matrix_mul (adele_ring
               k) (ring_matrix_scalar (adele_ring k) z) y) =
                   Cx(Re(adelic_kernel k (\r. Cx(rho r)) (group_id
                       (general_linear_group(adele_ring k))) (ring_matrix_mul
                           (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
                               y))) /\ &0 <= Re(adelic_kernel k (\r. Cx(rho r))
                                   (group_id (general_linear_group(adele_ring
                                       k))) (ring_matrix_mul (adele_ring k)
                                        (ring_matrix_scalar (adele_ring k) z)
                                        y))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC GPSK_KERNEL_RE THEN
    EXISTS_TAC `cpt:gpsk_ad^2^2->bool` THEN ASM_SIMP_TAC[GPSK_ZY_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN omega
        ==> measure_real_integrable (restrict_measure (@m. haar_measure
            (general_linear_group(adele_ring k)) (general_linear_topology
                (adele_ring k) (adele_topology k)) m) (s0:gpsk_ad^2^2->bool))
                    (\y. Re(adelic_kernel k (\r. Cx(rho r)) (group_id
                        (general_linear_group(adele_ring k))) (ring_matrix_mul
                            (adele_ring k) (ring_matrix_scalar (adele_ring k)
                                z) y))) /\
            measure_real_integral (restrict_measure (@m. haar_measure
                (general_linear_group(adele_ring k)) (general_linear_topology
                    (adele_ring k) (adele_topology k)) m)
                        (s0:gpsk_ad^2^2->bool)) (\y. Re(adelic_kernel k (\r.
                            Cx(rho r)) (group_id
                                (general_linear_group(adele_ring k)))
                                    (ring_matrix_mul (adele_ring k)
                                        (ring_matrix_scalar (adele_ring k) z)
                                        y))) =
            measure_real_integral (restrict_measure (@m. haar_measure
                (general_linear_group(adele_ring k)) (general_linear_topology
                    (adele_ring k) (adele_topology k)) m) (det_norm_slab k
                        (alpha * idele_norm k z pow 2) (beta * idele_norm k z
                            pow 2))) rho`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:gpsk_ad` THEN DISCH_TAC THEN
    MATCH_MP_TAC GPSK_SCALAR_SLAB THEN EXISTS_TAC `cpt:gpsk_ad^2^2->bool` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable (restrict_measure (nuz:gpsk_ad measure_space)
       omega)
      (\z. measure_real_integral (restrict_measure (@m. haar_measure
          (general_linear_group(adele_ring k)) (general_linear_topology
              (adele_ring k) (adele_topology k)) m) (s0:gpsk_ad^2^2->bool))
                  (\y. Re(adelic_kernel k (\r. Cx(rho r)) (group_id
                      (general_linear_group(adele_ring k))) (ring_matrix_mul
                          (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
                              y)))) /\
    measure_real_integral (restrict_measure (nuz:gpsk_ad measure_space) omega)
      (\z. measure_real_integral (restrict_measure (@m. haar_measure
          (general_linear_group(adele_ring k)) (general_linear_topology
              (adele_ring k) (adele_topology k)) m) (s0:gpsk_ad^2^2->bool))
                  (\y. Re(adelic_kernel k (\r. Cx(rho r)) (group_id
                      (general_linear_group(adele_ring k))) (ring_matrix_mul
                          (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
                              y)))) =
    (measure_value nuz (omega INTER {z | alpha <= idele_norm k z pow 2 /\
        idele_norm k z pow 2 <= beta})) * measure_real_integral ((@m.
            haar_measure (general_linear_group(adele_ring k))
                (general_linear_topology (adele_ring k) (adele_topology k)) m))
                    rho`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!z. z IN measure_carrier (restrict_measure (nuz:gpsk_ad measure_space)
         omega)
          ==> measure_real_integral (restrict_measure (@m. haar_measure
              (general_linear_group(adele_ring k)) (general_linear_topology
                  (adele_ring k) (adele_topology k)) m) (s0:gpsk_ad^2^2->bool))
                      (\y. Re(adelic_kernel k (\r. Cx(rho r)) (group_id
                          (general_linear_group(adele_ring k)))
                              (ring_matrix_mul (adele_ring k)
                                  (ring_matrix_scalar (adele_ring k) z) y))) =
              measure_real_integral (restrict_measure (@m. haar_measure
                  (general_linear_group(adele_ring k)) (general_linear_topology
                      (adele_ring k) (adele_topology k)) m) (det_norm_slab k
                          (alpha * idele_norm k z pow 2) (beta * idele_norm k z
                              pow 2))) rho`
    (fun th -> REWRITE_TAC[MATCH_MP MEASURE_REAL_INTEGRAL_EQ_ON th]) THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC GPSK_BAND_TONELLI THEN EXISTS_TAC `cpt:gpsk_ad^2^2->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_measurable (prod_measure (restrict_measure (nuz:gpsk_ad
       measure_space) omega) (restrict_measure (@m. haar_measure
           (general_linear_group(adele_ring k)) (general_linear_topology
               (adele_ring k) (adele_topology k)) m) (s0:gpsk_ad^2^2->bool)))
      (lift o (\p. Re(adelic_kernel k (\r. Cx(rho r)) (group_id
          (general_linear_group(adele_ring k))) (ring_matrix_mul (adele_ring k)
              (ring_matrix_scalar (adele_ring k) (FST p)) (SND p)))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_RE THEN
    MATCH_MP_TAC PROD_MEASURE_MEASURABLE_CONTINUOUS_MAP THEN
    MAP_EVERY EXISTS_TAC
     [`subtopology (idele_topology (k:A ring)) omega`;
      `subtopology (general_linear_topology (adele_ring k) (adele_topology k))
          (s0:gpsk_ad^2^2->bool)`] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[adelic_kernel] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `group_carrier(general_linear_group k):A^2^2->bool`; `(\r.
         Cx(rho r)):gpsk_ad^2^2->complex`;
      `prod_topology (subtopology (idele_topology (k:A ring)) omega)
                     (subtopology (general_linear_topology (adele_ring k)
                         (adele_topology k)) (s0:gpsk_ad^2^2->bool))`;
      `\p:gpsk_ad#gpsk_ad^2^2. group_id (general_linear_group(adele_ring
          k)):gpsk_ad^2^2`;
      `SND:gpsk_ad#gpsk_ad^2^2->gpsk_ad^2^2`;
          `FST:gpsk_ad#gpsk_ad^2^2->gpsk_ad`]
     GPSK_KERNEL_ZY_CONTINUOUS) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_FST_SND_SUBTOPOLOGY; CONTINUOUS_MAP_CONST;
                    GROUP_ID] THEN
    EXISTS_TAC `cpt:gpsk_ad^2^2->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(restrict_measure (nuz:gpsk_ad measure_space) omega):gpsk_ad
       measure_space`; `(restrict_measure (@m. haar_measure
           (general_linear_group(adele_ring k)) (general_linear_topology
               (adele_ring k) (adele_topology k)) m)
                   (s0:gpsk_ad^2^2->bool)):(gpsk_ad^2^2)measure_space`;
    `\p:gpsk_ad#gpsk_ad^2^2. Re(adelic_kernel k (\r. Cx(rho r)) (group_id
        (general_linear_group(adele_ring k))) (ring_matrix_mul (adele_ring k)
            (ring_matrix_scalar (adele_ring k) (FST p)) (SND p)))`]
                PROD_TONELLI_ITERATED_SWAP) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
      ASM_SIMP_TAC[PROD_MEASURE_CARRIER; IN_CROSS];
      MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_SIMP_TAC[]];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN measure_carrier (restrict_measure (@m. haar_measure
       (general_linear_group(adele_ring k)) (general_linear_topology
           (adele_ring k) (adele_topology k)) m) (s0:gpsk_ad^2^2->bool))
        ==> measure_integral (restrict_measure (nuz:gpsk_ad measure_space)
            omega) (\z. adelic_kernel k (\r. Cx(rho r)) (group_id
                (general_linear_group(adele_ring k))) (ring_matrix_mul
                    (adele_ring k) (ring_matrix_scalar (adele_ring k) z) y)) =
            Cx(measure_real_integral (restrict_measure (nuz:gpsk_ad
                measure_space) omega) (\z. Re(adelic_kernel k (\r. Cx(rho r))
                    (group_id (general_linear_group(adele_ring k)))
                        (ring_matrix_mul (adele_ring k) (ring_matrix_scalar
                            (adele_ring k) z) y))))`
  (fun th -> REWRITE_TAC[MATCH_MP MEASURE_INTEGRAL_EQ_ON th]) THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:gpsk_ad^2^2` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM MEASURE_INTEGRAL_CX] THEN
    MATCH_MP_TAC GPSK_INTEGRAL_EQ_ON_OMEGA THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:gpsk_ad` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`z:gpsk_ad`; `y:gpsk_ad^2^2`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  REWRITE_TAC[GPSK_INTEGRABLE_CX; MEASURE_INTEGRAL_CX; GSYM CX_MUL] THEN
  ASM_REWRITE_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* Linearity tools for the volume identity: linear combinations of           *)
(* integrals and of continuous functions of compact support, and the kernel  *)
(* integral at (1, z y) (statements (3) and (4a) at the trivial character).  *)
(* ------------------------------------------------------------------------- *)

let GPSK_CC_LINEAR = prove
 (`!(k:A ring) (f1:gpsk_ad^2^2->complex) (f2:gpsk_ad^2^2->complex) c1 c2.
     continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) f1 /\ (?cpt. compact_in (general_linear_topology
             (adele_ring k) (adele_topology k)) cpt /\ !pt. ~(pt IN cpt) ==> f1
                 pt = Cx(&0)) /\ continuous_map (general_linear_topology
                     (adele_ring k) (adele_topology k),euclidean) f2 /\ (?cpt.
                         compact_in (general_linear_topology (adele_ring k)
                             (adele_topology k)) cpt /\ !pt. ~(pt IN cpt) ==>
                                 f2 pt = Cx(&0))
     ==> continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) (\r. c1 * f1 r + c2 * f2 r) /\
         (?cpt. compact_in (general_linear_topology (adele_ring k)
             (adele_topology k)) cpt /\
                !pt. ~(pt IN cpt) ==> c1 * f1 pt + c2 * f2 pt = Cx(&0))`,
  GPSK_INTRO_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_LMUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC GPSK_CSUPP_LINEAR THEN ASM_REWRITE_TAC[]]);;

let GPSK_KERNEL1_INTEGRABLE = prove
 (`!(k:A ring) alpha beta s0 nuz omega (f:gpsk_ad^2^2->complex) y.
     number_field k /\ (is_slab_fundamental_domain k alpha beta s0 /\
         haar_measure (unit_group(adele_ring k)) (idele_topology k) nuz /\
             fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                 nuz omega) /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) f /\ (?cpt. compact_in (general_linear_topology
             (adele_ring k) (adele_topology k)) cpt /\ !pt. ~(pt IN cpt) ==> f
                 pt = Cx(&0)) /\
     y IN group_carrier(general_linear_group(adele_ring k))
     ==> measure_integrable (restrict_measure (nuz:gpsk_ad measure_space)
         omega) (\z. adelic_kernel k f (group_id
             (general_linear_group(adele_ring k))) (ring_matrix_mul (adele_ring
                 k) (ring_matrix_scalar (adele_ring k) z) y))`,
  GPSK_INTRO_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsk_ad^2^2->bool`;
    `nuz:gpsk_ad measure_space`; `omega:gpsk_ad->bool`;
    `\z:gpsk_ad. Cx(&1)`; `f:gpsk_ad^2^2->complex`; `group_id
        (general_linear_group(adele_ring k)):gpsk_ad^2^2`; `y:gpsk_ad^2^2`]
   GPS_KERNEL_INTEGRABLE_EXPLICIT) THEN
  ASM_REWRITE_TAC[HECKE_CHARACTER_TRIVIAL; COMPLEX_MUL_LID; GROUP_ID]);;

let GPSK_KERNEL1_LINEAR = prove
 (`!(k:A ring) alpha beta s0 nuz omega (f1:gpsk_ad^2^2->complex)
     (f2:gpsk_ad^2^2->complex) c1 c2 y.
     number_field k /\ (is_slab_fundamental_domain k alpha beta s0 /\
         haar_measure (unit_group(adele_ring k)) (idele_topology k) nuz /\
             fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                 nuz omega) /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) f1 /\ (?cpt. compact_in (general_linear_topology
             (adele_ring k) (adele_topology k)) cpt /\ !pt. ~(pt IN cpt) ==> f1
                 pt = Cx(&0)) /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) f2 /\ (?cpt. compact_in (general_linear_topology
             (adele_ring k) (adele_topology k)) cpt /\ !pt. ~(pt IN cpt) ==> f2
                 pt = Cx(&0)) /\
     y IN group_carrier(general_linear_group(adele_ring k))
     ==> measure_integral (restrict_measure (nuz:gpsk_ad measure_space) omega)
           (\z. adelic_kernel k (\r. c1 * f1 r + c2 * f2 r) (group_id
               (general_linear_group(adele_ring k))) (ring_matrix_mul
                   (adele_ring k) (ring_matrix_scalar (adele_ring k) z) y)) =
         c1 * measure_integral (restrict_measure (nuz:gpsk_ad measure_space)
             omega) (\z. adelic_kernel k f1 (group_id
                 (general_linear_group(adele_ring k))) (ring_matrix_mul
                     (adele_ring k) (ring_matrix_scalar (adele_ring k) z) y)) +
         c2 * measure_integral (restrict_measure (nuz:gpsk_ad measure_space)
             omega) (\z. adelic_kernel k f2 (group_id
                 (general_linear_group(adele_ring k))) (ring_matrix_mul
                     (adele_ring k) (ring_matrix_scalar (adele_ring k) z) y))`,
  GPSK_INTRO_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsk_ad^2^2->bool`;
    `nuz:gpsk_ad measure_space`; `omega:gpsk_ad->bool`;
    `\z:gpsk_ad. Cx(&1)`; `f1:gpsk_ad^2^2->complex`; `f2:gpsk_ad^2^2->complex`;
        `c1:complex`; `c2:complex`;
    `group_id (general_linear_group(adele_ring k)):gpsk_ad^2^2`;
        `y:gpsk_ad^2^2`]
   GPS_KERNEL_LINEAR_EXPLICIT) THEN
  ASM_REWRITE_TAC[HECKE_CHARACTER_TRIVIAL; COMPLEX_MUL_LID; GROUP_ID]);;


(* ------------------------------------------------------------------------- *)
(* The package "continuous of compact support, integrable, and the volume    *)
(* identity holds" is closed under linear combinations.  The conclusion is   *)
(* written flat and beta-normal so that MATCH_MP_TAC can be chained.         *)
(* ------------------------------------------------------------------------- *)

let GPSK_VOLUME_LINEAR = prove
 (`!(k:A ring) alpha beta s0 nuz omega (f1:gpsk_ad^2^2->complex)
     (f2:gpsk_ad^2^2->complex) c1 c2.
     number_field k /\ (is_slab_fundamental_domain k alpha beta s0 /\
         haar_measure (unit_group(adele_ring k)) (idele_topology k) nuz /\
             fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                 nuz omega) /\
     (continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) f1 /\
      (?cpt. compact_in (general_linear_topology (adele_ring k) (adele_topology
          k)) cpt /\ !pt. ~(pt IN cpt) ==> f1 pt = Cx(&0)) /\
      measure_integrable ((@m. haar_measure (general_linear_group(adele_ring
          k)) (general_linear_topology (adele_ring k) (adele_topology k)) m))
              f1 /\
      measure_integrable (restrict_measure (@m. haar_measure
          (general_linear_group(adele_ring k)) (general_linear_topology
              (adele_ring k) (adele_topology k)) m) (s0:gpsk_ad^2^2->bool))
        (\y. measure_integral (restrict_measure (nuz:gpsk_ad measure_space)
            omega) (\z. adelic_kernel k f1 (group_id
                (general_linear_group(adele_ring k))) (ring_matrix_mul
                    (adele_ring k) (ring_matrix_scalar (adele_ring k) z) y)))
                        /\
      measure_integral (restrict_measure (@m. haar_measure
          (general_linear_group(adele_ring k)) (general_linear_topology
              (adele_ring k) (adele_topology k)) m) (s0:gpsk_ad^2^2->bool))
        (\y. measure_integral (restrict_measure (nuz:gpsk_ad measure_space)
            omega) (\z. adelic_kernel k f1 (group_id
                (general_linear_group(adele_ring k))) (ring_matrix_mul
                    (adele_ring k) (ring_matrix_scalar (adele_ring k) z) y))) =
      Cx((measure_value nuz (omega INTER {z | alpha <= idele_norm k z pow 2 /\
          idele_norm k z pow 2 <= beta}))) * measure_integral ((@m.
              haar_measure (general_linear_group(adele_ring k))
                  (general_linear_topology (adele_ring k) (adele_topology k))
                      m)) f1) /\
     (continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) f2 /\
      (?cpt. compact_in (general_linear_topology (adele_ring k) (adele_topology
          k)) cpt /\ !pt. ~(pt IN cpt) ==> f2 pt = Cx(&0)) /\
      measure_integrable ((@m. haar_measure (general_linear_group(adele_ring
          k)) (general_linear_topology (adele_ring k) (adele_topology k)) m))
              f2 /\
      measure_integrable (restrict_measure (@m. haar_measure
          (general_linear_group(adele_ring k)) (general_linear_topology
              (adele_ring k) (adele_topology k)) m) (s0:gpsk_ad^2^2->bool))
        (\y. measure_integral (restrict_measure (nuz:gpsk_ad measure_space)
            omega) (\z. adelic_kernel k f2 (group_id
                (general_linear_group(adele_ring k))) (ring_matrix_mul
                    (adele_ring k) (ring_matrix_scalar (adele_ring k) z) y)))
                        /\
      measure_integral (restrict_measure (@m. haar_measure
          (general_linear_group(adele_ring k)) (general_linear_topology
              (adele_ring k) (adele_topology k)) m) (s0:gpsk_ad^2^2->bool))
        (\y. measure_integral (restrict_measure (nuz:gpsk_ad measure_space)
            omega) (\z. adelic_kernel k f2 (group_id
                (general_linear_group(adele_ring k))) (ring_matrix_mul
                    (adele_ring k) (ring_matrix_scalar (adele_ring k) z) y))) =
      Cx((measure_value nuz (omega INTER {z | alpha <= idele_norm k z pow 2 /\
          idele_norm k z pow 2 <= beta}))) * measure_integral ((@m.
              haar_measure (general_linear_group(adele_ring k))
                  (general_linear_topology (adele_ring k) (adele_topology k))
                      m)) f2)
     ==> continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) (\r. c1 * f1 r + c2 * f2 r) /\
         (?cpt. compact_in (general_linear_topology (adele_ring k)
             (adele_topology k)) cpt /\
                !pt. ~(pt IN cpt) ==> c1 * f1 pt + c2 * f2 pt = Cx(&0)) /\
         measure_integrable ((@m. haar_measure (general_linear_group(adele_ring
             k)) (general_linear_topology (adele_ring k) (adele_topology k))
                 m)) (\r. c1 * f1 r + c2 * f2 r) /\
         measure_integrable (restrict_measure (@m. haar_measure
             (general_linear_group(adele_ring k)) (general_linear_topology
                 (adele_ring k) (adele_topology k)) m) (s0:gpsk_ad^2^2->bool))
           (\y. measure_integral (restrict_measure (nuz:gpsk_ad measure_space)
               omega)
                  (\z. adelic_kernel k (\r. c1 * f1 r + c2 * f2 r) (group_id
                      (general_linear_group(adele_ring k))) (ring_matrix_mul
                          (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
                              y))) /\
         measure_integral (restrict_measure (@m. haar_measure
             (general_linear_group(adele_ring k)) (general_linear_topology
                 (adele_ring k) (adele_topology k)) m) (s0:gpsk_ad^2^2->bool))
           (\y. measure_integral (restrict_measure (nuz:gpsk_ad measure_space)
               omega)
                  (\z. adelic_kernel k (\r. c1 * f1 r + c2 * f2 r) (group_id
                      (general_linear_group(adele_ring k))) (ring_matrix_mul
                          (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
                              y))) =
         Cx((measure_value nuz (omega INTER {z | alpha <= idele_norm k z pow 2
             /\ idele_norm k z pow 2 <= beta}))) *
         measure_integral ((@m. haar_measure (general_linear_group(adele_ring
             k)) (general_linear_topology (adele_ring k) (adele_topology k))
                 m)) (\r. c1 * f1 r + c2 * f2 r)`,
  GPSK_INTRO_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `f1:gpsk_ad^2^2->complex`;
      `f2:gpsk_ad^2^2->complex`; `c1:complex`;
                 `c2:complex`] GPSK_CC_LINEAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL
   [`(@m. haar_measure (general_linear_group(adele_ring k))
       (general_linear_topology (adele_ring k) (adele_topology k))
           m):(gpsk_ad^2^2)measure_space`; `f1:gpsk_ad^2^2->complex`;
               `f2:gpsk_ad^2^2->complex`; `c1:complex`;
    `c2:complex`] MEASURE_INTEGRAL_COMPLEX_LINEAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsk_ad^2^2->bool`]
    GPSK_SLAB_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN measure_carrier (restrict_measure (@m. haar_measure
       (general_linear_group(adele_ring k)) (general_linear_topology
           (adele_ring k) (adele_topology k)) m) (s0:gpsk_ad^2^2->bool))
        ==> measure_integral (restrict_measure (nuz:gpsk_ad measure_space)
            omega)
              (\z. adelic_kernel k (\r. c1 * (f1:gpsk_ad^2^2->complex) r + c2 *
                  (f2:gpsk_ad^2^2->complex) r) (group_id
                      (general_linear_group(adele_ring k))) (ring_matrix_mul
                          (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
                              y)) =
            c1 * measure_integral (restrict_measure (nuz:gpsk_ad measure_space)
                omega) (\z. adelic_kernel k f1 (group_id
                    (general_linear_group(adele_ring k))) (ring_matrix_mul
                        (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
                            y)) +
            c2 * measure_integral (restrict_measure (nuz:gpsk_ad measure_space)
                omega) (\z. adelic_kernel k f2 (group_id
                    (general_linear_group(adele_ring k))) (ring_matrix_mul
                        (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
                            y))`
  (fun th -> REWRITE_TAC[MATCH_MP MEASURE_INTEGRAL_EQ_ON th]) THENL
   [ASM_SIMP_TAC[RESTRICT_MEASURE] THEN X_GEN_TAC `y:gpsk_ad^2^2` THEN
    DISCH_TAC THEN MATCH_MP_TAC GPSK_KERNEL1_LINEAR THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`; `s0:gpsk_ad^2^2->bool`]
        THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(restrict_measure (@m. haar_measure (general_linear_group(adele_ring k))
       (general_linear_topology (adele_ring k) (adele_topology k)) m)
           (s0:gpsk_ad^2^2->bool)):(gpsk_ad^2^2)measure_space`;
    `\y:gpsk_ad^2^2. measure_integral (restrict_measure (nuz:gpsk_ad
        measure_space) omega) (\z. adelic_kernel k (f1:gpsk_ad^2^2->complex)
            (group_id (general_linear_group(adele_ring k))) (ring_matrix_mul
                (adele_ring k) (ring_matrix_scalar (adele_ring k) z) y))`;
    `\y:gpsk_ad^2^2. measure_integral (restrict_measure (nuz:gpsk_ad
        measure_space) omega) (\z. adelic_kernel k (f2:gpsk_ad^2^2->complex)
            (group_id (general_linear_group(adele_ring k))) (ring_matrix_mul
                (adele_ring k) (ring_matrix_scalar (adele_ring k) z) y))`;
    `c1:complex`; `c2:complex`] MEASURE_INTEGRAL_COMPLEX_LINEAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_ACCEPT_TAC(COMPLEX_RING
   `(c1:complex) * (v * j1) + c2 * (v * j2) = v * (c1 * j1 + c2 * j2)`));;


(* ------------------------------------------------------------------------- *)
(* The base case of the package (a nonnegative function) and the splitting   *)
(* of a complex function into the positive parts of its real and imaginary   *)
(* parts.                                                                    *)
(* ------------------------------------------------------------------------- *)

let GPSK_VOLUME_BASE = prove
 (`!(k:A ring) alpha beta s0 nuz omega (rho:gpsk_ad^2^2->real) cpt.
     number_field k /\ (is_slab_fundamental_domain k alpha beta s0 /\
         haar_measure (unit_group(adele_ring k)) (idele_topology k) nuz /\
             fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                 nuz omega) /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) (\r. Cx(rho r)) /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k)) cpt
         /\ (!pt. ~(pt IN cpt) ==> rho pt = &0) /\
     (!pt. &0 <= rho pt)
     ==> continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) (\r. Cx(rho r)) /\
         (?cpt. compact_in (general_linear_topology (adele_ring k)
             (adele_topology k)) cpt /\ !pt. ~(pt IN cpt) ==> Cx(rho pt) =
                 Cx(&0)) /\
         measure_integrable ((@m. haar_measure (general_linear_group(adele_ring
             k)) (general_linear_topology (adele_ring k) (adele_topology k))
                 m)) (\r. Cx(rho r)) /\
         measure_integrable (restrict_measure (@m. haar_measure
             (general_linear_group(adele_ring k)) (general_linear_topology
                 (adele_ring k) (adele_topology k)) m) (s0:gpsk_ad^2^2->bool))
           (\y. measure_integral (restrict_measure (nuz:gpsk_ad measure_space)
               omega) (\z. adelic_kernel k (\r. Cx(rho r)) (group_id
                   (general_linear_group(adele_ring k))) (ring_matrix_mul
                       (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
                           y))) /\
         measure_integral (restrict_measure (@m. haar_measure
             (general_linear_group(adele_ring k)) (general_linear_topology
                 (adele_ring k) (adele_topology k)) m) (s0:gpsk_ad^2^2->bool))
           (\y. measure_integral (restrict_measure (nuz:gpsk_ad measure_space)
               omega) (\z. adelic_kernel k (\r. Cx(rho r)) (group_id
                   (general_linear_group(adele_ring k))) (ring_matrix_mul
                       (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
                           y))) =
         Cx((measure_value nuz (omega INTER {z | alpha <= idele_norm k z pow 2
             /\ idele_norm k z pow 2 <= beta}))) * measure_integral ((@m.
                 haar_measure (general_linear_group(adele_ring k))
                     (general_linear_topology (adele_ring k) (adele_topology
                         k)) m)) (\r. Cx(rho r))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `cpt:gpsk_ad^2^2->bool` THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GPSK_INTEGRABLE_CX] THEN MATCH_MP_TAC GPSK_RHO_INTEGRABLE THEN
    EXISTS_TAC `cpt:gpsk_ad^2^2->bool` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC GPSK_VOLUME_POS THEN EXISTS_TAC `cpt:gpsk_ad^2^2->bool` THEN
    ASM_REWRITE_TAC[]]);;

let GPSK_POSPART = prove
 (`!(top:Z topology) (q:Z->real) c.
     continuous_map (top,euclideanreal) q /\
     (!pt. ~(pt IN c) ==> q pt = &0)
     ==> continuous_map (top,euclidean) (\r. Cx(max (q r) (&0))) /\
         (!pt. ~(pt IN c) ==> max (q pt) (&0) = &0) /\
         (!pt. &0 <= max (q pt) (&0)) /\
         continuous_map (top,euclidean) (\r. Cx(max (--(q r)) (&0))) /\
         (!pt. ~(pt IN c) ==> max (--(q pt)) (&0) = &0) /\
         (!pt. &0 <= max (--(q pt)) (&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_CX THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_MAX THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_REAL_CONST];
    X_GEN_TAC `pt:Z` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    REAL_ARITH_TAC;
    GEN_TAC THEN REAL_ARITH_TAC;
    MATCH_MP_TAC CONTINUOUS_MAP_CX THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_MAX THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_REAL_CONST; CONTINUOUS_MAP_REAL_NEG];
    X_GEN_TAC `pt:Z` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    REAL_ARITH_TAC;
    GEN_TAC THEN REAL_ARITH_TAC]);;

let GPSK_COMPLEX_SPLIT = prove
 (`!w. Cx(&1) * (Cx(&1) * Cx(max (Re w) (&0)) +
                 --Cx(&1) * Cx(max (--Re w) (&0))) +
       ii * (Cx(&1) * Cx(max (Im w) (&0)) +
             --Cx(&1) * Cx(max (--Im w) (&0))) = w`,
  GEN_TAC THEN REWRITE_TAC[GSYM CX_NEG; GSYM CX_MUL; GSYM CX_ADD] THEN
  REWRITE_TAC[REAL_ARITH
   `&1 * (&1 * max x (&0) + -- &1 * max (--x) (&0)) = x /\
    &1 * max y (&0) + -- &1 * max (--y) (&0) = y`] THEN
  REWRITE_TAC[GSYM COMPLEX_EXPAND]);;


(* ------------------------------------------------------------------------- *)
(* Statement (7), the volume identity: the test function is continuous of    *)
(* compact support (for a function that is measurable and bounded only the   *)
(* first conjunct is false).                                                 *)
(* ------------------------------------------------------------------------- *)

let GPS_VOLUME_UNFOLD_EXPLICIT = prove
 (`!(k:A ring) alpha beta s0 nuz omega (hh:gpsk_ad^2^2->complex).
     number_field k /\ (is_slab_fundamental_domain k alpha beta s0 /\
         haar_measure (unit_group(adele_ring k)) (idele_topology k) nuz /\
             fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                 nuz omega) /\ continuous_map (general_linear_topology
                     (adele_ring k) (adele_topology k),euclidean) hh /\ (?cpt.
                         compact_in (general_linear_topology (adele_ring k)
                             (adele_topology k)) cpt /\ !pt. ~(pt IN cpt) ==>
                                 hh pt = Cx(&0))
     ==> (!y. y IN group_carrier(general_linear_group(adele_ring k)) ==>
         measure_integrable (restrict_measure (nuz:gpsk_ad measure_space)
             omega) (\z. adelic_kernel k hh (group_id
                 (general_linear_group(adele_ring k))) (ring_matrix_mul
                     (adele_ring k) (ring_matrix_scalar (adele_ring k) z) y)))
                         /\
         measure_integrable (restrict_measure (@m. haar_measure
             (general_linear_group(adele_ring k)) (general_linear_topology
                 (adele_ring k) (adele_topology k)) m) (s0:gpsk_ad^2^2->bool))
           (\y. measure_integral (restrict_measure (nuz:gpsk_ad measure_space)
               omega) (\z. adelic_kernel k hh (group_id
                   (general_linear_group(adele_ring k))) (ring_matrix_mul
                       (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
                           y))) /\
         measure_integral (restrict_measure (@m. haar_measure
             (general_linear_group(adele_ring k)) (general_linear_topology
                 (adele_ring k) (adele_topology k)) m) (s0:gpsk_ad^2^2->bool))
           (\y. measure_integral (restrict_measure (nuz:gpsk_ad measure_space)
               omega) (\z. adelic_kernel k hh (group_id
                   (general_linear_group(adele_ring k))) (ring_matrix_mul
                       (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
                           y))) =
         Cx((measure_value nuz (omega INTER {z | alpha <= idele_norm k z pow 2
             /\ idele_norm k z pow 2 <= beta}))) * measure_integral ((@m.
                 haar_measure (general_linear_group(adele_ring k))
                     (general_linear_topology (adele_ring k) (adele_topology
                         k)) m)) hh`,
  let lin =
    MATCH_MP_TAC GPSK_VOLUME_LINEAR THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN CONJ_TAC in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `cpt:gpsk_ad^2^2->bool` STRIP_ASSUME_TAC)))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `y:gpsk_ad^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC GPSK_KERNEL1_INTEGRABLE THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`; `s0:gpsk_ad^2^2->bool`]
        THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `cpt:gpsk_ad^2^2->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`general_linear_topology (adele_ring k) (adele_topology
      k):(gpsk_ad^2^2)topology`; `hh:gpsk_ad^2^2->complex`]
    CONTINUOUS_MAP_RE_IM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_topology (adele_ring k) (adele_topology
       k):(gpsk_ad^2^2)topology`; `\r:gpsk_ad^2^2. Re((hh:gpsk_ad^2^2->complex)
           r)`; `cpt:gpsk_ad^2^2->bool`]
   GPSK_POSPART) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RE_CX]; ALL_TAC] THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_topology (adele_ring k) (adele_topology
       k):(gpsk_ad^2^2)topology`; `\r:gpsk_ad^2^2. Im((hh:gpsk_ad^2^2->complex)
           r)`; `cpt:gpsk_ad^2^2->bool`]
   GPSK_POSPART) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[IM_CX]; ALL_TAC] THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `continuous_map (general_linear_topology (adele_ring k) (adele_topology
       k),euclidean) (\r:gpsk_ad^2^2. (Cx(&1) * (Cx(&1) * Cx(max (Re(hh r))
           (&0)) + --Cx(&1) * Cx(max (--Re(hh r)) (&0))) + ii * (Cx(&1) *
               Cx(max (Im(hh r)) (&0)) + --Cx(&1) * Cx(max (--Im(hh r))
                   (&0))))) /\
    (?cpt. compact_in (general_linear_topology (adele_ring k) (adele_topology
        k)) cpt /\ !pt:gpsk_ad^2^2. ~(pt IN cpt) ==> (Cx(&1) * (Cx(&1) * Cx(max
            (Re(hh pt)) (&0)) + --Cx(&1) * Cx(max (--Re(hh pt)) (&0))) + ii *
                (Cx(&1) * Cx(max (Im(hh pt)) (&0)) + --Cx(&1) * Cx(max (--Im(hh
                    pt)) (&0)))) = Cx(&0)) /\
    measure_integrable ((@m. haar_measure (general_linear_group(adele_ring k))
        (general_linear_topology (adele_ring k) (adele_topology k)) m))
            (\r:gpsk_ad^2^2. (Cx(&1) * (Cx(&1) * Cx(max (Re(hh r)) (&0)) +
                --Cx(&1) * Cx(max (--Re(hh r)) (&0))) + ii * (Cx(&1) * Cx(max
                    (Im(hh r)) (&0)) + --Cx(&1) * Cx(max (--Im(hh r)) (&0)))))
                        /\
    measure_integrable (restrict_measure (@m. haar_measure
        (general_linear_group(adele_ring k)) (general_linear_topology
            (adele_ring k) (adele_topology k)) m) (s0:gpsk_ad^2^2->bool))
      (\y. measure_integral (restrict_measure (nuz:gpsk_ad measure_space)
          omega) (\z. adelic_kernel k (\r:gpsk_ad^2^2. (Cx(&1) * (Cx(&1) *
              Cx(max (Re(hh r)) (&0)) + --Cx(&1) * Cx(max (--Re(hh r)) (&0))) +
                  ii * (Cx(&1) * Cx(max (Im(hh r)) (&0)) + --Cx(&1) * Cx(max
                      (--Im(hh r)) (&0))))) (group_id
                          (general_linear_group(adele_ring k)))
                              (ring_matrix_mul (adele_ring k)
                                  (ring_matrix_scalar (adele_ring k) z) y))) /\
    measure_integral (restrict_measure (@m. haar_measure
        (general_linear_group(adele_ring k)) (general_linear_topology
            (adele_ring k) (adele_topology k)) m) (s0:gpsk_ad^2^2->bool))
      (\y. measure_integral (restrict_measure (nuz:gpsk_ad measure_space)
          omega) (\z. adelic_kernel k (\r:gpsk_ad^2^2. (Cx(&1) * (Cx(&1) *
              Cx(max (Re(hh r)) (&0)) + --Cx(&1) * Cx(max (--Re(hh r)) (&0))) +
                  ii * (Cx(&1) * Cx(max (Im(hh r)) (&0)) + --Cx(&1) * Cx(max
                      (--Im(hh r)) (&0))))) (group_id
                          (general_linear_group(adele_ring k)))
                              (ring_matrix_mul (adele_ring k)
                                  (ring_matrix_scalar (adele_ring k) z) y))) =
    Cx((measure_value nuz (omega INTER {z | alpha <= idele_norm k z pow 2 /\
        idele_norm k z pow 2 <= beta}))) * measure_integral ((@m. haar_measure
            (general_linear_group(adele_ring k)) (general_linear_topology
                (adele_ring k) (adele_topology k)) m)) (\r:gpsk_ad^2^2. (Cx(&1)
                    * (Cx(&1) * Cx(max (Re(hh r)) (&0)) + --Cx(&1) * Cx(max
                        (--Re(hh r)) (&0))) + ii * (Cx(&1) * Cx(max (Im(hh r))
                            (&0)) + --Cx(&1) * Cx(max (--Im(hh r)) (&0)))))`
  MP_TAC THENL
   [lin THEN lin THEN MATCH_MP_TAC GPSK_VOLUME_BASE THEN
    EXISTS_TAC `cpt:gpsk_ad^2^2->bool` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GPSK_COMPLEX_SPLIT; ETA_AX] THEN SIMP_TAC[]]);;


(* ------------------------------------------------------------------------- *)
(* Towards statement (8) (the kernel as a convolution operator): left        *)
(* translation invariance of the complex Haar integral, and the shifted test *)
(* function y |-> f(x^-1 y) * v y (cut off outside the group).               *)
(* ------------------------------------------------------------------------- *)

let GPSK_HAAR_TRANSLATE = prove
 (`!(k:A ring) a (h:gpsk_ad^2^2->complex).
     number_field k /\ a IN group_carrier(general_linear_group(adele_ring k))
     ==> (measure_integrable ((@m. haar_measure
         (general_linear_group(adele_ring k)) (general_linear_topology
             (adele_ring k) (adele_topology k)) m)) (\x. h(group_mul
                 (general_linear_group(adele_ring k)) a x)) <=>
          measure_integrable ((@m. haar_measure
              (general_linear_group(adele_ring k)) (general_linear_topology
                  (adele_ring k) (adele_topology k)) m)) h) /\
         measure_integral ((@m. haar_measure (general_linear_group(adele_ring
             k)) (general_linear_topology (adele_ring k) (adele_topology k))
                 m)) (\x. h(group_mul (general_linear_group(adele_ring k)) a
                     x)) =
         measure_integral ((@m. haar_measure (general_linear_group(adele_ring
             k)) (general_linear_topology (adele_ring k) (adele_topology k))
                 m)) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC LEFT_INVARIANT_MEASURE_INTEGRAL_TRANSLATE THEN
  ASM_SIMP_TAC[GPSK_HAAR_FACTS]);;

let GPSK_SHIFT_CC = prove
 (`!(k:A ring) (f:gpsk_ad^2^2->complex) (v:gpsk_ad^2^2->complex) x.
     number_field k /\ continuous_map (general_linear_topology (adele_ring k)
         (adele_topology k),euclidean) f /\ (?cpt. compact_in
             (general_linear_topology (adele_ring k) (adele_topology k)) cpt /\
                 !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) v /\ x IN group_carrier(general_linear_group(adele_ring
             k))
     ==> continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) (\r. if r IN
             group_carrier(general_linear_group(adele_ring k)) then
                 f(ring_matrix_mul (adele_ring k) (group_inv
                     (general_linear_group(adele_ring k)) x) r) * v r else
                         Cx(&0)) /\
         (?cpt. compact_in (general_linear_topology (adele_ring k)
             (adele_topology k)) cpt /\
                !pt. ~(pt IN cpt)
                     ==> (if pt IN
                         group_carrier(general_linear_group(adele_ring k))
                          then f(ring_matrix_mul (adele_ring k) (group_inv
                              (general_linear_group(adele_ring k)) x) pt) * v
                                  pt
                          else Cx(&0)) = Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `cpt:gpsk_ad^2^2->bool` STRIP_ASSUME_TAC)
                    STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GPSK_TOP_FACTS) THEN
  REWRITE_TAC[GPSK_GL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC `\y:gpsk_ad^2^2. (f:gpsk_ad^2^2->complex)(group_mul
        (general_linear_group(adele_ring k)) (group_inv
            (general_linear_group(adele_ring k)) x) y) *
                (v:gpsk_ad^2^2->complex) y` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
    ASM_REWRITE_TAC[ETA_AX] THEN
    SUBGOAL_THEN
     `(\y:gpsk_ad^2^2. (f:gpsk_ad^2^2->complex)(group_mul
         (general_linear_group(adele_ring k)) (group_inv
             (general_linear_group(adele_ring k)) x) y)) =
      f o (\y. group_mul (general_linear_group(adele_ring k)) (group_inv
          (general_linear_group(adele_ring k)) x) y)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `general_linear_topology (adele_ring k) (adele_topology
        k):(gpsk_ad^2^2)topology` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID; GROUP_INV];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (\c:gpsk_ad^2^2. group_mul (general_linear_group(adele_ring
      k)) x c) cpt` THEN CONJ_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `general_linear_topology (adele_ring k) (adele_topology
        k):(gpsk_ad^2^2)topology` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID];
    ALL_TAC] THEN
  X_GEN_TAC `pt:gpsk_ad^2^2` THEN DISCH_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(group_mul (general_linear_group(adele_ring k)) (group_inv
      (general_linear_group(adele_ring k)) x) pt IN (cpt:gpsk_ad^2^2->bool))`
          ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `group_mul
        (general_linear_group(adele_ring k)) (group_inv
            (general_linear_group(adele_ring k)) x) pt:gpsk_ad^2^2` THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID];
    ASM_SIMP_TAC[COMPLEX_MUL_LZERO]]);;


(* ------------------------------------------------------------------------- *)
(* The kernel of the shifted test function at (1, z y) is the kernel of f    *)
(* at (x, z y) times xc z * v y, for v invariant under GL2(k) with central   *)
(* character xc.                                                             *)
(* ------------------------------------------------------------------------- *)

let GPSK_KERNEL_TWIST = prove
 (`!(k:A ring) xc (f:gpsk_ad^2^2->complex) (v:gpsk_ad^2^2->complex) x y z.
     number_field k /\ (?cpt. compact_in (general_linear_topology (adele_ring
         k) (adele_topology k)) cpt /\ !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
     is_ls_xi_function k {z | ring_unit (adele_ring k) z} xc v /\
     x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN
         group_carrier(general_linear_group(adele_ring k)) /\ ring_unit
             (adele_ring k) z
     ==> adelic_kernel k (\r. if r IN
         group_carrier(general_linear_group(adele_ring k)) then
             f(ring_matrix_mul (adele_ring k) (group_inv
                 (general_linear_group(adele_ring k)) x) r) * v r else Cx(&0))
                     (group_id (general_linear_group(adele_ring k)))
                         (ring_matrix_mul (adele_ring k) (ring_matrix_scalar
                             (adele_ring k) z) y) =
         (xc z * v y) * adelic_kernel k f x (ring_matrix_mul (adele_ring k)
             (ring_matrix_scalar (adele_ring k) z) y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `cpt:gpsk_ad^2^2->bool` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC))
       THEN
  SUBGOAL_THEN `ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring
      k) z) (y:gpsk_ad^2^2) IN group_carrier(general_linear_group(adele_ring
          k))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GPSK_ZY_IN]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [is_ls_xi_function]) THEN
  SUBGOAL_THEN `(v:gpsk_ad^2^2->complex)(ring_matrix_mul (adele_ring k)
      (ring_matrix_scalar (adele_ring k) z) y) = xc z * v y` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[adelic_kernel] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `group_carrier(general_linear_group k):A^2^2->bool`;
       `f:gpsk_ad^2^2->complex`; `(\r. if r IN
           group_carrier(general_linear_group(adele_ring k)) then
               f(ring_matrix_mul (adele_ring k) (group_inv
                   (general_linear_group(adele_ring k)) x) r) * v r else
                       Cx(&0)):gpsk_ad^2^2->complex`; `x:gpsk_ad^2^2`;
    `ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
        y:gpsk_ad^2^2`; `group_id (general_linear_group(adele_ring
            k)):gpsk_ad^2^2`; `ring_matrix_mul (adele_ring k)
                (ring_matrix_scalar (adele_ring k) z) y:gpsk_ad^2^2`;
    `\c:A^2^2. c`; `\c:A^2^2. c`;
    `\w:complex. (xc (z:gpsk_ad) * (v:gpsk_ad^2^2->complex) y) * w`;
    `{c:A^2^2 | c IN group_carrier(general_linear_group k) /\
                ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k)
                    (group_inv (general_linear_group(adele_ring k)) x)
                        (ring_matrix_map (adele_map k) c)) (ring_matrix_mul
                            (adele_ring k) (ring_matrix_scalar (adele_ring k)
                                z) y) IN (cpt:gpsk_ad^2^2->bool)}`]
   GPSK_KERNEL_ON_REINDEX) THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GPSK_SUPPORT_FINITE THEN ASM_REWRITE_TAC[];
    SIMP_TAC[IN_ELIM_THM];
    X_GEN_TAC `c:A^2^2` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k) (group_inv
         (general_linear_group(adele_ring k)) (x:gpsk_ad^2^2)) (ring_matrix_map
             (adele_map k) (c:A^2^2))) (ring_matrix_mul (adele_ring k)
                 (ring_matrix_scalar (adele_ring k) z)
                     (y:gpsk_ad^2^2)):gpsk_ad^2^2`) THEN
    ASM_REWRITE_TAC[NOT_CLAUSES];
    SIMP_TAC[];
    REWRITE_TAC[COMPLEX_MUL_RZERO];
    REWRITE_TAC[COMPLEX_ADD_LDISTRIB];
    X_GEN_TAC `c:A^2^2` THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k) (group_inv
         (general_linear_group(adele_ring k)) (group_id
             (general_linear_group(adele_ring k)))) (ring_matrix_map (adele_map
                 k) (c:A^2^2))) (ring_matrix_mul (adele_ring k)
                     (ring_matrix_scalar (adele_ring k) z) (y:gpsk_ad^2^2)) =
      ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map k) c)
          (ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
              y) /\
      ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map k) c)
          (ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
              y) IN group_carrier(general_linear_group(adele_ring k)) /\
      ring_matrix_mul (adele_ring k) (group_inv
          (general_linear_group(adele_ring k)) (x:gpsk_ad^2^2))
              (ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map k) c)
                  (ring_matrix_mul (adele_ring k) (ring_matrix_scalar
                      (adele_ring k) z) y)) =
      ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k) (group_inv
          (general_linear_group(adele_ring k)) x) (ring_matrix_map (adele_map
              k) c)) (ring_matrix_mul (adele_ring k) (ring_matrix_scalar
                  (adele_ring k) z) y)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GPSK_GL] THEN
      ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID; GROUP_MUL; GROUP_INV;
                   GPSK_GLOBAL_POINT; GPSK_SC_IN; GROUP_MUL_ASSOC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(v:gpsk_ad^2^2->complex)(ring_matrix_mul (adele_ring k) (ring_matrix_map
         (adele_map k) c) (ring_matrix_mul (adele_ring k) (ring_matrix_scalar
             (adele_ring k) z) y)) = v(ring_matrix_mul (adele_ring k)
                 (ring_matrix_scalar (adele_ring k) z) y)`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING]);;


(* ------------------------------------------------------------------------- *)
(* Statement (8a): the kernel represents the convolution operator on         *)
(* functions with central character (the volume identity at the shifted      *)
(* test function, and left invariance of the Haar measure).                  *)
(* ------------------------------------------------------------------------- *)

let GPS_KERNEL_CONV_OP_EXPLICIT = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc (f:gpsk_ad^2^2->complex) v x.
     number_field k /\ (is_slab_fundamental_domain k alpha beta s0 /\
         haar_measure (unit_group(adele_ring k)) (idele_topology k) nuz /\
             fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                 nuz omega) /\ hecke_character k xc /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) f /\ (?cpt. compact_in (general_linear_topology
             (adele_ring k) (adele_topology k)) cpt /\ !pt. ~(pt IN cpt) ==> f
                 pt = Cx(&0)) /\
     is_ls_xi_function k {z | ring_unit (adele_ring k) z} xc v /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) v /\ x IN group_carrier(general_linear_group(adele_ring
             k))
     ==> measure_integrable (restrict_measure (@m. haar_measure
         (general_linear_group(adele_ring k)) (general_linear_topology
             (adele_ring k) (adele_topology k)) m) (s0:gpsk_ad^2^2->bool)) (\y.
                 (measure_integral (restrict_measure nuz omega) (\z. xc z *
                     adelic_kernel k f x (ring_matrix_mul (adele_ring k)
                         (ring_matrix_scalar (adele_ring k) z) y))) * v y) /\
         Cx((measure_value nuz (omega INTER {z | alpha <= idele_norm k z pow 2
             /\ idele_norm k z pow 2 <= beta}))) * conv_op k f v x =
         measure_integral (restrict_measure (@m. haar_measure
             (general_linear_group(adele_ring k)) (general_linear_topology
                 (adele_ring k) (adele_topology k)) m) (s0:gpsk_ad^2^2->bool))
                     (\y. (measure_integral (restrict_measure nuz omega) (\z.
                         xc z * adelic_kernel k f x (ring_matrix_mul
                             (adele_ring k) (ring_matrix_scalar (adele_ring k)
                                 z) y))) * v y)`,
  GPSK_INTRO_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GPSK_HAAR_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsk_ad^2^2->bool`]
    GPSK_SLAB_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:gpsk_ad^2^2->complex`;
      `v:gpsk_ad^2^2->complex`; `x:gpsk_ad^2^2`]
    GPSK_SHIFT_CC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsk_ad^2^2->bool`;
    `nuz:gpsk_ad measure_space`; `omega:gpsk_ad->bool`; `(\r. if r IN
        group_carrier(general_linear_group(adele_ring k)) then
            f(ring_matrix_mul (adele_ring k) (group_inv
                (general_linear_group(adele_ring k)) x) r) * v r else
                    Cx(&0)):gpsk_ad^2^2->complex`]
   GPS_VOLUME_UNFOLD_EXPLICIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!y. y IN measure_carrier (restrict_measure (@m. haar_measure
       (general_linear_group(adele_ring k)) (general_linear_topology
           (adele_ring k) (adele_topology k)) m) (s0:gpsk_ad^2^2->bool))
        ==> measure_integral (restrict_measure (nuz:gpsk_ad measure_space)
            omega) (\z. adelic_kernel k (\r. if r IN
                group_carrier(general_linear_group(adele_ring k)) then
                    f(ring_matrix_mul (adele_ring k) (group_inv
                        (general_linear_group(adele_ring k)) x) r) * v r else
                            Cx(&0)) (group_id (general_linear_group(adele_ring
                                k))) (ring_matrix_mul (adele_ring k)
                                    (ring_matrix_scalar (adele_ring k) z) y)) =
            (measure_integral (restrict_measure nuz omega) (\z. xc z *
                adelic_kernel k f x (ring_matrix_mul (adele_ring k)
                    (ring_matrix_scalar (adele_ring k) z) y))) *
                        (v:gpsk_ad^2^2->complex) y`
  (fun th -> REWRITE_TAC[MATCH_MP MEASURE_INTEGRAL_EQ_ON th]) THENL
   [ASM_SIMP_TAC[RESTRICT_MEASURE] THEN X_GEN_TAC `y:gpsk_ad^2^2` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(y:gpsk_ad^2^2) IN
        group_carrier(general_linear_group(adele_ring k))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [COMPLEX_MUL_SYM] THEN
    REWRITE_TAC[GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
    MATCH_MP_TAC GPSK_INTEGRAL_EQ_ON_OMEGA THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:gpsk_ad` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `xc:gpsk_ad->complex`; `f:gpsk_ad^2^2->complex`;
         `v:gpsk_ad^2^2->complex`; `x:gpsk_ad^2^2`;
      `y:gpsk_ad^2^2`; `z:gpsk_ad`] GPSK_KERNEL_TWIST) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  REWRITE_TAC[conv_op; right_convolution] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `x:gpsk_ad^2^2`; `(\r. if r IN
      group_carrier(general_linear_group(adele_ring k)) then f(ring_matrix_mul
          (adele_ring k) (group_inv (general_linear_group(adele_ring k)) x) r)
              * v r else Cx(&0)):gpsk_ad^2^2->complex`]
    GPSK_HAAR_TRANSLATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `!m (f:Z->complex) f'.
      (!x. x IN measure_carrier m ==> f x = f' x)
      ==> measure_integral m f = measure_integral m f'`) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:gpsk_ad^2^2` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL; GPSK_GL; GROUP_MUL_ASSOC; GROUP_INV;
               GROUP_MUL_LINV; GROUP_MUL_LID] THEN
  CONV_TAC COMPLEX_RING);;


(* ------------------------------------------------------------------------- *)
(* Statement (8b): the convolution f1 * f2 (cut off outside the group) is    *)
(* continuous of compact support.  It is the right convolution of f1 with    *)
(* f2 o inv (left invariance only), and it vanishes off c1 c2.               *)
(* ------------------------------------------------------------------------- *)

let GPSK_CONV_RIGHT = prove
 (`!(k:A ring) (f1:gpsk_ad^2^2->complex) (f2:gpsk_ad^2^2->complex) x.
     number_field k /\ x IN group_carrier(general_linear_group(adele_ring k))
     ==> measure_integral ((@m. haar_measure (general_linear_group(adele_ring
         k)) (general_linear_topology (adele_ring k) (adele_topology k)) m))
             (\y. f1 y * f2(ring_matrix_mul (adele_ring k) (group_inv
                 (general_linear_group(adele_ring k)) y) x)) =
         right_convolution (general_linear_group(adele_ring k)) ((@m.
             haar_measure (general_linear_group(adele_ring k))
                 (general_linear_topology (adele_ring k) (adele_topology k))
                     m)) f1 (\w. f2(group_inv (general_linear_group(adele_ring
                         k)) w)) x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[right_convolution] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GPSK_HAAR_FACTS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x:gpsk_ad^2^2`;
    `\y:gpsk_ad^2^2. (f1:gpsk_ad^2^2->complex) y *
        (f2:gpsk_ad^2^2->complex)(ring_matrix_mul (adele_ring k) (group_inv
            (general_linear_group(adele_ring k)) y) x)`]
   GPSK_HAAR_TRANSLATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `!m (f:Z->complex) f'.
      (!x. x IN measure_carrier m ==> f x = f' x)
      ==> measure_integral m f = measure_integral m f'`) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:gpsk_ad^2^2` THEN DISCH_TAC THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[GPSK_GL] THEN
  MATCH_MP_TAC(GROUP_RULE
   `group_mul (G:B group) (group_inv G (group_mul G x w)) x =
    group_inv G w`) THEN
  ASM_REWRITE_TAC[]);;

let GPSK_CONV_SUPPORT = prove
 (`!(k:A ring) (f1:gpsk_ad^2^2->complex) (f2:gpsk_ad^2^2->complex) c1 c2 pt.
     number_field k /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k)) c1
         /\ (!r. ~(r IN c1) ==> f1 r = Cx(&0)) /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k)) c2
         /\ (!r. ~(r IN c2) ==> f2 r = Cx(&0)) /\
     ~(pt IN group_setmul (general_linear_group(adele_ring k)) c1 c2)
     ==> (if pt IN group_carrier(general_linear_group(adele_ring k))
          then measure_integral ((@m. haar_measure
              (general_linear_group(adele_ring k)) (general_linear_topology
                  (adele_ring k) (adele_topology k)) m))
                 (\y. f1 y * f2(ring_matrix_mul (adele_ring k) (group_inv
                     (general_linear_group(adele_ring k)) y) pt))
          else Cx(&0)) = Cx(&0)`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GPSK_HAAR_FACTS) THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_ZERO_ON]
   `!m (f:Z->complex).
      (!x. x IN measure_carrier m ==> f x = vec 0)
      ==> measure_integral m f = vec 0`) THEN
  ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN X_GEN_TAC `y:gpsk_ad^2^2` THEN DISCH_TAC
      THEN
  ASM_CASES_TAC `(y:gpsk_ad^2^2) IN c1` THENL
   [ALL_TAC; ASM_SIMP_TAC[COMPLEX_MUL_LZERO]] THEN
  SUBGOAL_THEN `~(ring_matrix_mul (adele_ring k) (group_inv
      (general_linear_group(adele_ring k)) y) pt IN (c2:gpsk_ad^2^2->bool))`
   (fun th -> ASM_SIMP_TAC[th; COMPLEX_MUL_RZERO]) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  REWRITE_TAC[CONTRAPOS_THM; IN_GROUP_SETMUL] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`y:gpsk_ad^2^2`; `ring_matrix_mul (adele_ring k)
      (group_inv (general_linear_group(adele_ring k)) y) pt:gpsk_ad^2^2`] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GPSK_GL] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC(GROUP_RULE
   `group_mul (G:B group) y (group_mul G (group_inv G y) w) = w`) THEN
  ASM_REWRITE_TAC[]);;

let GPS_CONVOLUTION_CONTINUOUS_COMPACT_EXPLICIT = prove
 (`!(k:A ring) (f1:gpsk_ad^2^2->complex) (f2:gpsk_ad^2^2->complex).
     number_field k /\ continuous_map (general_linear_topology (adele_ring k)
         (adele_topology k),euclidean) f1 /\ (?cpt. compact_in
             (general_linear_topology (adele_ring k) (adele_topology k)) cpt /\
                 !pt. ~(pt IN cpt) ==> f1 pt = Cx(&0)) /\ continuous_map
                     (general_linear_topology (adele_ring k) (adele_topology
                         k),euclidean) f2 /\ (?cpt. compact_in
                             (general_linear_topology (adele_ring k)
                                 (adele_topology k)) cpt /\ !pt. ~(pt IN cpt)
                                     ==> f2 pt = Cx(&0))
     ==> continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) (\x. if x IN
             group_carrier(general_linear_group(adele_ring k)) then
                 measure_integral (@m. haar_measure
                     (general_linear_group(adele_ring k))
                         (general_linear_topology (adele_ring k)
                             (adele_topology k)) m) (\y. f1 y *
                                 f2(ring_matrix_mul (adele_ring k) (group_inv
                                     (general_linear_group(adele_ring k)) y)
                                        x)) else Cx(&0)) /\
         (?cpt. compact_in (general_linear_topology (adele_ring k)
             (adele_topology k)) cpt /\
                !pt. ~(pt IN cpt) ==> (\x. if x IN
                    group_carrier(general_linear_group(adele_ring k)) then
                        measure_integral (@m. haar_measure
                            (general_linear_group(adele_ring k))
                                (general_linear_topology (adele_ring k)
                                    (adele_topology k)) m) (\y. f1 y *
                                        f2(ring_matrix_mul (adele_ring k)
                                        (group_inv
                                        (general_linear_group(adele_ring k)) y)
                                        x)) else Cx(&0)) pt = Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `c1:gpsk_ad^2^2->bool` STRIP_ASSUME_TAC)
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `c2:gpsk_ad^2^2->bool` STRIP_ASSUME_TAC))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GPSK_TOP_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GPSK_HAAR_FACTS) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `right_convolution (general_linear_group(adele_ring k)) ((@m. haar_measure
         (general_linear_group(adele_ring k)) (general_linear_topology
             (adele_ring k) (adele_topology k)) m)) (f1:gpsk_ad^2^2->complex)
        (\w. (f2:gpsk_ad^2^2->complex)(group_inv
            (general_linear_group(adele_ring k)) w))` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:gpsk_ad^2^2` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC GPSK_CONV_RIGHT THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_RIGHT_CONVOLUTION THEN
    EXISTS_TAC `IMAGE (group_inv (general_linear_group(adele_ring k)))
        (c2:gpsk_ad^2^2->bool)` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\w:gpsk_ad^2^2. (f2:gpsk_ad^2^2->complex)(group_inv
           (general_linear_group(adele_ring k)) w)) =
        f2 o (\w. group_inv (general_linear_group(adele_ring k)) w)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `general_linear_topology (adele_ring k) (adele_topology
          k):(gpsk_ad^2^2)topology` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_ID];
      MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `general_linear_topology (adele_ring k) (adele_topology
          k):(gpsk_ad^2^2)topology` THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2 o
        GEN_REWRITE_RULE I [topological_group]);
      X_GEN_TAC `w:gpsk_ad^2^2` THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      REWRITE_TAC[CONTRAPOS_THM; IN_IMAGE] THEN DISCH_TAC THEN
      EXISTS_TAC `group_inv (general_linear_group(adele_ring k))
          (w:gpsk_ad^2^2)` THEN
      ASM_SIMP_TAC[GROUP_INV_INV]];
    EXISTS_TAC `group_setmul (general_linear_group(adele_ring k))
        (c1:gpsk_ad^2^2->bool) c2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC COMPACT_IN_GROUP_SETMUL THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `pt:gpsk_ad^2^2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC GPSK_CONV_SUPPORT THEN
      MAP_EVERY EXISTS_TAC [`c1:gpsk_ad^2^2->bool`; `c2:gpsk_ad^2^2->bool`]
          THEN
      ASM_REWRITE_TAC[]]]);;


(* ------------------------------------------------------------------------- *)
(* Continuous functions of compact support are integrable for the Haar       *)
(* measure; the integrand of a convolution; and the kernel of a convolution  *)
(* is the integral of f1 against the kernel of f2 (a finite sum over global  *)
(* points and an integral exchanged).                                        *)
(* ------------------------------------------------------------------------- *)

let GPSK_CC_INTEGRABLE = prove
 (`!(k:A ring) (f:gpsk_ad^2^2->complex).
     number_field k /\ continuous_map (general_linear_topology (adele_ring k)
         (adele_topology k),euclidean) f /\ (?cpt. compact_in
             (general_linear_topology (adele_ring k) (adele_topology k)) cpt /\
                 !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) ==> measure_integrable
                     ((@m. haar_measure (general_linear_group(adele_ring k))
                         (general_linear_topology (adele_ring k)
                             (adele_topology k)) m)) f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `cpt:gpsk_ad^2^2->bool` STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GPSK_TOP_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GPSK_HAAR_FACTS) THEN
  MATCH_MP_TAC MEASURE_INTEGRABLE_RADON_COMPACT_SUPPORT THEN
  MAP_EVERY EXISTS_TAC [`general_linear_topology (adele_ring k) (adele_topology
      k):(gpsk_ad^2^2)topology`; `cpt:gpsk_ad^2^2->bool`] THEN
  ASM_SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN]);;

let GPSK_CONV_INTEGRAND = prove
 (`!(k:A ring) (f1:gpsk_ad^2^2->complex) (f2:gpsk_ad^2^2->complex) w.
     number_field k /\ continuous_map (general_linear_topology (adele_ring k)
         (adele_topology k),euclidean) f1 /\ (?cpt. compact_in
             (general_linear_topology (adele_ring k) (adele_topology k)) cpt /\
                 !pt. ~(pt IN cpt) ==> f1 pt = Cx(&0)) /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) f2 /\ w IN group_carrier(general_linear_group(adele_ring
             k))
     ==> measure_integrable ((@m. haar_measure (general_linear_group(adele_ring
         k)) (general_linear_topology (adele_ring k) (adele_topology k)) m))
             (\r. f1 r * f2(group_mul (general_linear_group(adele_ring k))
                 (group_inv (general_linear_group(adele_ring k)) r) w))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `c1:gpsk_ad^2^2->bool` STRIP_ASSUME_TAC)
                    STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GPSK_TOP_FACTS) THEN
  MATCH_MP_TAC GPSK_CC_INTEGRABLE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
    SUBGOAL_THEN
     `(\r:gpsk_ad^2^2. (f2:gpsk_ad^2^2->complex)(group_mul
         (general_linear_group(adele_ring k)) (group_inv
             (general_linear_group(adele_ring k)) r) w)) =
      f2 o (\r. group_mul (general_linear_group(adele_ring k)) (group_inv
          (general_linear_group(adele_ring k)) r) w)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `general_linear_topology (adele_ring k) (adele_topology
        k):(gpsk_ad^2^2)topology` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_ID];
    EXISTS_TAC `c1:gpsk_ad^2^2->bool` THEN ASM_SIMP_TAC[COMPLEX_MUL_LZERO]]);;

let GPSK_KERNEL_CONV = prove
 (`!(k:A ring) (f1:gpsk_ad^2^2->complex) (f2:gpsk_ad^2^2->complex) x y.
     number_field k /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) f1 /\ (?cpt. compact_in (general_linear_topology
             (adele_ring k) (adele_topology k)) cpt /\ !pt. ~(pt IN cpt) ==> f1
                 pt = Cx(&0)) /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) f2 /\ (?cpt. compact_in (general_linear_topology
             (adele_ring k) (adele_topology k)) cpt /\ !pt. ~(pt IN cpt) ==> f2
                 pt = Cx(&0)) /\
     x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN
         group_carrier(general_linear_group(adele_ring k))
     ==> measure_integral ((@m. haar_measure (general_linear_group(adele_ring
         k)) (general_linear_topology (adele_ring k) (adele_topology k)) m))
           (\r. f1 r * adelic_kernel k f2 (group_mul
               (general_linear_group(adele_ring k)) x r) y) =
         adelic_kernel k (\x. if x IN
             group_carrier(general_linear_group(adele_ring k)) then
                 measure_integral (@m. haar_measure
                     (general_linear_group(adele_ring k))
                         (general_linear_topology (adele_ring k)
                             (adele_topology k)) m) (\y. f1 y *
                                 f2(ring_matrix_mul (adele_ring k) (group_inv
                                     (general_linear_group(adele_ring k)) y)
                                        x)) else Cx(&0)) x y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `c1:gpsk_ad^2^2->bool` STRIP_ASSUME_TAC)
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `c2:gpsk_ad^2^2->bool` STRIP_ASSUME_TAC)
       STRIP_ASSUME_TAC))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GPSK_TOP_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GPSK_HAAR_FACTS) THEN
  REWRITE_TAC[adelic_kernel; GPSK_GL] THEN
  ABBREV_TAC
   `uq = {c:A^2^2 | c IN group_carrier(general_linear_group k) /\
                    group_mul (general_linear_group(adele_ring k)) (group_mul
                        (general_linear_group(adele_ring k)) (group_inv
                            (general_linear_group(adele_ring k)) x)
                                (ring_matrix_map (adele_map k) c)) y IN
                    group_setmul (general_linear_group(adele_ring k))
                        (c1:gpsk_ad^2^2->bool) c2}` THEN
  SUBGOAL_THEN
   `FINITE (uq:A^2^2->bool) /\ (!c. c IN uq ==> c IN
       group_carrier(general_linear_group k))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "uq" THEN SIMP_TAC[IN_ELIM_THM] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `group_setmul (general_linear_group(adele_ring k))
         (c1:gpsk_ad^2^2->bool) c2`; `x:gpsk_ad^2^2`;
      `y:gpsk_ad^2^2`] GPSK_SUPPORT_FINITE) THEN
    REWRITE_TAC[GPSK_GL] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC COMPACT_IN_GROUP_SETMUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!(r:gpsk_ad^2^2) (c:A^2^2). r IN
       group_carrier(general_linear_group(adele_ring k)) /\ c IN
           group_carrier(general_linear_group k)
           ==> group_mul (general_linear_group(adele_ring k)) (group_mul
               (general_linear_group(adele_ring k)) (group_inv
                   (general_linear_group(adele_ring k)) (group_mul
                       (general_linear_group(adele_ring k)) x r))
                           (ring_matrix_map (adele_map k) c)) y = group_mul
                               (general_linear_group(adele_ring k)) (group_inv
                                   (general_linear_group(adele_ring k)) r)
                                       (group_mul
                                        (general_linear_group(adele_ring k))
                                        (group_mul
                                        (general_linear_group(adele_ring k))
                                        (group_inv
                                        (general_linear_group(adele_ring k)) x)
                                        (ring_matrix_map (adele_map k) c)) y))
                                        /\
    (!c:A^2^2. c IN group_carrier(general_linear_group k) ==> group_mul
        (general_linear_group(adele_ring k)) (group_mul
            (general_linear_group(adele_ring k)) (group_inv
                (general_linear_group(adele_ring k)) x) (ring_matrix_map
                    (adele_map k) c)) y IN
                        group_carrier(general_linear_group(adele_ring k)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC(GROUP_RULE
       `group_mul (G:B group)
          (group_mul G (group_inv G (group_mul G x r)) q) y =
        group_mul G (group_inv G r)
          (group_mul G (group_mul G (group_inv G x) q) y)`) THEN
      ASM_SIMP_TAC[GPSK_GLOBAL_POINT];
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GPSK_GLOBAL_POINT]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!pt. ~(pt IN group_setmul (general_linear_group(adele_ring k))
       (c1:gpsk_ad^2^2->bool) c2)
         ==> (if pt IN group_carrier(general_linear_group(adele_ring k)) then
             measure_integral (@m. haar_measure
                 (general_linear_group(adele_ring k)) (general_linear_topology
                     (adele_ring k) (adele_topology k)) m) (\w. f1 w *
                         f2(group_mul (general_linear_group(adele_ring k))
                             (group_inv (general_linear_group(adele_ring k)) w)
                                 pt)) else Cx(&0)) = Cx(&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `pt:gpsk_ad^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `f1:gpsk_ad^2^2->complex`; `f2:gpsk_ad^2^2->complex`;
         `c1:gpsk_ad^2^2->bool`; `c2:gpsk_ad^2^2->bool`;
      `pt:gpsk_ad^2^2`] GPSK_CONV_SUPPORT) THEN
    ASM_REWRITE_TAC[GPSK_GL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `adelic_kernel_on k (group_carrier(general_linear_group k)) (\q. if q IN
       group_carrier(general_linear_group(adele_ring k)) then measure_integral
           (@m. haar_measure (general_linear_group(adele_ring k))
               (general_linear_topology (adele_ring k) (adele_topology k)) m)
                   (\w. f1 w * f2(group_mul (general_linear_group(adele_ring
                       k)) (group_inv (general_linear_group(adele_ring k)) w)
                           q)) else Cx(&0)) x y =
    vsum uq (\c:A^2^2. (\q. if q IN
        group_carrier(general_linear_group(adele_ring k)) then measure_integral
            (@m. haar_measure (general_linear_group(adele_ring k))
                (general_linear_topology (adele_ring k) (adele_topology k)) m)
                    (\w. f1 w * f2(group_mul (general_linear_group(adele_ring
                        k)) (group_inv (general_linear_group(adele_ring k)) w)
                            q)) else Cx(&0)) (group_mul
                                (general_linear_group(adele_ring k)) (group_mul
                                    (general_linear_group(adele_ring k))
                                        (group_inv
                                        (general_linear_group(adele_ring k)) x)
                                        (ring_matrix_map (adele_map k) c)) y))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `group_carrier(general_linear_group k):A^2^2->bool`; `(\q. if
         q IN group_carrier(general_linear_group(adele_ring k)) then
             measure_integral (@m. haar_measure
                 (general_linear_group(adele_ring k)) (general_linear_topology
                     (adele_ring k) (adele_topology k)) m) (\w. f1 w *
                         f2(group_mul (general_linear_group(adele_ring k))
                             (group_inv (general_linear_group(adele_ring k)) w)
                                 q)) else Cx(&0)):gpsk_ad^2^2->complex`;
                                     `x:gpsk_ad^2^2`; `y:gpsk_ad^2^2`;
      `uq:A^2^2->bool`] GPSK_KERNEL_ON_VSUM) THEN
    PURE_REWRITE_TAC[GPSK_GL] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      ASM_SIMP_TAC[];
      X_GEN_TAC `c:A^2^2` THEN REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT2)) THEN
      EXPAND_TAC "uq" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM] THEN
      REWRITE_TAC[NOT_CLAUSES] THEN FIRST_ASSUM MATCH_ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. r IN measure_carrier ((@m. haar_measure
       (general_linear_group(adele_ring k)) (general_linear_topology
           (adele_ring k) (adele_topology k)) m):(gpsk_ad^2^2)measure_space)
        ==> f1 r * adelic_kernel_on k (group_carrier(general_linear_group k))
            f2 (group_mul (general_linear_group(adele_ring k)) x r) y =
            vsum uq (\c:A^2^2. f1 r * f2(group_mul
                (general_linear_group(adele_ring k)) (group_mul
                    (general_linear_group(adele_ring k)) (group_inv
                        (general_linear_group(adele_ring k)) (group_mul
                            (general_linear_group(adele_ring k)) x r))
                                (ring_matrix_map (adele_map k) c)) y))`
  (fun th -> REWRITE_TAC[MATCH_MP MEASURE_INTEGRAL_EQ_ON th]) THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `r:gpsk_ad^2^2` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(r:gpsk_ad^2^2) IN c1` THENL
     [ALL_TAC;
      ASM_SIMP_TAC[COMPLEX_MUL_LZERO] THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `group_carrier(general_linear_group k):A^2^2->bool`;
         `f2:gpsk_ad^2^2->complex`; `group_mul (general_linear_group(adele_ring
             k)) x r:gpsk_ad^2^2`;
      `y:gpsk_ad^2^2`; `uq:A^2^2->bool`] GPSK_KERNEL_ON_VSUM) THEN
    PURE_REWRITE_TAC[GPSK_GL] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        ASM_SIMP_TAC[];
        X_GEN_TAC `c:A^2^2` THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT2)) THEN
        EXPAND_TAC "uq" THEN REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_REWRITE_TAC[IN_GROUP_SETMUL] THEN DISCH_TAC THEN
        MAP_EVERY EXISTS_TAC
         [`r:gpsk_ad^2^2`; `group_mul (general_linear_group(adele_ring k))
             (group_mul (general_linear_group(adele_ring k)) (group_inv
                 (general_linear_group(adele_ring k)) (group_mul
                     (general_linear_group(adele_ring k)) x r))
                         (ring_matrix_map (adele_map k) c)) y:gpsk_ad^2^2`]
                             THEN
        ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
          GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM] THEN
          REWRITE_TAC[NOT_CLAUSES] THEN FIRST_ASSUM MATCH_ACCEPT_TAC;
          ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
          MATCH_MP_TAC(GROUP_RULE
           `group_mul (G:B group) r (group_mul G (group_inv G r) w) =
            w`) THEN
          ASM_SIMP_TAC[]]];
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[VSUM_COMPLEX_LMUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:A^2^2. c IN uq
        ==> (measure_integrable ((@m. haar_measure
            (general_linear_group(adele_ring k)) (general_linear_topology
                (adele_ring k) (adele_topology k)) m))
               (\r:gpsk_ad^2^2. (f1:gpsk_ad^2^2->complex) r *
                         (f2:gpsk_ad^2^2->complex)(group_mul
                             (general_linear_group(adele_ring k)) (group_mul
                                 (general_linear_group(adele_ring k))
                                     (group_inv
                                        (general_linear_group(adele_ring k))
                                        (group_mul
                                        (general_linear_group(adele_ring k)) x
                                        r)) (ring_matrix_map (adele_map k) c))
                                        y)) <=>
             measure_integrable ((@m. haar_measure
                 (general_linear_group(adele_ring k)) (general_linear_topology
                     (adele_ring k) (adele_topology k)) m))
               (\r. f1 r * f2(group_mul (general_linear_group(adele_ring k))
                   (group_inv (general_linear_group(adele_ring k)) r)
                       (group_mul (general_linear_group(adele_ring k))
                           (group_mul (general_linear_group(adele_ring k))
                               (group_inv (general_linear_group(adele_ring k))
                                   x) (ring_matrix_map (adele_map k) c)) y))))
                                       /\
            measure_integral ((@m. haar_measure
                (general_linear_group(adele_ring k)) (general_linear_topology
                    (adele_ring k) (adele_topology k)) m))
               (\r. f1 r * f2(group_mul (general_linear_group(adele_ring k))
                   (group_mul (general_linear_group(adele_ring k)) (group_inv
                       (general_linear_group(adele_ring k)) (group_mul
                           (general_linear_group(adele_ring k)) x r))
                               (ring_matrix_map (adele_map k) c)) y)) =
            measure_integral ((@m. haar_measure
                (general_linear_group(adele_ring k)) (general_linear_topology
                    (adele_ring k) (adele_topology k)) m))
               (\r. f1 r * f2(group_mul (general_linear_group(adele_ring k))
                   (group_inv (general_linear_group(adele_ring k)) r)
                       (group_mul (general_linear_group(adele_ring k))
                           (group_mul (general_linear_group(adele_ring k))
                               (group_inv (general_linear_group(adele_ring k))
                                   x) (ring_matrix_map (adele_map k) c)) y)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:A^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `r:gpsk_ad^2^2` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(@m. haar_measure (general_linear_group(adele_ring k))
       (general_linear_topology (adele_ring k) (adele_topology k))
           m):(gpsk_ad^2^2)measure_space`;
    `\(c:A^2^2) (r:gpsk_ad^2^2). (f1:gpsk_ad^2^2->complex) r *
        (f2:gpsk_ad^2^2->complex)(group_mul (general_linear_group(adele_ring
            k)) (group_mul (general_linear_group(adele_ring k)) (group_inv
                (general_linear_group(adele_ring k)) (group_mul
                    (general_linear_group(adele_ring k)) x r)) (ring_matrix_map
                        (adele_map k) c)) y)`;
    `uq:A^2^2->bool`] MEASURE_INTEGRAL_VSUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:A^2^2` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC GPSK_CONV_INTEGRAND THEN
    ASM_SIMP_TAC[] THEN EXISTS_TAC `c1:gpsk_ad^2^2->bool` THEN
        ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `c:A^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN ASM_SIMP_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* The integrand of the composition (in the group variable and the idele):   *)
(* continuity along continuous maps into GL2(A_k) and into the ideles.       *)
(* ------------------------------------------------------------------------- *)

let GPSK_COMPOSE_INTEGRAND_CONTINUOUS = prove
 (`!(k:A ring) xc (f1:gpsk_ad^2^2->complex) (f2:gpsk_ad^2^2->complex) x y
     (top0:Z topology) a c.
     number_field k /\ hecke_character k xc /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) f1 /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) f2 /\ (?cpt. compact_in (general_linear_topology
             (adele_ring k) (adele_topology k)) cpt /\ !pt. ~(pt IN cpt) ==> f2
                 pt = Cx(&0)) /\
     x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN
         group_carrier(general_linear_group(adele_ring k)) /\
     continuous_map (top0,general_linear_topology (adele_ring k)
         (adele_topology k)) a /\
     continuous_map (top0,idele_topology k) c
     ==> continuous_map (top0,euclidean)
           (\t. f1(a t) *
                (xc(c t) *
                 adelic_kernel k f2 (group_mul (general_linear_group(adele_ring
                     k)) x (a t)) (ring_matrix_mul (adele_ring k)
                         (ring_matrix_scalar (adele_ring k) (c t)) y)))`,
  GPSK_INTRO_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GPSK_TOP_FACTS) THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
   [SUBGOAL_THEN `(\t:Z. (f1:gpsk_ad^2^2->complex)(a t)) = f1 o a` SUBST1_TAC
       THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `general_linear_topology (adele_ring k) (adele_topology
        k):(gpsk_ad^2^2)topology` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
   [SUBGOAL_THEN `(\t:Z. (xc:gpsk_ad->complex)(c t)) = xc o c`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `idele_topology (k:A ring)` THEN
    ASM_SIMP_TAC[GPSK_HECKE_CONT];
    ALL_TAC] THEN
  REWRITE_TAC[adelic_kernel] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `group_carrier(general_linear_group k):A^2^2->bool`;
       `f2:gpsk_ad^2^2->complex`; `top0:Z topology`;
    `\t:Z. group_mul (general_linear_group(adele_ring k)) x ((a:Z->gpsk_ad^2^2)
        t)`; `\t:Z. (y:gpsk_ad^2^2)`; `c:Z->gpsk_ad`]
   GPSK_KERNEL_ZY_CONTINUOUS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; ETA_AX]);;


(* ------------------------------------------------------------------------- *)
(* Fubini on GL2(A_k) x omega for the integrand of the composition.          *)
(* ------------------------------------------------------------------------- *)

let GPSK_COMPOSE_FUBINI = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc (f1:gpsk_ad^2^2->complex)
     (f2:gpsk_ad^2^2->complex) x y.
     number_field k /\ (is_slab_fundamental_domain k alpha beta s0 /\
         haar_measure (unit_group(adele_ring k)) (idele_topology k) nuz /\
             fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                 nuz omega) /\ hecke_character k xc /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) f1 /\ (?cpt. compact_in (general_linear_topology
             (adele_ring k) (adele_topology k)) cpt /\ !pt. ~(pt IN cpt) ==> f1
                 pt = Cx(&0)) /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) f2 /\ (?cpt. compact_in (general_linear_topology
             (adele_ring k) (adele_topology k)) cpt /\ !pt. ~(pt IN cpt) ==> f2
                 pt = Cx(&0)) /\
     x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN
         group_carrier(general_linear_group(adele_ring k))
     ==> measure_integral ((@m. haar_measure (general_linear_group(adele_ring
         k)) (general_linear_topology (adele_ring k) (adele_topology k)) m))
           (\r. measure_integral (restrict_measure (nuz:gpsk_ad measure_space)
               omega) (\z. (f1 r * (xc z * adelic_kernel k f2 (group_mul
                   (general_linear_group(adele_ring k)) x r) (ring_matrix_mul
                       (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
                           y))))) =
         measure_integral (restrict_measure (nuz:gpsk_ad measure_space) omega)
           (\z. measure_integral ((@m. haar_measure
               (general_linear_group(adele_ring k)) (general_linear_topology
                   (adele_ring k) (adele_topology k)) m)) (\r. (f1 r * (xc z *
                       adelic_kernel k f2 (group_mul
                           (general_linear_group(adele_ring k)) x r)
                               (ring_matrix_mul (adele_ring k)
                                   (ring_matrix_scalar (adele_ring k) z)
                                       y)))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `c1:gpsk_ad^2^2->bool` STRIP_ASSUME_TAC)
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GPSK_TOP_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GPSK_HAAR_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `nuz:gpsk_ad measure_space`;
                 `omega:gpsk_ad->bool`] GPSK_OMEGA_SPACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`(@m. haar_measure (general_linear_group(adele_ring k))
       (general_linear_topology (adele_ring k) (adele_topology k))
           m):(gpsk_ad^2^2)measure_space`; `(restrict_measure (nuz:gpsk_ad
               measure_space) omega):gpsk_ad measure_space`;
    `\t:gpsk_ad^2^2#gpsk_ad. (f1 (FST t) * (xc (SND t) * adelic_kernel k f2
        (group_mul (general_linear_group(adele_ring k)) x (FST t))
            (ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k)
                (SND t)) y)))`] PROD_FUBINI_ITERATED_SWAP) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2)] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC PROD_MEASURE_MEASURABLE_CONTINUOUS_MAP THEN
    MAP_EVERY EXISTS_TAC
     [`general_linear_topology (adele_ring k) (adele_topology
         k):(gpsk_ad^2^2)topology`;
      `subtopology (idele_topology (k:A ring)) omega`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GPSK_COMPOSE_INTEGRAND_CONTINUOUS THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_FST] THEN
    MP_TAC(ISPECL
     [`general_linear_topology (adele_ring k) (adele_topology
         k):(gpsk_ad^2^2)topology`;
      `subtopology (idele_topology (k:A ring)) omega`]
     CONTINUOUS_MAP_SND) THEN
    REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN SIMP_TAC[];
    MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `r:gpsk_ad^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_NORM_OF_INTEGRABLE THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_COMPLEX_LMUL]
     `!m (f:Z->complex) a.
        measure_integrable m f ==> measure_integrable m (\x. a * f x)`) THEN
    MATCH_MP_TAC GPS_KERNEL_INTEGRABLE_EXPLICIT THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`; `s0:gpsk_ad^2^2->bool`]
        THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC GPSK_RHO_INTEGRABLE THEN EXISTS_TAC `c1:gpsk_ad^2^2->bool` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `pt:gpsk_ad^2^2` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_NORM_0;
                 MEASURE_REAL_INTEGRAL_ZERO]] THEN
  REWRITE_TAC[GSYM MEASURE_INTEGRAL_CX] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f2:gpsk_ad^2^2->complex`; `IMAGE (\r:gpsk_ad^2^2. group_mul
       (general_linear_group(adele_ring k)) x r) c1`; `{y:gpsk_ad^2^2}`]
   GPSK_KERNEL_BAND1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[COMPACT_IN_SING] THEN
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `general_linear_topology (adele_ring k) (adele_topology
        k):(gpsk_ad^2^2)topology` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real`
   (X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `nuz:gpsk_ad measure_space`; `omega:gpsk_ad->bool`;
    `general_linear_topology (adele_ring k) (adele_topology
        k):(gpsk_ad^2^2)topology`;
    `\p:gpsk_ad^2^2#gpsk_ad. Cx(norm((f1 (FST p) * (xc (SND p) * adelic_kernel
        k f2 (group_mul (general_linear_group(adele_ring k)) x (FST p))
            (ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k)
                (SND p)) y)))))`;
    `a:real`; `b:real`] GPSK_OMEGA_CONTINUOUS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_CX THEN
    MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN
    MATCH_MP_TAC GPSK_COMPOSE_INTEGRAND_CONTINUOUS THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND];
    MAP_EVERY X_GEN_TAC [`t:gpsk_ad^2^2`; `p:gpsk_ad`; `z:gpsk_ad`] THEN
    STRIP_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `xc:gpsk_ad->complex`; `f2:gpsk_ad^2^2->complex`; `group_mul
         (general_linear_group(adele_ring k)) x t:gpsk_ad^2^2`;
      `y:gpsk_ad^2^2`] GPSK_INTEGRAND) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`t:gpsk_ad^2^2`; `z:gpsk_ad`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`group_carrier(general_linear_group k):A^2^2->bool`; `group_mul
         (general_linear_group(adele_ring k)) x t:gpsk_ad^2^2`;
             `y:gpsk_ad^2^2`] THEN
    ASM_REWRITE_TAC[IN_SING; GSYM adelic_kernel] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[CX_INJ; COMPLEX_NORM_ZERO; COMPLEX_ENTIRE;
                DE_MORGAN_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `t:gpsk_ad^2^2` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~((f1:gpsk_ad^2^2->complex) t = Cx(&0))` THEN
    GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[NOT_CLAUSES] THEN FIRST_ASSUM MATCH_ACCEPT_TAC]);;


(* ------------------------------------------------------------------------- *)
(* Statement (8c): composition of kernels is the kernel of the convolution   *)
(* (statement (8a) at v = the kernel of f2 in its first variable, Fubini,    *)
(* and the kernel of a convolution).                                         *)
(* ------------------------------------------------------------------------- *)

let GPS_KERNEL_COMPOSE_EXPLICIT = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc (f1:gpsk_ad^2^2->complex)
     (f2:gpsk_ad^2^2->complex) x y.
     number_field k /\ (is_slab_fundamental_domain k alpha beta s0 /\
         haar_measure (unit_group(adele_ring k)) (idele_topology k) nuz /\
             fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                 nuz omega) /\ hecke_character k xc /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) f1 /\ (?cpt. compact_in (general_linear_topology
             (adele_ring k) (adele_topology k)) cpt /\ !pt. ~(pt IN cpt) ==> f1
                 pt = Cx(&0)) /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) f2 /\ (?cpt. compact_in (general_linear_topology
             (adele_ring k) (adele_topology k)) cpt /\ !pt. ~(pt IN cpt) ==> f2
                 pt = Cx(&0)) /\
     x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN
         group_carrier(general_linear_group(adele_ring k))
     ==> measure_integrable (restrict_measure (@m. haar_measure
         (general_linear_group(adele_ring k)) (general_linear_topology
             (adele_ring k) (adele_topology k)) m) (s0:gpsk_ad^2^2->bool))
           (\r. (measure_integral (restrict_measure nuz omega) (\z. xc z *
               adelic_kernel k f1 x (ring_matrix_mul (adele_ring k)
                   (ring_matrix_scalar (adele_ring k) z) r))) *
                       (measure_integral (restrict_measure nuz omega) (\z. xc z
                           * adelic_kernel k f2 r (ring_matrix_mul (adele_ring
                               k) (ring_matrix_scalar (adele_ring k) z) y))))
                                   /\
         measure_integral (restrict_measure (@m. haar_measure
             (general_linear_group(adele_ring k)) (general_linear_topology
                 (adele_ring k) (adele_topology k)) m) (s0:gpsk_ad^2^2->bool))
           (\r. (measure_integral (restrict_measure nuz omega) (\z. xc z *
               adelic_kernel k f1 x (ring_matrix_mul (adele_ring k)
                   (ring_matrix_scalar (adele_ring k) z) r))) *
                       (measure_integral (restrict_measure nuz omega) (\z. xc z
                           * adelic_kernel k f2 r (ring_matrix_mul (adele_ring
                               k) (ring_matrix_scalar (adele_ring k) z) y)))) =
         Cx((measure_value nuz (omega INTER {z | alpha <= idele_norm k z pow 2
             /\ idele_norm k z pow 2 <= beta}))) * (measure_integral
                 (restrict_measure nuz omega) (\z. xc z * adelic_kernel k (\x.
                     if x IN group_carrier(general_linear_group(adele_ring k))
                         then measure_integral (@m. haar_measure
                             (general_linear_group(adele_ring k))
                                 (general_linear_topology (adele_ring k)
                                     (adele_topology k)) m) (\y. f1 y *
                                        f2(ring_matrix_mul (adele_ring k)
                                        (group_inv
                                        (general_linear_group(adele_ring k)) y)
                                        x)) else Cx(&0)) x (ring_matrix_mul
                                        (adele_ring k) (ring_matrix_scalar
                                        (adele_ring k) z) y)))`,
  GPSK_INTRO_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GPSK_TOP_FACTS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsk_ad^2^2->bool`;
    `nuz:gpsk_ad measure_space`; `omega:gpsk_ad->bool`;
    `xc:gpsk_ad->complex`; `f1:gpsk_ad^2^2->complex`; `\r:gpsk_ad^2^2.
        (measure_integral (restrict_measure nuz omega) (\z. xc z *
            adelic_kernel k f2 r (ring_matrix_mul (adele_ring k)
                (ring_matrix_scalar (adele_ring k) z) y)))`;
    `x:gpsk_ad^2^2`] GPS_KERNEL_CONV_OP_EXPLICIT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[is_ls_xi_function; IN_ELIM_THM] THEN CONJ_TAC THENL
       [MAP_EVERY X_GEN_TAC [`q:A^2^2`; `w:gpsk_ad^2^2`] THEN STRIP_TAC THEN
        MP_TAC(ISPECL
         [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsk_ad^2^2->bool`;
          `nuz:gpsk_ad measure_space`; `omega:gpsk_ad->bool`;
          `xc:gpsk_ad->complex`; `f2:gpsk_ad^2^2->complex`; `w:gpsk_ad^2^2`;
              `y:gpsk_ad^2^2`]
         GPS_KERNEL_EQUIVARIANT_EXPLICIT) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o SPEC `q:A^2^2` o CONJUNCT1) THEN
        ASM_SIMP_TAC[];
        MAP_EVERY X_GEN_TAC [`u:gpsk_ad`; `w:gpsk_ad^2^2`] THEN STRIP_TAC THEN
        MP_TAC(ISPECL
         [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsk_ad^2^2->bool`;
          `nuz:gpsk_ad measure_space`; `omega:gpsk_ad->bool`;
          `xc:gpsk_ad->complex`; `f2:gpsk_ad^2^2->complex`; `w:gpsk_ad^2^2`;
              `y:gpsk_ad^2^2`]
         GPS_KERNEL_EQUIVARIANT_EXPLICIT) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o SPEC `u:gpsk_ad` o CONJUNCT2) THEN
        ASM_SIMP_TAC[]];
      SUBGOAL_THEN
       `(\r:gpsk_ad^2^2. (measure_integral (restrict_measure nuz omega) (\z. xc
           z * adelic_kernel k f2 r (ring_matrix_mul (adele_ring k)
               (ring_matrix_scalar (adele_ring k) z) y)))) =
        (\p. (measure_integral (restrict_measure nuz omega) (\z. xc z *
            adelic_kernel k f2 (FST p) (ring_matrix_mul (adele_ring k)
                (ring_matrix_scalar (adele_ring k) z) (SND p))))) o (\r.
                    (r,y))`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `prod_topology (general_linear_topology (adele_ring k)
          (adele_topology k):(gpsk_ad^2^2)topology) (general_linear_topology
              (adele_ring k) (adele_topology k):(gpsk_ad^2^2)topology)` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF] THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST];
        MATCH_MP_TAC GPS_KERNEL_CONTINUOUS_EXPLICIT THEN
        MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`;
            `s0:gpsk_ad^2^2->bool`] THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  REWRITE_TAC[conv_op; right_convolution] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!r:gpsk_ad^2^2. (measure_integral (restrict_measure nuz omega) (\z. xc z *
       adelic_kernel k f2 (group_mul (general_linear_group(adele_ring k)) x r)
           (ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k)
               z) y))) * (f1:gpsk_ad^2^2->complex) r =
             measure_integral (restrict_measure (nuz:gpsk_ad measure_space)
                 omega) (\z. (f1 r * (xc z * adelic_kernel k f2 (group_mul
                     (general_linear_group(adele_ring k)) x r) (ring_matrix_mul
                         (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
                             y))))`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [COMPLEX_MUL_SYM] THEN
    REWRITE_TAC[GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_GEN];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsk_ad^2^2->bool`;
    `nuz:gpsk_ad measure_space`; `omega:gpsk_ad->bool`;
    `xc:gpsk_ad->complex`; `f1:gpsk_ad^2^2->complex`;
        `f2:gpsk_ad^2^2->complex`; `x:gpsk_ad^2^2`; `y:gpsk_ad^2^2`]
   GPSK_COMPOSE_FUBINI) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GPSK_INTEGRAL_EQ_ON_OMEGA THEN EXISTS_TAC `k:A ring` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:gpsk_ad` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!r:gpsk_ad^2^2. (f1 r * (xc z * adelic_kernel k f2 (group_mul
       (general_linear_group(adele_ring k)) x r) (ring_matrix_mul (adele_ring
           k) (ring_matrix_scalar (adele_ring k) z) y))) =
             xc z * (f1 r * adelic_kernel k f2 (group_mul
                 (general_linear_group(adele_ring k)) x r) (ring_matrix_mul
                     (adele_ring k) (ring_matrix_scalar (adele_ring k) z) y))`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC GPSK_KERNEL_CONV THEN ASM_SIMP_TAC[GPSK_ZY_IN]);;


(* ------------------------------------------------------------------------- *)
(* Statements (9a), (9b): the flat of a continuous function of compact       *)
(* support is one, and the flat is an involution on functions vanishing      *)
(* outside the group.                                                        *)
(* ------------------------------------------------------------------------- *)

let GPS_FLAT_CONTINUOUS_COMPACT = prove
 (`!(k:A ring) md (f:gpsk_ad^2^2->complex).
     number_field k /\ continuous_map (general_linear_topology (adele_ring k)
         (adele_topology k),euclidean) f /\ (?cpt. compact_in
             (general_linear_topology (adele_ring k) (adele_topology k)) cpt /\
                 !pt. ~(pt IN cpt) ==> f pt = Cx(&0))
     ==> continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) (spectrum_flat k md f) /\
         (?cpt. compact_in (general_linear_topology (adele_ring k)
             (adele_topology k)) cpt /\
                !pt. ~(pt IN cpt) ==> (spectrum_flat k md f) pt = Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `cpt:gpsk_ad^2^2->bool` STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GPSK_TOP_FACTS) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `\y:gpsk_ad^2^2. cnj((f:gpsk_ad^2^2->complex)(group_inv
         (general_linear_group(adele_ring k)) y)) *
               Cx(idele_norm k (ring_matrix_det (adele_ring k) y) rpow --md)`
                   THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:gpsk_ad^2^2` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[spectrum_flat];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_CNJ THEN
      SUBGOAL_THEN
       `(\y:gpsk_ad^2^2. (f:gpsk_ad^2^2->complex)(group_inv
           (general_linear_group(adele_ring k)) y)) =
        f o (\y. group_inv (general_linear_group(adele_ring k)) y)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `general_linear_topology (adele_ring k) (adele_topology
          k):(gpsk_ad^2^2)topology` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_ID];
      MATCH_MP_TAC CONTINUOUS_MAP_CX_IDELE_NORM_DET_RPOW THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (group_inv (general_linear_group(adele_ring k)))
      (cpt:gpsk_ad^2^2->bool)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `general_linear_topology (adele_ring k) (adele_topology
        k):(gpsk_ad^2^2)topology` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [topological_group]);
    ALL_TAC] THEN
  X_GEN_TAC `pt:gpsk_ad^2^2` THEN DISCH_TAC THEN REWRITE_TAC[spectrum_flat]
      THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `(f:gpsk_ad^2^2->complex)(group_inv
      (general_linear_group(adele_ring k)) pt) = Cx(&0)`
   (fun th -> REWRITE_TAC[th; CNJ_CX; COMPLEX_MUL_LZERO]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  REWRITE_TAC[CONTRAPOS_THM; IN_IMAGE] THEN DISCH_TAC THEN
  EXISTS_TAC `group_inv (general_linear_group(adele_ring k)) (pt:gpsk_ad^2^2)`
      THEN
  ASM_SIMP_TAC[GROUP_INV_INV]);;

let GPS_FLAT_FLAT = prove
 (`!(k:A ring) md (f:gpsk_ad^2^2->complex).
     number_field k /\ (!x. ~(x IN
         group_carrier(general_linear_group(adele_ring k))) ==> f x = Cx(&0))
     ==> spectrum_flat k md (spectrum_flat k md f) = f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `y:gpsk_ad^2^2` THEN REWRITE_TAC[spectrum_flat] THEN
  ASM_CASES_TAC `(y:gpsk_ad^2^2) IN
      group_carrier(general_linear_group(adele_ring k))` THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV] THEN
  REWRITE_TAC[CNJ_MUL; CNJ_CNJ; CNJ_CX; GSYM COMPLEX_MUL_ASSOC;
              GSYM CX_MUL] THEN
  SUBGOAL_THEN
   `idele_norm k (ring_matrix_det (adele_ring k) (group_inv
       (general_linear_group(adele_ring k)) (y:gpsk_ad^2^2))) rpow --md *
           idele_norm k (ring_matrix_det (adele_ring k) y) rpow --md =
    &1`
   (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RID]) THEN
  REWRITE_TAC[GSYM RPOW_MUL] THEN ASM_SIMP_TAC[GPSK_ADET_INV; RPOW_ONE]);;


(* ------------------------------------------------------------------------- *)
(* Towards statement (9c): the complex integral commutes with conjugation;   *)
(* a fundamental domain depends on the action only through its values on     *)
(* the carrier; and the integral over omega of a function invariant under    *)
(* the principal ideles is invariant under inversion of the ideles.          *)
(* ------------------------------------------------------------------------- *)

let GPSK_INTEGRAL_CNJ = prove
 (`!(m:Z measure_space) (f:Z->complex).
     measure_integrable m f
     ==> measure_integrable m (\x. cnj(f x)) /\
         measure_integral m (\x. cnj(f x)) = cnj(measure_integral m f)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`m:Z measure_space`; `f:Z->complex`; `1`]
    MEASURE_INTEGRAL_COMPONENT) THEN
  MP_TAC(ISPECL [`m:Z measure_space`; `f:Z->complex`; `2`]
    MEASURE_INTEGRAL_COMPONENT) THEN
  ASM_REWRITE_TAC[DIMINDEX_2; ARITH; GSYM RE_DEF; GSYM IM_DEF] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL [`m:Z measure_space`; `\x:Z. Im((f:Z->complex) x)`]
    MEASURE_REAL_INTEGRAL_NEG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_integrable m (\x:Z. cnj((f:Z->complex) x))`
  ASSUME_TAC THENL
   [REWRITE_TAC[measure_integrable; DIMINDEX_2; FORALL_2; GSYM RE_DEF;
                GSYM IM_DEF; RE_CNJ; IM_CNJ] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[MEASURE_INTEGRAL_EQ_COMPONENTS] THEN
  REWRITE_TAC[DIMINDEX_2; FORALL_2; GSYM RE_DEF; GSYM IM_DEF; RE_CNJ;
              IM_CNJ] THEN
  ASM_REWRITE_TAC[]);;

let GPSK_OMEGA_INVERSION = prove
 (`!(k:A ring) nuz omega (h:gpsk_ad->complex).
     number_field k /\ haar_measure (unit_group(adele_ring k)) (idele_topology
         k) nuz /\ fundamental_domain (principal_ideles k) (ring_mul
             (adele_ring k)) nuz omega /\
     measure_measurable nuz h /\ (!p z. p IN principal_ideles k /\ ring_unit
         (adele_ring k) z ==> h(ring_mul (adele_ring k) p z) = h z)
     ==> (measure_integrable (restrict_measure (nuz:gpsk_ad measure_space)
         omega) (\z. h(ring_inv (adele_ring k) z)) <=>
          measure_integrable (restrict_measure (nuz:gpsk_ad measure_space)
              omega) h) /\
         measure_integral (restrict_measure (nuz:gpsk_ad measure_space) omega)
             (\z. h(ring_inv (adele_ring k) z)) =
         measure_integral (restrict_measure (nuz:gpsk_ad measure_space) omega)
             h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `nuz:gpsk_ad measure_space`;
                 `omega:gpsk_ad->bool`] GPSK_NUZ_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRINCIPAL_IDELES_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TOPOLOGICAL_GROUP_IDELES) THEN
  SUBGOAL_THEN
   `!z. ring_unit (adele_ring (k:A ring)) z
        ==> ring_inv (adele_ring k) (ring_inv (adele_ring k) z) = z`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:gpsk_ad` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`unit_group(adele_ring (k:A ring))`; `z:gpsk_ad`]
      GROUP_INV_INV) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!p. p IN principal_ideles (k:A ring)
         ==> ring_unit (adele_ring k) p) /\
    (!p. p IN principal_ideles (k:A ring)
         ==> ring_inv (adele_ring k) p IN principal_ideles k)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    REWRITE_TAC[UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z x. z IN principal_ideles (k:A ring) /\ ring_unit (adele_ring k) x
          ==> ring_mul (adele_ring k) x z = ring_mul (adele_ring k) z x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `pushforward_measure (ring_inv (adele_ring (k:A ring)))
      {z | ring_unit (adele_ring k) z} nuz = nuz`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`unit_group(adele_ring (k:A ring))`; `idele_topology (k:A ring)`;
      `nuz:gpsk_ad measure_space`;
      `group_inv (unit_group(adele_ring (k:A ring)))`]
     HAAR_MEASURE_PUSHFORWARD_INVOLUTIVE_EQ_SELF) THEN
    REWRITE_TAC[group_automorphism; ABELIAN_GROUP_ISOMORPHISM_INVERSION;
                ABELIAN_UNIT_GROUP] THEN
    REWRITE_TAC[UNIT_GROUP] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_IDELE_TOPOLOGY; IN_ELIM_THM] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [topological_group]) THEN
    REWRITE_TAC[UNIT_GROUP];
    ALL_TAC] THEN
  ABBREV_TAC
   `omega2 = IMAGE (ring_inv (adele_ring (k:A ring))) omega` THEN
  SUBGOAL_THEN
   `fundamental_domain (principal_ideles k) (ring_mul (adele_ring k)) nuz
      (omega2:gpsk_ad->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`unit_group(adele_ring (k:A ring))`;
      `unit_group(adele_ring (k:A ring))`;
      `group_inv (unit_group(adele_ring (k:A ring)))`;
      `principal_ideles (k:A ring)`; `principal_ideles (k:A ring)`;
      `nuz:gpsk_ad measure_space`; `omega:gpsk_ad->bool`]
     FUNDAMENTAL_DOMAIN_IMAGE_GROUP_ISOMORPHISM) THEN
    REWRITE_TAC[ABELIAN_GROUP_ISOMORPHISM_INVERSION; ABELIAN_UNIT_GROUP] THEN
    REWRITE_TAC[UNIT_GROUP] THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `z:gpsk_ad` THEN DISCH_TAC THEN EQ_TAC THEN DISCH_TAC THENL
         [SUBGOAL_THEN
           `z = ring_inv (adele_ring (k:A ring)) (ring_inv (adele_ring k) z)`
          SUBST1_TAC THENL
           [ASM_SIMP_TAC[];
            FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
          ASM_SIMP_TAC[]];
        MATCH_MP_TAC GPSK_FD_ACTION_EQ THEN
        EXISTS_TAC `ring_mul (adele_ring (k:A ring))` THEN
        ASM_REWRITE_TAC[IN_ELIM_THM]];
      DISCH_TAC THEN MATCH_MP_TAC GPSK_FD_ACTION_EQ THEN
      EXISTS_TAC
       `\(z:gpsk_ad) (y:gpsk_ad). ring_mul (adele_ring (k:A ring)) y z` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `nuz:gpsk_ad measure_space`;
                 `omega2:gpsk_ad->bool`] GPSK_NUZ_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(el 3 ths) THEN ASSUME_TAC(el 4 ths)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `nuz:gpsk_ad measure_space`; `omega2:gpsk_ad->bool`;
    `omega:gpsk_ad->bool`; `h:gpsk_ad->complex`] GPSK_OMEGA_INDEPENDENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`restrict_measure nuz (omega2:gpsk_ad->bool)`;
    `(\z. (h:gpsk_ad->complex)(ring_inv (adele_ring (k:A ring)) z)) o
     ring_inv (adele_ring (k:A ring))`;
    `h:gpsk_ad->complex`] MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RESTRICT_MEASURE; o_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_inv (adele_ring (k:A ring))`; `omega:gpsk_ad->bool`;
    `restrict_measure nuz (omega2:gpsk_ad->bool)`;
    `\z. (h:gpsk_ad->complex)(ring_inv (adele_ring (k:A ring)) z)`]
   MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RESTRICT_MEASURE] THEN EXPAND_TAC "omega2" THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `pushforward_measure (ring_inv (adele_ring (k:A ring))) omega
      (restrict_measure nuz (omega2:gpsk_ad->bool)) =
    restrict_measure nuz omega`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`nuz:gpsk_ad measure_space`; `nuz:gpsk_ad measure_space`;
      `ring_inv (adele_ring (k:A ring))`; `omega:gpsk_ad->bool`]
     PUSHFORWARD_RESTRICT_MEASURE_PREIMAGE) THEN
    ASM_SIMP_TAC[IN_ELIM_THM; RING_UNIT_INV] THEN
    SUBGOAL_THEN
     `{x | ring_unit (adele_ring (k:A ring)) x /\
           ring_inv (adele_ring k) x IN omega} = omega2`
     (fun th -> REWRITE_TAC[th]) THEN
    EXPAND_TAC "omega2" THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `z:gpsk_ad` THEN EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC `ring_inv (adele_ring (k:A ring)) z` THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `w:gpsk_ad`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      ASM_SIMP_TAC[RING_UNIT_INV]];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;


(* ------------------------------------------------------------------------- *)
(* The kernel of the flat of f at (x,y) is the conjugate of the kernel of f  *)
(* at (y,x) times a power of the determinants (reindexing by the inverse of  *)
(* the global point).                                                        *)
(* ------------------------------------------------------------------------- *)

let GPSK_ADET_INV_EQ = prove
 (`!(k:A ring) (x:gpsk_ad^2^2).
     number_field k /\ x IN group_carrier(general_linear_group(adele_ring k))
     ==> idele_norm k (ring_matrix_det (adele_ring k) (group_inv
         (general_linear_group(adele_ring k)) x)) = inv(idele_norm k
             (ring_matrix_det (adele_ring k) x))`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC REAL_MUL_LINV_UNIQ THEN MATCH_MP_TAC GPSK_ADET_INV THEN
  ASM_REWRITE_TAC[]);;

let GPSK_KERNEL_FLAT_POINT = prove
 (`!(k:A ring) md (f:gpsk_ad^2^2->complex) x y.
     number_field k /\ (?cpt. compact_in (general_linear_topology (adele_ring
         k) (adele_topology k)) cpt /\ !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
             x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN
                 group_carrier(general_linear_group(adele_ring k))
     ==> adelic_kernel k (spectrum_flat k md f) x y =
         cnj(adelic_kernel k f y x) *
         Cx(idele_norm k (ring_matrix_det (adele_ring k) x) rpow md *
             idele_norm k (ring_matrix_det (adele_ring k) y) rpow --md)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `cpt:gpsk_ad^2^2->bool` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC))
       THEN
  REWRITE_TAC[adelic_kernel] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `group_carrier(general_linear_group k):A^2^2->bool`;
       `f:gpsk_ad^2^2->complex`;
    `spectrum_flat (k:A ring) md (f:gpsk_ad^2^2->complex)`; `y:gpsk_ad^2^2`;
        `x:gpsk_ad^2^2`; `x:gpsk_ad^2^2`;
    `y:gpsk_ad^2^2`; `group_inv (general_linear_group (k:A
        ring):(A^2^2)group)`;
    `group_inv (general_linear_group (k:A ring):(A^2^2)group)`;
    `\w:complex. cnj w * Cx(idele_norm k (ring_matrix_det (adele_ring k)
        (x:gpsk_ad^2^2)) rpow md *
                            idele_norm k (ring_matrix_det (adele_ring k)
                                (y:gpsk_ad^2^2)) rpow --md)`;
    `{c:A^2^2 | c IN group_carrier(general_linear_group k) /\ ring_matrix_mul
        (adele_ring k) (ring_matrix_mul (adele_ring k) (group_inv
            (general_linear_group(adele_ring k)) y) (ring_matrix_map (adele_map
                k) c)) x IN (cpt:gpsk_ad^2^2->bool)}`]
   GPSK_KERNEL_ON_REINDEX) THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GPSK_SUPPORT_FINITE THEN ASM_REWRITE_TAC[];
    SIMP_TAC[IN_ELIM_THM];
    X_GEN_TAC `c:A^2^2` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k) (group_inv
         (general_linear_group(adele_ring k)) (y:gpsk_ad^2^2)) (ring_matrix_map
             (adele_map k) (c:A^2^2))) (x:gpsk_ad^2^2):gpsk_ad^2^2`) THEN
    ASM_REWRITE_TAC[NOT_CLAUSES];
    SIMP_TAC[GROUP_INV; GROUP_INV_INV];
    REWRITE_TAC[CNJ_CX; COMPLEX_MUL_LZERO];
    REWRITE_TAC[CNJ_ADD; COMPLEX_ADD_RDISTRIB];
    X_GEN_TAC `c:A^2^2` THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k) (group_inv
         (general_linear_group(adele_ring k)) (x:gpsk_ad^2^2)) (ring_matrix_map
             (adele_map k) (group_inv (general_linear_group k) (c:A^2^2))))
                 (y:gpsk_ad^2^2)
      IN group_carrier(general_linear_group(adele_ring k)) /\
      group_inv (general_linear_group(adele_ring k))
        (ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k)
            (group_inv (general_linear_group(adele_ring k)) x) (ring_matrix_map
                (adele_map k) (group_inv (general_linear_group k) c))) y) =
      ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k) (group_inv
          (general_linear_group(adele_ring k)) y) (ring_matrix_map (adele_map
              k) c)) x /\
      idele_norm k (ring_matrix_det (adele_ring k) (ring_matrix_mul (adele_ring
          k) (ring_matrix_mul (adele_ring k) (group_inv
              (general_linear_group(adele_ring k)) x) (ring_matrix_map
                  (adele_map k) (group_inv (general_linear_group k) c))) y)) =
      inv(idele_norm k (ring_matrix_det (adele_ring k) x)) * idele_norm k
          (ring_matrix_det (adele_ring k) y)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[GPSK_GLOBAL_INV] THEN REWRITE_TAC[GPSK_GL] THEN
      SUBGOAL_THEN `ring_matrix_map (adele_map k) (c:A^2^2) IN
          group_carrier(general_linear_group(adele_ring k))` ASSUME_TAC THENL
       [ASM_SIMP_TAC[GPSK_GLOBAL_POINT]; ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
        MATCH_MP_TAC(GROUP_RULE
         `group_inv (G:B group)
            (group_mul G (group_mul G (group_inv G x) (group_inv G q)) y) =
          group_mul G (group_mul G (group_inv G y) q) x`) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[GPSK_ADET_MUL; GROUP_MUL; GROUP_INV; GPSK_ADET_INV_EQ;
                     IDELE_NORM_DET_GLOBAL_POINTS; REAL_INV_1;
                     REAL_MUL_RID]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[spectrum_flat] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[RPOW_MUL; RPOW_INV; RPOW_NEG; REAL_INV_INV;
                REAL_INV_MUL]]);;


(* ------------------------------------------------------------------------- *)
(* Statement (9c): the kernel of the flat.  For a character of modulus md,   *)
(* xc z * |z|^(-2 md) is the conjugate of xc(z^-1); then inversion           *)
(* invariance of the integral over omega.                                    *)
(* ------------------------------------------------------------------------- *)

let GPSK_MODULUS_INV = prove
 (`!(k:A ring) xc md z.
     number_field k /\ hecke_character k xc /\ has_modulus k xc md /\
     ring_unit (adele_ring k) z
     ==> xc z * Cx((idele_norm k z pow 2) rpow --md) =
         cnj(xc(ring_inv (adele_ring k) z))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(xc:gpsk_ad->complex) z * xc(ring_inv (adele_ring (k:A ring)) z) =
    Cx(&1)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `xc:gpsk_ad->complex`; `z:gpsk_ad`;
      `ring_inv (adele_ring (k:A ring)) z`] GPSK_HECKE_MUL) THEN
    ASM_SIMP_TAC[RING_UNIT_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`unit_group(adele_ring (k:A ring))`; `z:gpsk_ad`]
      GROUP_MUL_RINV) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC GPSK_HECKE_PRINCIPAL THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [subgroup_of] o
      MATCH_MP PRINCIPAL_IDELES_SUBGROUP) THEN
    REWRITE_TAC[UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(idele_norm (k:A ring) z pow 2) rpow --md =
    inv(norm((xc:gpsk_ad->complex) z) pow 2)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `z:gpsk_ad` o
      GEN_REWRITE_RULE I [has_modulus]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[RPOW_NEG; REAL_POW_2; RPOW_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[CX_INV; CX_POW] THEN
  MP_TAC(SPEC `(xc:gpsk_ad->complex) z` COMPLEX_MUL_CNJ) THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(REWRITE_RULE[CNJ_MUL; CNJ_CX] (AP_TERM `cnj` th)) THEN
    MP_TAC th) THEN
  MP_TAC(ISPECL [`k:A ring`; `xc:gpsk_ad->complex`; `z:gpsk_ad`]
    GPSK_HECKE_NZ) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD);;

let GPS_KERNEL_FLAT_EXPLICIT = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc md (f:gpsk_ad^2^2->complex) x y.
     number_field k /\ (is_slab_fundamental_domain k alpha beta s0 /\
         haar_measure (unit_group(adele_ring k)) (idele_topology k) nuz /\
             fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                 nuz omega) /\ hecke_character k xc /\
     has_modulus k xc md /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) f /\ (?cpt. compact_in (general_linear_topology
             (adele_ring k) (adele_topology k)) cpt /\ !pt. ~(pt IN cpt) ==> f
                 pt = Cx(&0)) /\
     x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN
         group_carrier(general_linear_group(adele_ring k))
     ==> (measure_integral (restrict_measure nuz omega) (\z. xc z *
         adelic_kernel k (spectrum_flat k md f) x (ring_matrix_mul (adele_ring
             k) (ring_matrix_scalar (adele_ring k) z) y))) * Cx(idele_norm k
                 (ring_matrix_det (adele_ring k) y) rpow md) =
         cnj((measure_integral (restrict_measure nuz omega) (\z. xc z *
             adelic_kernel k f y (ring_matrix_mul (adele_ring k)
                 (ring_matrix_scalar (adele_ring k) z) x)))) * Cx(idele_norm k
                     (ring_matrix_det (adele_ring k) x) rpow md)`,
  GPSK_INTRO_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `nuz:gpsk_ad measure_space`;
                 `omega:gpsk_ad->bool`] GPSK_NUZ_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `xc:gpsk_ad->complex`; `f:gpsk_ad^2^2->complex`;
      `y:gpsk_ad^2^2`;
                 `x:gpsk_ad^2^2`] GPSK_INTEGRAND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsk_ad^2^2->bool`;
    `nuz:gpsk_ad measure_space`; `omega:gpsk_ad->bool`;
    `xc:gpsk_ad->complex`; `f:gpsk_ad^2^2->complex`; `y:gpsk_ad^2^2`;
        `x:gpsk_ad^2^2`]
   GPS_KERNEL_INTEGRABLE_EXPLICIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `nuz:gpsk_ad measure_space`; `omega:gpsk_ad->bool`;
    `\z:gpsk_ad. xc z * adelic_kernel k (f:gpsk_ad^2^2->complex) y
        (ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
            x)`]
   GPSK_OMEGA_INVERSION) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RADON_MEASURE_MEASURABLE_CONTINUOUS_MAP THEN
    EXISTS_TAC `idele_topology (k:A ring)` THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`(restrict_measure (nuz:gpsk_ad measure_space) omega):gpsk_ad
       measure_space`;
    `\z:gpsk_ad. xc(ring_inv (adele_ring (k:A ring)) z) *
                 adelic_kernel k (f:gpsk_ad^2^2->complex) y
                   (ring_matrix_mul (adele_ring k) (ring_matrix_scalar
                       (adele_ring k) (ring_inv (adele_ring k) z)) x)`]
   GPSK_INTEGRAL_CNJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `(measure_integral (restrict_measure nuz omega) (\z. xc z * adelic_kernel k
       (spectrum_flat k md f) x (ring_matrix_mul (adele_ring k)
           (ring_matrix_scalar (adele_ring k) z) y))) =
    measure_integral (restrict_measure (nuz:gpsk_ad measure_space) omega)
     (\z. Cx(idele_norm k (ring_matrix_det (adele_ring k) x) rpow md *
         idele_norm k (ring_matrix_det (adele_ring k) y) rpow --md) *
          cnj(xc(ring_inv (adele_ring k) z) *
              adelic_kernel k (f:gpsk_ad^2^2->complex) y
                (ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring
                    k) (ring_inv (adele_ring k) z)) x)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC GPSK_INTEGRAL_EQ_ON_OMEGA THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:gpsk_ad` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `md:real`; `f:gpsk_ad^2^2->complex`; `x:gpsk_ad^2^2`;
         `ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
             y:gpsk_ad^2^2`]
     GPSK_KERNEL_FLAT_POINT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GPSK_ZY_IN]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `adelic_kernel k (f:gpsk_ad^2^2->complex) (ring_matrix_mul (adele_ring k)
         (ring_matrix_scalar (adele_ring k) z) y) x =
      adelic_kernel k f y (ring_matrix_mul (adele_ring k) (ring_matrix_scalar
          (adele_ring k) (ring_inv (adele_ring k) z)) x)`
    SUBST1_TAC THENL
     [REWRITE_TAC[adelic_kernel] THEN
      MATCH_MP_TAC GPSK_KERNEL_SCALAR_SHIFT THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `idele_norm k (ring_matrix_det (adele_ring k) (ring_matrix_mul (adele_ring
         k) (ring_matrix_scalar (adele_ring k) z) (y:gpsk_ad^2^2))) =
      idele_norm (k:A ring) z pow 2 * idele_norm k (ring_matrix_det (adele_ring
          k) y)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GPSK_GL] THEN
      ASM_SIMP_TAC[GPSK_ADET_MUL; GPSK_SC_IN; GPSK_ADET_SCALAR];
      ALL_TAC] THEN
    REWRITE_TAC[RPOW_MUL; CNJ_MUL; CX_MUL] THEN
    MP_TAC(ISPECL [`k:A ring`; `xc:gpsk_ad->complex`; `md:real`;
                   `z:gpsk_ad`] GPSK_MODULUS_INV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `idele_norm k (ring_matrix_det (adele_ring k) (y:gpsk_ad^2^2))
      rpow --md * idele_norm k (ring_matrix_det (adele_ring k) y) rpow md = &1`
  ASSUME_TAC THENL
   [REWRITE_TAC[RPOW_NEG] THEN MATCH_MP_TAC REAL_MUL_LINV THEN
    MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC RPOW_POS_LT THEN
    MATCH_MP_TAC GPSK_ADET_POS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[CX_MUL] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `Cx`) THEN REWRITE_TAC[CX_MUL] THEN
  MATCH_ACCEPT_TAC(COMPLEX_RING
   `b' * b = Cx(&1) ==> ((a * b') * j) * b = j * a`));;


(* ------------------------------------------------------------------------- *)
(* Addendum STF_CONVOLUTION_VSUM_EXPLICIT (cbd_convolution written out): the *)
(* convolution is additive over finite sums in each argument.                *)
(* ------------------------------------------------------------------------- *)

let STF_CONVOLUTION_VSUM_EXPLICIT = prove
 (`!(k:A ring) (m:num) (fj:num->gpsk_ad^2^2->complex) f.
     number_field k /\
     (!j. j < m
          ==> continuous_map (general_linear_topology (adele_ring k)
              (adele_topology k),euclidean) (fj j) /\
              (?cpt. compact_in (general_linear_topology (adele_ring k)
                  (adele_topology k)) cpt /\ !r. ~(r IN cpt) ==> fj j r =
                      Cx(&0))) /\
     continuous_map (general_linear_topology (adele_ring k) (adele_topology
         k),euclidean) f /\
     (?cpt. compact_in (general_linear_topology (adele_ring k) (adele_topology
         k)) cpt /\ !r. ~(r IN cpt) ==> f r = Cx(&0))
     ==> (\x. if x IN group_carrier(general_linear_group(adele_ring k)) then
         measure_integral (@m. haar_measure (general_linear_group(adele_ring
             k)) (general_linear_topology (adele_ring k) (adele_topology k)) m)
                 (\y. (\r. vsum {j | j < m} (\j. fj j r)) y * f(ring_matrix_mul
                     (adele_ring k) (group_inv (general_linear_group(adele_ring
                         k)) y) x)) else Cx(&0)) =
         (\r. vsum {j | j < m} (\j. (\x. if x IN
             group_carrier(general_linear_group(adele_ring k)) then
                 measure_integral (@m. haar_measure
                     (general_linear_group(adele_ring k))
                         (general_linear_topology (adele_ring k)
                             (adele_topology k)) m) (\y. (fj j) y *
                                 f(ring_matrix_mul (adele_ring k) (group_inv
                                     (general_linear_group(adele_ring k)) y)
                                        x)) else Cx(&0)) r)) /\
         (\x. if x IN group_carrier(general_linear_group(adele_ring k)) then
             measure_integral (@m. haar_measure
                 (general_linear_group(adele_ring k)) (general_linear_topology
                     (adele_ring k) (adele_topology k)) m) (\y. f y * (\r. vsum
                         {j | j < m} (\j. fj j r))(ring_matrix_mul (adele_ring
                             k) (group_inv (general_linear_group(adele_ring k))
                                 y) x)) else Cx(&0)) =
         (\r. vsum {j | j < m} (\j. (\x. if x IN
             group_carrier(general_linear_group(adele_ring k)) then
                 measure_integral (@m. haar_measure
                     (general_linear_group(adele_ring k))
                         (general_linear_topology (adele_ring k)
                             (adele_topology k)) m) (\y. f y * (fj
                                 j)(ring_matrix_mul (adele_ring k) (group_inv
                                     (general_linear_group(adele_ring k)) y)
                                        x)) else Cx(&0)) r))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  REWRITE_TAC[FUN_EQ_THM; GPSK_GL] THEN
  CONJ_TAC THEN X_GEN_TAC `x:gpsk_ad^2^2` THEN
  ASM_CASES_TAC `(x:gpsk_ad^2^2) IN
      group_carrier(general_linear_group(adele_ring k))` THEN
  ASM_REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0] THEN
  REWRITE_TAC[COMPLEX_VEC_0] THENL
   [MP_TAC(ISPECL
     [`(@m. haar_measure (general_linear_group(adele_ring k))
         (general_linear_topology (adele_ring k) (adele_topology k))
             m):(gpsk_ad^2^2)measure_space`;
      `\(j:num) (y:gpsk_ad^2^2). (fj:num->gpsk_ad^2^2->complex) j y *
          (f:gpsk_ad^2^2->complex)(group_mul (general_linear_group(adele_ring
              k)) (group_inv (general_linear_group(adele_ring k)) y) x)`;
      `{j:num | j < m}`] MEASURE_INTEGRAL_VSUM) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC GPSK_CONV_INTEGRAND THEN ASM_SIMP_TAC[ETA_AX];
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2)] THEN
    AP_TERM_TAC THEN ABS_TAC THEN
    SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_NUMSEG_LT];
    MP_TAC(ISPECL
     [`(@m. haar_measure (general_linear_group(adele_ring k))
         (general_linear_topology (adele_ring k) (adele_topology k))
             m):(gpsk_ad^2^2)measure_space`;
      `\(j:num) (y:gpsk_ad^2^2). (f:gpsk_ad^2^2->complex) y *
          (fj:num->gpsk_ad^2^2->complex) j (group_mul
              (general_linear_group(adele_ring k)) (group_inv
                  (general_linear_group(adele_ring k)) y) x)`;
      `{j:num | j < m}`] MEASURE_INTEGRAL_VSUM) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC GPSK_CONV_INTEGRAND THEN ASM_SIMP_TAC[ETA_AX];
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2)] THEN
    AP_TERM_TAC THEN ABS_TAC THEN
    SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT]]);;


(* ------------------------------------------------------------------------- *)
(* Restore the parsing environment.                                          *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "gpsk_ad";;
the_interface := cbd_gps_kernel_saved_interface;;
type_invention_error := cbd_gps_kernel_saved_tie;;
