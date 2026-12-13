(* ========================================================================= *)
(* Langlands-Tunnell at 3, the global elliptic comparison: integrability of  *)
(* the two geometric sides.                                                  *)
(*                                                                           *)
(* Setting. k is a number field, G = GL_2 of the adeles of k with its Haar   *)
(* measure, s0 a fundamental domain of GL_2(k) in the slab alpha <= |det x|  *)
(* <= beta, nuz a Haar measure of the ideles and omega a fundamental domain  *)
(* of the principal ideles (cbd_measure_data). For a test function f         *)
(* (continuous with compact support on G) and a set s of rational matrices,  *)
(*   adelic_kernel_on k s f x y = sum over c in s of f(x^-1 c y).            *)
(* The elliptic side of f and chi is the integral over x in s0 of the        *)
(* integral over z in omega of chi(z) K(x, z x), K the kernel of the         *)
(* elliptic cell; the twisted elliptic side over a cyclic extension l is     *)
(* the same over l with K(x, sg(z x)), K the kernel of the twisted elliptic  *)
(* set (FLT/cbd_defs.ml).                                                    *)
(*                                                                           *)
(* The five statements:                                                      *)
(*   ORB_ELL_INTEGRABLE, ORB_ELL_INTEGRABLE_ABOVE                            *)
(*       the inner integrand is integrable over omega for every x in G and   *)
(*       the inner integral is integrable over s0, for chi continuous and    *)
(*       invariant under the principal ideles;                               *)
(*   ORB_ELLIPTIC_SIDE_VSUM, ORB_TWISTED_ELLIPTIC_SIDE_VSUM,                 *)
(*   ORB_ELLIPTIC_SIDE_CHARACTER_VSUM                                        *)
(*       the two sides are additive in the test function (finite sums) and   *)
(*       the lower side in the function chi.                                 *)
(* The file uses REG_COMPACT, REG_COMPACT_ABOVE (FLT/cbd_reg_vanish.ml). No  *)
(* new definitions.                                                          *)
(*                                                                           *)
(* Method. Both sides are instances of ONE theorem, ORBI_KERNEL_INTEGRABLE,  *)
(* for the kernel adelic_kernel_on k s f x (tw x z) of ANY set s of          *)
(* rational matrices along a map tw : G x ideles -> G such that              *)
(*   (TWC) tw is continuous;                                                 *)
(*   (TWS) tw x (a z) = b (tw x z) for a in k^*, with a rational scalar      *)
(*         matrix b depending on a only;                                     *)
(*   (TWN) |det(tw x z)| = |z|^2 |det x|;                                    *)
(*   (INV) the kernel at (q x, tw (q x) z) equals the kernel at (x, tw x z)  *)
(*         for q in GL_2(k);                                                 *)
(*   (CUSP) for every t0 in G the kernel at (x, tw x z) vanishes when x is   *)
(*         in G, x t0^-1 is of level zero and high enough (the conclusion    *)
(*         of REG_COMPACT).                                                  *)
(* Lower side: tw x z = z x and s the elliptic cell. Upper side: tw x z =    *)
(* sg(z x) and s the twisted elliptic set, over l. No invariance of the      *)
(* kernel in z is used: multiplying z by a principal idele replaces s by     *)
(* its image under c -> c b (ORBI_KERNEL_SCALE), and all estimates are       *)
(* uniform in s.                                                             *)
(*   Part I, general lemmas.                                                 *)
(*   Part II, the kernel along tw: for x and z in compact sets only the      *)
(*     terms of a fixed finite set of matrices occur (ORBI_KERNEL_LOCAL_     *)
(*     SUM); the kernel is continuous in z; it vanishes unless |z| lies in   *)
(*     a band (ORBI_KERNEL_BAND, from TWN and the compact support); the      *)
(*     band is k^* times a compact set, so on the band the kernel is         *)
(*     bounded (ORBI_KERNEL_BOUND) and close to its value at x0 for x near   *)
(*     x0 (ORBI_KERNEL_UNIFORM, tube lemma), uniformly in s.                 *)
(*   Part III, the integrals: omega meets the band in finite measure, so     *)
(*     the inner integral exists, is bounded for x in a compact set          *)
(*     (ORBI_INNER_BOUND) and continuous in x (ORBI_OUTER_CONTINUOUS). On    *)
(*     the slab every x is, modulo GL_2(k), h x0 with h in one centre-cut    *)
(*     Siegel set and x0 in a finite set; with INV and CUSP the inner        *)
(*     integral vanishes at x if h is high, and the rest of the Siegel set   *)
(*     is compact: the inner integral is bounded on the slab (ORBI_OUTER_    *)
(*     BOUNDED). s0 has finite Haar measure (ORBI_SLAB_DOMAIN), hence        *)
(*     ORBI_KERNEL_INTEGRABLE.                                               *)
(*   Part IV, the lower side: the four properties of tw x z = z x, and       *)
(*     ORB_ELL_INTEGRABLE.                                                   *)
(*   Part V, the upper side: the same for tw x z = sg(z x) (the terms are    *)
(*     permuted by the sigma-conjugation d -> q d sg(q)^-1), and             *)
(*     ORB_ELL_INTEGRABLE_ABOVE.                                             *)
(*   Part VI, additivity: the kernel of a finite sum of test functions is    *)
(*     the sum of the kernels at points of G; with the integrability of      *)
(*     every term the double integral is additive (ORBI_SIDE_VSUM,           *)
(*     ORBI_SIDE_CHARACTER_VSUM); a Hecke character is continuous and        *)
(*     invariant under the principal ideles.                                 *)
(*                                                                           *)
(* Names: the lemmas of this file are named ORBI_, the general lemmas have   *)
(* library names. Loading: the needs lines below (the first is the           *)
(* definition file FLT/cbd_defs.ml, the last the file of REG_COMPACT and     *)
(* REG_COMPACT_ABOVE).                                                       *)
(* ========================================================================= *)

let cbd_orb_integrable_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "FLT/idelefundomain.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspintegral.ml";;
(* REG_COMPACT, REG_COMPACT_ABOVE.                                           *)
type_invention_error := false;;
needs "FLT/cbd_reg_vanish.ml";;
type_invention_error := true;;

let cbd_orb_integrable_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* PART I. General lemmas.                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Topology. A map that agrees near every point with a continuous map is     *)
(* continuous; a continuous map into a Euclidean space is bounded on a       *)
(* compact set.                                                              *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_LOCALLY_EQ = prove
 (`!(top:A topology) (top':B topology) (f:A->B).
        (!x. x IN topspace top
             ==> ?u h. open_in top u /\ x IN u /\
                       continuous_map (subtopology top u,top') h /\
                       (!y. y IN u ==> f y = h y))
        ==> continuous_map (top,top') f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:A->A->bool`; `h:A->A->B`] THEN DISCH_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:A`,`:K`] PASTING_LEMMA) THEN
  MAP_EVERY EXISTS_TAC
   [`h:A->A->B`; `u:A->A->bool`; `topspace top:A->bool`] THEN
  REWRITE_TAC[IN_INTER] THEN REPEAT CONJ_TAC THEN ASM_SMT_TAC[]);;

let CONTINUOUS_MAP_COMPACT_IN_NORM_BOUND = prove
 (`!(top:A topology) (f:A->real^N) c.
        continuous_map (top,euclidean) f /\ compact_in top c
        ==> ?b. !x. x IN c ==> norm(f x) <= b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`top:A topology`; `euclidean:(real^N)topology`;
                 `f:A->real^N`; `c:A->bool`] IMAGE_COMPACT_IN) THEN
  ASM_REWRITE_TAC[COMPACT_IN_EUCLIDEAN] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[bounded; FORALL_IN_IMAGE] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Measure spaces.                                                           *)
(* A bounded measurable function on a space of finite measure is integrable; *)
(* a function on s that vanishes off a measurable subset t can be integrated *)
(* over t; if t has finite measure and the function is bounded on t, it is   *)
(* integrable over s with the obvious bound; a continuous function is        *)
(* measurable for a Haar measure.                                            *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRABLE_BOUNDED_FINITE = prove
 (`!(m:A measure_space) (h:A->complex) b.
        measure_carrier m IN measure_finite m /\ measure_measurable m h /\
        (!x. x IN measure_carrier m ==> norm(h x) <= b)
        ==> measure_integrable m h`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MEASURE_INTEGRABLE_OF_NORM_INTEGRABLE THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_DOMINATED THEN
  EXISTS_TAC `\x:A. (b:real)` THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_CONST; NORM_POS_LE] THEN
  SUBGOAL_THEN `lift o (\x:A. norm((h:A->complex) x)) = (lift o norm) o h`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
  ASM_REWRITE_TAC[CONTINUOUS_AT_LIFT_NORM]);;

let MEASURE_INTEGRAL_RESTRICT_SUPPORT = prove
 (`!(m:A measure_space) s t (f:A->real^N).
        s IN measure_sets m /\ t IN measure_sets m /\ t SUBSET s /\
        (!x. x IN s /\ ~(x IN t) ==> f x = vec 0)
        ==> (measure_integrable (restrict_measure m s) f <=>
             measure_integrable (restrict_measure m t) f) /\
            measure_integral (restrict_measure m s) f =
            measure_integral (restrict_measure m t) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE_INTEGRAL_EQ] THEN
  SUBGOAL_THEN
   `(\x:A. if x IN s then (f:A->real^N) x else vec 0) =
    (\x. if x IN t then f x else vec 0)`
   (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
  ASM_CASES_TAC `(x:A) IN t` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `(x:A) IN s` (fun th -> REWRITE_TAC[th]) THEN
    ASM SET_TAC[];
    COND_CASES_TAC THEN ASM_SIMP_TAC[]]);;

let MEASURE_INTEGRABLE_RESTRICT_BOUNDED_SUPPORT = prove
 (`!(m:A measure_space) s t (f:A->complex) b.
        s IN measure_sets m /\ t IN measure_finite m /\ t SUBSET s /\
        measure_measurable (restrict_measure m t) f /\
        (!x. x IN s /\ ~(x IN t) ==> f x = Cx(&0)) /\
        (!x. x IN t ==> norm(f x) <= b)
        ==> measure_integrable (restrict_measure m s) f /\
            norm(measure_integral (restrict_measure m s) f) <=
            &2 * b * measure_value m t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(t:A->bool) IN measure_sets m` ASSUME_TAC THENL
   [ASM_MESON_TAC[MEASURE_FINITE_IMP_SETS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `s:A->bool`; `t:A->bool`;
                 `f:A->complex`] MEASURE_INTEGRAL_RESTRICT_SUPPORT) THEN
  ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
  SUBGOAL_THEN
   `measure_carrier (restrict_measure m (t:A->bool)) = t /\
    t IN measure_finite (restrict_measure m t) /\
    measure_value (restrict_measure m t) t = measure_value m t`
  MP_TAC THENL
   [ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM; SUBSET_REFL]; ALL_TAC] THEN
  ABBREV_TAC `mt = restrict_measure m (t:A->bool)` THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_integrable mt (f:A->complex)` ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_INTEGRABLE_BOUNDED_FINITE THEN
    EXISTS_TAC `b:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`mt:A measure_space`; `f:A->complex`; `b:real`]
        MEASURE_INTEGRAL_NORM_BOUND) THEN
  ASM_REWRITE_TAC[]);;

let HAAR_MEASURE_CONTINUOUS_MAP_MEASURABLE = prove
 (`!(G:A group) top m (f:A->real^N).
        haar_measure G top m /\ continuous_map (top,euclidean) f
        ==> measure_measurable m f`,
  REWRITE_TAC[haar_measure; radon_measure] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MEASURE_MEASURABLE_CONTINUOUS_MAP_OPEN_SETS THEN
  EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:A->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[OPEN_IMP_BOREL_IN]);;

(* ------------------------------------------------------------------------- *)
(* Scalar matrices over the adeles.                                          *)
(* The first two are the local lemmas sc_inv_l, sc_cont_l of                 *)
(* EXISTS_HAS_MODULUS_OF_IS_AUTOMORPHIC_FN_AT_OF_CONTINUOUS                  *)
(* (FLT/spectralcuspops.ml) at top level; the tree has the first as          *)
(* RING_MATRIX_INV_SCALAR in FLT/cuspdescent.ml, which is not loaded here.   *)
(* ------------------------------------------------------------------------- *)

let ORBI_MATRIX_INV_SCALAR = prove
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
               GENERAL_LINEAR_GROUP;
               RING_MATRIX_SCALAR_MUL; RING_UNIT_IN_CARRIER; RING_INV;
               RING_MUL_LINV; RING_MATRIX_SCALAR_1]);;

let CONTINUOUS_MAP_RING_MATRIX_SCALAR_IDELE = prove
 (`!k:A ring.
        number_field k
        ==> continuous_map (idele_topology k,(general_linear_topology
          (adele_ring (k:A ring)) (adele_topology k):((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology))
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
                      (ring_inv (adele_ring k) x):(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$i$j`
                THEN
    ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM;
                 ORBI_MATRIX_INV_SCALAR; RING_MATRIX_SCALAR_COMPONENT] THEN
    ASM_CASES_TAC `i:num = j` THEN ASM_REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_ADELE_TOPOLOGY; RING_0] THEN
    SUBGOAL_THEN
     `continuous_map (idele_topology k,adele_topology k)
        ((\x:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool). x) o
         (\x. group_inv (unit_group(adele_ring (k:A ring))) x))`
    MP_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `idele_topology (k:A ring)` THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_INCLUSION] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
      ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES; CONTINUOUS_MAP_ID];
      REWRITE_TAC[o_DEF; UNIT_GROUP; ETA_AX]]]);;

(* ------------------------------------------------------------------------- *)
(* Ideles. A norm band of the ideles is the product of the principal         *)
(* ideles and a compact set (the local lemma IDELE_NORM_BAND_CLASS_COMPACT   *)
(* of IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_FINITE before the passage to the    *)
(* idele classes).                                                           *)
(* ------------------------------------------------------------------------- *)

let IDELE_NORM_BAND_COMPACT_COVER =
  let lemma = prove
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
        ASM_SIMP_TAC[RING_MUL_LINV; RING_MUL_LID]]]) in
  prove
   (`!(k:A ring) a b.
        number_field k /\ &0 < a
        ==> ?q. compact_in (idele_topology k) q /\
                !x. ring_unit (adele_ring k) x /\
                    a <= idele_norm k x /\ idele_norm k x <= b
                    ==> ?p y. p IN principal_ideles k /\ y IN q /\
                              ring_mul (adele_ring k) p y = x`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(X_CHOOSE_THEN `w:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool` STRIP_ASSUME_TAC
      o
      MATCH_MP NORM_ONE_IDELE_COMPACT_COVER) THEN
    FIRST_ASSUM(X_CHOOSE_THEN `s:real->((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` STRIP_ASSUME_TAC o
      MATCH_MP IDELE_NORM_CONTINUOUS_SECTION) THEN
    SUBGOAL_THEN
     `!r. &0 < r ==> ring_unit (adele_ring k)
       ((s:real->((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) r)`
    ASSUME_TAC THENL
     [X_GEN_TAC `r:real` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [group_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; UNIT_GROUP; IN_ELIM_THM] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
      ASM_SIMP_TAC[UNIT_GROUP; SUBSET; IN_ELIM_THM; FIELD_UNIT;
                   FIELD_REAL_RING; REAL_RING_CLAUSES; IN_UNIV;
                   REAL_LT_IMP_NZ];
      ALL_TAC] THEN
    EXISTS_TAC
     `group_setmul (unit_group(adele_ring k))
                   (IMAGE (s:real->((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
                (real_interval[a,b])) w` THEN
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
    X_GEN_TAC `x:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN STRIP_TAC THEN
    ABBREV_TAC `t = idele_norm k (x:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))` THEN
    SUBGOAL_THEN `&0 < (t:real)` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC
     `y = ring_mul (adele_ring k)
            (ring_inv (adele_ring k) ((s:real->((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) t)) x` THEN
    SUBGOAL_THEN `(x:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
      ring_carrier(adele_ring k)` ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_unit]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_unit (adele_ring k) (y:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) /\ idele_norm k y =
       &1`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `ring_unit (adele_ring k) (y:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))` ASSUME_TAC THENL
       [EXPAND_TAC "y" THEN ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV];
        ASM_REWRITE_TAC[]] THEN
      SUBGOAL_THEN
       `ring_mul (adele_ring k) y ((s:real->((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) t) = x`
      ASSUME_TAC THENL
       [EXPAND_TAC "y" THEN
        MP_TAC(ISPECL [`adele_ring(k:A ring)`;
          `(s:real->((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) t`;
                       `(s:real->((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) t`;
                `x:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] lemma) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `y:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `(s:real->((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) t`]
        IDELE_NORM_MUL) THEN
      ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `&0 < (t:real)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`) THEN ASM_REWRITE_TAC[]
      THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `adele_map k (c:A) IN principal_ideles k` ASSUME_TAC THENL
     [REWRITE_TAC[principal_ideles; IN_IMAGE; IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPEC `k:A ring` PRINCIPAL_IDELES_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_unit (adele_ring k) (adele_map k (c:A))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_ADELE_MAP]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`ring_inv (adele_ring k) (adele_map k (c:A))`;
      `ring_mul (adele_ring k) ((s:real->((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) t)
         (ring_mul (adele_ring k) (adele_map k (c:A)) y)`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
        GEN_REWRITE_RULE I [subgroup_of]) THEN
      REWRITE_TAC[UNIT_GROUP] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[group_setmul; UNIT_GROUP; IN_ELIM_THM; IN_IMAGE;
                  IN_REAL_INTERVAL] THEN
      ASM_SMT_TAC[];
      EXPAND_TAC "y" THEN
      MP_TAC(ISPECL [`adele_ring(k:A ring)`; `adele_map k (c:A)`;
                     `(s:real->((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) t`;
                `x:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] lemma) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]]);;

(* ------------------------------------------------------------------------- *)
(* Topology again. A continuous map on a product is uniformly close to its   *)
(* value at x0 over a compact set of second arguments, for x near x0; the    *)
(* same for a finite family of maps. (The first is the tube lemma step of    *)
(* CONTINUOUS_MAP_PARAMETRIC_INTEGRAL_COMPACT_CARRIER,                       *)
(* FLT/spectralcuspintegral.ml.)                                             *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_PROD_UNIFORM_COMPACT = prove
 (`!(top:A topology) (top':B topology) (h:A#B->real^N) q x0 e.
        continuous_map (prod_topology top top',euclidean) h /\
        compact_in top' q /\ x0 IN topspace top /\ &0 < e
        ==> ?u. open_in top u /\ x0 IN u /\
                !x y. x IN u /\ y IN q ==> norm(h(x,y) - h(x0,y)) < e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`top:A topology`; `top':B topology`; `x0:A`; `q:B->bool`;
    `{z | z IN topspace(prod_topology (top:A topology) (top':B topology)) /\
          (\z. (h:A#B->real^N) z - h(x0,SND z)) z IN ball(vec 0,e)}`]
   TUBE_LEMMA_RIGHT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `euclidean:(real^N)topology` THEN
      REWRITE_TAC[GSYM OPEN_IN; OPEN_BALL] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(\z:A#B. (h:A#B->real^N)(x0,SND z)) =
                    h o (\z. (x0,SND z))` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `prod_topology (top:A topology) (top':B topology)` THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_CONST;
                      CONTINUOUS_MAP_SND; ETA_AX; TOPSPACE_PROD_TOPOLOGY;
                      CROSS_EQ_EMPTY] THEN
      REWRITE_TAC[CONTINUOUS_MAP_SND; GSYM ETA_AX];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_CROSS; IN_SING; IN_ELIM_THM;
                  TOPSPACE_PROD_TOPOLOGY; IN_CROSS] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_SUB_REFL; CENTRE_IN_BALL]
      THEN ASM_MESON_TAC[COMPACT_IN_SUBSET_TOPSPACE; SUBSET]];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_CROSS; IN_ELIM_THM; IN_BALL_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A->bool` (X_CHOOSE_THEN `v:B->bool`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `u:A->bool` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:B`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `y:B`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]]);;

let CONTINUOUS_MAP_PROD_UNIFORM_COMPACT_FINITE = prove
 (`!(top:A topology) (top':B topology) (hf:C->A#B->real^N) q x0 e t.
        FINITE t /\
        (!c. c IN t
             ==> continuous_map (prod_topology top top',euclidean) (hf c)) /\
        compact_in top' q /\ x0 IN topspace top /\ &0 < e
        ==> ?u. open_in top u /\ x0 IN u /\
                !c x y. c IN t /\ x IN u /\ y IN q
                        ==> norm(hf c (x,y) - hf c (x0,y)) < e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`t:C->bool`,`t:C->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REPEAT DISCH_TAC THEN EXISTS_TAC `topspace top:A->bool` THEN
    ASM_REWRITE_TAC[OPEN_IN_TOPSPACE; NOT_IN_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c0:C`; `t:C->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REPEAT DISCH_TAC THEN
  REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u1:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`top:A topology`; `top':B topology`; `(hf:C->A#B->real^N) c0`;
    `q:B->bool`; `x0:A`; `e:real`] CONTINUOUS_MAP_PROD_UNIFORM_COMPACT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u2:A->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `u1 INTER u2:A->bool` THEN
  ASM_SIMP_TAC[OPEN_IN_INTER] THEN ASM_REWRITE_TAC[IN_INTER; IN_INSERT] THEN
  MAP_EVERY X_GEN_TAC [`c:C`; `x:A`; `y:B`] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  STRIP_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An iterated integral of a finite sum.                                     *)
(* ------------------------------------------------------------------------- *)

let ORBI_INTEGRAL_EQ = prove
 (`!(m:A measure_space) (f:A->real^N) h.
        (!x. x IN measure_carrier m ==> f x = h x)
        ==> measure_integral m f = measure_integral m h`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP MEASURE_INTEGRAL_EQ_ON) THEN SIMP_TAC[]);;

let MEASURE_INTEGRAL_ITERATED_VSUM = prove
 (`!(m1:A measure_space) (m2:B measure_space) (hf:J->A->B->real^N) t.
        FINITE t /\
        (!j x. j IN t /\ x IN measure_carrier m1
               ==> measure_integrable m2 (hf j x)) /\
        (!j. j IN t
             ==> measure_integrable m1 (\x. measure_integral m2 (hf j x)))
        ==> measure_integral m1
              (\x. measure_integral m2 (\z. vsum t (\j. hf j x z))) =
            vsum t (\j. measure_integral m1
                          (\x. measure_integral m2 (hf j x)))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `measure_integral m1
      (\x:A. vsum t (\j:J. measure_integral m2
                              ((hf:J->A->B->real^N) j x)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ORBI_INTEGRAL_EQ THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`m2:B measure_space`; `\j:J. (hf:J->A->B->real^N) j x`; `t:J->bool`]
     MEASURE_INTEGRAL_VSUM) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL
     [`m1:A measure_space`;
      `\(j:J) (x:A). measure_integral m2 ((hf:J->A->B->real^N) j x)`;
      `t:J->bool`] MEASURE_INTEGRAL_VSUM) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The adelic kernel summed over a set of matrices.                          *)
(* The definition without its lets and with the group operations of GL_2     *)
(* of the adeles; a bijection of the index sets that respects the terms      *)
(* gives equal kernels; the kernel of a finite sum of functions with         *)
(* finite supports is the sum of the kernels.                                *)
(* ------------------------------------------------------------------------- *)

let ADELIC_KERNEL_ON_EXPAND = prove
 (`!(k:A ring) s (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) x y.
        adelic_kernel_on k s f x y =
        if FINITE {c | c IN s /\ c IN group_carrier(general_linear_group k) /\
                       ~(f(group_mul (general_linear_group(adele_ring k))
                (group_mul (general_linear_group(adele_ring k)) (group_inv
                (general_linear_group(adele_ring k)) x) (ring_matrix_map
                (adele_map k) c)) y) = Cx(&0))}
        then vsum {c | c IN s /\ c IN group_carrier(general_linear_group k) /\
                       ~(f(group_mul (general_linear_group(adele_ring k))
                (group_mul (general_linear_group(adele_ring k)) (group_inv
                (general_linear_group(adele_ring k)) x) (ring_matrix_map
                (adele_map k) c)) y) = Cx(&0))}
                  (\c. f(group_mul (general_linear_group(adele_ring k))
                (group_mul (general_linear_group(adele_ring k)) (group_inv
                (general_linear_group(adele_ring k)) x) (ring_matrix_map
                (adele_map k) c)) y))
        else Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[adelic_kernel_on] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP]);;

let ADELIC_KERNEL_ON_REINDEX = prove
 (`!(k:A ring) s s2 (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) x y x2 y2
   (p:A^2^2->A^2^2).
        (!c. c IN s /\ c IN group_carrier(general_linear_group k)
             ==> p c IN s2 /\ p c IN group_carrier(general_linear_group k)) /\
        (!c d. c IN s /\ c IN group_carrier(general_linear_group k) /\
               d IN s /\ d IN group_carrier(general_linear_group k) /\
               p c = p d
               ==> c = d) /\
        (!d. d IN s2 /\ d IN group_carrier(general_linear_group k)
             ==> ?c. c IN s /\ c IN group_carrier(general_linear_group k) /\
                     p c = d) /\
        (!c. c IN s /\ c IN group_carrier(general_linear_group k)
             ==> f(group_mul (general_linear_group(adele_ring k)) (group_mul
               (general_linear_group(adele_ring k)) (group_inv
               (general_linear_group(adele_ring k)) x2) (ring_matrix_map
               (adele_map k) (p c))) y2) = f(group_mul
               (general_linear_group(adele_ring k)) (group_mul
               (general_linear_group(adele_ring k)) (group_inv
               (general_linear_group(adele_ring k)) x) (ring_matrix_map
               (adele_map k) c)) y))
        ==> adelic_kernel_on k s2 f x2 y2 = adelic_kernel_on k s f x y`,
  INTRO_TAC "!k s s2 f x y x2 y2 p; into inj surj eq" THEN
  REWRITE_TAC[ADELIC_KERNEL_ON_EXPAND] THEN
  ABBREV_TAC
   `u = {c:A^2^2 | c IN s /\ c IN group_carrier(general_linear_group k) /\
                   ~((f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)(group_mul
                (general_linear_group(adele_ring k)) (group_mul
                (general_linear_group(adele_ring k)) (group_inv
                (general_linear_group(adele_ring k)) x) (ring_matrix_map
                (adele_map k) c)) y) = Cx(&0))}` THEN
  SUBGOAL_THEN
   `{d:A^2^2 | d IN s2 /\ d IN group_carrier(general_linear_group k) /\
               ~((f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)(group_mul
                (general_linear_group(adele_ring k)) (group_mul
                (general_linear_group(adele_ring k)) (group_inv
                (general_linear_group(adele_ring k)) x2) (ring_matrix_map
                (adele_map k) d)) y2) = Cx(&0))} =
    IMAGE (p:A^2^2->A^2^2) u`
  SUBST1_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `d:A^2^2` THEN EQ_TAC THENL
     [STRIP_TAC THEN USE_THEN "surj" (MP_TAC o SPEC `d:A^2^2`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:A^2^2` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `c:A^2^2` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "eq" (MP_TAC o SPEC `c:A^2^2`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `c:A^2^2`
       (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
      USE_THEN "into" (MP_TAC o SPEC `c:A^2^2`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "eq" (MP_TAC o SPEC `c:A^2^2`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c d:A^2^2. c IN u /\ d IN u /\ (p:A^2^2->A^2^2) c = p d ==> c = d`
  ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:A^2^2->A^2^2`; `u:(A^2^2)->bool`]
        FINITE_IMAGE_INJ_EQ) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`p:A^2^2->A^2^2`;
    `\c:A^2^2. (f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)(group_mul
      (general_linear_group(adele_ring k)) (group_mul
      (general_linear_group(adele_ring k)) (group_inv
      (general_linear_group(adele_ring k)) x2) (ring_matrix_map (adele_map k)
      c)) y2)`;
    `u:(A^2^2)->bool`] VSUM_IMAGE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN
  EXPAND_TAC "u" THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
  REPEAT STRIP_TAC THEN USE_THEN "eq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let ADELIC_KERNEL_ON_VSUM = prove
 (`!(k:A ring) s (fj:J->(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) t x y.
        FINITE t /\
        (!j. j IN t
             ==> FINITE {c | c IN group_carrier(general_linear_group k) /\
                             ~(fj j (group_mul (general_linear_group(adele_ring
                k)) (group_mul (general_linear_group(adele_ring k)) (group_inv
                (general_linear_group(adele_ring k)) x) (ring_matrix_map
                (adele_map k) c)) y) = Cx(&0))})
        ==> adelic_kernel_on k s (\w. vsum t (\j. fj j w)) x y =
            vsum t (\j. adelic_kernel_on k s (fj j) x y)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `uu = {c:A^2^2 | c IN s /\ c IN group_carrier(general_linear_group k) /\
                    ?j:J. j IN t /\
                          ~((fj:J->(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
                j (group_mul (general_linear_group(adele_ring k)) (group_mul
                (general_linear_group(adele_ring k)) (group_inv
                (general_linear_group(adele_ring k)) x) (ring_matrix_map
                (adele_map k) c)) y) =
                            Cx(&0))}` THEN
  SUBGOAL_THEN `FINITE (uu:(A^2^2)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `UNIONS (IMAGE (\j:J. {c:A^2^2 |
                 c IN group_carrier(general_linear_group k) /\
                 ~((fj:J->(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
                j (group_mul (general_linear_group(adele_ring k)) (group_mul
                (general_linear_group(adele_ring k)) (group_inv
                (general_linear_group(adele_ring k)) x) (ring_matrix_map
                (adele_map k) c)) y) = Cx(&0))}) t)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE];
      EXPAND_TAC "uu" THEN
      REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j:J. j IN t
          ==> adelic_kernel_on k s ((fj:J->(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) j)
            x y =
              vsum uu (\c. fj j (group_mul (general_linear_group(adele_ring k))
                (group_mul (general_linear_group(adele_ring k)) (group_inv
                (general_linear_group(adele_ring k)) x) (ring_matrix_map
                (adele_map k) c)) y))`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:J` THEN DISCH_TAC THEN
    REWRITE_TAC[ADELIC_KERNEL_ON_EXPAND] THEN
    SUBGOAL_THEN
     `{c:A^2^2 | c IN s /\ c IN group_carrier(general_linear_group k) /\
                 ~((fj:J->(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
                j (group_mul (general_linear_group(adele_ring k)) (group_mul
                (general_linear_group(adele_ring k)) (group_inv
                (general_linear_group(adele_ring k)) x) (ring_matrix_map
                (adele_map k) c)) y) = Cx(&0))}
      SUBSET uu`
    ASSUME_TAC THENL
     [EXPAND_TAC "uu" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `c:A^2^2` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `j:J` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `FINITE {c:A^2^2 | c IN s /\
                        c IN group_carrier(general_linear_group k) /\
                        ~((fj:J->(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
                j (group_mul (general_linear_group(adele_ring k)) (group_mul
                (general_linear_group(adele_ring k)) (group_inv
                (general_linear_group(adele_ring k)) x) (ring_matrix_map
                (adele_map k) c)) y) = Cx(&0))}`
     (fun th -> REWRITE_TAC[th]) THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `uu:(A^2^2)->bool` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_SUPERSET THEN
    ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "uu" THEN REWRITE_TAC[IN_ELIM_THM; COMPLEX_VEC_0] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum t (\j:J. adelic_kernel_on k s ((fj:J->(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) j) x y) =
    vsum t (\j. vsum uu (\c. fj j (group_mul (general_linear_group(adele_ring
      k)) (group_mul (general_linear_group(adele_ring k)) (group_inv
      (general_linear_group(adele_ring k)) x) (ring_matrix_map (adele_map k)
      c)) y)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ADELIC_KERNEL_ON_EXPAND] THEN
  SUBGOAL_THEN
   `{c:A^2^2 | c IN s /\ c IN group_carrier(general_linear_group k) /\
               ~(vsum t (\j:J. (fj:J->(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
                j (group_mul (general_linear_group(adele_ring k)) (group_mul
                (general_linear_group(adele_ring k)) (group_inv
                (general_linear_group(adele_ring k)) x) (ring_matrix_map
                (adele_map k) c)) y)) =
                 Cx(&0))}
    SUBSET uu`
  ASSUME_TAC THENL
   [EXPAND_TAC "uu" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `c:A^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`] THEN
    DISCH_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    MATCH_MP_TAC VSUM_EQ_0 THEN ASM_SIMP_TAC[COMPLEX_VEC_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {c:A^2^2 | c IN s /\ c IN group_carrier(general_linear_group k) /\
                      ~(vsum t (\j:J. (fj:J->(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
                j
                                        (group_mul
                (general_linear_group(adele_ring k)) (group_mul
                (general_linear_group(adele_ring k)) (group_inv
                (general_linear_group(adele_ring k)) x) (ring_matrix_map
                (adele_map k) c)) y)) = Cx(&0))}`
   (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `uu:(A^2^2)->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum uu (\c:A^2^2. vsum t (\j:J. (fj:J->(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) j
                                       (group_mul
                (general_linear_group(adele_ring k)) (group_mul
                (general_linear_group(adele_ring k)) (group_inv
                (general_linear_group(adele_ring k)) x) (ring_matrix_map
                (adele_map k) c)) y)))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_SUPERSET THEN
    ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "uu" THEN REWRITE_TAC[IN_ELIM_THM; COMPLEX_VEC_0] THEN
    SMT_TAC[];
    MP_TAC(ISPECL
     [`\(c:A^2^2) (j:J). (fj:J->(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) j
       (group_mul (general_linear_group(adele_ring k)) (group_mul
       (general_linear_group(adele_ring k)) (group_inv
       (general_linear_group(adele_ring k)) x) (ring_matrix_map (adele_map k)
       c)) y)`;
      `uu:(A^2^2)->bool`; `t:J->bool`] VSUM_SWAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC]);;

(* ========================================================================= *)
(* PART II. The kernel of a test function along a map tw.                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* GL_2 of the adeles as a group: the matrix operations as group operations  *)
(* (to use GROUP_RULE), homomorphisms induced by ring homomorphisms, and the *)
(* facts on the adelic group of a number field that the proofs use.          *)
(* ------------------------------------------------------------------------- *)

let ORBI_GL_GROUP = prove
 (`(!r:A ring. ring_matrix_1 r:A^N^N = group_id(general_linear_group r)) /\
   (!r:A ring. ring_matrix_inv r =
               group_inv(general_linear_group r:(A^N^N)group)) /\
   (!r:A ring. ring_matrix_mul r =
               group_mul(general_linear_group r:(A^N^N)group))`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP]);;

let ORBI_GL2_HOM = prove
 (`!(r:A ring) (r':B ring) (f:A->B).
        ring_homomorphism(r,r') f
        ==> group_homomorphism
             (general_linear_group r:(A^2^2)group,general_linear_group r')
             (ring_matrix_map f) /\
            (!x:A^2^2. x IN group_carrier(general_linear_group r)
                       ==> ring_matrix_map f x IN
                           group_carrier(general_linear_group r')) /\
            ring_matrix_map f (group_id(general_linear_group r):A^2^2) =
            group_id(general_linear_group r') /\
            (!x:A^2^2. x IN group_carrier(general_linear_group r)
                       ==> ring_matrix_map f
                             (group_inv (general_linear_group r) x) =
                           group_inv (general_linear_group r')
                             (ring_matrix_map f x)) /\
            (!x y:A^2^2.
                 x IN group_carrier(general_linear_group r) /\
                 y IN group_carrier(general_linear_group r)
                 ==> ring_matrix_map f
                       (group_mul (general_linear_group r) x y) =
                     group_mul (general_linear_group r')
                       (ring_matrix_map f x) (ring_matrix_map f y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP
   (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
  SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE]);;

let ORBI_ADELE_GL2 = prove
 (`!k:A ring.
        number_field k
        ==> topological_group (general_linear_group(adele_ring (k:A
          ring)):((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
          (general_linear_topology (adele_ring (k:A ring)) (adele_topology
          k):((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) /\
            topspace (general_linear_topology (adele_ring (k:A ring))
              (adele_topology k):((((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) =
              group_carrier (general_linear_group(adele_ring k)) /\
            locally_compact_space (general_linear_topology (adele_ring (k:A
              ring)) (adele_topology k):((((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology)
              /\
            haar_measure (general_linear_group(adele_ring (k:A
              ring)):((((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
              (general_linear_topology (adele_ring k) (adele_topology k)) (@m.
              haar_measure (general_linear_group(adele_ring k))
              (general_linear_topology (adele_ring k) (adele_topology k)) m) /\
            ring_homomorphism (k,adele_ring k) (adele_map k) /\
            (!c:A^2^2. c IN group_carrier(general_linear_group k)
                       ==> ring_matrix_map (adele_map k) c IN
                           group_carrier (general_linear_group(adele_ring k)))
                /\
            (!c:A^2^2. c IN group_carrier(general_linear_group k)
                       ==> ring_matrix_map (adele_map k)
                             (group_inv (general_linear_group k) c) =
                           group_inv (general_linear_group(adele_ring k))
                (ring_matrix_map (adele_map k) c)) /\
            (!c d:A^2^2.
                 c IN group_carrier(general_linear_group k) /\
                 d IN group_carrier(general_linear_group k)
                 ==> ring_matrix_map (adele_map k)
                       (group_mul (general_linear_group k) c d) =
                     group_mul (general_linear_group(adele_ring k))
                (ring_matrix_map (adele_map k) c)
                                     (ring_matrix_map (adele_map k) d))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `haar_measure (general_linear_group(adele_ring (k:A
    ring)):((((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
    (general_linear_topology (adele_ring k) (adele_topology k)) (@m.
    haar_measure (general_linear_group(adele_ring k)) (general_linear_topology
    (adele_ring k) (adele_topology k)) m)` ASSUME_TAC THENL
   [CONV_TAC SELECT_CONV THEN
    MATCH_MP_TAC EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (k,adele_ring k) (adele_map (k:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_ADELE_MAP;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBI_GL2_HOM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN ASM_SIMP_TAC[]);;

let ORBI_COMPACT_IN_CARRIER = prove
 (`!(r:A ring) top v (x:A^N^N).
        compact_in (general_linear_topology r top) v /\ x IN v
        ==> x IN group_carrier(general_linear_group r)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let ORBI_COMPACT_IN_IDELES = prove
 (`!(k:A ring) q y.
        number_field k /\ compact_in (idele_topology k) q /\ y IN q
        ==> ring_unit (adele_ring k) y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
  ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; SUBSET; IN_ELIM_THM]);;

let ORBI_DET_NORM_POS = prove
 (`!(k:A ring) (y:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
        number_field k /\ y IN group_carrier (general_linear_group(adele_ring
          k))
        ==> &0 < idele_norm k (ring_matrix_det (adele_ring k) y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  STRIP_TAC THEN MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[]);;

let ORBI_DET_NORM_MUL = prove
 (`!(k:A ring) (x:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) y.
        number_field k /\
        x IN group_carrier (general_linear_group(adele_ring k)) /\ y IN
          group_carrier (general_linear_group(adele_ring k))
        ==> idele_norm k (ring_matrix_det (adele_ring k)
                           (group_mul (general_linear_group(adele_ring k)) x
                y)) =
            idele_norm k (ring_matrix_det (adele_ring k) x) *
            idele_norm k (ring_matrix_det (adele_ring k) y)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  MATCH_MP_TAC IDELE_NORM_DET_RING_MATRIX_MUL THEN ASM_REWRITE_TAC[]);;

let ORBI_DET_NORM_INV = prove
 (`!(k:A ring) (y:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
        number_field k /\ y IN group_carrier (general_linear_group(adele_ring
          k))
        ==> idele_norm k (ring_matrix_det (adele_ring k) y) *
            idele_norm k (ring_matrix_det (adele_ring k)
                           (group_inv (general_linear_group(adele_ring k)) y))
                = &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`; `group_inv
    (general_linear_group(adele_ring (k:A ring)):((((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) y`]
        ORBI_DET_NORM_MUL) THEN
  ASM_SIMP_TAC[GROUP_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GROUP_MUL_RINV; IDELE_NORM_DET_GROUP_ID]);;

(* ------------------------------------------------------------------------- *)
(* The rational points that meet a compact set, uniformly over two compact   *)
(* sets of arguments (ADELE_GL2_GLOBAL_POINTS_COMPACT_FINITE for the compact *)
(* set v c w^-1).                                                            *)
(* ------------------------------------------------------------------------- *)

let ORBI_GLOBAL_POINTS_FINITE = prove
 (`!(k:A ring) c v w.
        number_field k /\
        compact_in (general_linear_topology (adele_ring (k:A ring))
          (adele_topology k):((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) c /\
          compact_in (general_linear_topology (adele_ring (k:A ring))
          (adele_topology k):((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) v /\
          compact_in (general_linear_topology (adele_ring (k:A ring))
          (adele_topology k):((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) w
        ==> FINITE {q:A^2^2 | q IN group_carrier(general_linear_group k) /\
                              ?x y. x IN v /\ y IN w /\ group_mul
                (general_linear_group(adele_ring k)) (group_mul
                (general_linear_group(adele_ring k)) (group_inv
                (general_linear_group(adele_ring k)) x) (ring_matrix_map
                (adele_map k) q)) y IN c}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBI_ADELE_GL2) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `group_setmul (general_linear_group(adele_ring (k:A
      ring)):((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
      (group_setmul (general_linear_group(adele_ring k)) v c)
                  (IMAGE (group_inv (general_linear_group(adele_ring k))) w)`;
    `group_id (general_linear_group(adele_ring (k:A
      ring)):((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`; `group_id
      (general_linear_group(adele_ring (k:A ring)):((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`]
   ADELE_GL2_GLOBAL_POINTS_COMPACT_FINITE) THEN
  ASM_REWRITE_TAC[GROUP_ID; ORBI_GL_GROUP] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC COMPACT_IN_GROUP_SETMUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC COMPACT_IN_GROUP_SETMUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `(general_linear_topology
        (adele_ring (k:A ring)) (adele_topology k):((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology)` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `topological_group (general_linear_group(adele_ring (k:A
        ring)):((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
        (general_linear_topology (adele_ring (k:A ring)) (adele_topology
        k):((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology)` THEN
      SIMP_TAC[topological_group]];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[FINITE_SUBSET]
   `!s t:(A^2^2)->bool. s SUBSET t ==> FINITE t ==> FINITE s`) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `q:A^2^2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` (X_CHOOSE_THEN
     `y:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`
     STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
     (general_linear_group(adele_ring k)) /\
    (y:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
      (general_linear_group(adele_ring k)) /\
    ring_matrix_map (adele_map k) (q:A^2^2) IN group_carrier
      (general_linear_group(adele_ring (k:A ring)):((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC ORBI_COMPACT_IN_CARRIER THEN
    EXISTS_TAC `adele_topology (k:A ring)` THENL
     [EXISTS_TAC `v:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`; EXISTS_TAC
       `w:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID; GROUP_MUL_RID] THEN
  REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC
   [`group_mul (general_linear_group(adele_ring (k:A
     ring)):((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) x (group_mul
     (general_linear_group(adele_ring k)) (group_mul
     (general_linear_group(adele_ring k)) (group_inv
     (general_linear_group(adele_ring k)) x) (ring_matrix_map (adele_map k) q))
     y)`; `group_inv (general_linear_group(adele_ring (k:A
     ring)):((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) y`] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`; `group_mul
     (general_linear_group(adele_ring k)) (group_mul
     (general_linear_group(adele_ring k)) (group_inv
     (general_linear_group(adele_ring k)) x) (ring_matrix_map (adele_map k) q))
     y:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC(GROUP_RULE
     `!G x y a:A.
          x IN group_carrier G /\ y IN group_carrier G /\
          a IN group_carrier G
          ==> a = group_mul G
                    (group_mul G x
                      (group_mul G (group_mul G (group_inv G x) a) y))
                    (group_inv G y)`) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The map tw takes GL_2 x ideles into GL_2; on compact sets v, w of         *)
(* arguments the kernel over ANY set s of matrices is the sum of the terms   *)
(* of a fixed finite set of rational matrices.                               *)
(* ------------------------------------------------------------------------- *)

let ORBI_TW_CARRIER = prove
 (`!(k:A ring) (tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) x z.
        number_field k /\ continuous_map (prod_topology
          (general_linear_topology (adele_ring k) (adele_topology k))
          (idele_topology k),general_linear_topology (adele_ring k)
          (adele_topology k)) (\p:(((A->complex)->complex)#
 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2#((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool). tw (FST p) (SND p))
          /\
        x IN group_carrier (general_linear_group(adele_ring k)) /\ ring_unit
          (adele_ring k) z
        ==> tw x z IN group_carrier (general_linear_group(adele_ring k))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_PROD_TOPOLOGY;
              TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  DISCH_THEN(MP_TAC o SPEC `(x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2),
    (z:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`) THEN
  ASM_SIMP_TAC[IN_CROSS; TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM]);;

let ORBI_KERNEL_LOCAL_SUM = prove
 (`!(k:A ring) (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
   (tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) v w.
        number_field k /\ continuous_map (general_linear_topology (adele_ring
          k) (adele_topology k),euclidean) f /\ (?c. compact_in
          (general_linear_topology (adele_ring k) (adele_topology k)) c /\ !x.
          ~(x IN c) ==> f x = Cx(&0)) /\ continuous_map (prod_topology
          (general_linear_topology (adele_ring k) (adele_topology k))
          (idele_topology k),general_linear_topology (adele_ring k)
          (adele_topology k)) (\p:(((A->complex)->complex)#
 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2#((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool). tw (FST p) (SND p))
          /\
        compact_in (general_linear_topology (adele_ring k) (adele_topology k))
          v /\ compact_in (idele_topology k) w
        ==> ?fz. FINITE fz /\
                 fz SUBSET group_carrier(general_linear_group k) /\
                 !s x z. x IN v /\ z IN w
                         ==> adelic_kernel_on k s f x (tw x z) =
                             vsum {c | c IN fz /\ c IN s}
                                  (\c. f(group_mul
                (general_linear_group(adele_ring k)) (group_mul
                (general_linear_group(adele_ring k)) (group_inv
                (general_linear_group(adele_ring k)) x) (ring_matrix_map
                (adele_map k) c)) (tw x z)))`,
  INTRO_TAC "!k f tw v w; nf fc (@cs. csc supp) twc vc wc" THEN
  ABBREV_TAC
   `wy = IMAGE (\p:(((A->complex)->complex)#
 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2#((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool).
                   (tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) (FST p)
                (SND p))
               (v CROSS w)` THEN
  SUBGOAL_THEN `compact_in (general_linear_topology (adele_ring (k:A ring))
    (adele_topology k):((((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology)
    (wy:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)` ASSUME_TAC
    THENL
   [EXPAND_TAC "wy" THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `prod_topology (general_linear_topology (adele_ring (k:A ring))
      (adele_topology k):((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology)
      (idele_topology (k:A ring))` THEN
    ASM_REWRITE_TAC[COMPACT_IN_CROSS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `cs:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
    `v:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
                 `wy:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`]
                ORBI_GLOBAL_POINTS_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `fz = {q:A^2^2 | q IN group_carrier(general_linear_group k) /\
                    ?x y. x IN v /\ y IN (wy:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool) /\
                          group_mul (general_linear_group(adele_ring k))
                (group_mul (general_linear_group(adele_ring k)) (group_inv
                (general_linear_group(adele_ring k)) x) (ring_matrix_map
                (adele_map k) q)) y IN (cs:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)}`
                THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(fz:(A^2^2)->bool) SUBSET group_carrier(general_linear_group k)`
  ASSUME_TAC THENL
   [EXPAND_TAC "fz" THEN SIMP_TAC[SUBSET; IN_ELIM_THM]; ALL_TAC] THEN
  EXISTS_TAC `fz:(A^2^2)->bool` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`s:(A^2^2)->bool`; `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `z:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
  STRIP_TAC THEN REWRITE_TAC[ADELIC_KERNEL_ON_EXPAND] THEN
  ABBREV_TAC
   `u = {c:A^2^2 | c IN s /\ c IN group_carrier(general_linear_group k) /\
                   ~((f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)(group_mul
                (general_linear_group(adele_ring k)) (group_mul
                (general_linear_group(adele_ring k)) (group_inv
                (general_linear_group(adele_ring k)) x) (ring_matrix_map
                (adele_map k) c)) (tw x (z:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)))) =
                     Cx(&0))}` THEN
  SUBGOAL_THEN `(u:(A^2^2)->bool) SUBSET {c | c IN fz /\ c IN s}`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["u"; "fz"] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `c:A^2^2` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC
     [`x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
       `(tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) x z`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "wy" THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `(x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2),
        (z:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))` THEN
      ASM_REWRITE_TAC[IN_CROSS];
      MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
      USE_THEN "supp" (fun th -> DISCH_THEN(MP_TAC o MATCH_MP th)) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (u:(A^2^2)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{c:A^2^2 | c IN fz /\ c IN s}` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `fz:(A^2^2)->bool` THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC VSUM_SUPERSET THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "u" THEN REWRITE_TAC[IN_ELIM_THM; COMPLEX_VEC_0] THEN
  X_GEN_TAC `c:A^2^2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  SUBGOAL_THEN `(c:A^2^2) IN group_carrier(general_linear_group k)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Continuity of the terms on GL_2 x ideles and of the kernel in the idele.  *)
(* ------------------------------------------------------------------------- *)

let ORBI_TERM_CONTINUOUS = prove
 (`!(k:A ring) (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
   (tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) c.
        number_field k /\
        continuous_map ((general_linear_topology (adele_ring (k:A ring))
          (adele_topology k):((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology),euclidean)
          f /\ continuous_map (prod_topology (general_linear_topology
          (adele_ring k) (adele_topology k)) (idele_topology
          k),general_linear_topology (adele_ring k) (adele_topology k))
          (\p:(((A->complex)->complex)#
 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2#((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool). tw (FST p) (SND p))
          /\
        c IN group_carrier(general_linear_group k)
        ==> continuous_map
             (prod_topology (general_linear_topology (adele_ring k)
               (adele_topology k)) (idele_topology k),euclidean)
             (\p. f(group_mul (general_linear_group(adele_ring k)) (group_mul
               (general_linear_group(adele_ring k)) (group_inv
               (general_linear_group(adele_ring k)) (FST p)) (ring_matrix_map
               (adele_map k) c)) (tw (FST p) (SND p))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBI_ADELE_GL2) THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM o_DEF] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `(general_linear_topology
    (adele_ring (k:A ring)) (adele_topology k):((((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology)` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
    ASM_REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_FST];
    REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN DISJ2_TAC THEN
    ASM_SIMP_TAC[]]);;

let ORBI_KERNEL_CONTINUOUS_IDELE = prove
 (`!(k:A ring) (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
   (tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) s x.
        number_field k /\ continuous_map (general_linear_topology (adele_ring
          k) (adele_topology k),euclidean) f /\ (?c. compact_in
          (general_linear_topology (adele_ring k) (adele_topology k)) c /\ !x.
          ~(x IN c) ==> f x = Cx(&0)) /\ continuous_map (prod_topology
          (general_linear_topology (adele_ring k) (adele_topology k))
          (idele_topology k),general_linear_topology (adele_ring k)
          (adele_topology k)) (\p:(((A->complex)->complex)#
 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2#((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool). tw (FST p) (SND p))
          /\
        x IN group_carrier (general_linear_group(adele_ring k))
        ==> continuous_map (idele_topology k,euclidean)
                           (\z. adelic_kernel_on k s f x (tw x z))`,
  INTRO_TAC "!k f tw s x; nf fc cs twc xg" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBI_ADELE_GL2) THEN
  MATCH_MP_TAC CONTINUOUS_MAP_LOCALLY_EQ THEN
  X_GEN_TAC `z0:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN DISCH_TAC THEN
  MP_TAC(SPEC `k:A ring` LOCALLY_COMPACT_SPACE_IDELE_TOPOLOGY) THEN
  ASM_REWRITE_TAC[locally_compact_space] THEN
  DISCH_THEN(MP_TAC o SPEC `z0:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`) THEN ASM_REWRITE_TAC[]
    THEN
  DISCH_THEN(X_CHOOSE_THEN `u:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`
   (X_CHOOSE_THEN `w:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool` STRIP_ASSUME_TAC))
     THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
     `tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `{x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2}`;
      `w:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`]
      ORBI_KERNEL_LOCAL_SUM) THEN
  ASM_REWRITE_TAC[COMPACT_IN_SING] THEN
  DISCH_THEN(X_CHOOSE_THEN `fz:(A^2^2)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "rep")))) THEN
  MAP_EVERY EXISTS_TAC
   [`u:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`;
    `\z:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool). vsum {c:A^2^2 | c IN fz
      /\ c IN s}
                    (\c. (f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)(group_mul
                (general_linear_group(adele_ring k)) (group_mul
                (general_linear_group(adele_ring k)) (group_inv
                (general_linear_group(adele_ring k)) x) (ring_matrix_map
                (adele_map k) c)) (tw x z)))`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
    MATCH_MP_TAC CONTINUOUS_MAP_VSUM THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `fz:(A^2^2)->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `c:A^2^2` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(\z:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool).
       (f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)(group_mul
       (general_linear_group(adele_ring k)) (group_mul
       (general_linear_group(adele_ring k)) (group_inv
       (general_linear_group(adele_ring k)) x) (ring_matrix_map (adele_map k)
       c)) (tw x z))) =
      (\p. f(group_mul (general_linear_group(adele_ring k)) (group_mul
        (general_linear_group(adele_ring k)) (group_inv
        (general_linear_group(adele_ring k)) (FST p)) (ring_matrix_map
        (adele_map k) c)) (tw (FST p) (SND p)))) o (\z. (x,z))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `prod_topology (general_linear_topology (adele_ring (k:A ring))
      (adele_topology k):((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology)
      (idele_topology (k:A ring))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_ID;
                  CONTINUOUS_MAP_CONST] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC ORBI_TERM_CONTINUOUS THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `z:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN DISCH_TAC THEN
    USE_THEN "rep" MATCH_MP_TAC THEN REWRITE_TAC[IN_SING] THEN
    FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Scaling the idele by a principal idele replaces the index set s by its    *)
(* image under multiplication by a scalar matrix: no invariance of s is      *)
(* needed.                                                                   *)
(* ------------------------------------------------------------------------- *)

let ORBI_KERNEL_SCALE = prove
 (`!(k:A ring) (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
   (tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) s p.
        number_field k /\ continuous_map (prod_topology
          (general_linear_topology (adele_ring k) (adele_topology k))
          (idele_topology k),general_linear_topology (adele_ring k)
          (adele_topology k)) (\p:(((A->complex)->complex)#
 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2#((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool). tw (FST p) (SND p))
          /\ (!a. ring_unit k a ==> ?b. ring_unit k b /\
          !(x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) z. x IN
          group_carrier(general_linear_group(adele_ring k)) /\ ring_unit
          (adele_ring k) z ==> tw x (ring_mul (adele_ring k) (adele_map k a) z)
          = group_mul (general_linear_group(adele_ring k)) (ring_matrix_map
          (adele_map k) (ring_matrix_scalar k b)) (tw x z)) /\
        p IN principal_ideles k
        ==> ?s2. !x z. x IN group_carrier (general_linear_group(adele_ring k))
          /\
                       ring_unit (adele_ring k) z
                       ==> adelic_kernel_on k s f x
                             (tw x (ring_mul (adele_ring k) p z)) =
                           adelic_kernel_on k s2 f x (tw x z)`,
  INTRO_TAC "!k f tw s p; nf twc tws pr" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBI_ADELE_GL2) THEN
  USE_THEN "pr" MP_TAC THEN
  REWRITE_TAC[principal_ideles; IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  USE_THEN "tws" (MP_TAC o SPEC `a:A`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sc"))) THEN
  SUBGOAL_THEN
   `ring_matrix_scalar k (b:A):A^2^2 IN
    group_carrier(general_linear_group k)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR]; ALL_TAC] THEN
  ABBREV_TAC `sb = ring_matrix_scalar k (b:A):A^2^2` THEN
  EXISTS_TAC
   `IMAGE (\c:A^2^2. group_mul (general_linear_group k) c sb)
          {c | c IN s /\ c IN group_carrier(general_linear_group k)}` THEN
  MAP_EVERY X_GEN_TAC [`x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `z:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN STRIP_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC ADELIC_KERNEL_ON_REINDEX THEN
  EXISTS_TAC `\c:A^2^2. group_mul (general_linear_group k) c (sb:A^2^2)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:A^2^2` THEN STRIP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `c:A^2^2` THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[GROUP_MUL]];
    MAP_EVERY X_GEN_TAC [`c:A^2^2`; `d:A^2^2`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`general_linear_group (k:A ring):(A^2^2)group`;
                   `c:A^2^2`; `d:A^2^2`; `sb:A^2^2`] GROUP_MUL_RCANCEL) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `d:A^2^2` THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `c:A^2^2` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
    EXISTS_TAC `c:A^2^2` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `c:A^2^2` THEN STRIP_TAC THEN AP_TERM_TAC THEN
    USE_THEN "sc" (MP_TAC o SPECL [`x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
      `z:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(GROUP_RULE
     `!G x c b y:A.
          x IN group_carrier G /\ c IN group_carrier G /\
          b IN group_carrier G /\ y IN group_carrier G
          ==> group_mul G (group_mul G (group_inv G x) (group_mul G c b)) y =
              group_mul G (group_mul G (group_inv G x) c)
                          (group_mul G b y)`) THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC ORBI_TW_CARRIER THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Real arithmetic used below.                                               *)
(* ------------------------------------------------------------------------- *)

let ORBI_REAL_SQ_BAND = prove
 (`!a b t. &0 < t /\ a <= t pow 2 /\ t pow 2 <= b
           ==> min a (&1) <= t /\ t <= max b (&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISJ_CASES_TAC(REAL_ARITH `(t:real) <= &1 \/ &1 < t`) THENL
   [SUBGOAL_THEN `(t:real) pow 2 <= t` MP_TAC THENL
     [REWRITE_TAC[REAL_POW_2] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    SUBGOAL_THEN `(t:real) < t pow 2` MP_TAC THENL
     [REWRITE_TAC[REAL_POW_2] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC]]);;

let ORBI_EPS_SPLIT = prove
 (`!n e. &0 < e ==> &0 < e / (&n + &1) /\ &n * e / (&n + &1) <= e`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &n + &1` ASSUME_TAC THENL
   [MP_TAC(SPEC `n:num` REAL_POS) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_DIV] THEN
  SUBGOAL_THEN `e = (&n + &1) * e / (&n + &1)`
   (fun th -> GEN_REWRITE_TAC RAND_CONV [th])
  THENL
   [UNDISCH_TAC `&0 < &n + &1` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
   [REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC]);;

let ORBI_EPS_SCALE = prove
 (`!b r. &0 <= b /\ &0 < r
         ==> &0 < r / (b + &1) /\ b * r / (b + &1) < r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < b + &1` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_DIV] THEN
  SUBGOAL_THEN `r = (b + &1) * r / (b + &1)`
   (fun th -> GEN_REWRITE_TAC RAND_CONV [th])
  THENL
   [UNDISCH_TAC `&0 < b + &1` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LT_RMUL THEN CONJ_TAC THENL
   [REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Bounds: a test function is bounded; the norm of the determinant is        *)
(* bounded above and away from 0 on a compact set; a continuous function on  *)
(* the idele classes is bounded on a norm band.                              *)
(* ------------------------------------------------------------------------- *)

let ORBI_TEST_BOUNDED = prove
 (`!(k:A ring) (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex).
        continuous_map (general_linear_topology (adele_ring k) (adele_topology
          k),euclidean) f /\ (?c. compact_in (general_linear_topology
          (adele_ring k) (adele_topology k)) c /\ !x. ~(x IN c) ==> f x =
          Cx(&0)) ==> ?b. &0 <= b /\ !y. norm(f y) <= b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `cs:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "supp")))) THEN
  MP_TAC(ISPECL [`(general_linear_topology (adele_ring (k:A ring))
    (adele_topology k):((((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology)`;
    `f:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `cs:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`]
        CONTINUOUS_MAP_COMPACT_IN_NORM_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `b:real` (LABEL_TAC "bd"))
  THEN EXISTS_TAC `abs b` THEN REWRITE_TAC[REAL_ABS_POS] THEN
  X_GEN_TAC `y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
  ASM_CASES_TAC `(y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN cs` THENL
   [USE_THEN "bd" (MP_TAC o SPEC `y:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REAL_ARITH_TAC];
    USE_THEN "supp" (MP_TAC o SPEC `y:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_ABS_POS]]);;

let ORBI_SUPPORT_DET_BAND = prove
 (`!(k:A ring) (cs:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool).
        number_field k /\ compact_in (general_linear_topology (adele_ring k)
          (adele_topology k)) cs
        ==> ?a b. &0 < a /\
                  !y. y IN cs
                      ==> a <= idele_norm k (ring_matrix_det (adele_ring k) y)
                /\
                          idele_norm k (ring_matrix_det (adele_ring k) y) <=
                b`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBI_ADELE_GL2) THEN
  SUBGOAL_THEN
   `continuous_map ((general_linear_topology (adele_ring (k:A ring))
     (adele_topology k):((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology),euclidean)
      (\y:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. Cx(idele_norm k
        (ring_matrix_det (adele_ring k) y)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_CX THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_NORM_DET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map ((general_linear_topology (adele_ring (k:A ring))
     (adele_topology k):((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology),euclidean)
      (\y:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. Cx(idele_norm k
        (ring_matrix_det (adele_ring k)
                                    (group_inv (general_linear_group(adele_ring
                k)) y))))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\y:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. Cx(idele_norm k
       (ring_matrix_det (adele_ring k)
                                    (group_inv (general_linear_group(adele_ring
                k)) y)))) =
      (\y. Cx(idele_norm k (ring_matrix_det (adele_ring k) y))) o
      group_inv (general_linear_group(adele_ring (k:A
        ring)):((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC
      `(general_linear_topology (adele_ring (k:A ring)) (adele_topology
      k):((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology)` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `topological_group (general_linear_group(adele_ring (k:A
      ring)):((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
      (general_linear_topology (adele_ring (k:A ring)) (adele_topology
      k):((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology)` THEN
    SIMP_TAC[topological_group];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(general_linear_topology (adele_ring (k:A ring)) (adele_topology
     k):((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology)`;
    `\y:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. Cx(idele_norm k
      (ring_matrix_det (adele_ring k) y))`;
    `cs:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`]
      CONTINUOUS_MAP_COMPACT_IN_NORM_BOUND) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_CX] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:real` (LABEL_TAC "b1")) THEN
  MP_TAC(ISPECL
   [`(general_linear_topology (adele_ring (k:A ring)) (adele_topology
     k):((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology)`;
    `\y:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. Cx(idele_norm k
      (ring_matrix_det (adele_ring k)
                                  (group_inv (general_linear_group(adele_ring
                k)) y)))`;
    `cs:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`]
      CONTINUOUS_MAP_COMPACT_IN_NORM_BOUND) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_CX] THEN
  DISCH_THEN(X_CHOOSE_THEN `b2:real` (LABEL_TAC "b2")) THEN
  MAP_EVERY EXISTS_TAC [`inv(abs b2 + &1)`; `b1:real`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_INV THEN REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
    (general_linear_group(adele_ring k))` ASSUME_TAC THENL
   [MATCH_MP_TAC ORBI_COMPACT_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`adele_topology (k:A ring)`;
      `cs:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] ORBI_DET_NORM_INV)
    THEN
  MP_TAC(ISPECL [`k:A ring`; `y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] ORBI_DET_NORM_POS)
    THEN
  MP_TAC(ISPECL [`k:A ring`; `group_inv (general_linear_group(adele_ring (k:A
    ring)):((((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) y`]
    ORBI_DET_NORM_POS) THEN
  ASM_SIMP_TAC[GROUP_INV] THEN
  REMOVE_THEN "b1" (MP_TAC o SPEC `y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
  REMOVE_THEN "b2" (MP_TAC o SPEC `y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
    ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`idele_norm k (ring_matrix_det (adele_ring k)
                            (group_inv (general_linear_group(adele_ring (k:A
                ring)):((((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
                y))`,`t:real`) THEN
  SPEC_TAC(`idele_norm k (ring_matrix_det (adele_ring k)
    (y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))`,
           `r:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  SUBGOAL_THEN `r = inv t` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_MUL_LINV_UNIQ THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC);;

let ORBI_CHI_BAND_BOUND = prove
 (`!(k:A ring) (chi:((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) lo hi.
        number_field k /\ continuous_map (idele_topology k,euclidean) chi /\
          (!a z. a IN principal_ideles k /\ ring_unit (adele_ring k) z ==>
          chi(ring_mul (adele_ring k) a z) = chi z) /\ &0 < lo
        ==> ?b. &0 <= b /\
                !z. ring_unit (adele_ring k) z /\ lo <= idele_norm k z /\
                idele_norm k z <= hi
                    ==> norm(chi z) <= b`,
  INTRO_TAC "!k chi lo hi; nf chic chii lopos" THEN
  MP_TAC(ISPECL [`k:A ring`; `lo:real`; `hi:real`]
        IDELE_NORM_BAND_COMPACT_COVER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cov"))) THEN
  MP_TAC(ISPECL [`idele_topology (k:A ring)`; `chi:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
                 `q:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`]
                CONTINUOUS_MAP_COMPACT_IN_NORM_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real` (LABEL_TAC "bd")) THEN
  EXISTS_TAC `abs b` THEN REWRITE_TAC[REAL_ABS_POS] THEN
  X_GEN_TAC `z:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN STRIP_TAC THEN
  USE_THEN "cov" (MP_TAC o SPEC `z:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` (X_CHOOSE_THEN
    `y:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (SUBST_ALL_TAC o SYM))))) THEN
  SUBGOAL_THEN `ring_unit (adele_ring k) (y:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))` ASSUME_TAC THENL
   [MATCH_MP_TAC ORBI_COMPACT_IN_IDELES THEN
    EXISTS_TAC `q:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool` THEN
      ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "chii" (MP_TAC o SPECL [`p:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `y:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "bd" (MP_TAC o SPEC `y:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The kernel vanishes unless the idele lies in a norm band (the norm of     *)
(* the determinant of x^-1 c (tw x z) is the square of the norm of z).       *)
(* ------------------------------------------------------------------------- *)

let ORBI_KERNEL_BAND = prove
 (`!(k:A ring) (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
   (tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
        number_field k /\ continuous_map (general_linear_topology (adele_ring
          k) (adele_topology k),euclidean) f /\ (?c. compact_in
          (general_linear_topology (adele_ring k) (adele_topology k)) c /\ !x.
          ~(x IN c) ==> f x = Cx(&0)) /\ continuous_map (prod_topology
          (general_linear_topology (adele_ring k) (adele_topology k))
          (idele_topology k),general_linear_topology (adele_ring k)
          (adele_topology k)) (\p:(((A->complex)->complex)#
 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2#((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool). tw (FST p) (SND p))
          /\ (!(x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) z. x IN
          group_carrier(general_linear_group(adele_ring k)) /\ ring_unit
          (adele_ring k) z ==> idele_norm k (ring_matrix_det (adele_ring k) (tw
          x z)) = idele_norm k z pow 2 * idele_norm k (ring_matrix_det
          (adele_ring k) x))
        ==> ?lo hi.
              &0 < lo /\
              !s x z. x IN group_carrier (general_linear_group(adele_ring k))
                /\
                      ring_unit (adele_ring k) z /\
                      ~(lo <= idele_norm k z /\ idele_norm k z <= hi)
                      ==> adelic_kernel_on k s f x (tw x z) = Cx(&0)`,
  INTRO_TAC "!k f tw; nf fc (@cs. csc supp) twc twn" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBI_ADELE_GL2) THEN
  MP_TAC(ISPECL [`k:A ring`; `cs:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`]
    ORBI_SUPPORT_DET_BAND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real` (X_CHOOSE_THEN `b:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ab")))) THEN
  MAP_EVERY EXISTS_TAC [`min a (&1)`; `max b (&1)`] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`s:(A^2^2)->bool`; `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `z:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
  STRIP_TAC THEN REWRITE_TAC[ADELIC_KERNEL_ON_EXPAND] THEN
  SUBGOAL_THEN
   `{c:A^2^2 | c IN s /\ c IN group_carrier(general_linear_group k) /\
               ~((f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)(group_mul
                (general_linear_group(adele_ring k)) (group_mul
                (general_linear_group(adele_ring k)) (group_inv
                (general_linear_group(adele_ring k)) x) (ring_matrix_map
                (adele_map k) c)) (tw x (z:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)))) =
                 Cx(&0))} = {}`
  SUBST1_TAC THENL
   [ALL_TAC; REWRITE_TAC[FINITE_EMPTY; VSUM_CLAUSES; COMPLEX_VEC_0]] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
  X_GEN_TAC `c:A^2^2` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) x z IN
     group_carrier (general_linear_group(adele_ring k)) /\
    group_inv (general_linear_group(adele_ring k)) (x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
      (general_linear_group(adele_ring k)) /\
    ring_matrix_map (adele_map k) (c:A^2^2) IN group_carrier
      (general_linear_group(adele_ring (k:A ring)):((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV] THEN MATCH_MP_TAC ORBI_TW_CARRIER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group(adele_ring k)) (group_inv
     (general_linear_group(adele_ring k)) (x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))
                    (ring_matrix_map (adele_map k) (c:A^2^2)) IN
    group_carrier (general_linear_group(adele_ring k))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `idele_norm k
      (ring_matrix_det (adele_ring k) (group_mul
        (general_linear_group(adele_ring k)) (group_mul
        (general_linear_group(adele_ring k)) (group_inv
        (general_linear_group(adele_ring k)) (x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))
        (ring_matrix_map (adele_map k) c)) (tw x z))) =
    idele_norm k (z:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) pow 2`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] ORBI_DET_NORM_INV)
     THEN
    ASM_SIMP_TAC[ORBI_DET_NORM_MUL; IDELE_NORM_DET_GLOBAL_POINTS] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `group_mul (general_linear_group(adele_ring k)) (group_mul
    (general_linear_group(adele_ring k)) (group_inv
    (general_linear_group(adele_ring k)) x) (ring_matrix_map (adele_map k) c))
    (tw x (z:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))) IN
    (cs:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    USE_THEN "supp" (fun th -> DISCH_THEN(MP_TAC o MATCH_MP th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "ab" (MP_TAC o SPEC `group_mul (general_linear_group(adele_ring k))
    (group_mul (general_linear_group(adele_ring k)) (group_inv
    (general_linear_group(adele_ring k)) x) (ring_matrix_map (adele_map k) c))
    (tw x (z:((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))):(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:real`; `b:real`; `idele_norm k (z:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`]
        ORBI_REAL_SQ_BAND) THEN
  ASM_SIMP_TAC[IDELE_NORM_POS]);;

(* ------------------------------------------------------------------------- *)
(* The kernel on a norm band: for x in a compact set v and z in the band it  *)
(* is the sum of the terms of a subset of a fixed finite set at a point of   *)
(* a fixed compact set of ideles. Hence a bound and a uniform continuity     *)
(* statement, both uniform in the set s.                                     *)
(* ------------------------------------------------------------------------- *)

let ORBI_KERNEL_BAND_SUM = prove
 (`!(k:A ring) (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
   (tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) v lo hi.
        number_field k /\ continuous_map (general_linear_topology (adele_ring
          k) (adele_topology k),euclidean) f /\ (?c. compact_in
          (general_linear_topology (adele_ring k) (adele_topology k)) c /\ !x.
          ~(x IN c) ==> f x = Cx(&0)) /\ continuous_map (prod_topology
          (general_linear_topology (adele_ring k) (adele_topology k))
          (idele_topology k),general_linear_topology (adele_ring k)
          (adele_topology k)) (\p:(((A->complex)->complex)#
 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2#((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool). tw (FST p) (SND p))
          /\ (!a. ring_unit k a ==> ?b. ring_unit k b /\
          !(x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) z. x IN
          group_carrier(general_linear_group(adele_ring k)) /\ ring_unit
          (adele_ring k) z ==> tw x (ring_mul (adele_ring k) (adele_map k a) z)
          = group_mul (general_linear_group(adele_ring k)) (ring_matrix_map
          (adele_map k) (ring_matrix_scalar k b)) (tw x z)) /\
        compact_in (general_linear_topology (adele_ring k) (adele_topology k))
          v /\ &0 < lo
        ==> ?q fz.
              compact_in (idele_topology k) q /\ FINITE fz /\
              fz SUBSET group_carrier(general_linear_group k) /\
              !s z. ring_unit (adele_ring k) z /\ lo <= idele_norm k z /\
                idele_norm k z <= hi
                    ==> ?s2 y. y IN q /\
                               !x. x IN v
                                   ==> adelic_kernel_on k s f x (tw x z) =
                                       vsum {c | c IN fz /\ c IN s2}
                                            (\c. f(group_mul
                (general_linear_group(adele_ring k)) (group_mul
                (general_linear_group(adele_ring k)) (group_inv
                (general_linear_group(adele_ring k)) x) (ring_matrix_map
                (adele_map k) c)) (tw x y)))`,
  INTRO_TAC "!k f tw v lo hi; nf fc cs twc tws vc lopos" THEN
  MP_TAC(ISPECL [`k:A ring`; `lo:real`; `hi:real`]
        IDELE_NORM_BAND_COMPACT_COVER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cov"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
     `tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
      `q:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`]
      ORBI_KERNEL_LOCAL_SUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `fz:(A^2^2)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "rep")))) THEN
  MAP_EVERY EXISTS_TAC [`q:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`;
    `fz:(A^2^2)->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`s:(A^2^2)->bool`; `z:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN STRIP_TAC THEN
  USE_THEN "cov" (MP_TAC o SPEC `z:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` (X_CHOOSE_THEN
    `y:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "zeq"))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
     `tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `s:(A^2^2)->bool`; `p:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] ORBI_KERNEL_SCALE)
      THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s2:(A^2^2)->bool` (LABEL_TAC "sc")) THEN
  MAP_EVERY EXISTS_TAC [`s2:(A^2^2)->bool`; `y:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC THEN
  REMOVE_THEN "zeq" (SUBST1_TAC o SYM) THEN
  USE_THEN "sc" (MP_TAC o SPECL [`x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `y:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC ORBI_COMPACT_IN_CARRIER THEN
      MAP_EVERY EXISTS_TAC
       [`adele_topology (k:A ring)`; `v:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC ORBI_COMPACT_IN_IDELES THEN
      EXISTS_TAC `q:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool` THEN
        ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "rep" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let ORBI_KERNEL_BOUND = prove
 (`!(k:A ring) (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
   (tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) v lo hi.
        number_field k /\ continuous_map (general_linear_topology (adele_ring
          k) (adele_topology k),euclidean) f /\ (?c. compact_in
          (general_linear_topology (adele_ring k) (adele_topology k)) c /\ !x.
          ~(x IN c) ==> f x = Cx(&0)) /\ continuous_map (prod_topology
          (general_linear_topology (adele_ring k) (adele_topology k))
          (idele_topology k),general_linear_topology (adele_ring k)
          (adele_topology k)) (\p:(((A->complex)->complex)#
 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2#((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool). tw (FST p) (SND p))
          /\ (!a. ring_unit k a ==> ?b. ring_unit k b /\
          !(x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) z. x IN
          group_carrier(general_linear_group(adele_ring k)) /\ ring_unit
          (adele_ring k) z ==> tw x (ring_mul (adele_ring k) (adele_map k a) z)
          = group_mul (general_linear_group(adele_ring k)) (ring_matrix_map
          (adele_map k) (ring_matrix_scalar k b)) (tw x z)) /\
        compact_in (general_linear_topology (adele_ring k) (adele_topology k))
          v /\ &0 < lo
        ==> ?b. !s x z. x IN v /\ ring_unit (adele_ring k) z /\
                        lo <= idele_norm k z /\ idele_norm k z <= hi
                        ==> norm(adelic_kernel_on k s f x (tw x z)) <= b`,
  INTRO_TAC "!k f tw v lo hi; nf fc cs twc tws vc lopos" THEN
  MP_TAC(ISPECL [`k:A ring`; `f:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`]
    ORBI_TEST_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `mf:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fb"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
     `tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`; `lo:real`;
      `hi:real`] ORBI_KERNEL_BAND_SUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`
   (X_CHOOSE_THEN `fz:(A^2^2)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rep")))))) THEN
  EXISTS_TAC `&(CARD(fz:(A^2^2)->bool)) * mf` THEN
  MAP_EVERY X_GEN_TAC [`s:(A^2^2)->bool`; `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `z:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
  STRIP_TAC THEN
  USE_THEN "rep" (MP_TAC o SPECL [`s:(A^2^2)->bool`;
    `z:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s2:(A^2^2)->bool` (X_CHOOSE_THEN
    `y:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
   (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `FINITE {c:A^2^2 | c IN fz /\ c IN s2} /\
    CARD {c:A^2^2 | c IN fz /\ c IN s2} <= CARD(fz:(A^2^2)->bool)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `fz:(A^2^2)->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[] THEN SET_TAC[]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `&(CARD {c:A^2^2 | c IN fz /\ c IN s2}) * mf` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_NORM_BOUND THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE]]);;

let ORBI_KERNEL_UNIFORM = prove
 (`!(k:A ring) (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
   (tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) lo hi x0 e.
        number_field k /\ continuous_map (general_linear_topology (adele_ring
          k) (adele_topology k),euclidean) f /\ (?c. compact_in
          (general_linear_topology (adele_ring k) (adele_topology k)) c /\ !x.
          ~(x IN c) ==> f x = Cx(&0)) /\ continuous_map (prod_topology
          (general_linear_topology (adele_ring k) (adele_topology k))
          (idele_topology k),general_linear_topology (adele_ring k)
          (adele_topology k)) (\p:(((A->complex)->complex)#
 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2#((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool). tw (FST p) (SND p))
          /\ (!a. ring_unit k a ==> ?b. ring_unit k b /\
          !(x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) z. x IN
          group_carrier(general_linear_group(adele_ring k)) /\ ring_unit
          (adele_ring k) z ==> tw x (ring_mul (adele_ring k) (adele_map k a) z)
          = group_mul (general_linear_group(adele_ring k)) (ring_matrix_map
          (adele_map k) (ring_matrix_scalar k b)) (tw x z)) /\
        &0 < lo /\ x0 IN group_carrier (general_linear_group(adele_ring k)) /\
          &0 < e
        ==> ?u. open_in (general_linear_topology (adele_ring k) (adele_topology
          k)) u /\ x0 IN u /\
                !s x z. x IN u /\ ring_unit (adele_ring k) z /\
                        lo <= idele_norm k z /\ idele_norm k z <= hi
                        ==> norm(adelic_kernel_on k s f x (tw x z) -
                                 adelic_kernel_on k s f x0 (tw x0 z)) <= e`,
  INTRO_TAC "!k f tw lo hi x0 e; nf fc cs twc tws lopos x0g epos" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBI_ADELE_GL2) THEN
  UNDISCH_TAC `locally_compact_space (general_linear_topology (adele_ring (k:A
    ring)) (adele_topology k):((((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology)` THEN
  REWRITE_TAC[locally_compact_space] THEN
  DISCH_THEN(MP_TAC o SPEC `x0:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
    ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u0:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`
   (X_CHOOSE_THEN `v:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`
     STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
     `tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`; `lo:real`;
      `hi:real`] ORBI_KERNEL_BAND_SUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`
   (X_CHOOSE_THEN `fz:(A^2^2)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rep")))))) THEN
  MP_TAC(ISPECL [`CARD(fz:(A^2^2)->bool)`; `e:real`] ORBI_EPS_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `d = e / (&(CARD(fz:(A^2^2)->bool)) + &1)` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`(general_linear_topology (adele_ring (k:A ring)) (adele_topology
     k):((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology)`;
     `idele_topology (k:A ring)`;
    `\(c:A^2^2) (p:(((A->complex)->complex)#
 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2#((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)).
        (f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)(group_mul
          (general_linear_group(adele_ring k)) (group_mul
          (general_linear_group(adele_ring k)) (group_inv
          (general_linear_group(adele_ring k)) (FST p)) (ring_matrix_map
          (adele_map k) c)) (tw (FST p) (SND p)))`;
    `q:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`;
      `x0:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`; `d:real`;
      `fz:(A^2^2)->bool`]
   CONTINUOUS_MAP_PROD_UNIFORM_COMPACT_FINITE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:A^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC ORBI_TERM_CONTINUOUS THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u1:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "tube")))) THEN
  EXISTS_TAC `u0 INTER u1:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool` THEN
  ASM_SIMP_TAC[OPEN_IN_INTER; IN_INTER] THEN
  MAP_EVERY X_GEN_TAC [`s:(A^2^2)->bool`; `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `z:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
  STRIP_TAC THEN
  USE_THEN "rep" (MP_TAC o SPECL [`s:(A^2^2)->bool`;
    `z:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s2:(A^2^2)->bool` (X_CHOOSE_THEN
    `y:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sum")))) THEN
  USE_THEN "sum" (MP_TAC o SPEC `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
  USE_THEN "sum" (MP_TAC o SPEC `x0:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
  SUBGOAL_THEN `(x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN v /\
    (x0:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN v`
   (fun th -> REWRITE_TAC[th])
  THENL
   [CONJ_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `FINITE {c:A^2^2 | c IN fz /\ c IN s2} /\
    CARD {c:A^2^2 | c IN fz /\ c IN s2} <= CARD(fz:(A^2^2)->bool)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `fz:(A^2^2)->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[] THEN SET_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM VSUM_SUB] THEN
  TRANS_TAC REAL_LE_TRANS `&(CARD {c:A^2^2 | c IN fz /\ c IN s2}) * d` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_NORM_BOUND THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `c:A^2^2` THEN STRIP_TAC THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
    USE_THEN "tube" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    TRANS_TAC REAL_LE_TRANS `&(CARD(fz:(A^2^2)->bool)) * d` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_OF_NUM_LE; REAL_LT_IMP_LE]]);;

(* ========================================================================= *)
(* PART III. The two integrals.                                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The inner integral. A fundamental domain of the principal ideles lies in  *)
(* the ideles; a measurable function on the ideles that vanishes off a norm  *)
(* band and is bounded on it is integrable over the domain, with a bound     *)
(* (IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_FINITE).                              *)
(* ------------------------------------------------------------------------- *)

let ORBI_IDELE_DOMAIN = prove
 (`!(k:A ring) nuz omega.
        haar_measure (unit_group(adele_ring k)) (idele_topology k) nuz /\
        fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                           nuz omega
        ==> omega IN measure_sets nuz /\
            (!z. z IN omega ==> ring_unit (adele_ring k) z)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[haar_measure; left_invariant_measure; fundamental_domain;
              UNIT_GROUP] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MEASURE_SETS_SUBSET_CARRIER) THEN
  ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]);;

let ORBI_BAND_INTEGRABLE = prove
 (`!(k:A ring) nuz omega lo hi (h:((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) b.
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) nuz /\
        fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                           nuz omega /\
        &0 < lo /\
        measure_measurable nuz h /\
        (!z. ring_unit (adele_ring k) z /\ ~(lo <= idele_norm k z /\ idele_norm
          k z <= hi)
             ==> h z = Cx(&0)) /\
        (!z. ring_unit (adele_ring k) z /\ lo <= idele_norm k z /\ idele_norm k
          z <= hi
             ==> norm(h z) <= b)
        ==> measure_integrable (restrict_measure nuz omega) h /\
            norm(measure_integral (restrict_measure nuz omega) h) <=
            &2 * b *
            measure_value nuz
             (omega INTER {z | ring_unit (adele_ring k) z /\
                               lo <= idele_norm k z /\ idele_norm k z <= hi})`,
  INTRO_TAC "!k nuz omega lo hi h b; nf haar fd lopos meas supp bd" THEN
  MP_TAC(ISPECL [`k:A ring`; `nuz:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
                 `omega:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`]
                ORBI_IDELE_DOMAIN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "units")) THEN
  SUBGOAL_THEN
   `omega INTER {z:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool) | ring_unit (adele_ring
     k) z /\ lo <= idele_norm k z /\ idele_norm k z <= hi}
    IN measure_finite nuz`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_FINITE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_INTEGRABLE_RESTRICT_BOUNDED_SUPPORT THEN
  ASM_REWRITE_TAC[INTER_SUBSET] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_RESTRICT_MEASURE THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_FINITE_IMP_SETS THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `z:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
      REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    STRIP_TAC THEN USE_THEN "supp" MATCH_MP_TAC THEN
    SUBGOAL_THEN `ring_unit (adele_ring k) (z:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))` ASSUME_TAC THENL
     [USE_THEN "units" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `z:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
      REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    STRIP_TAC THEN USE_THEN "bd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let ORBI_BAND_INTEGRAL_BOUND = prove
 (`!(k:A ring) nuz omega lo hi (h:((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) b.
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) nuz /\
        fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                           nuz omega /\
        &0 < lo /\
        measure_measurable nuz h /\
        (!z. ring_unit (adele_ring k) z /\ ~(lo <= idele_norm k z /\ idele_norm
          k z <= hi)
             ==> h z = Cx(&0)) /\
        (!z. ring_unit (adele_ring k) z /\ lo <= idele_norm k z /\ idele_norm k
          z <= hi
             ==> norm(h z) <= b)
        ==> norm(measure_integral (restrict_measure nuz omega) h) <=
            &2 * b *
            measure_value nuz
             (omega INTER {z | ring_unit (adele_ring k) z /\
                               lo <= idele_norm k z /\ idele_norm k z <= hi})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP ORBI_BAND_INTEGRABLE) THEN SIMP_TAC[]);;

let ORBI_INTEGRAND_MEASURABLE = prove
 (`!(k:A ring) nuz (chi:((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
   (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
    (tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) s x.
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) nuz /\
        continuous_map (idele_topology k,euclidean) chi /\
        continuous_map (general_linear_topology (adele_ring k) (adele_topology
          k),euclidean) f /\ (?c. compact_in (general_linear_topology
          (adele_ring k) (adele_topology k)) c /\ !x. ~(x IN c) ==> f x =
          Cx(&0)) /\ continuous_map (prod_topology (general_linear_topology
          (adele_ring k) (adele_topology k)) (idele_topology
          k),general_linear_topology (adele_ring k) (adele_topology k))
          (\p:(((A->complex)->complex)#
 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2#((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool). tw (FST p) (SND p))
          /\ x IN group_carrier (general_linear_group(adele_ring k))
        ==> measure_measurable nuz
             (\z. chi z * adelic_kernel_on k s f x (tw x z))`,
  INTRO_TAC "!k nuz chi f tw s x; nf haar chic fc cs twc xg" THEN
  MATCH_MP_TAC HAAR_MEASURE_CONTINUOUS_MAP_MEASURABLE THEN
  MAP_EVERY EXISTS_TAC
   [`unit_group(adele_ring (k:A ring))`; `idele_topology (k:A ring)`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
  MATCH_MP_TAC ORBI_KERNEL_CONTINUOUS_IDELE THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The inner integral exists, with a bound that is uniform for x in a        *)
(* compact set and in the set s.                                             *)
(* ------------------------------------------------------------------------- *)

let ORBI_INNER_BOUND = prove
 (`!(k:A ring) nuz omega (chi:((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
   (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
    (tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) v.
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) nuz /\
        fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                           nuz omega /\
        continuous_map (idele_topology k,euclidean) chi /\ (!a z. a IN
          principal_ideles k /\ ring_unit (adele_ring k) z ==> chi(ring_mul
          (adele_ring k) a z) = chi z) /\ continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
          f /\ (?c. compact_in (general_linear_topology (adele_ring k)
          (adele_topology k)) c /\ !x. ~(x IN c) ==> f x = Cx(&0)) /\
          continuous_map (prod_topology (general_linear_topology (adele_ring k)
          (adele_topology k)) (idele_topology k),general_linear_topology
          (adele_ring k) (adele_topology k)) (\p:(((A->complex)->complex)#
 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2#((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool). tw (FST p) (SND p))
          /\ (!a. ring_unit k a ==> ?b. ring_unit k b /\
          !(x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) z. x IN
          group_carrier(general_linear_group(adele_ring k)) /\ ring_unit
          (adele_ring k) z ==> tw x (ring_mul (adele_ring k) (adele_map k a) z)
          = group_mul (general_linear_group(adele_ring k)) (ring_matrix_map
          (adele_map k) (ring_matrix_scalar k b)) (tw x z)) /\
          (!(x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) z. x IN
          group_carrier(general_linear_group(adele_ring k)) /\ ring_unit
          (adele_ring k) z ==> idele_norm k (ring_matrix_det (adele_ring k) (tw
          x z)) = idele_norm k z pow 2 * idele_norm k (ring_matrix_det
          (adele_ring k) x)) /\
        compact_in (general_linear_topology (adele_ring k) (adele_topology k))
          v
        ==> ?b. !s x. x IN v
                      ==> measure_integrable (restrict_measure nuz omega)
                            (\z. chi z * adelic_kernel_on k s f x (tw x z)) /\
                          norm(measure_integral (restrict_measure nuz omega)
                            (\z. chi z *
                                 adelic_kernel_on k s f x (tw x z))) <= b`,
  INTRO_TAC "!k nuz omega chi f tw v;
             nf haar fd chic chii fc cs twc tws twn vc" THEN
  MP_TAC(ISPECL [`k:A ring`; `f:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
                 `tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
                ORBI_KERNEL_BAND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `lo:real` (X_CHOOSE_THEN `hi:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "band")))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
     `tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`; `lo:real`;
      `hi:real`] ORBI_KERNEL_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bk:real` (LABEL_TAC "bk")) THEN
  MP_TAC(ISPECL [`k:A ring`; `chi:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`; `lo:real`;
    `hi:real`]
        ORBI_CHI_BAND_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bc:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bc"))) THEN
  EXISTS_TAC
   `&2 * (bc * bk) *
    measure_value nuz
     (omega INTER {z:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool) | ring_unit (adele_ring
       k) z /\
                             lo <= idele_norm k z /\ idele_norm k z <= hi})`
                THEN
  MAP_EVERY X_GEN_TAC [`s:(A^2^2)->bool`; `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
    (general_linear_group(adele_ring k))` ASSUME_TAC THENL
   [MATCH_MP_TAC ORBI_COMPACT_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`adele_topology (k:A ring)`;
      `v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC ORBI_BAND_INTEGRABLE THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ORBI_INTEGRAND_MEASURABLE THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `z:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN STRIP_TAC THEN
    USE_THEN "band" (MP_TAC o SPECL
     [`s:(A^2^2)->bool`; `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
       `z:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO];
    X_GEN_TAC `z:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN STRIP_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[NORM_POS_LE] THEN CONJ_TAC THENL
     [USE_THEN "bc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "bk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

let ORBI_INNER_INTEGRABLE = prove
 (`!(k:A ring) nuz omega (chi:((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
   (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
    (tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) s x.
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) nuz /\
        fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                           nuz omega /\
        continuous_map (idele_topology k,euclidean) chi /\ (!a z. a IN
          principal_ideles k /\ ring_unit (adele_ring k) z ==> chi(ring_mul
          (adele_ring k) a z) = chi z) /\ continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
          f /\ (?c. compact_in (general_linear_topology (adele_ring k)
          (adele_topology k)) c /\ !x. ~(x IN c) ==> f x = Cx(&0)) /\
          continuous_map (prod_topology (general_linear_topology (adele_ring k)
          (adele_topology k)) (idele_topology k),general_linear_topology
          (adele_ring k) (adele_topology k)) (\p:(((A->complex)->complex)#
 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2#((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool). tw (FST p) (SND p))
          /\ (!a. ring_unit k a ==> ?b. ring_unit k b /\
          !(x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) z. x IN
          group_carrier(general_linear_group(adele_ring k)) /\ ring_unit
          (adele_ring k) z ==> tw x (ring_mul (adele_ring k) (adele_map k a) z)
          = group_mul (general_linear_group(adele_ring k)) (ring_matrix_map
          (adele_map k) (ring_matrix_scalar k b)) (tw x z)) /\
          (!(x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) z. x IN
          group_carrier(general_linear_group(adele_ring k)) /\ ring_unit
          (adele_ring k) z ==> idele_norm k (ring_matrix_det (adele_ring k) (tw
          x z)) = idele_norm k z pow 2 * idele_norm k (ring_matrix_det
          (adele_ring k) x)) /\
        x IN group_carrier (general_linear_group(adele_ring k))
        ==> measure_integrable (restrict_measure nuz omega)
              (\z. chi z * adelic_kernel_on k s f x (tw x z))`,
  INTRO_TAC "!k nuz omega chi f tw s x;
             nf haar fd chic chii fc cs twc tws twn xg" THEN
  MP_TAC(ISPECL
   [`k:A ring`; `nuz:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
     `omega:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`;
    `chi:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
      `{x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2}`]
      ORBI_INNER_BOUND) THEN
  ASM_REWRITE_TAC[COMPACT_IN_SING; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real`
   (MP_TAC o SPECL [`s:(A^2^2)->bool`; `x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`])) THEN
  REWRITE_TAC[IN_SING] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The inner integral is a continuous function of x: the kernels at x and    *)
(* at x0 are uniformly close on the band, the domain meets the band in a     *)
(* set of finite measure and chi is bounded there.                           *)
(* ------------------------------------------------------------------------- *)

let ORBI_OUTER_CONTINUOUS = prove
 (`!(k:A ring) nuz omega (chi:((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
   (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
    (tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) s.
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) nuz /\
        fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                           nuz omega /\
        continuous_map (idele_topology k,euclidean) chi /\ (!a z. a IN
          principal_ideles k /\ ring_unit (adele_ring k) z ==> chi(ring_mul
          (adele_ring k) a z) = chi z) /\ continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
          f /\ (?c. compact_in (general_linear_topology (adele_ring k)
          (adele_topology k)) c /\ !x. ~(x IN c) ==> f x = Cx(&0)) /\
          continuous_map (prod_topology (general_linear_topology (adele_ring k)
          (adele_topology k)) (idele_topology k),general_linear_topology
          (adele_ring k) (adele_topology k)) (\p:(((A->complex)->complex)#
 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2#((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool). tw (FST p) (SND p))
          /\ (!a. ring_unit k a ==> ?b. ring_unit k b /\
          !(x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) z. x IN
          group_carrier(general_linear_group(adele_ring k)) /\ ring_unit
          (adele_ring k) z ==> tw x (ring_mul (adele_ring k) (adele_map k a) z)
          = group_mul (general_linear_group(adele_ring k)) (ring_matrix_map
          (adele_map k) (ring_matrix_scalar k b)) (tw x z)) /\
          (!(x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) z. x IN
          group_carrier(general_linear_group(adele_ring k)) /\ ring_unit
          (adele_ring k) z ==> idele_norm k (ring_matrix_det (adele_ring k) (tw
          x z)) = idele_norm k z pow 2 * idele_norm k (ring_matrix_det
          (adele_ring k) x))
        ==> continuous_map ((general_linear_topology (adele_ring (k:A ring))
          (adele_topology k):((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology),euclidean)
              (\x. measure_integral (restrict_measure nuz omega)
                     (\z. chi z * adelic_kernel_on k s f x (tw x z)))`,
  INTRO_TAC "!k nuz omega chi f tw s;
             nf haar fd chic chii fc cs twc tws twn" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBI_ADELE_GL2) THEN
  REWRITE_TAC[GSYM MTOPOLOGY_EUCLIDEAN_METRIC; CONTINUOUS_MAP_TO_METRIC] THEN
  REWRITE_TAC[MTOPOLOGY_EUCLIDEAN_METRIC; IN_MBALL; EUCLIDEAN_METRIC;
              IN_UNIV] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x0:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC THEN
  X_GEN_TAC `r:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `f:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
                 `tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
                ORBI_KERNEL_BAND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `lo:real` (X_CHOOSE_THEN `hi:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "band")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `chi:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`; `lo:real`;
    `hi:real`]
        ORBI_CHI_BAND_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bc:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bc"))) THEN
  ABBREV_TAC
   `mu0 = measure_value nuz
           (omega INTER {z:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool) | ring_unit
             (adele_ring k) z /\
                                   lo <= idele_norm k z /\ idele_norm k z <=
                hi})` THEN
  SUBGOAL_THEN `&0 <= mu0` ASSUME_TAC THENL
   [EXPAND_TAC "mu0" THEN REWRITE_TAC[MEASURE_VALUE_POS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`&2 * bc * mu0`; `r:real`] ORBI_EPS_SCALE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `e = r / (&2 * bc * mu0 + &1)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "small")) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
     `tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `lo:real`; `hi:real`; `x0:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`; `e:real`]
      ORBI_KERNEL_UNIFORM) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `u:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "unif"))) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
    (general_linear_group(adele_ring k))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(general_linear_topology (adele_ring (k:A ring))
     (adele_topology k):((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology)`;
     `u:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`]
     OPEN_IN_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `nuz:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
     `omega:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`;
    `chi:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
      `s:(A^2^2)->bool`; `x0:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   ORBI_INNER_INTEGRABLE) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `nuz:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
     `omega:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`;
    `chi:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
      `s:(A^2^2)->bool`; `y:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   ORBI_INNER_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[dist] THEN
  MP_TAC(ISPECL
   [`restrict_measure nuz (omega:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)`;
    `\z:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool).
      (chi:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) z *
               adelic_kernel_on k s (f:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
                x0
                 ((tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) x0 z)`;
    `\z:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool).
      (chi:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) z *
               adelic_kernel_on k s (f:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
                y
                 ((tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) y z)`]
   MEASURE_INTEGRAL_SUB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC `&2 * (bc * e) * mu0` THEN CONJ_TAC THENL
   [EXPAND_TAC "mu0" THEN MATCH_MP_TAC ORBI_BAND_INTEGRAL_BOUND THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_SUB THEN CONJ_TAC THEN
      MATCH_MP_TAC ORBI_INTEGRAND_MEASURABLE THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `z:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN STRIP_TAC THEN
      USE_THEN "band" (MP_TAC o SPECL
       [`s:(A^2^2)->bool`; `x0:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
         `z:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "band" (MP_TAC o SPECL
       [`s:(A^2^2)->bool`; `y:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
         `z:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL];
      X_GEN_TAC `z:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN STRIP_TAC THEN
      REWRITE_TAC[GSYM COMPLEX_SUB_LDISTRIB; COMPLEX_NORM_MUL] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
      CONJ_TAC THENL
       [USE_THEN "bc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ONCE_REWRITE_TAC[NORM_SUB] THEN USE_THEN "unif" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]]];
    REMOVE_THEN "small" MP_TAC THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Reduction theory for the outer integral. Every point of a slab is, up to  *)
(* a rational matrix on the left, h x0 with h in ONE centre-cut Siegel set   *)
(* and x0 in a finite set (CENTRE_CUT_SIEGEL_SET_FINITE_COVER and            *)
(* CENTRE_CUT_SIEGEL_SET_SLAB_COVER); in the Siegel set a bound on the       *)
(* product of the local heights bounds each of them.                         *)
(* ------------------------------------------------------------------------- *)

let ORBI_SLAB_REDUCTION = prove
 (`!(k:A ring) alpha beta.
        number_field k /\ &0 < alpha
        ==> ?t c u.
              FINITE t /\ t SUBSET group_carrier
                (general_linear_group(adele_ring (k:A
                ring)):((((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\
                &0 < c /\
              !x. x IN det_norm_slab k alpha beta
                  ==> ?q h x0.
                        q IN group_carrier(general_linear_group k) /\
                        x0 IN t /\
                        h IN centre_cut_siegel_set k c u (&1) (&2) /\
                        group_mul (general_linear_group(adele_ring k))
                (ring_matrix_map (adele_map k) q) x =
                        group_mul (general_linear_group(adele_ring k)) h x0`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CENTRE_CUT_SIEGEL_SET_FINITE_COVER) THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool` (X_CHOOSE_THEN
    `c:real`
   (X_CHOOSE_THEN `u:real` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`&1`; `&2`]) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `c:real`; `u:real`; `&1`; `&2`; `t0:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
    `alpha:real`; `beta:real`] CENTRE_CUT_SIEGEL_SET_SLAB_COVER) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "cov")))) THEN
  MAP_EVERY EXISTS_TAC [`t:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`; `c:real`;
    `u:real`] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
    REWRITE_TAC[det_norm_slab; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  USE_THEN "cov" (MP_TAC o SPEC `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE; IN_IMAGE; ORBI_GL_GROUP] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:A^2^2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
    `x0:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `h:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`
     STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC [`h:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `x0:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] THEN
    ASM_REWRITE_TAC[]);;

let ORBI_REAL_CAP = prove
 (`!a p cp tb. &0 < cp /\ &0 <= a /\ cp <= p /\ a * p <= tb
               ==> a <= tb / cp`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  TRANS_TAC REAL_LE_TRANS `a * p:real` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]);;

let ORBI_HEIGHT_CAP = prove
 (`!(k:A ring) c u d1 d2 tb (h:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) e.
        number_field k /\ &0 < c /\
        h IN centre_cut_siegel_set k c u d1 d2 /\
        arch_height k (ring_matrix_map FST h) <= tb /\
        e IN complex_embeddings k
        ==> arch_local_height (lambda i j. FST(h$i$j) e) <=
            tb / c pow (CARD(complex_embeddings k) - 1)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[centre_cut_siegel_set; IN_ELIM_THM; arch_height] THEN
  INTRO_TAC "nf cpos (lz sieg) prod emb" THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  USE_THEN "prod" MP_TAC THEN
  SUBGOAL_THEN
   `!s:A->complex.
       ((lambda i j. ((ring_matrix_map FST (h:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                       :((A->complex)->complex)^2^2)$i$j) s):complex^2^2) =
       (lambda i j. FST(h$i$j) s)`
   (fun th -> REWRITE_TAC[th])
  THENL [SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_matrix_map]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\s:A->complex.
        arch_local_height ((lambda i j. FST((h:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$i$j)
          s):complex^2^2)`;
    `complex_embeddings (k:A ring)`; `e:A->complex`] PRODUCT_DELETE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
  MATCH_MP_TAC ORBI_REAL_CAP THEN
  EXISTS_TAC
   `product (complex_embeddings (k:A ring) DELETE (e:A->complex))
            (\s. arch_local_height
                  ((lambda i j. FST((h:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$i$j)
                s):complex^2^2))` THEN
  ASM_SIMP_TAC[REAL_POW_LT] THEN CONJ_TAC THENL
   [USE_THEN "sieg" (MP_TAC o SPEC `e:A->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`c:real`; `complex_embeddings (k:A ring) DELETE (e:A->complex)`]
   PRODUCT_CONST) THEN
  ASM_SIMP_TAC[FINITE_DELETE; CARD_DELETE] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC PRODUCT_LE THEN
  ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE; REAL_LT_IMP_LE]);;

(* ------------------------------------------------------------------------- *)
(* The inner integral is bounded on the slab, if the kernel is invariant     *)
(* under the rational points and vanishes high in the cusp: modulo the       *)
(* rational points x lies in a compact set, or the kernel vanishes at x.     *)
(* ------------------------------------------------------------------------- *)

let ORBI_INNER_EQ = prove
 (`!(k:A ring) nuz omega (h1:((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) h2.
        haar_measure (unit_group(adele_ring k)) (idele_topology k) nuz /\
        fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                           nuz omega /\
        (!z. ring_unit (adele_ring k) z ==> h1 z = h2 z)
        ==> measure_integral (restrict_measure nuz omega) h1 =
            measure_integral (restrict_measure nuz omega) h2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `nuz:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
                 `omega:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`]
                ORBI_IDELE_DOMAIN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`restrict_measure nuz (omega:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)`;
     `h1:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `h2:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
      MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RESTRICT_MEASURE] THEN ASM_MESON_TAC[]; SIMP_TAC[]]);;

let ORBI_OUTER_BOUNDED = prove
 (`!(k:A ring) alpha beta nuz omega (chi:((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    (f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
      (tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) s.
        number_field k /\ &0 < alpha /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) nuz /\
        fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                           nuz omega /\
        continuous_map (idele_topology k,euclidean) chi /\ (!a z. a IN
          principal_ideles k /\ ring_unit (adele_ring k) z ==> chi(ring_mul
          (adele_ring k) a z) = chi z) /\ continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
          f /\ (?c. compact_in (general_linear_topology (adele_ring k)
          (adele_topology k)) c /\ !x. ~(x IN c) ==> f x = Cx(&0)) /\
          continuous_map (prod_topology (general_linear_topology (adele_ring k)
          (adele_topology k)) (idele_topology k),general_linear_topology
          (adele_ring k) (adele_topology k)) (\p:(((A->complex)->complex)#
 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2#((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool). tw (FST p) (SND p))
          /\ (!a. ring_unit k a ==> ?b. ring_unit k b /\
          !(x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) z. x IN
          group_carrier(general_linear_group(adele_ring k)) /\ ring_unit
          (adele_ring k) z ==> tw x (ring_mul (adele_ring k) (adele_map k a) z)
          = group_mul (general_linear_group(adele_ring k)) (ring_matrix_map
          (adele_map k) (ring_matrix_scalar k b)) (tw x z)) /\
          (!(x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) z. x IN
          group_carrier(general_linear_group(adele_ring k)) /\ ring_unit
          (adele_ring k) z ==> idele_norm k (ring_matrix_det (adele_ring k) (tw
          x z)) = idele_norm k z pow 2 * idele_norm k (ring_matrix_det
          (adele_ring k) x)) /\
        (!q x z. q IN group_carrier(general_linear_group k) /\ x IN
          group_carrier(general_linear_group(adele_ring k)) /\ ring_unit
          (adele_ring k) z ==> adelic_kernel_on k s f (group_mul
          (general_linear_group(adele_ring k)) (ring_matrix_map (adele_map k)
          q) x) (tw (group_mul (general_linear_group(adele_ring k))
          (ring_matrix_map (adele_map k) q) x) z) = adelic_kernel_on k s f x
          (tw x z)) /\ (!t0. t0 IN
          group_carrier(general_linear_group(adele_ring k)) ==> ?t. (!x z.
          x IN group_carrier(general_linear_group(adele_ring k)) /\
          group_mul (general_linear_group(adele_ring k)) x (group_inv
          (general_linear_group(adele_ring k)) t0) IN adelic_level_zero k
          (ring_carrier(ring_of_integers k)) /\ t < arch_height k
          (ring_matrix_map FST (group_mul (general_linear_group(adele_ring k))
          x (group_inv (general_linear_group(adele_ring k)) t0))) /\ ring_unit
          (adele_ring k) z ==> adelic_kernel_on k s f x (tw x z) = Cx(&0)))
        ==> ?b. !x. x IN det_norm_slab k alpha beta
                    ==> norm(measure_integral (restrict_measure nuz omega)
                              (\z. chi z *
                                   adelic_kernel_on k s f x (tw x z))) <= b`,
  INTRO_TAC "!k alpha beta nuz omega chi f tw s;
             nf apos haar fd chic chii fc cs twc tws twn inv cusp" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBI_ADELE_GL2) THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`]
        ORBI_SLAB_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool` (X_CHOOSE_THEN
    `c:real`
   (X_CHOOSE_THEN `u:real` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "red"))))))) THEN
  SUBGOAL_THEN
   `!t0:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. ?tv:real. t0 IN t
     ==> (!x z. x IN group_carrier(general_linear_group(adele_ring k)) /\
     group_mul (general_linear_group(adele_ring k)) x (group_inv
     (general_linear_group(adele_ring k)) t0) IN adelic_level_zero k
     (ring_carrier(ring_of_integers k)) /\ tv < arch_height k (ring_matrix_map
     FST (group_mul (general_linear_group(adele_ring k)) x (group_inv
     (general_linear_group(adele_ring k)) t0))) /\ ring_unit (adele_ring k) z
     ==> adelic_kernel_on k s f x (tw x z) = Cx(&0))`
  MP_TAC THENL
   [X_GEN_TAC `t0:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN ASM_CASES_TAC
     `(t0:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN t` THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "cusp" MATCH_MP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `tt:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->real` (LABEL_TAC
      "tt"))] THEN
  ABBREV_TAC `nh = CARD(complex_embeddings (k:A ring)) - 1` THEN
  ABBREV_TAC
   `kc = UNIONS (IMAGE (\x0:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
            IMAGE (\h:(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. group_mul
              (general_linear_group(adele_ring (k:A
              ring)):((((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) h
              x0)
                  (centre_cut_siegel_set k c u (&1) (&2) INTER
                   {y:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 | !e. e
                IN complex_embeddings k
                                  ==> arch_local_height
                                        (lambda i j. FST(y$i$j) e) <=
                                      (tt:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->real) x0
                / c pow nh})) t)` THEN
  SUBGOAL_THEN `compact_in (general_linear_topology (adele_ring (k:A ring))
    (adele_topology k):((((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology)
    (kc:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)` ASSUME_TAC
    THENL
   [EXPAND_TAC "kc" THEN MATCH_MP_TAC COMPACT_IN_UNIONS THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x0:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC
      THEN
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `(general_linear_topology
      (adele_ring (k:A ring)) (adele_topology k):((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CENTRE_CUT_SIEGEL_SET_HEIGHT_CAP_COMPACT THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST] THEN
      DISJ2_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `nuz:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
     `omega:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`;
    `chi:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
      `kc:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`]
      ORBI_INNER_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real` (LABEL_TAC "ib")) THEN
  EXISTS_TAC `abs b` THEN X_GEN_TAC `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC THEN
  USE_THEN "red" (MP_TAC o SPEC `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:A^2^2` (X_CHOOSE_THEN
    `h:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`
   (X_CHOOSE_THEN `x0:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` (CONJUNCTS_THEN2
     ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "yeq" o SYM))))))) THEN
  SUBGOAL_THEN `(x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
    (general_linear_group(adele_ring k))` ASSUME_TAC THENL
   [UNDISCH_TAC `(x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN det_norm_slab k
     alpha beta` THEN
    SIMP_TAC[det_norm_slab; IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC
   `y = group_mul (general_linear_group(adele_ring (k:A
     ring)):((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
     (ring_matrix_map (adele_map k) (q:A^2^2)) x` THEN
  SUBGOAL_THEN
   `measure_integral (restrict_measure nuz omega)
      (\z. (chi:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) z *
           adelic_kernel_on k s (f:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) x
             ((tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) x z)) =
    measure_integral (restrict_measure nuz omega)
      (\z. chi z * adelic_kernel_on k s f y (tw y z))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC ORBI_INNER_EQ THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN DISCH_TAC THEN
    AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN EXPAND_TAC "y" THEN
    USE_THEN "inv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
     adelic_level_zero k (ring_carrier(ring_of_integers k)) /\
    h IN group_carrier (general_linear_group(adele_ring k)) /\
      (x0:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
      (general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC
       `(h:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
         centre_cut_siegel_set k c u (&1) (&2)` THEN
      SIMP_TAC[centre_cut_siegel_set; IN_ELIM_THM];
      CONJ_TAC THENL
       [UNDISCH_TAC
         `(h:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
           centre_cut_siegel_set k c u (&1) (&2)` THEN
        SIMP_TAC[centre_cut_siegel_set; adelic_level_zero; IN_ELIM_THM];
        FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_mul (general_linear_group(adele_ring k))
    (y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) (group_inv
    (general_linear_group(adele_ring k)) x0) = h`
  ASSUME_TAC THENL
   [USE_THEN "yeq" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(GROUP_RULE
     `!G h x:A. h IN group_carrier G /\ x IN group_carrier G
                ==> group_mul G (group_mul G h x) (group_inv G x) = h`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `(tt:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->real) x0 <
     arch_height k (ring_matrix_map FST (h:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))`
  THENL
   [SUBGOAL_THEN
     `!z. ring_unit (adele_ring k) z
          ==> adelic_kernel_on k s (f:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) y
                ((tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) y z) =
                Cx(&0)`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN DISCH_TAC THEN
      USE_THEN "tt" (MP_TAC o SPEC `x0:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "yeq" (SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[GROUP_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_integral (restrict_measure nuz omega)
        (\z. (chi:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) z *
             adelic_kernel_on k s (f:(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
               y
               ((tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) y z)) =
      measure_integral (restrict_measure nuz omega)
        (\z:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool). Cx(&0))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC ORBI_INNER_EQ THEN EXISTS_TAC `k:A ring` THEN
      ASM_SIMP_TAC[COMPLEX_MUL_RZERO];
      REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0; NORM_0;
                  REAL_ABS_POS]];
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> a <= abs b`) THEN
    USE_THEN "ib" (MP_TAC o SPECL [`s:(A^2^2)->bool`;
      `y:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    EXPAND_TAC "kc" THEN REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE] THEN
    EXISTS_TAC `x0:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
      ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `h:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
    ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN EXPAND_TAC "nh" THEN
    MATCH_MP_TAC ORBI_HEIGHT_CAP THEN
    MAP_EVERY EXISTS_TAC [`u:real`; `&1`; `&2`] THEN
    ASM_REWRITE_TAC[GSYM REAL_NOT_LT]]);;

(* ------------------------------------------------------------------------- *)
(* What the measure data give: the slab domain lies in GL_2 of the adeles,   *)
(* is measurable and has FINITE Haar measure (ADELE_GL2_HAAR_FUNDAMENTAL_    *)
(* DOMAIN_DET_BAND_FINITE with GL2_GLOBAL_POINTS_SLAB_GROUP_FACTS).          *)
(* ------------------------------------------------------------------------- *)

let ORBI_SLAB_DOMAIN = prove
 (`!(k:A ring) alpha beta (s0:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool) nuz omega.
        number_field k /\ cbd_measure_data k alpha beta s0 nuz omega
        ==> &0 < alpha /\
            haar_measure (unit_group(adele_ring k)) (idele_topology k) nuz /\
            fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                               nuz omega /\
            s0 SUBSET det_norm_slab k alpha beta /\
            (!x. x IN s0 ==> x IN group_carrier
              (general_linear_group(adele_ring k))) /\
            s0 IN measure_finite (@m. haar_measure
              (general_linear_group(adele_ring k)) (general_linear_topology
              (adele_ring k) (adele_topology k)) m) /\
            s0 IN measure_sets (@m. haar_measure
              (general_linear_group(adele_ring k)) (general_linear_topology
              (adele_ring k) (adele_topology k)) m)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_measure_data; is_slab_fundamental_domain] THEN
  INTRO_TAC "nf ((apos ab sub fds) haar fd)" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBI_ADELE_GL2) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC THEN
    USE_THEN "sub" (MP_TAC o SPEC `x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` o
      GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[det_norm_slab; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
    `s0:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`]
        GL2_GLOBAL_POINTS_SLAB_GROUP_FACTS) THEN
  ASM_REWRITE_TAC[is_slab_fundamental_domain] THEN STRIP_TAC THEN
  MATCH_MP_TAC(MESON[MEASURE_FINITE_IMP_SETS]
   `!(m:A measure_space) s.
        s IN measure_finite m
        ==> s IN measure_finite m /\ s IN measure_sets m`) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `(@m:((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space.
     haar_measure (general_linear_group(adele_ring (k:A ring)))
     (general_linear_topology (adele_ring k) (adele_topology k)) m)`;
     `alpha:real`; `beta:real`; `s0:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`]
   ADELE_GL2_HAAR_FUNDAMENTAL_DOMAIN_DET_BAND_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `{x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 | x IN group_carrier
     (general_linear_group(adele_ring k)) /\
               idele_norm k (ring_matrix_det (adele_ring k) x) IN
               real_interval[alpha,beta]} =
    det_norm_slab k alpha beta`
  SUBST1_TAC THENL
   [REWRITE_TAC[det_norm_slab; IN_REAL_INTERVAL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(s0:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool) INTER
    det_norm_slab k alpha beta = s0`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(SET_RULE `!s t:A->bool. s SUBSET t ==> s INTER t = s`) THEN
    ASM_REWRITE_TAC[];
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* THE ABSTRACT THEOREM. For a test function f, a continuous function chi on *)
(* the idele classes and a map tw with the three properties, if the kernel   *)
(* over s is invariant under the rational points and vanishes high in the    *)
(* cusp, then the inner integral exists at every x and is an integrable      *)
(* function of x on the slab domain (continuous, bounded on the slab, and    *)
(* the domain has finite measure).                                           *)
(* ------------------------------------------------------------------------- *)

let ORBI_KERNEL_INTEGRABLE = prove
 (`!(k:A ring) alpha beta s0 nuz omega (chi:((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    (f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
      (tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) s.
        number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
        continuous_map (idele_topology k,euclidean) chi /\ (!a z. a IN
          principal_ideles k /\ ring_unit (adele_ring k) z ==> chi(ring_mul
          (adele_ring k) a z) = chi z) /\ continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
          f /\ (?c. compact_in (general_linear_topology (adele_ring k)
          (adele_topology k)) c /\ !x. ~(x IN c) ==> f x = Cx(&0)) /\
          continuous_map (prod_topology (general_linear_topology (adele_ring k)
          (adele_topology k)) (idele_topology k),general_linear_topology
          (adele_ring k) (adele_topology k)) (\p:(((A->complex)->complex)#
 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2#((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool). tw (FST p) (SND p))
          /\ (!a. ring_unit k a ==> ?b. ring_unit k b /\
          !(x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) z. x IN
          group_carrier(general_linear_group(adele_ring k)) /\ ring_unit
          (adele_ring k) z ==> tw x (ring_mul (adele_ring k) (adele_map k a) z)
          = group_mul (general_linear_group(adele_ring k)) (ring_matrix_map
          (adele_map k) (ring_matrix_scalar k b)) (tw x z)) /\
          (!(x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) z. x IN
          group_carrier(general_linear_group(adele_ring k)) /\ ring_unit
          (adele_ring k) z ==> idele_norm k (ring_matrix_det (adele_ring k) (tw
          x z)) = idele_norm k z pow 2 * idele_norm k (ring_matrix_det
          (adele_ring k) x)) /\
        (!q x z. q IN group_carrier(general_linear_group k) /\ x IN
          group_carrier(general_linear_group(adele_ring k)) /\ ring_unit
          (adele_ring k) z ==> adelic_kernel_on k s f (group_mul
          (general_linear_group(adele_ring k)) (ring_matrix_map (adele_map k)
          q) x) (tw (group_mul (general_linear_group(adele_ring k))
          (ring_matrix_map (adele_map k) q) x) z) = adelic_kernel_on k s f x
          (tw x z)) /\ (!t0. t0 IN
          group_carrier(general_linear_group(adele_ring k)) ==> ?t. (!x z.
          x IN group_carrier(general_linear_group(adele_ring k)) /\
          group_mul (general_linear_group(adele_ring k)) x (group_inv
          (general_linear_group(adele_ring k)) t0) IN adelic_level_zero k
          (ring_carrier(ring_of_integers k)) /\ t < arch_height k
          (ring_matrix_map FST (group_mul (general_linear_group(adele_ring k))
          x (group_inv (general_linear_group(adele_ring k)) t0))) /\ ring_unit
          (adele_ring k) z ==> adelic_kernel_on k s f x (tw x z) = Cx(&0)))
        ==> (!x. x IN group_carrier (general_linear_group(adele_ring k))
                 ==> measure_integrable (restrict_measure nuz omega)
                       (\z. chi z * adelic_kernel_on k s f x (tw x z))) /\
            measure_integrable (restrict_measure (@m. haar_measure
              (general_linear_group(adele_ring k)) (general_linear_topology
              (adele_ring k) (adele_topology k)) m) s0)
              (\x. measure_integral (restrict_measure nuz omega)
                     (\z. chi z * adelic_kernel_on k s f x (tw x z)))`,
  INTRO_TAC "!k alpha beta s0 nuz omega chi f tw s;
             nf md chic chii fc cs twc tws twn inv cusp" THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
    `nuz:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
      `omega:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`]
      ORBI_SLAB_DOMAIN) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "apos haar fd sub sc fin meas" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBI_ADELE_GL2) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC ORBI_INNER_INTEGRABLE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_INTEGRABLE_BOUNDED_FINITE THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `nuz:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
    `omega:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`;
      `chi:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
      `s:(A^2^2)->bool`] ORBI_OUTER_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `b:real` THEN DISCH_THEN(LABEL_TAC "bd") THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM; SUBSET_REFL] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_RESTRICT_MEASURE THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HAAR_MEASURE_CONTINUOUS_MAP_MEASURABLE THEN
    MAP_EVERY EXISTS_TAC [`(general_linear_group(adele_ring (k:A
      ring)):((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`;
      `(general_linear_topology (adele_ring (k:A ring)) (adele_topology
      k):((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology)`] THEN
      ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ORBI_OUTER_CONTINUOUS THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC
      THEN
    USE_THEN "bd" MATCH_MP_TAC THEN
    USE_THEN "sub" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* PART IV. The lower side: tw x z = z x, s the elliptic cell of GL_2(k).    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Scalar matrices are central (in the form used with GROUP_RULE); the       *)
(* elliptic cell is stable under conjugation.                                *)
(* ------------------------------------------------------------------------- *)

let ORBI_SCALAR_CENTRAL = prove
 (`!(r:A ring) c (m:A^N^N).
        ring_unit r c /\ m IN group_carrier(general_linear_group r)
        ==> group_mul (general_linear_group r) (ring_matrix_scalar r c) m =
            group_mul (general_linear_group r) m (ring_matrix_scalar r c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]);;

let ORBI_SCALAR_SHIFT = prove
 (`!(r:A ring) c (a:A^N^N) x.
        ring_unit r c /\
        a IN group_carrier(general_linear_group r) /\
        x IN group_carrier(general_linear_group r)
        ==> group_mul (general_linear_group r) (ring_matrix_scalar r c)
                      (group_mul (general_linear_group r) a x) =
            group_mul (general_linear_group r) a
                      (group_mul (general_linear_group r)
                                 (ring_matrix_scalar r c) x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(ring_matrix_scalar r c:A^N^N) IN group_carrier(general_linear_group r)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC ORBI_SCALAR_CENTRAL THEN ASM_REWRITE_TAC[]);;

let ORBI_ELLIPTIC_CELL_CONJUGATE =
  let lemma = prove
   (`!r a c d:A.
        a IN ring_carrier r /\ c IN ring_carrier r /\ d IN ring_carrier r /\
        ring_mul r a d = ring_1 r
        ==> ring_mul r a (ring_mul r c d) = c`,
    REPEAT STRIP_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN RING_TAC) in
  prove
   (`!(k:A ring) (q:A^2^2) c.
        q IN group_carrier(general_linear_group k) /\
        c IN gl2_elliptic_cell k
        ==> group_mul (general_linear_group k) q
              (group_mul (general_linear_group k) c
                 (group_inv (general_linear_group k) q)) IN
            gl2_elliptic_cell k`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IN_GL2_ELLIPTIC_CELL] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    SUBGOAL_THEN
     `ring_matrix_trace k
        (group_mul (general_linear_group k) (q:A^2^2)
          (group_mul (general_linear_group k) c
             (group_inv (general_linear_group k) q))) =
      ring_matrix_trace k c /\
      ring_matrix_det k
        (group_mul (general_linear_group k) (q:A^2^2)
          (group_mul (general_linear_group k) c
             (group_inv (general_linear_group k) q))) =
      ring_matrix_det k c`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    UNDISCH_TAC `(c:A^2^2) IN group_carrier(general_linear_group k)` THEN
    UNDISCH_TAC `(q:A^2^2) IN group_carrier(general_linear_group k)` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_TRACE_CONJUGATE THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_MATRIX_DET_MUL; RING_MATRIX_MUL; RING_MATRIX_INV;
                   RING_MATRIX_DET_INV] THEN
      MATCH_MP_TAC lemma THEN
      ASM_SIMP_TAC[RING_MATRIX_DET; RING_INV; RING_MUL_RINV]]);;

(* ------------------------------------------------------------------------- *)
(* The three properties of tw x z = z x.                                     *)
(* ------------------------------------------------------------------------- *)

let ORBI_LOWER_TWC = prove
 (`!k:A ring. number_field k ==> continuous_map (prod_topology
   (general_linear_topology (adele_ring k) (adele_topology k)) (idele_topology
   k),general_linear_topology (adele_ring k) (adele_topology k))
   (\p:(((A->complex)->complex)#
 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2#((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool). ring_matrix_mul
   (adele_ring k) (ring_matrix_scalar (adele_ring k) (SND p)) (FST p))`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ORBI_GL_GROUP] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBI_ADELE_GL2) THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
  ASM_REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_FST] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM o_DEF] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `idele_topology (k:A ring)` THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_SND;
               CONTINUOUS_MAP_RING_MATRIX_SCALAR_IDELE]);;

let ORBI_LOWER_SCALE = prove
 (`!(k:A ring) a (x:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) z.
        number_field k /\ ring_unit k a /\
        x IN group_carrier (general_linear_group(adele_ring k)) /\ ring_unit
          (adele_ring k) z
        ==> group_mul (general_linear_group(adele_ring k))
              (ring_matrix_scalar (adele_ring k)
                 (ring_mul (adele_ring k) (adele_map k a) z)) x =
            group_mul (general_linear_group(adele_ring k))
              (ring_matrix_map (adele_map k) (ring_matrix_scalar k a))
              (group_mul (general_linear_group(adele_ring k))
                (ring_matrix_scalar (adele_ring k) z) x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBI_ADELE_GL2) THEN
  SUBGOAL_THEN
   `ring_matrix_map (adele_map k) (ring_matrix_scalar k (a:A):A^2^2) =
    (ring_matrix_scalar (adele_ring k) (adele_map k
      a):(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_SCALAR THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (adele_ring k) (adele_map k (a:A))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_ADELE_MAP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_matrix_scalar (adele_ring k)
       (ring_mul (adele_ring k) (adele_map k (a:A))
         z):(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) =
    group_mul (general_linear_group(adele_ring k)) (ring_matrix_scalar
      (adele_ring k) (adele_map k a))
                    (ring_matrix_scalar (adele_ring k) z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_MATRIX_SCALAR_MUL THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  MATCH_MP_TAC(GROUP_RULE
   `!G a b x:A.
        a IN group_carrier G /\ b IN group_carrier G /\ x IN group_carrier G
        ==> group_mul G (group_mul G a b) x =
            group_mul G a (group_mul G b x)`) THEN
  ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR]);;

let ORBI_LOWER_TWS = prove
 (`!k:A ring. number_field k ==> (!a. ring_unit k a ==> ?b. ring_unit k b /\
   !(x:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) z. x IN
   group_carrier(general_linear_group(adele_ring k)) /\ ring_unit (adele_ring
   k) z ==> ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k)
   (ring_mul (adele_ring k) (adele_map k a) z)) x = group_mul
   (general_linear_group(adele_ring k)) (ring_matrix_map (adele_map k)
   (ring_matrix_scalar k b)) (ring_matrix_mul (adele_ring k)
   (ring_matrix_scalar (adele_ring k) z) x))`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ORBI_GL_GROUP] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN EXISTS_TAC `a:A` THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ORBI_LOWER_SCALE THEN ASM_REWRITE_TAC[]);;

let ORBI_LOWER_TWN = prove
 (`!k:A ring. number_field k ==> (!(x:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) z. x IN
   group_carrier(general_linear_group(adele_ring k)) /\ ring_unit (adele_ring
   k) z ==> idele_norm k (ring_matrix_det (adele_ring k) (ring_matrix_mul
   (adele_ring k) (ring_matrix_scalar (adele_ring k) z) x)) = idele_norm k z
   pow 2 * idele_norm k (ring_matrix_det (adele_ring k) x))`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ORBI_GL_GROUP] THEN
  MAP_EVERY X_GEN_TAC [`x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `z:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ORBI_DET_NORM_MUL; IN_GENERAL_LINEAR_GROUP_SCALAR;
               IDELE_NORM_RING_MATRIX_DET_SCALAR]);;

(* ------------------------------------------------------------------------- *)
(* The elliptic kernel at (x, z x) is invariant under the rational points:   *)
(* the terms are permuted by c -> q c q^-1 (z is central).                   *)
(* ------------------------------------------------------------------------- *)

let ORBI_LOWER_INV = prove
 (`!(k:A ring) (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex).
        number_field k ==> (!q x z. q IN group_carrier(general_linear_group k)
          /\ x IN group_carrier(general_linear_group(adele_ring k)) /\
          ring_unit (adele_ring k) z ==> adelic_kernel_on k (gl2_elliptic_cell
          k) f (group_mul (general_linear_group(adele_ring k)) (ring_matrix_map
          (adele_map k) q) x) (ring_matrix_mul (adele_ring k)
          (ring_matrix_scalar (adele_ring k) z) (group_mul
          (general_linear_group(adele_ring k)) (ring_matrix_map (adele_map k)
          q) x)) = adelic_kernel_on k (gl2_elliptic_cell k) f x
          (ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
          x))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBI_ADELE_GL2) THEN
  MAP_EVERY X_GEN_TAC [`q:A^2^2`; `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `z:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN STRIP_TAC THEN
  MATCH_MP_TAC ADELIC_KERNEL_ON_REINDEX THEN
  EXISTS_TAC
   `\c:A^2^2. group_mul (general_linear_group k) q
               (group_mul (general_linear_group k) c
                  (group_inv (general_linear_group k) q))` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_inv (general_linear_group k) (q:A^2^2) IN
    group_carrier(general_linear_group k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:A^2^2` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; ORBI_ELLIPTIC_CELL_CONJUGATE];
    MAP_EVERY X_GEN_TAC [`c:A^2^2`; `d:A^2^2`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`general_linear_group (k:A ring):(A^2^2)group`;
                   `q:A^2^2`; `c:A^2^2`] (GROUP_RULE
     `!G q c:A.
          q IN group_carrier G /\ c IN group_carrier G
          ==> group_mul G (group_inv G q)
                (group_mul G
                  (group_mul G q (group_mul G c (group_inv G q))) q) = c`))
    THEN
    MP_TAC(ISPECL [`general_linear_group (k:A ring):(A^2^2)group`;
                   `q:A^2^2`; `d:A^2^2`] (GROUP_RULE
     `!G q c:A.
          q IN group_carrier G /\ c IN group_carrier G
          ==> group_mul G (group_inv G q)
                (group_mul G
                  (group_mul G q (group_mul G c (group_inv G q))) q) = c`))
    THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    X_GEN_TAC `d:A^2^2` THEN STRIP_TAC THEN
    EXISTS_TAC
     `group_mul (general_linear_group k)
        (group_inv (general_linear_group k) (q:A^2^2))
        (group_mul (general_linear_group k) d
           (group_inv (general_linear_group k)
              (group_inv (general_linear_group k) q)))` THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; ORBI_ELLIPTIC_CELL_CONJUGATE] THEN
    MATCH_MP_TAC(GROUP_RULE
     `!G q d:A.
          q IN group_carrier G /\ d IN group_carrier G
          ==> group_mul G q
                (group_mul G
                  (group_mul G (group_inv G q)
                     (group_mul G d (group_inv G (group_inv G q))))
                  (group_inv G q)) = d`) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `c:A^2^2` THEN STRIP_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[ORBI_GL_GROUP] THEN
    SUBGOAL_THEN
     `ring_matrix_map (adele_map k)
        (group_mul (general_linear_group k) (q:A^2^2)
          (group_mul (general_linear_group k) c
             (group_inv (general_linear_group k) q))) =
      group_mul (general_linear_group(adele_ring (k:A
        ring)):((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
        (ring_matrix_map (adele_map k) q)
        (group_mul (general_linear_group(adele_ring k)) (ring_matrix_map
          (adele_map k) c)
           (group_inv (general_linear_group(adele_ring k)) (ring_matrix_map
             (adele_map k) q)))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_map (adele_map k) (q:A^2^2) IN group_carrier
       (general_linear_group(adele_ring (k:A ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) /\
      ring_matrix_map (adele_map k) (c:A^2^2) IN group_carrier
        (general_linear_group(adele_ring (k:A ring)):((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`adele_ring (k:A ring)`; `z:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `ring_matrix_map (adele_map k) (q:A^2^2):(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
        `x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
     ORBI_SCALAR_SHIFT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(GROUP_RULE
     `!G q x c s:A.
          q IN group_carrier G /\ x IN group_carrier G /\
          c IN group_carrier G /\ s IN group_carrier G
          ==> group_mul G
                (group_mul G (group_inv G (group_mul G q x))
                   (group_mul G q (group_mul G c (group_inv G q))))
                (group_mul G q (group_mul G s x)) =
              group_mul G (group_mul G (group_inv G x) c)
                          (group_mul G s x)`) THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR]]);;

(* ------------------------------------------------------------------------- *)
(* The vanishing high in the cusp is REG_COMPACT, in the notation of the     *)
(* abstract theorem; then ORB_ELL_INTEGRABLE.                                *)
(* ------------------------------------------------------------------------- *)

let ORBI_LOWER_CUSP = prove
 (`!(k:A ring) (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex).
        number_field k /\ continuous_map (general_linear_topology (adele_ring
          k) (adele_topology k),euclidean) f /\ (?c. compact_in
          (general_linear_topology (adele_ring k) (adele_topology k)) c /\ !x.
          ~(x IN c) ==> f x = Cx(&0))
        ==> (!t0. t0 IN group_carrier(general_linear_group(adele_ring k)) ==>
          ?t. (!x z. x IN group_carrier(general_linear_group(adele_ring k)) /\
          group_mul (general_linear_group(adele_ring k)) x
          (group_inv (general_linear_group(adele_ring k)) t0) IN
          adelic_level_zero k (ring_carrier(ring_of_integers k)) /\ t <
          arch_height k (ring_matrix_map FST (group_mul
          (general_linear_group(adele_ring k)) x (group_inv
          (general_linear_group(adele_ring k)) t0))) /\ ring_unit (adele_ring
          k) z ==> adelic_kernel_on k (gl2_elliptic_cell k) f x
          (ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
          x) = Cx(&0)))`,
  INTRO_TAC "!k f; nf fc cs" THEN
  X_GEN_TAC `t0:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `f:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `t0:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
        REG_COMPACT) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[adelic_kernel_elliptic_part; ORBI_GL_GROUP] THEN
  DISCH_THEN ACCEPT_TAC);;

let ORB_ELL_INTEGRABLE = prove
 (`!(k:A ring) alpha beta s0 nuz omega chi f.
     number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
     continuous_map (idele_topology k,euclidean) chi /\ (!a z. a IN
       principal_ideles k /\ ring_unit (adele_ring k) z ==> chi(ring_mul
       (adele_ring k) a z) = chi z) /\ continuous_map (general_linear_topology
       (adele_ring k) (adele_topology k),euclidean) f /\ (?c. compact_in
       (general_linear_topology (adele_ring k) (adele_topology k)) c /\ !x. ~(x
       IN c) ==> f x = Cx(&0))
     ==> (!x. x IN group_carrier (general_linear_group(adele_ring (k:A
       ring)):((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
              ==> measure_integrable (restrict_measure nuz omega)
                    (\z. chi z *
                         adelic_kernel_elliptic_part k f x (ring_matrix_mul
                (adele_ring k) (ring_matrix_scalar (adele_ring k) z) x))) /\
         measure_integrable (restrict_measure (@m. haar_measure
           (general_linear_group(adele_ring k)) (general_linear_topology
           (adele_ring k) (adele_topology k)) m) s0)
           (\x. measure_integral (restrict_measure nuz omega)
                  (\z. chi z *
                       adelic_kernel_elliptic_part k f x (ring_matrix_mul
                (adele_ring k) (ring_matrix_scalar (adele_ring k) z) x)))`,
  INTRO_TAC "!k alpha beta s0 nuz omega chi f; nf md chic chii fc cs" THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
    `nuz:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
      `omega:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`;
    `chi:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
      `(\(x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
      (z:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)). ring_matrix_mul
      (adele_ring k) (ring_matrix_scalar (adele_ring k) z) x)`;
    `gl2_elliptic_cell (k:A ring)`] ORBI_KERNEL_INTEGRABLE)) THEN
  REWRITE_TAC[adelic_kernel_elliptic_part] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ORBI_LOWER_TWC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ORBI_LOWER_TWS THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ORBI_LOWER_TWN THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ORBI_LOWER_INV THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ORBI_LOWER_CUSP THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* PART V. The upper side: tw x z = sg(z x), s the twisted elliptic set of   *)
(* GL_2(l).                                                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The action of a field automorphism sg on GL_2 of the adeles of l (the     *)
(* first clauses repeat SIGMA_ADELIC_ACT_DET of FLT/oddvanishingnorm.ml,     *)
(* which is not loaded here).                                                *)
(* ------------------------------------------------------------------------- *)

let ORBI_SIGMA_GL = prove
 (`!(l:B ring) (sg:B->B).
        number_field l /\ ring_automorphism l sg
        ==> ring_homomorphism (l,l) sg /\
            (!x:(((B->complex)->complex)#
              ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2. x IN
              group_carrier (general_linear_group(adele_ring l))
                        ==> sigma_adelic_act l sg x IN group_carrier
                (general_linear_group(adele_ring l))) /\
            (!x y:(((B->complex)->complex)#
              ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2.
                 x IN group_carrier (general_linear_group(adele_ring l)) /\ y
                IN group_carrier (general_linear_group(adele_ring l))
                 ==> sigma_adelic_act l sg (group_mul
                (general_linear_group(adele_ring l)) x y) =
                     group_mul (general_linear_group(adele_ring l))
                (sigma_adelic_act l sg x)
                                      (sigma_adelic_act l sg y)) /\
            (!d:B^2^2. d IN group_carrier(general_linear_group l)
                       ==> sigma_adelic_act l sg
                             (ring_matrix_map (adele_map l) d) =
                           ring_matrix_map (adele_map l)
                             (ring_matrix_map sg d)) /\
            (!x:(((B->complex)->complex)#
              ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2.
                 x IN group_carrier (general_linear_group(adele_ring l))
                 ==> idele_norm l (ring_matrix_det (adele_ring l)
                                    (sigma_adelic_act l sg x)) =
                     idele_norm l (ring_matrix_det (adele_ring l) x)) /\
            continuous_map ((general_linear_topology (adele_ring (l:B ring))
              (adele_topology l):((((B->complex)->complex)#
              ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)topology),
              (general_linear_topology (adele_ring (l:B ring)) (adele_topology
              l):((((B->complex)->complex)#
              ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)topology))
              (sigma_adelic_act l sg)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_isomorphism (l,l) (sg:B->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `ring_homomorphism(adele_ring l,adele_ring l)
      (adele_transport ((l:B ring),l) sg)`
  ASSUME_TAC THENL
   [REWRITE_TAC[adele_ring; ADELE_TRANSPORT_PAIRED;
                RING_HOMOMORPHISM_PAIRED2; ETA_AX] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_TRANSPORT;
                 RING_HOMOMORPHISM_FINITE_ADELE_TRANSPORT;
                 DEDEKIND_RING_OF_INTEGERS;
                 RING_ISOMORPHISM_RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`adele_ring (l:B ring)`; `adele_ring (l:B ring)`;
    `adele_transport ((l:B ring),l) sg`] ORBI_GL2_HOM) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[sigma_adelic_act] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[sigma_adelic_act] THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SIGMA_ADELIC_ACT_GLOBAL_POINTS THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:(((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; sigma_adelic_act] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`adele_ring (l:B ring)`; `adele_ring (l:B ring)`;
      `adele_transport ((l:B ring),l) sg`; `x:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`]
     RING_MATRIX_DET_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC IDELE_NORM_GALOIS_INVARIANT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CONTINUOUS_SIGMA_ADELIC_ACT THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The twisted elliptic set is a union of sigma-conjugacy classes.           *)
(* ------------------------------------------------------------------------- *)

let ORBI_SIGMA_CONJ_CLASS = prove
 (`!(l:B ring) (sg:B->B) (d:B^2^2) x.
        ring_homomorphism(l,l) sg /\
        d IN group_carrier(general_linear_group l) /\
        x IN group_carrier(general_linear_group l)
        ==> sigma_conj_class l sg
              (group_mul (general_linear_group l)
                 (group_mul (general_linear_group l)
                    (group_inv (general_linear_group l) x) d)
                 (ring_matrix_map sg x)) =
            sigma_conj_class l sg d`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBI_GL2_HOM) THEN
  REWRITE_TAC[sigma_conj_class; is_sigma_conj; ORBI_GL_GROUP; EXTENSION;
              IN_ELIM_THM] THEN
  X_GEN_TAC `e:B^2^2` THEN AP_TERM_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:B^2^2`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    EXISTS_TAC `group_mul (general_linear_group l) (x:B^2^2) y` THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN
    SUBGOAL_THEN
     `ring_matrix_map (sg:B->B) (x:B^2^2) IN
      group_carrier(general_linear_group l) /\
      ring_matrix_map sg (y:B^2^2) IN group_carrier(general_linear_group l)`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SPEC_TAC(`ring_matrix_map (sg:B->B) (y:B^2^2)`,`v:B^2^2`) THEN
    SPEC_TAC(`ring_matrix_map (sg:B->B) (x:B^2^2)`,`u:B^2^2`) THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN GROUP_TAC;
    DISCH_THEN(X_CHOOSE_THEN `w:B^2^2`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    EXISTS_TAC
     `group_mul (general_linear_group l)
        (group_inv (general_linear_group l) (x:B^2^2)) w` THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    SUBGOAL_THEN
     `ring_matrix_map (sg:B->B) (x:B^2^2) IN
      group_carrier(general_linear_group l) /\
      ring_matrix_map sg (w:B^2^2) IN group_carrier(general_linear_group l)`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SPEC_TAC(`ring_matrix_map (sg:B->B) (w:B^2^2)`,`v:B^2^2`) THEN
    SPEC_TAC(`ring_matrix_map (sg:B->B) (x:B^2^2)`,`u:B^2^2`) THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN GROUP_TAC]);;

let ORBI_TWISTED_SET_CONJ = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) d x.
        ring_homomorphism(l,l) sg /\
        d IN cbd_twisted_elliptic_set (k,l) h sg /\
        x IN group_carrier(general_linear_group l)
        ==> group_mul (general_linear_group l)
              (group_mul (general_linear_group l)
                 (group_inv (general_linear_group l) x) d)
              (ring_matrix_map sg x) IN
            cbd_twisted_elliptic_set (k,l) h sg`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_twisted_elliptic_set; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBI_GL2_HOM) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; ORBI_SIGMA_CONJ_CLASS]);;

(* ------------------------------------------------------------------------- *)
(* The three properties of tw x z = sg(z x).                                 *)
(* ------------------------------------------------------------------------- *)

let ORBI_UPPER_TWC = prove
 (`!(l:B ring) (sg:B->B).
        number_field l /\ ring_automorphism l sg ==> continuous_map
          (prod_topology (general_linear_topology (adele_ring l)
          (adele_topology l)) (idele_topology l),general_linear_topology
          (adele_ring l) (adele_topology l)) (\p:(((B->complex)->complex)#
 ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2#((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool). sigma_adelic_act l
          sg (ring_matrix_mul (adele_ring l) (ring_matrix_scalar (adele_ring l)
          (SND p)) (FST p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `sg:B->B`] ORBI_SIGMA_GL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM o_DEF] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `(general_linear_topology
    (adele_ring (l:B ring)) (adele_topology l):((((B->complex)->complex)#
    ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)topology)` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ORBI_LOWER_TWC THEN ASM_REWRITE_TAC[]);;

let ORBI_UPPER_TWS = prove
 (`!(l:B ring) (sg:B->B).
        number_field l /\ ring_automorphism l sg ==> (!a. ring_unit l a ==> ?b.
          ring_unit l b /\ !(x:(((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2) z. x IN
          group_carrier(general_linear_group(adele_ring l)) /\ ring_unit
          (adele_ring l) z ==> sigma_adelic_act l sg (ring_matrix_mul
          (adele_ring l) (ring_matrix_scalar (adele_ring l) (ring_mul
          (adele_ring l) (adele_map l a) z)) x) = group_mul
          (general_linear_group(adele_ring l)) (ring_matrix_map (adele_map l)
          (ring_matrix_scalar l b)) (sigma_adelic_act l sg (ring_matrix_mul
          (adele_ring l) (ring_matrix_scalar (adele_ring l) z) x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `sg:B->B`] ORBI_SIGMA_GL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sgc")
   (CONJUNCTS_THEN2 (LABEL_TAC "sgm") (CONJUNCTS_THEN2 (LABEL_TAC "sgg")
     (K ALL_TAC))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBI_ADELE_GL2) THEN
  X_GEN_TAC `a:B` THEN DISCH_TAC THEN EXISTS_TAC `(sg:B->B) a` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:(((B->complex)->complex)#
    ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`;
    `z:((B->complex)->complex)#
    ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`] THEN STRIP_TAC THEN
  REWRITE_TAC[ORBI_GL_GROUP] THEN
  MP_TAC(ISPECL [`l:B ring`; `a:B`; `x:(((B->complex)->complex)#
    ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`;
    `z:((B->complex)->complex)#
    ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`]
        ORBI_LOWER_SCALE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(ring_matrix_scalar l (a:B):B^2^2) IN
    group_carrier(general_linear_group l) /\
    group_mul (general_linear_group(adele_ring l)) (ring_matrix_scalar
      (adele_ring l) z) (x:(((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2) IN
    group_carrier (general_linear_group(adele_ring l))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
    MATCH_MP_TAC GROUP_MUL THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (adele_map l) (ring_matrix_scalar l (a:B):B^2^2) IN
    group_carrier (general_linear_group(adele_ring (l:B
      ring)):((((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)group)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "sgm" (fun th -> ASM_SIMP_TAC[th]) THEN
  USE_THEN "sgg" (fun th -> ASM_SIMP_TAC[th]) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_MATRIX_MAP_SCALAR THEN ASM_REWRITE_TAC[]);;

let ORBI_UPPER_TWN = prove
 (`!(l:B ring) (sg:B->B).
        number_field l /\ ring_automorphism l sg ==>
          (!(x:(((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2) z. x IN
          group_carrier(general_linear_group(adele_ring l)) /\ ring_unit
          (adele_ring l) z ==> idele_norm l (ring_matrix_det (adele_ring l)
          (sigma_adelic_act l sg (ring_matrix_mul (adele_ring l)
          (ring_matrix_scalar (adele_ring l) z) x))) = idele_norm l z pow 2 *
          idele_norm l (ring_matrix_det (adele_ring l) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `sg:B->B`] ORBI_SIGMA_GL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o el 4 o CONJUNCTS) THEN
  DISCH_THEN(LABEL_TAC "sgn") THEN
  MAP_EVERY X_GEN_TAC [`x:(((B->complex)->complex)#
    ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`;
    `z:((B->complex)->complex)#
    ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`] THEN STRIP_TAC THEN
  REWRITE_TAC[ORBI_GL_GROUP] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group(adele_ring l)) (ring_matrix_scalar
     (adele_ring l) z) (x:(((B->complex)->complex)#
     ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2) IN
    group_carrier (general_linear_group(adele_ring l))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_MUL THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR];
    ALL_TAC] THEN
  USE_THEN "sgn" (fun th -> ASM_SIMP_TAC[th]) THEN
  ASM_SIMP_TAC[ORBI_DET_NORM_MUL; IN_GENERAL_LINEAR_GROUP_SCALAR;
               IDELE_NORM_RING_MATRIX_DET_SCALAR]);;

(* ------------------------------------------------------------------------- *)
(* The twisted kernel at (x, sg(z x)) is invariant under the rational        *)
(* points: the terms are permuted by d -> q d sg(q)^-1, a sigma-conjugation. *)
(* ------------------------------------------------------------------------- *)

let ORBI_UPPER_INV = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (ph:(((B->complex)->complex)#
   ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex).
        number_field l /\ ring_automorphism l sg
        ==> (!q x z. q IN group_carrier(general_linear_group l) /\ x IN
          group_carrier(general_linear_group(adele_ring l)) /\ ring_unit
          (adele_ring l) z ==> adelic_kernel_on l (cbd_twisted_elliptic_set
          (k,l) h sg) ph (group_mul (general_linear_group(adele_ring l))
          (ring_matrix_map (adele_map l) q) x) (sigma_adelic_act l sg
          (ring_matrix_mul (adele_ring l) (ring_matrix_scalar (adele_ring l) z)
          (group_mul (general_linear_group(adele_ring l)) (ring_matrix_map
          (adele_map l) q) x))) = adelic_kernel_on l (cbd_twisted_elliptic_set
          (k,l) h sg) ph x (sigma_adelic_act l sg (ring_matrix_mul (adele_ring
          l) (ring_matrix_scalar (adele_ring l) z) x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `sg:B->B`] ORBI_SIGMA_GL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sgc")
   (CONJUNCTS_THEN2 (LABEL_TAC "sgm") (CONJUNCTS_THEN2 (LABEL_TAC "sgg")
     (K ALL_TAC))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBI_GL2_HOM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBI_ADELE_GL2) THEN
  MAP_EVERY X_GEN_TAC [`q:B^2^2`; `x:(((B->complex)->complex)#
    ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`;
    `z:((B->complex)->complex)#
    ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_inv (general_linear_group l) (q:B^2^2) IN
    group_carrier(general_linear_group l) /\
    group_inv (general_linear_group l)
      (group_inv (general_linear_group l) (q:B^2^2)) IN
    group_carrier(general_linear_group l) /\
    ring_matrix_map (sg:B->B) (q:B^2^2) IN
    group_carrier(general_linear_group l) /\
    group_inv (general_linear_group l) (ring_matrix_map (sg:B->B) (q:B^2^2))
    IN group_carrier(general_linear_group l) /\
    ring_matrix_map (sg:B->B) (group_inv (general_linear_group l) (q:B^2^2))
    IN group_carrier(general_linear_group l)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  MATCH_MP_TAC ADELIC_KERNEL_ON_REINDEX THEN
  EXISTS_TAC
   `\d:B^2^2.
      group_mul (general_linear_group l)
        (group_mul (general_linear_group l)
           (group_inv (general_linear_group l)
              (group_inv (general_linear_group l) (q:B^2^2))) d)
        (ring_matrix_map (sg:B->B) (group_inv (general_linear_group l) q))`
          THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `d:B^2^2` THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC ORBI_TWISTED_SET_CONJ THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[GROUP_MUL]];
    MAP_EVERY X_GEN_TAC [`c:B^2^2`; `d:B^2^2`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`general_linear_group (l:B ring):(B^2^2)group`;
      `group_inv (general_linear_group l) (q:B^2^2)`; `c:B^2^2`;
      `ring_matrix_map (sg:B->B)
         (group_inv (general_linear_group l) (q:B^2^2))`]
     (GROUP_RULE
       `!G a c r:A.
            a IN group_carrier G /\ c IN group_carrier G /\
            r IN group_carrier G
            ==> group_mul G a
                  (group_mul G
                    (group_mul G (group_mul G (group_inv G a) c) r)
                    (group_inv G r)) = c`)) THEN
    MP_TAC(ISPECL
     [`general_linear_group (l:B ring):(B^2^2)group`;
      `group_inv (general_linear_group l) (q:B^2^2)`; `d:B^2^2`;
      `ring_matrix_map (sg:B->B)
         (group_inv (general_linear_group l) (q:B^2^2))`]
     (GROUP_RULE
       `!G a c r:A.
            a IN group_carrier G /\ c IN group_carrier G /\
            r IN group_carrier G
            ==> group_mul G a
                  (group_mul G
                    (group_mul G (group_mul G (group_inv G a) c) r)
                    (group_inv G r)) = c`)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    X_GEN_TAC `d:B^2^2` THEN STRIP_TAC THEN
    EXISTS_TAC
     `group_mul (general_linear_group l)
        (group_mul (general_linear_group l)
           (group_inv (general_linear_group l) (q:B^2^2)) d)
        (ring_matrix_map (sg:B->B) q)` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ORBI_TWISTED_SET_CONJ THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[GROUP_MUL];
      ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC(GROUP_RULE
       `!G q d u:A.
            q IN group_carrier G /\ d IN group_carrier G /\
            u IN group_carrier G
            ==> group_mul G
                  (group_mul G (group_inv G (group_inv G q))
                     (group_mul G (group_mul G (group_inv G q) d) u))
                  (group_inv G u) = d`) THEN
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `d:B^2^2` THEN STRIP_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[ORBI_GL_GROUP] THEN
    SUBGOAL_THEN
     `ring_matrix_map (adele_map l) (q:B^2^2) IN group_carrier
       (general_linear_group(adele_ring (l:B ring)):((((B->complex)->complex)#
       ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)group) /\
      ring_matrix_map (adele_map l) (d:B^2^2) IN group_carrier
        (general_linear_group(adele_ring (l:B ring)):((((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)group) /\
      ring_matrix_map (adele_map l) (ring_matrix_map (sg:B->B) (q:B^2^2)) IN
      group_carrier (general_linear_group(adele_ring (l:B
        ring)):((((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)group) /\
      group_mul (general_linear_group(adele_ring l)) (ring_matrix_scalar
        (adele_ring l) z) (x:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2) IN
      group_carrier (general_linear_group(adele_ring l))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[] THEN MATCH_MP_TAC GROUP_MUL THEN
      ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `sigma_adelic_act l sg
        (group_mul (general_linear_group(adele_ring l)) (ring_matrix_scalar
          (adele_ring l) z) (x:(((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)) IN
      group_carrier (general_linear_group(adele_ring l))`
    ASSUME_TAC THENL
     [USE_THEN "sgc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_map (adele_map l)
        (group_mul (general_linear_group l)
          (group_mul (general_linear_group l)
             (group_inv (general_linear_group l)
                (group_inv (general_linear_group l) (q:B^2^2))) d)
          (ring_matrix_map (sg:B->B) (group_inv (general_linear_group l) q))) =
      group_mul (general_linear_group(adele_ring (l:B
        ring)):((((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)group)
        (group_mul (general_linear_group(adele_ring l))
           (group_inv (general_linear_group(adele_ring l))
              (group_inv (general_linear_group(adele_ring l)) (ring_matrix_map
                (adele_map l) q)))
           (ring_matrix_map (adele_map l) d))
        (group_inv (general_linear_group(adele_ring l))
           (ring_matrix_map (adele_map l) (ring_matrix_map sg q)))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `sigma_adelic_act l sg
        (group_mul (general_linear_group(adele_ring l)) (ring_matrix_scalar
          (adele_ring l) z)
           (group_mul (general_linear_group(adele_ring l)) (ring_matrix_map
             (adele_map l) (q:B^2^2))
                             (x:(((B->complex)->complex)#
                ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2))) =
      group_mul (general_linear_group(adele_ring l))
        (ring_matrix_map (adele_map l) (ring_matrix_map (sg:B->B) q))
        (sigma_adelic_act l sg
           (group_mul (general_linear_group(adele_ring l)) (ring_matrix_scalar
             (adele_ring l) z) x))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL
       [`adele_ring (l:B ring)`; `z:((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`;
        `ring_matrix_map (adele_map l) (q:B^2^2):(((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`;
          `x:(((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`]
       ORBI_SCALAR_SHIFT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(GROUP_RULE
     `!G q x c r w:A.
          q IN group_carrier G /\ x IN group_carrier G /\
          c IN group_carrier G /\ r IN group_carrier G /\
          w IN group_carrier G
          ==> group_mul G
                (group_mul G (group_inv G (group_mul G q x))
                   (group_mul G
                      (group_mul G (group_inv G (group_inv G q)) c)
                      (group_inv G r)))
                (group_mul G r w) =
              group_mul G (group_mul G (group_inv G x) c) w`) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The vanishing high in the cusp is REG_COMPACT_ABOVE; then                 *)
(* ORB_ELL_INTEGRABLE_ABOVE.                                                 *)
(* ------------------------------------------------------------------------- *)

let ORBI_UPPER_CUSP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (ph:(((B->complex)->complex)#
   ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex).
        cbd_cyclic_extension (k,l) h sg /\ continuous_map
          (general_linear_topology (adele_ring l) (adele_topology l),euclidean)
          ph /\ (?c. compact_in (general_linear_topology (adele_ring l)
          (adele_topology l)) c /\ !x. ~(x IN c) ==> ph x = Cx(&0))
        ==> (!t0. t0 IN group_carrier(general_linear_group(adele_ring l)) ==>
          ?t. (!x z. x IN group_carrier(general_linear_group(adele_ring l)) /\
          group_mul (general_linear_group(adele_ring l)) x
          (group_inv (general_linear_group(adele_ring l)) t0) IN
          adelic_level_zero l (ring_carrier(ring_of_integers l)) /\ t <
          arch_height l (ring_matrix_map FST (group_mul
          (general_linear_group(adele_ring l)) x (group_inv
          (general_linear_group(adele_ring l)) t0))) /\ ring_unit (adele_ring
          l) z ==> adelic_kernel_on l (cbd_twisted_elliptic_set (k,l) h sg) ph
          x (sigma_adelic_act l sg (ring_matrix_mul (adele_ring l)
          (ring_matrix_scalar (adele_ring l) z) x)) = Cx(&0)))`,
  INTRO_TAC "!k l h sg ph; cyc fc cs" THEN
  X_GEN_TAC `t0:(((B->complex)->complex)#
    ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `ph:(((B->complex)->complex)#
     ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex`;
    `t0:(((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`]
      REG_COMPACT_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ORBI_GL_GROUP] THEN
  DISCH_THEN ACCEPT_TAC);;

let ORB_ELL_INTEGRABLE_ABOVE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) alpha beta s0 nuz omega chi ph.
     cbd_cyclic_extension (k,l) h sg /\
     cbd_measure_data l alpha beta s0 nuz omega /\
     continuous_map (idele_topology l,euclidean) chi /\ (!a z. a IN
       principal_ideles l /\ ring_unit (adele_ring l) z ==> chi(ring_mul
       (adele_ring l) a z) = chi z) /\ continuous_map (general_linear_topology
       (adele_ring l) (adele_topology l),euclidean) ph /\ (?c. compact_in
       (general_linear_topology (adele_ring l) (adele_topology l)) c /\ !x. ~(x
       IN c) ==> ph x = Cx(&0))
     ==> (!x. x IN group_carrier (general_linear_group(adele_ring (l:B
       ring)):((((B->complex)->complex)#
       ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)group)
              ==> measure_integrable (restrict_measure nuz omega)
                    (\z. chi z *
                         adelic_kernel_on l
                           (cbd_twisted_elliptic_set (k,l) h sg) ph x
                           (sigma_adelic_act l sg (ring_matrix_mul (adele_ring
                l) (ring_matrix_scalar (adele_ring l) z) x)))) /\
         measure_integrable (restrict_measure (@m. haar_measure
           (general_linear_group(adele_ring l)) (general_linear_topology
           (adele_ring l) (adele_topology l)) m) s0)
           (\x. measure_integral (restrict_measure nuz omega)
                  (\z. chi z *
                       adelic_kernel_on l
                         (cbd_twisted_elliptic_set (k,l) h sg) ph x
                         (sigma_adelic_act l sg (ring_matrix_mul (adele_ring l)
                (ring_matrix_scalar (adele_ring l) z) x))))`,
  INTRO_TAC "!k l h sg alpha beta s0 nuz omega chi ph;
             cyc md chic chii fc cs" THEN
  SUBGOAL_THEN `number_field (l:B ring) /\ ring_automorphism l (sg:B->B)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "cyc" MP_TAC THEN REWRITE_TAC[cbd_cyclic_extension] THEN
    MESON_TAC[GALOIS_GROUP_RING_AUTOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`l:B ring`; `alpha:real`; `beta:real`; `s0:(((B->complex)->complex)#
     ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->bool`;
    `nuz:(((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool))measure_space`;
      `omega:((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->bool`;
    `chi:((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex`;
      `ph:(((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex`;
      `(\(x:(((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)
      (z:((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool)). sigma_adelic_act l sg
      (ring_matrix_mul (adele_ring l) (ring_matrix_scalar (adele_ring l) z)
      x))`;
    `cbd_twisted_elliptic_set (k:A ring,l:B ring) h sg`]
   ORBI_KERNEL_INTEGRABLE)) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ORBI_UPPER_TWC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ORBI_UPPER_TWS THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ORBI_UPPER_TWN THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ORBI_UPPER_INV THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ORBI_UPPER_CUSP THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* PART VI. Additivity of the two sides.                                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The kernel of a finite sum of test functions is the sum of the kernels    *)
(* at points of GL_2 of the adeles (finite supports).                        *)
(* ------------------------------------------------------------------------- *)

let ORBI_KERNEL_VSUM = prove
 (`!(k:A ring) (fj:J->(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) (jt:J->bool)
   s x y.
        number_field k /\ FINITE jt /\
        (!j. j IN jt ==> continuous_map (general_linear_topology (adele_ring k)
          (adele_topology k),euclidean) (fj j) /\ (?c. compact_in
          (general_linear_topology (adele_ring k) (adele_topology k)) c /\ !x.
          ~(x IN c) ==> (fj j) x = Cx(&0))) /\
        x IN group_carrier (general_linear_group(adele_ring k)) /\ y IN
          group_carrier (general_linear_group(adele_ring k))
        ==> adelic_kernel_on k s (\w. vsum jt (\j. fj j w)) x y =
            vsum jt (\j. adelic_kernel_on k s (fj j) x y)`,
  INTRO_TAC "!k fj jt s x y; nf fin tst xg yg" THEN
  MATCH_MP_TAC ADELIC_KERNEL_ON_VSUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `j:J` THEN DISCH_TAC THEN
  USE_THEN "tst" (MP_TAC o SPEC `j:J`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
    `cs:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "supp")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `cs:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
    `{x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2}`;
    `{y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2}`]
        ORBI_GLOBAL_POINTS_FINITE) THEN
  ASM_REWRITE_TAC[COMPACT_IN_SING; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  MATCH_MP_TAC(MESON[FINITE_SUBSET]
   `!s t:(A^2^2)->bool. s SUBSET t ==> FINITE t ==> FINITE s`) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `c:A^2^2` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] THEN REWRITE_TAC[]
    THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  USE_THEN "supp" (fun th -> DISCH_THEN(MP_TAC o MATCH_MP th)) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The double integral of the abstract theorem is additive in the test       *)
(* function and in the function chi.                                         *)
(* ------------------------------------------------------------------------- *)

let ORBI_SIDE_VSUM = prove
 (`!(k:A ring) alpha beta s0 nuz omega (chi:((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    (fj:J->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
      (jt:J->bool) (tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) s.
        number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
        continuous_map (idele_topology k,euclidean) chi /\ (!a z. a IN
          principal_ideles k /\ ring_unit (adele_ring k) z ==> chi(ring_mul
          (adele_ring k) a z) = chi z) /\ FINITE jt /\
        (!j. j IN jt ==> continuous_map (general_linear_topology (adele_ring k)
          (adele_topology k),euclidean) (fj j) /\ (?c. compact_in
          (general_linear_topology (adele_ring k) (adele_topology k)) c /\ !x.
          ~(x IN c) ==> (fj j) x = Cx(&0))) /\
        continuous_map (prod_topology (general_linear_topology (adele_ring k)
          (adele_topology k)) (idele_topology k),general_linear_topology
          (adele_ring k) (adele_topology k)) (\p:(((A->complex)->complex)#
 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2#((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool). tw (FST p) (SND p))
          /\ (!a. ring_unit k a ==> ?b. ring_unit k b /\
          !(x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) z. x IN
          group_carrier(general_linear_group(adele_ring k)) /\ ring_unit
          (adele_ring k) z ==> tw x (ring_mul (adele_ring k) (adele_map k a) z)
          = group_mul (general_linear_group(adele_ring k)) (ring_matrix_map
          (adele_map k) (ring_matrix_scalar k b)) (tw x z)) /\
          (!(x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) z. x IN
          group_carrier(general_linear_group(adele_ring k)) /\ ring_unit
          (adele_ring k) z ==> idele_norm k (ring_matrix_det (adele_ring k) (tw
          x z)) = idele_norm k z pow 2 * idele_norm k (ring_matrix_det
          (adele_ring k) x)) /\
        (!j. j IN jt ==> (!q x z. q IN group_carrier(general_linear_group k) /\
          x IN group_carrier(general_linear_group(adele_ring k)) /\ ring_unit
          (adele_ring k) z ==> adelic_kernel_on k s (fj j) (group_mul
          (general_linear_group(adele_ring k)) (ring_matrix_map (adele_map k)
          q) x) (tw (group_mul (general_linear_group(adele_ring k))
          (ring_matrix_map (adele_map k) q) x) z) = adelic_kernel_on k s (fj j)
          x (tw x z))) /\
        (!j. j IN jt ==> (!t0. t0 IN
          group_carrier(general_linear_group(adele_ring k)) ==> ?t. (!x z.
          x IN group_carrier(general_linear_group(adele_ring k)) /\
          group_mul (general_linear_group(adele_ring k)) x (group_inv
          (general_linear_group(adele_ring k)) t0) IN adelic_level_zero k
          (ring_carrier(ring_of_integers k)) /\ t < arch_height k
          (ring_matrix_map FST (group_mul (general_linear_group(adele_ring k))
          x (group_inv (general_linear_group(adele_ring k)) t0))) /\ ring_unit
          (adele_ring k) z ==> adelic_kernel_on k s (fj j) x (tw x z) =
          Cx(&0))))
        ==> measure_integral (restrict_measure (@m. haar_measure
          (general_linear_group(adele_ring k)) (general_linear_topology
          (adele_ring k) (adele_topology k)) m) s0)
              (\x. measure_integral (restrict_measure nuz omega)
                     (\z. chi z *
                          adelic_kernel_on k s (\w. vsum jt (\j. fj j w))
                                           x (tw x z))) =
            vsum jt
              (\j. measure_integral (restrict_measure (@m. haar_measure
                (general_linear_group(adele_ring k)) (general_linear_topology
                (adele_ring k) (adele_topology k)) m) s0)
                     (\x. measure_integral (restrict_measure nuz omega)
                            (\z. chi z *
                                 adelic_kernel_on k s (fj j) x (tw x z))))`,
  INTRO_TAC "!k alpha beta s0 nuz omega chi fj jt tw s;
             nf md chic chii fin tst twc tws twn inv cusp" THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
    `nuz:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
      `omega:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`]
      ORBI_SLAB_DOMAIN) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "apos haar fd sub sc sfin smeas" THEN
  SUBGOAL_THEN
   `measure_carrier (restrict_measure (@m:((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space.
     haar_measure (general_linear_group(adele_ring (k:A ring)))
     (general_linear_topology (adele_ring k) (adele_topology k)) m)
     (s0:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)) = s0`
  (LABEL_TAC "car") THENL [ASM_SIMP_TAC[RESTRICT_MEASURE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j:J. j IN jt
          ==> (!x. x IN group_carrier (general_linear_group(adele_ring k))
                   ==> measure_integrable (restrict_measure nuz omega)
                         (\z. (chi:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) z *
                              adelic_kernel_on k s
                                ((fj:J->(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
                j) x
                                ((tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) x z)))
                /\
              measure_integrable (restrict_measure (@m. haar_measure
                (general_linear_group(adele_ring k)) (general_linear_topology
                (adele_ring k) (adele_topology k)) m) s0)
                (\x. measure_integral (restrict_measure nuz omega)
                       (\z. chi z * adelic_kernel_on k s (fj j) x (tw x z)))`
  (LABEL_TAC "int") THENL
   [X_GEN_TAC `j:J` THEN DISCH_TAC THEN
    MATCH_MP_TAC ORBI_KERNEL_INTEGRABLE THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
    REMOVE_THEN "tst" (MP_TAC o SPEC `j:J`) THEN
    REMOVE_THEN "inv" (MP_TAC o SPEC `j:J`) THEN
    REMOVE_THEN "cusp" (MP_TAC o SPEC `j:J`) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `measure_integral (restrict_measure (@m:((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space.
     haar_measure (general_linear_group(adele_ring (k:A ring)))
     (general_linear_topology (adele_ring k) (adele_topology k)) m) s0)
      (\x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. measure_integral
        (restrict_measure nuz omega)
         (\z:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool). vsum jt
            (\j:J. (chi:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) z *
                   adelic_kernel_on k s ((fj:J->(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
                j) x
                     ((tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) x z))))`
                THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ORBI_INTEGRAL_EQ THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC
      THEN
    SUBGOAL_THEN `(x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
      (general_linear_group(adele_ring k))` ASSUME_TAC THENL
     [USE_THEN "sc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC ORBI_INNER_EQ THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `fj:J->(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
       `jt:J->bool`; `s:(A^2^2)->bool`;
      `x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
        `(tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) x z`]
        ORBI_KERNEL_VSUM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ORBI_TW_CARRIER THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[VSUM_COMPLEX_LMUL];
    MP_TAC(ISPECL
     [`restrict_measure (@m:((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space.
       haar_measure (general_linear_group(adele_ring (k:A ring)))
       (general_linear_topology (adele_ring k) (adele_topology k)) m)
       (s0:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)`;
      `restrict_measure nuz (omega:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)`;
      `\(j:J) (x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
        (z:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)).
          (chi:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) z *
          adelic_kernel_on k s ((fj:J->(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) j)
            x
            ((tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) x z)`;
      `jt:J->bool`] MEASURE_INTEGRAL_ITERATED_VSUM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`j:J`; `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] THEN STRIP_TAC
       THEN
      USE_THEN "int" (MP_TAC o SPEC `j:J`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
      USE_THEN "sc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `j:J` THEN DISCH_TAC THEN
      USE_THEN "int" (MP_TAC o SPEC `j:J`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]]);;

let ORBI_SIDE_CHARACTER_VSUM = prove
 (`!(k:A ring) alpha beta s0 nuz omega (ct:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)->bool)
    (f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
      (tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) s.
        number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
        FINITE ct /\ (!chi. chi IN ct ==> continuous_map (idele_topology
          k,euclidean) chi /\ (!a z. a IN principal_ideles k /\ ring_unit
          (adele_ring k) z ==> chi(ring_mul (adele_ring k) a z) = chi z)) /\
        continuous_map (general_linear_topology (adele_ring k) (adele_topology
          k),euclidean) f /\ (?c. compact_in (general_linear_topology
          (adele_ring k) (adele_topology k)) c /\ !x. ~(x IN c) ==> f x =
          Cx(&0)) /\ continuous_map (prod_topology (general_linear_topology
          (adele_ring k) (adele_topology k)) (idele_topology
          k),general_linear_topology (adele_ring k) (adele_topology k))
          (\p:(((A->complex)->complex)#
 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2#((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool). tw (FST p) (SND p))
          /\ (!a. ring_unit k a ==> ?b. ring_unit k b /\
          !(x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) z. x IN
          group_carrier(general_linear_group(adele_ring k)) /\ ring_unit
          (adele_ring k) z ==> tw x (ring_mul (adele_ring k) (adele_map k a) z)
          = group_mul (general_linear_group(adele_ring k)) (ring_matrix_map
          (adele_map k) (ring_matrix_scalar k b)) (tw x z)) /\
          (!(x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) z. x IN
          group_carrier(general_linear_group(adele_ring k)) /\ ring_unit
          (adele_ring k) z ==> idele_norm k (ring_matrix_det (adele_ring k) (tw
          x z)) = idele_norm k z pow 2 * idele_norm k (ring_matrix_det
          (adele_ring k) x)) /\
        (!q x z. q IN group_carrier(general_linear_group k) /\ x IN
          group_carrier(general_linear_group(adele_ring k)) /\ ring_unit
          (adele_ring k) z ==> adelic_kernel_on k s f (group_mul
          (general_linear_group(adele_ring k)) (ring_matrix_map (adele_map k)
          q) x) (tw (group_mul (general_linear_group(adele_ring k))
          (ring_matrix_map (adele_map k) q) x) z) = adelic_kernel_on k s f x
          (tw x z)) /\ (!t0. t0 IN
          group_carrier(general_linear_group(adele_ring k)) ==> ?t. (!x z.
          x IN group_carrier(general_linear_group(adele_ring k)) /\
          group_mul (general_linear_group(adele_ring k)) x (group_inv
          (general_linear_group(adele_ring k)) t0) IN adelic_level_zero k
          (ring_carrier(ring_of_integers k)) /\ t < arch_height k
          (ring_matrix_map FST (group_mul (general_linear_group(adele_ring k))
          x (group_inv (general_linear_group(adele_ring k)) t0))) /\ ring_unit
          (adele_ring k) z ==> adelic_kernel_on k s f x (tw x z) = Cx(&0)))
        ==> measure_integral (restrict_measure (@m. haar_measure
          (general_linear_group(adele_ring k)) (general_linear_topology
          (adele_ring k) (adele_topology k)) m) s0)
              (\x. measure_integral (restrict_measure nuz omega)
                     (\z. vsum ct (\chi. chi z) *
                          adelic_kernel_on k s f x (tw x z))) =
            vsum ct
              (\chi. measure_integral (restrict_measure (@m. haar_measure
                (general_linear_group(adele_ring k)) (general_linear_topology
                (adele_ring k) (adele_topology k)) m) s0)
                       (\x. measure_integral (restrict_measure nuz omega)
                              (\z. chi z *
                                   adelic_kernel_on k s f x (tw x z))))`,
  INTRO_TAC "!k alpha beta s0 nuz omega ct f tw s;
             nf md fin chis fc cs twc tws twn inv cusp" THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
    `nuz:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
      `omega:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`]
      ORBI_SLAB_DOMAIN) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "apos haar fd sub sc sfin smeas" THEN
  SUBGOAL_THEN
   `measure_carrier (restrict_measure (@m:((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space.
     haar_measure (general_linear_group(adele_ring (k:A ring)))
     (general_linear_topology (adele_ring k) (adele_topology k)) m)
     (s0:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)) = s0`
  (LABEL_TAC "car") THENL [ASM_SIMP_TAC[RESTRICT_MEASURE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!chi:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex.
        chi IN ct
        ==> (!x. x IN group_carrier (general_linear_group(adele_ring k))
                 ==> measure_integrable (restrict_measure nuz omega)
                       (\z. chi z *
                            adelic_kernel_on k s (f:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
                x
                              ((tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) x z)))
                /\
            measure_integrable (restrict_measure (@m. haar_measure
              (general_linear_group(adele_ring k)) (general_linear_topology
              (adele_ring k) (adele_topology k)) m) s0)
              (\x. measure_integral (restrict_measure nuz omega)
                     (\z. chi z * adelic_kernel_on k s f x (tw x z)))`
  (LABEL_TAC "int") THENL
   [X_GEN_TAC `chi:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex` THEN DISCH_TAC
     THEN
    MATCH_MP_TAC ORBI_KERNEL_INTEGRABLE THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
    REMOVE_THEN "chis" (MP_TAC o SPEC `chi:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `measure_integral (restrict_measure (@m:((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space.
     haar_measure (general_linear_group(adele_ring (k:A ring)))
     (general_linear_topology (adele_ring k) (adele_topology k)) m) s0)
      (\x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. measure_integral
        (restrict_measure nuz omega)
         (\z:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool). vsum ct
            (\chi:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex.
                 chi z *
                 adelic_kernel_on k s (f:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
                x
                   ((tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) x z))))`
                THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
    ASM_SIMP_TAC[VSUM_COMPLEX_RMUL];
    MP_TAC(ISPECL
     [`restrict_measure (@m:((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space.
       haar_measure (general_linear_group(adele_ring (k:A ring)))
       (general_linear_topology (adele_ring k) (adele_topology k)) m)
       (s0:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)`;
      `restrict_measure nuz (omega:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)`;
      `\(chi:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
        (x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
        (z:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)).
          chi z *
          adelic_kernel_on k s (f:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) x
            ((tw:(((A->complex)->complex)#
((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) x z)`;
      `ct:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)->bool`]
        MEASURE_INTEGRAL_ITERATED_VSUM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`chi:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
       `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] THEN
      STRIP_TAC THEN
      USE_THEN "int" (MP_TAC o SPEC `chi:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
      USE_THEN "sc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `chi:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex` THEN
        DISCH_TAC THEN
      USE_THEN "int" (MP_TAC o SPEC `chi:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]]);;

(* ------------------------------------------------------------------------- *)
(* A Hecke character is a continuous function on the ideles that is          *)
(* invariant under the principal ideles.                                     *)
(* ------------------------------------------------------------------------- *)

let HECKE_CHARACTER_PRINCIPAL_INVARIANT = prove
 (`!(k:A ring) (chi:((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex).
        number_field k /\ hecke_character k chi ==> continuous_map
          (idele_topology k,euclidean) chi /\ (!a z. a IN principal_ideles k /\
          ring_unit (adele_ring k) z ==> chi(ring_mul (adele_ring k) a z) = chi
          z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HECKE_CHARACTER] THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
  INTRO_TAC "nf nz mul one cont" THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`a:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `z:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_unit (adele_ring k) (a:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))` ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` PRINCIPAL_IDELES_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "mul" (MP_TAC o SPECL [`a:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `z:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "one" (MP_TAC o SPEC `a:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The three additivity statements of the interface.                         *)
(* ------------------------------------------------------------------------- *)

let ORB_ELLIPTIC_SIDE_VSUM = prove
 (`!(k:A ring) alpha beta s0 nuz omega chi (m:num) fj.
     number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
     hecke_character k chi /\
     (!j. j < m ==> continuous_map (general_linear_topology (adele_ring k)
       (adele_topology k),euclidean) (fj j) /\ (?c. compact_in
       (general_linear_topology (adele_ring k) (adele_topology k)) c /\ !x. ~(x
       IN c) ==> (fj j) x = Cx(&0)))
     ==> cbd_elliptic_side k s0 nuz omega chi
           (\x. vsum {j | j < m} (\j. fj j x)) =
         vsum {j | j < m}
              (\j. cbd_elliptic_side k s0 nuz omega chi (fj j))`,
  INTRO_TAC "!k alpha beta s0 nuz omega chi m fj; nf md hc tst" THEN
  MP_TAC(ISPECL [`k:A ring`; `chi:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
    HECKE_CHARACTER_PRINCIPAL_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[cbd_elliptic_side; adelic_kernel_elliptic_part] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
    `nuz:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
      `omega:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`;
    `chi:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `fj:num->(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`; `{j:num
      | j < m}`;
    `(\(x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
      (z:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)). ring_matrix_mul
      (adele_ring k) (ring_matrix_scalar (adele_ring k) z) x)`;
      `gl2_elliptic_cell (k:A ring)`] ORBI_SIDE_VSUM)) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ORBI_LOWER_TWC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ORBI_LOWER_TWS THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ORBI_LOWER_TWN THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC ORBI_LOWER_INV THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC ORBI_LOWER_CUSP THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "tst" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let ORB_TWISTED_ELLIPTIC_SIDE_VSUM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) alpha beta s0 nuz omega chi
    (m:num) pj.
     cbd_cyclic_extension (k,l) h sg /\
     cbd_measure_data l alpha beta s0 nuz omega /\
     hecke_character l chi /\
     (!j. j < m ==> continuous_map (general_linear_topology (adele_ring l)
       (adele_topology l),euclidean) (pj j) /\ (?c. compact_in
       (general_linear_topology (adele_ring l) (adele_topology l)) c /\ !x. ~(x
       IN c) ==> (pj j) x = Cx(&0)))
     ==> cbd_twisted_elliptic_side (k,l) h sg s0 nuz omega chi
           (\x. vsum {j | j < m} (\j. pj j x)) =
         vsum {j | j < m}
              (\j. cbd_twisted_elliptic_side (k,l) h sg s0 nuz omega chi
                     (pj j))`,
  INTRO_TAC "!k l h sg alpha beta s0 nuz omega chi m pj; cyc md hc tst" THEN
  SUBGOAL_THEN `number_field (l:B ring) /\ ring_automorphism l (sg:B->B)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "cyc" MP_TAC THEN REWRITE_TAC[cbd_cyclic_extension] THEN
    MESON_TAC[GALOIS_GROUP_RING_AUTOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `chi:((B->complex)->complex)#
    ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex`]
    HECKE_CHARACTER_PRINCIPAL_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[cbd_twisted_elliptic_side] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`l:B ring`; `alpha:real`; `beta:real`; `s0:(((B->complex)->complex)#
     ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->bool`;
    `nuz:(((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool))measure_space`;
      `omega:((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->bool`;
    `chi:((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex`;
      `pj:num->(((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex`; `{j:num
      | j < m}`;
    `(\(x:(((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)
      (z:((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool)). sigma_adelic_act l sg
      (ring_matrix_mul (adele_ring l) (ring_matrix_scalar (adele_ring l) z)
      x))`; `cbd_twisted_elliptic_set (k:A ring,l:B ring) h sg`]
   ORBI_SIDE_VSUM)) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ORBI_UPPER_TWC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ORBI_UPPER_TWS THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ORBI_UPPER_TWN THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC ORBI_UPPER_INV THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC ORBI_UPPER_CUSP THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "tst" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let ORB_ELLIPTIC_SIDE_CHARACTER_VSUM = prove
 (`!(k:A ring) alpha beta s0 nuz omega (t:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)->bool) f.
     number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
     FINITE t /\ (!chi. chi IN t ==> continuous_map (idele_topology
       k,euclidean) chi /\ (!a z. a IN principal_ideles k /\ ring_unit
       (adele_ring k) z ==> chi(ring_mul (adele_ring k) a z) = chi z)) /\
       continuous_map (general_linear_topology (adele_ring k) (adele_topology
       k),euclidean) f /\ (?c. compact_in (general_linear_topology (adele_ring
       k) (adele_topology k)) c /\ !x. ~(x IN c) ==> f x = Cx(&0))
     ==> cbd_elliptic_side k s0 nuz omega (\z. vsum t (\chi. chi z)) f =
         vsum t (\chi. cbd_elliptic_side k s0 nuz omega chi f)`,
  INTRO_TAC "!k alpha beta s0 nuz omega t f; nf md fin chis fc cs" THEN
  REWRITE_TAC[cbd_elliptic_side; adelic_kernel_elliptic_part] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
    `nuz:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
      `omega:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`;
    `t:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)->bool`;
      `f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
      `(\(x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
      (z:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)). ring_matrix_mul
      (adele_ring k) (ring_matrix_scalar (adele_ring k) z) x)`;
    `gl2_elliptic_cell (k:A ring)`] ORBI_SIDE_CHARACTER_VSUM)) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ORBI_LOWER_TWC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ORBI_LOWER_TWS THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ORBI_LOWER_TWN THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ORBI_LOWER_INV THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ORBI_LOWER_CUSP THEN ASM_REWRITE_TAC[]]);;

the_interface := cbd_orb_integrable_saved_interface;;
type_invention_error := cbd_orb_integrable_saved_tie;;
