(* ========================================================================= *)
(* cbd_bad_descent.ml -- the matching functions at the non-split bad places  *)
(* of GL2 (Langlands-Tunnell), first file: general lemmas, test functions    *)
(* and the descent of twisted orbital integrals to a closed subgroup of the  *)
(* twisted centralizer. The second file, cbd_bad_orbcalc.ml, needs this      *)
(* file and has the statements for a cyclic pair. Nothing here depends on    *)
(* another file on the non-split bad places except the definitions.          *)
(*                                                                           *)
(* Main theorems:                                                            *)
(*                                                                           *)
(*   IS_TEST_FN_ON_REGULAR         a test function (locally constant, zero   *)
(*                                 off a compact set) on a Hausdorff space   *)
(*                                 is continuous, Borel, of compact support  *)
(*                                 and bounded                               *)
(*   IS_TEST_FN_ON_ADD, IS_TEST_FN_ON_RESTRICT_CLOPEN                        *)
(*   DESCENT_WEIGHT_EXISTS         for a closed subgroup H with Haar measure *)
(*                                 etam and a compact c: a test function     *)
(*                                 al >= 0 with INT_H al(h'^-1 h y) = 1 for  *)
(*                                 h in H, y in c (al = 1_V / b, V = c u, u  *)
(*                                 a compact open subgroup, b(x) = etam{h |  *)
(*                                 h^-1 x in V}; left invariance only)       *)
(*   DESCENT_TEST_FN               u |-> INT_G al(x) ph(x^-1 u d0 s(x)) is a *)
(*                                 test function on H (tube lemma)           *)
(*   DESCENT_TWISTED_ORBITAL_INTEGRAL                                        *)
(*                                 the twisted orbital integral of ph at     *)
(*                                 u0 d0 is the orbital integral on H at u0  *)
(*                                 of the fibre integral: the section        *)
(*                                 function on G is W(x) = INT_H w(h)        *)
(*                                 al(h^-1 x); Tonelli on tt x H for its     *)
(*                                 section property and for the              *)
(*                                 integrability of w(h) P(h^-1 u0 h),       *)
(*                                 Fubini on G x H for the value             *)
(*                                                                           *)
(* The section at the top has the general lemmas of both                     *)
(* parts (measurability, integrability, Haar measures, the tube lemma,       *)
(* centralizers, scalar matrices, the norm of a cyclic extension as a        *)
(* product of conjugates, unions of cosets of an open subgroup). All other   *)
(* names begin with CBDOI_.                                                  *)
(* ========================================================================= *)

let cbd_bad_descent_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_bad_defs.ml";;
type_invention_error := false;;
needs "FLT/twistedsum.ml";;
type_invention_error := true;;

let cbd_bad_descent_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* Assume chosen conjuncts (numbered from 0) of the conclusion of a theorem  *)
(* `p ==> c0 /\ .. /\ cn` whose hypothesis p follows from the assumptions by *)
(* rewriting.                                                                *)

let CBDOI_FACTS_TAC th ks =
  MP_TAC th THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th' ->
    let ths = CONJUNCTS th' in
    MAP_EVERY (fun k -> ASSUME_TAC(el k ths)) ks);;

(* ========================================================================= *)
(* GENERAL LEMMAS (measures, integrals, Haar measures, topology, groups,     *)
(* matrices, the norm of a cyclic extension, cosets of an open subgroup).    *)
(* Each is stated in standard form.                                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Measurable functions.                                                     *)
(* ------------------------------------------------------------------------- *)

(* A Borel measurable real function is measurable for a measure on the       *)
(* space whose measurable sets include the Borel sets (the local lemma       *)
(* "bridge" of FLT/fundomain.ml).                                            *)

let CBDOI_BOREL_IMP_MEASURE_MEASURABLE = prove
 (`!(top:A topology) (m:A measure_space) (f:A->real).
     measure_carrier m = topspace top /\
     (!s. borel_in top s ==> s IN measure_sets m) /\
     borel_measurable_map (top,euclideanreal) f
     ==> measure_measurable m (lift o f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN
  X_GEN_TAC `t:real` THEN
  SUBGOAL_THEN
   `borel_in top {x:A | x IN topspace top /\ f x IN {y | (t:real) < y}}`
  MP_TAC THENL
   [UNDISCH_TAC `borel_measurable_map (top,euclideanreal) (f:A->real)` THEN
    REWRITE_TAC[borel_measurable_map] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
    REWRITE_TAC[GSYM REAL_OPEN_IN;
                REWRITE_RULE[real_gt] REAL_OPEN_HALFSPACE_GT];
    ASM_SIMP_TAC[IN_ELIM_THM]]);;

(* The product of two measurable real functions is measurable (the local     *)
(* lemma "measurable_real_mul" of FLT/fundomain.ml).                         *)

let CBDOI_MEASURE_MEASURABLE_REAL_MUL = prove
 (`!(m:A measure_space) (f:A->real) (g:A->real).
     measure_measurable m (lift o f) /\ measure_measurable m (lift o g)
     ==> measure_measurable m (lift o (\x. f x * g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\x:A. pastecart ((lift o (f:A->real)) x) ((lift o (g:A->real)) x)`;
    `\v:real^(1,1)finite_sum. lift(drop(fstcart v) * drop(sndcart v))`]
    MEASURE_MEASURABLE_COMPOSE_CONTINUOUS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_PASTECART THEN
      ASM_REWRITE_TAC[ETA_AX];
      GEN_TAC THEN REWRITE_TAC[LIFT_CMUL; LIFT_DROP] THEN
      MATCH_MP_TAC CONTINUOUS_MUL THEN
      REWRITE_TAC[o_DEF; LIFT_DROP; ETA_AX] THEN
      SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART; LINEAR_SNDCART]];
    REWRITE_TAC[o_DEF; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP]]);;

(* A Borel measurable function on the product of two second countable        *)
(* spaces is measurable for the product of sigma-finite measures that have   *)
(* the open sets.                                                            *)

let CBDOI_PROD_BOREL_IMP_MEASURE_MEASURABLE = prove
 (`!(top1:A topology) (top2:B topology) (m1:A measure_space)
    (m2:B measure_space) (f:A#B->real).
     second_countable top1 /\ second_countable top2 /\
     sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
     measure_carrier m1 = topspace top1 /\
     measure_carrier m2 = topspace top2 /\
     (!u. open_in top1 u ==> u IN measure_sets m1) /\
     (!v. open_in top2 v ==> v IN measure_sets m2) /\
     borel_measurable_map (prod_topology top1 top2,euclideanreal) f
     ==> measure_measurable (prod_measure m1 m2) (lift o f)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CBDOI_BOREL_IMP_MEASURE_MEASURABLE THEN
  EXISTS_TAC `prod_topology (top1:A topology) (top2:B topology)` THEN
  ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; TOPSPACE_PROD_TOPOLOGY] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BOREL_IN_PROD_MEASURE_SETS THEN
  MAP_EVERY EXISTS_TAC [`top1:A topology`; `top2:B topology`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Integrals.                                                                *)
(* ------------------------------------------------------------------------- *)

(* An integral that is not zero is the integral of an integrable function.   *)

let CBDOI_MEASURE_REAL_INTEGRAL_NONZERO_IMP_INTEGRABLE = prove
 (`!(m:A measure_space) (f:A->real).
     ~(measure_real_integral m f = &0) ==> measure_real_integrable m f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[measure_real_integral] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

(* A bounded Borel measurable function that vanishes off a compact set is    *)
(* integrable for a Radon measure.                                           *)

let CBDOI_MEASURE_REAL_INTEGRABLE_BOUNDED_COMPACT = prove
 (`!(top:A topology) (m:A measure_space) (f:A->real) k b.
     radon_measure top m /\
     borel_measurable_map (top,euclideanreal) f /\
     compact_in top k /\
     (!x. x IN topspace top /\ ~(x IN k) ==> f x = &0) /\
     (!x. x IN topspace top ==> abs(f x) <= b)
     ==> measure_real_integrable m f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[radon_measure] THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_measurable m (lift o (f:A->real))` ASSUME_TAC THENL
   [MATCH_MP_TAC CBDOI_BOREL_IMP_MEASURE_MEASURABLE THEN
    EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. abs((f:A->real) x)`;
                 `\x:A. if x IN k then abs b else &0`]
    MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_REAL_ABS THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`m:A measure_space`; `k:A->bool`; `abs b:real`]
        MEASURE_REAL_INTEGRAL_INDICATOR_CONST) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      REWRITE_TAC[REAL_ABS_POS] THEN COND_CASES_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `x <= b ==> x <= abs b`) THEN
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[REAL_ABS_NUM; REAL_LE_REFL]]];
    SIMP_TAC[]]);;

(* The same for a continuous function with values in real^N.                 *)

let CBDOI_MEASURE_INTEGRABLE_BOUNDED_COMPACT = prove
 (`!(top:A topology) (m:A measure_space) (f:A->real^N) k b.
     radon_measure top m /\ continuous_map (top,euclidean) f /\
     compact_in top k /\
     (!x. x IN topspace top /\ ~(x IN k) ==> f x = vec 0) /\
     (!x. x IN topspace top ==> norm(f x) <= b)
     ==> measure_integrable m f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[measure_integrable] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC CBDOI_MEASURE_REAL_INTEGRABLE_BOUNDED_COMPACT THEN
  MAP_EVERY EXISTS_TAC [`top:A topology`; `k:A->bool`; `b:real`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
    MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[VEC_COMPONENT];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `norm((f:A->real^N) x)` THEN
    ASM_SIMP_TAC[COMPONENT_LE_NORM]]);;

(* A measure_real_integral of a nonnegative function is nonnegative (also    *)
(* when the function is not integrable).                                     *)

let CBDOI_MEASURE_REAL_INTEGRAL_POS = prove
 (`!(m:A measure_space) (f:A->real).
     (!x. x IN measure_carrier m ==> &0 <= f x)
     ==> &0 <= measure_real_integral m f`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `measure_real_integrable m (f:A->real)` THENL
   [MATCH_MP_TAC MEASURE_REAL_INTEGRAL_POS_LE THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[measure_real_integral; REAL_LE_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* Haar measures.                                                            *)
(* ------------------------------------------------------------------------- *)

(* What a Haar measure gives at once.                                        *)

let CBDOI_HAAR_MEASURE_FACTS = prove
 (`!(G:A group) (top:A topology) (m:A measure_space).
     haar_measure G top m
     ==> topological_group G top /\ topspace top = group_carrier G /\
         measure_carrier m = group_carrier G /\
         radon_measure top m /\ left_invariant_measure G m /\
         (!a. a IN group_carrier G
              ==> pushforward_measure (\y. group_mul G a y)
                    (group_carrier G) m = m) /\
         (!s. borel_in top s ==> s IN measure_sets m) /\
         (!u. open_in top u ==> u IN measure_sets m) /\
         (!k. compact_in top k ==> k IN measure_finite m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[haar_measure] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [left_invariant_measure]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
   [topological_group]) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN
  ASM_SIMP_TAC[OPEN_IMP_BOREL_IN] THEN ASM_MESON_TAC[]);;

let CBDOI_HAAR_SUBGROUP_CARRIER = prove
 (`!(G:A group) (top:A topology) (h:A->bool) (nu:A measure_space).
     h subgroup_of G /\
     haar_measure (subgroup_generated G h) (subtopology top h) nu
     ==> measure_carrier nu = h`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP CBDOI_HAAR_MEASURE_FACTS) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]);;

(* The same for a Haar measure on a subgroup h of G, in terms of h.          *)

let CBDOI_HAAR_SUBGROUP_FACTS = prove
 (`!(G:A group) (top:A topology) (h:A->bool) (m:A measure_space).
     h subgroup_of G /\
     haar_measure (subgroup_generated G h) (subtopology top h) m
     ==> topspace(subtopology top h) = h /\ measure_carrier m = h /\
         radon_measure (subtopology top h) m /\
         left_invariant_measure (subgroup_generated G h) m /\
         (!s. borel_in (subtopology top h) s ==> s IN measure_sets m) /\
         (!u. open_in (subtopology top h) u ==> u IN measure_sets m) /\
         (!k. compact_in (subtopology top h) k ==> k IN measure_finite m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CBDOI_HAAR_MEASURE_FACTS) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]);;

(* The integral of a nonnegative integrable function that does not vanish    *)
(* on some nonempty open set is not zero.                                    *)

let CBDOI_HAAR_INTEGRAL_NONZERO = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (f:A->real) v.
     haar_measure G top m /\ measure_real_integrable m f /\
     (!x. x IN group_carrier G ==> &0 <= f x) /\
     open_in top v /\ ~(v = {}) /\ (!x. x IN v ==> ~(f x = &0))
     ==> ~(measure_real_integral m f = &0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`]
    CBDOI_HAAR_MEASURE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:A->real`]
    MEASURE_REAL_INTEGRAL_POS_EQ_0) THEN
  ASM_REWRITE_TAC[measure_ae; NOT_EXISTS_THM] THEN
  X_GEN_TAC `n:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                 `v:A->bool`] HAAR_MEASURE_OPEN_POS) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MEASURE_NULL_SUBSET THEN EXISTS_TAC `n:A->bool` THEN
  ASM_REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Topology: the tube lemma for functions that are locally constant in       *)
(* the second variable, uniformly near each point of a compact set of        *)
(* first variables.                                                          *)
(* ------------------------------------------------------------------------- *)

let CBDOI_TUBE_LOCALLY_CONSTANT = prove
 (`!(top1:A topology) (top2:B topology) (k:A->bool) (ff:A->B->C) (u0:B).
     compact_in top1 k /\ u0 IN topspace top2 /\
     (!x. x IN k
          ==> ?v w. open_in top1 v /\ open_in top2 w /\ x IN v /\ u0 IN w /\
                    !x' u. x' IN v /\ u IN w ==> ff x' u = ff x' u0)
     ==> ?w. open_in top2 w /\ u0 IN w /\
             !x u. x IN k /\ u IN w ==> ff x u = ff x u0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!V:(A->bool)->bool.
       FINITE V
       ==> (!v. v IN V
                ==> ?w:B->bool. open_in top2 w /\ u0 IN w /\
                                !x' u. x' IN v /\ u IN w
                                       ==> (ff:A->B->C) x' u = ff x' u0)
           ==> ?w. open_in top2 w /\ u0 IN w /\
                   !x u. x IN UNIONS V /\ u IN w ==> ff x u = ff x u0`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    REWRITE_TAC[UNIONS_0; NOT_IN_EMPTY; UNIONS_INSERT; FORALL_IN_INSERT;
                IN_UNION] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `topspace top2:B->bool` THEN
      ASM_REWRITE_TAC[OPEN_IN_TOPSPACE];
      MAP_EVERY X_GEN_TAC [`v:A->bool`; `V:(A->bool)->bool`] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      DISCH_THEN(fun ih ->
        DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (MP_TAC o MATCH_MP ih))) THEN
      DISCH_THEN(X_CHOOSE_THEN `w1:B->bool` STRIP_ASSUME_TAC) THEN
      DISCH_THEN(X_CHOOSE_THEN `w2:B->bool` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `w1 INTER w2:B->bool` THEN
      ASM_SIMP_TAC[OPEN_IN_INTER; IN_INTER] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC
   `{v:A->bool | open_in top1 v /\
                 ?w:B->bool. open_in top2 w /\ u0 IN w /\
                             !x' u. x' IN v /\ u IN w
                                    ==> (ff:A->B->C) x' u = ff x' u0}` o
    CONJUNCT2 o GEN_REWRITE_RULE I [compact_in]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_UNIONS; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o check (fun th ->
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
      is_exists(rand(snd(dest_forall(concl th)))))) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `V:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `V:(A->bool)->bool`) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `v:A->bool` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `(V:(A->bool)->bool) SUBSET
      {v | open_in top1 v /\
           ?w:B->bool. open_in top2 w /\ u0 IN w /\
                       !x' u. x' IN v /\ u IN w
                              ==> (ff:A->B->C) x' u = ff x' u0}` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `v:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:B->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(k:A->bool) SUBSET UNIONS V` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

let CBDOI_TUBE_CONTINUOUS = prove
 (`!(top1:A topology) (top2:B topology) (top:C topology) (k:A->bool)
    (act:A->B->C) (psi:C->D) (u0:B).
     compact_in top1 k /\ u0 IN topspace top2 /\
     continuous_map (prod_topology top1 top2,top)
                    (\z. act (FST z) (SND z)) /\
     (!g. g IN topspace top
          ==> ?v. open_in top v /\ g IN v /\ !g'. g' IN v ==> psi g' = psi g)
     ==> ?w. open_in top2 w /\ u0 IN w /\
             !x u. x IN k /\ u IN w ==> psi(act x u) = psi(act x u0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`top1:A topology`; `top2:B topology`; `k:A->bool`;
    `\(x:A) (u:B). (psi:C->D)((act:A->B->C) x u)`; `u0:B`]
   CBDOI_TUBE_LOCALLY_CONSTANT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN topspace top1` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPACT_IN_SUBSET_TOPSPACE; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(act:A->B->C) x u0 IN topspace top` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `(x:A,u0:B)` o MATCH_MP (REWRITE_RULE
     [SUBSET; FORALL_IN_IMAGE] CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE)) THEN
    ASM_REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY; IN_CROSS];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(act:A->B->C) x u0`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v0:C->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`\z:A#B. (act:A->B->C) (FST z) (SND z)`;
    `prod_topology (top1:A topology) (top2:B topology)`;
    `top:C topology`; `v0:C->bool`] OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[OPEN_IN_PROD_TOPOLOGY_ALT] THEN
  DISCH_THEN(MP_TAC o SPECL [`x:A`; `u0:B`]) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; TOPSPACE_PROD_TOPOLOGY; IN_CROSS] THEN
  REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:A->bool` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:B->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`x':A`; `u:B`] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `(psi:C->D)((act:A->B->C) x u0)` THEN
  CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Groups: the centralizer of one element, and of its product with a         *)
(* central element.                                                          *)
(* ------------------------------------------------------------------------- *)

let CBDOI_IN_GROUP_CENTRALIZER_SING = prove
 (`!(G:A group) (a:A) (x:A).
     a IN group_carrier G
     ==> (x IN group_centralizer G {a} <=>
          x IN group_carrier G /\ group_mul G x a = group_mul G a x)`,
  REWRITE_TAC[group_centralizer; IN_ELIM_THM; IN_SING] THEN MESON_TAC[]);;

let CBDOI_GROUP_CENTRALIZER_CENTRAL_MUL = prove
 (`!(G:A group) (a:A) (c:A).
     a IN group_carrier G /\ c IN group_carrier G /\
     (!x. x IN group_carrier G ==> group_mul G a x = group_mul G x a)
     ==> group_centralizer G {group_mul G a c} = group_centralizer G {c}`,
  REPEAT GEN_TAC THEN INTRO_TAC "a c comm" THEN
  REWRITE_TAC[EXTENSION] THEN X_GEN_TAC `x:A` THEN
  REMOVE_THEN "comm" (MP_TAC o SPEC `x:A`) THEN
  ASM_SIMP_TAC[CBDOI_IN_GROUP_CENTRALIZER_SING; GROUP_MUL] THEN
  ASM_CASES_TAC `(x:A) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `group_mul G a (group_mul G x c) = group_mul G a (group_mul G c (x:A))` THEN
  CONJ_TAC THENL
   [BINOP_TAC THENL [POP_ASSUM MP_TAC THEN GROUP_TAC; GROUP_TAC];
    GROUP_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Matrices: scalar matrices are central in GL; trace and determinant of a   *)
(* conjugate in GL2.                                                         *)
(* ------------------------------------------------------------------------- *)

let CBDOI_GL_SCALAR_CENTRAL = prove
 (`!(r:A ring) b (x:A^N^N).
     ring_unit r b /\ x IN group_carrier(general_linear_group r)
     ==> group_mul (general_linear_group r) (ring_matrix_scalar r b) x =
         group_mul (general_linear_group r) x (ring_matrix_scalar r b)`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]);;

let CBDOI_GL_CONJ_TRACE_DET = prove
 (`!(r:A ring) (y:A^2^2) (g:A^2^2).
     y IN group_carrier(general_linear_group r) /\
     g IN group_carrier(general_linear_group r)
     ==> ring_matrix_trace r
           (group_mul (general_linear_group r)
              (group_inv (general_linear_group r) y)
              (group_mul (general_linear_group r) g y)) =
         ring_matrix_trace r g /\
         ring_matrix_det r
           (group_mul (general_linear_group r)
              (group_inv (general_linear_group r) y)
              (group_mul (general_linear_group r) g y)) =
         ring_matrix_det r g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_inv (general_linear_group r) (y:A^2^2) IN
    group_carrier(general_linear_group r)`
  MP_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`general_linear_group (r:A ring):(A^2^2)group`; `y:A^2^2`]
    GROUP_INV_INV) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(g:A^2^2) IN group_carrier(general_linear_group r)` THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `ring_matrix_inv r (y:A^2^2)`; `g:A^2^2`]
      RING_MATRIX_TRACE_CONJUGATE) THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `ring_matrix_inv r (y:A^2^2)`; `g:A^2^2`]
      RING_MATRIX_DET_CONJUGATE) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The norm of a cyclic Galois extension as the product of the conjugates    *)
(* under the powers of a generator (the local lemma tn1_norm_iter of         *)
(* FLT/twistednorm.ml, copied: it is not exported there).                    *)
(* ------------------------------------------------------------------------- *)

let CBDOI_GALOIS_NORM_PRODUCT = prove
 (`!(h:A->B) (k:A ring) (l:B ring) (sg:B->B) (x:B).
      finite_extension(k,l) h /\ galois_extension(k,l) h /\
      sg IN group_carrier(galois_group(k,l) h) /\
      subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
      x IN ring_carrier l
      ==> ring_product l {i | i < extension_degree(k,l) h} (\i. ITER i sg x) =
          h(algebra_norm(k,l) h x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `extension_degree(k,l) (h:A->B) =
    group_element_order (galois_group(k,l) h) (sg:B->B)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`galois_group(k,l) (h:A->B)`; `sg:B->B`]
      CARD_CYCLIC_SUBGROUP_ORDER) THEN
    ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
      GALOIS_EXTENSION_EQ_CARD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`]
    ALGEBRA_TRACE_NORM_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`galois_group(k,l) (h:A->B)`; `sg:B->B`]
    FINITE_CYCLIC_SUBGROUP_EXPLICIT) THEN
  ASM_SIMP_TAC[FINITE_GALOIS_GROUP; GALOIS_GROUP_POW_EQ_ITER] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `\i:num. ITER i (sg:B->B)`;
    `{i:num | i < group_element_order (galois_group(k,l) (h:A->B))
        (sg:B->B)}`;
    `x:B`] RING_PRODUCT_IMAGE_APPLY) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`galois_group(k,l) (h:A->B)`; `sg:B->B`; `i:num`; `j:num`]
      GROUP_POW_EQ) THEN
    ASM_REWRITE_TAC[GALOIS_GROUP_POW_EQ_ITER] THEN
    REWRITE_TAC[CONG] THEN ASM_SIMP_TAC[MOD_LT];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM SIMPLE_IMAGE_GEN]]);;

(* ------------------------------------------------------------------------- *)
(* Integer powers of a positive real q: the two neighbours 1/q^m and q/q^m   *)
(* are a square of a power of q times 1 and times q, in one order or the     *)
(* other.                                                                    *)
(* ------------------------------------------------------------------------- *)

let CBDOI_ZPOW_WINDOW = prove
 (`!q m. &0 < q
         ==> ?k1 k2 e1 e2.
               (e1 = &1 /\ e2 = q \/ e1 = q /\ e2 = &1) /\
               inv(q zpow m) = (q zpow k1) pow 2 * e1 /\
               q / (q zpow m) = (q zpow k2) pow 2 * e2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?k:int. m = &2 * k \/ m = &2 * k + &1` MP_TAC THENL
   [EXISTS_TAC `m div &2` THEN
    MP_TAC(SPECL [`m:int`; `&2:int`] INT_DIVISION) THEN
    REWRITE_TAC[INT_ABS_NUM] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int` MP_TAC) THEN
  SUBGOAL_THEN `~(q = &0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `q zpow (&2 * k) = q zpow k * q zpow k /\
    q zpow (&2 * k + &1) = (q zpow k * q zpow k) * q /\
    q zpow (--k) = inv(q zpow k) /\
    q zpow (--k - &1) = inv(q zpow k * q) /\
    &0 < q zpow k`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INT_ARITH `&2 * k:int = k + k`;
                INT_ARITH `--k - &1:int = --(k + &1)`] THEN
    ASM_SIMP_TAC[REAL_ZPOW_ADD; REAL_ZPOW_NEG; REAL_ZPOW_1; REAL_ZPOW_LT];
    ALL_TAC] THEN
  ABBREV_TAC `z = q zpow k` THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THENL
   [MAP_EVERY EXISTS_TAC [`--k:int`; `--k:int`; `&1`; `q:real`];
    MAP_EVERY EXISTS_TAC [`--k - &1:int`; `--k:int`; `q:real`; `&1`]] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `&0 < z` THEN UNDISCH_TAC `&0 < q` THEN
  CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Sets that are unions of left cosets of an open subgroup are open and      *)
(* closed; a compact one is a finite union of cosets and its Haar measure    *)
(* is the number of cosets times that of the subgroup.                       *)
(* ------------------------------------------------------------------------- *)

let CBDOI_RIGHT_INVARIANT_CLOPEN = prove
 (`!(G:A group) (top:A topology) (U:A->bool) (S:A->bool).
     topological_group G top /\ U subgroup_of G /\ open_in top U /\
     S SUBSET group_carrier G /\
     (!x u. x IN S /\ u IN U ==> group_mul G x u IN S)
     ==> open_in top S /\ closed_in top S`,
  let lemma = prove
   (`!(G:A group) (top:A topology) (U:A->bool) (S:A->bool).
       topological_group G top /\ U subgroup_of G /\ open_in top U /\
       S SUBSET group_carrier G /\
       (!x u. x IN S /\ u IN U ==> group_mul G x u IN S)
       ==> open_in top S`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(!x:A. x IN S ==> x IN group_carrier G) /\ group_id G IN U`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(U:A->bool) subgroup_of G` THEN
      UNDISCH_TAC `(S:A->bool) SUBSET group_carrier G` THEN
      REWRITE_TAC[subgroup_of; SUBSET] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `S = UNIONS {left_coset G (x:A) U | x | x IN S}`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[IN_UNIONS; IN_ELIM_THM; LEFT_COSET_AS_IMAGE] THEN
      X_GEN_TAC `y:A` THEN EQ_TAC THENL
       [DISCH_TAC THEN EXISTS_TAC `IMAGE (group_mul G (y:A)) U` THEN
        CONJ_TAC THENL
         [EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `group_id G:A` THEN
          ASM_SIMP_TAC[GROUP_MUL_RID]];
        DISCH_THEN(X_CHOOSE_THEN `k:A->bool` (fun th ->
          MP_TAC(CONJUNCT2 th) THEN MP_TAC(CONJUNCT1 th))) THEN
        DISCH_THEN(X_CHOOSE_THEN `x:A`
         (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
        REWRITE_TAC[IN_IMAGE] THEN
        DISCH_THEN(X_CHOOSE_THEN `u:A`
         (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC OPEN_IN_UNIONS THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES]]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC lemma THEN
    MAP_EVERY EXISTS_TAC [`G:A group`; `U:A->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
   [topological_group]) THEN
  ASM_REWRITE_TAC[closed_in] THEN MATCH_MP_TAC lemma THEN
  MAP_EVERY EXISTS_TAC [`G:A group`; `U:A->bool`] THEN
  ASM_REWRITE_TAC[SUBSET_DIFF] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `u:A`] THEN REWRITE_TAC[IN_DIFF] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(u:A) IN group_carrier G /\ group_inv G u IN U`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(U:A->bool) subgroup_of G` THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN DISCH_TAC THEN
  UNDISCH_TAC `~((x:A) IN S)` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `x:A = group_mul G (group_mul G x u) (group_inv G u)`
  SUBST1_TAC THENL [GROUP_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let CBDOI_COMPACT_IN_LEFT_COSET = prove
 (`!(G:A group) (top:A topology) (x:A) (k:A->bool).
     topological_group G top /\ x IN group_carrier G /\ compact_in top k
     ==> compact_in top (left_coset G x k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[left_coset] THEN
  MATCH_MP_TAC COMPACT_IN_GROUP_SETMUL THEN
  ASM_REWRITE_TAC[COMPACT_IN_SING] THEN
  FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
   [topological_group]) THEN
  ASM_REWRITE_TAC[]);;

let CBDOI_HAAR_MEASURE_COSET_UNION = prove
 (`!(G:A group) (top:A topology) (mu:A measure_space) (U:A->bool)
    (M:A->bool).
     haar_measure G top mu /\
     U subgroup_of G /\ open_in top U /\ compact_in top U /\
     compact_in top M /\
     (!x u. x IN M /\ u IN U ==> group_mul G x u IN M)
     ==> FINITE {left_coset G x U | x | x IN M} /\
         M IN measure_finite mu /\
         measure_value mu M =
         &(CARD {left_coset G x U | x | x IN M}) * measure_value mu U`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `mu:A measure_space`]
    CBDOI_HAAR_MEASURE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `(!x:A. x IN M ==> x IN group_carrier G) /\
    (!x:A. x IN U ==> x IN group_carrier G) /\
    U SUBSET group_carrier G /\ group_id G IN U`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`top:A topology`; `M:A->bool`]
        COMPACT_IN_SUBSET_TOPSPACE) THEN
      ASM_REWRITE_TAC[SUBSET];
      UNDISCH_TAC `(U:A->bool) subgroup_of G` THEN
      REWRITE_TAC[subgroup_of; SUBSET] THEN SIMP_TAC[];
      UNDISCH_TAC `(U:A->bool) subgroup_of G` THEN
      REWRITE_TAC[subgroup_of] THEN SIMP_TAC[];
      UNDISCH_TAC `(U:A->bool) subgroup_of G` THEN
      REWRITE_TAC[subgroup_of] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:A. x IN M /\ y IN M /\ y IN left_coset G x U
            ==> left_coset G y U = left_coset G x U`
  (LABEL_TAC "ceq") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `U:A->bool`; `x:A`; `y:A`] LEFT_COSET_EQ) THEN
    MP_TAC(ISPECL [`G:A group`; `U:A->bool`; `y:A`; `x:A`] IN_LEFT_COSET) THEN
    ASM_SIMP_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {left_coset G (x:A) U | x | x IN M}` ASSUME_TAC THENL
   [MP_TAC(SPEC `{left_coset G (x:A) U | x | x IN M}`
      (CONJUNCT2(GEN_REWRITE_RULE I [compact_in]
        (ASSUME `compact_in top (M:A->bool)`)))) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FORALL_IN_GSPEC; SUBSET; IN_UNIONS; IN_ELIM_THM] THEN
      CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES];
        X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        EXISTS_TAC `left_coset G (x:A) U` THEN CONJ_TAC THENL
         [EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC IN_LEFT_COSET_SELF THEN ASM_SIMP_TAC[]]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `V:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `V:(A->bool)->bool` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    UNDISCH_TAC `(M:A->bool) SUBSET UNIONS V` THEN
    REWRITE_TAC[SUBSET; IN_UNIONS] THEN
    DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:A->bool` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC
     `(V:(A->bool)->bool) SUBSET {left_coset G (x:A) U | x | x IN M}` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `v:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x':A`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    SUBGOAL_THEN `left_coset G (x:A) U = left_coset G x' U`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    USE_THEN "ceq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `UNIONS {left_coset G (x:A) U | x | x IN M} = M`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_UNIONS; IN_ELIM_THM; LEFT_COSET_AS_IMAGE] THEN
    X_GEN_TAC `y:A` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `k:A->bool` (fun th ->
        MP_TAC(CONJUNCT2 th) THEN MP_TAC(CONJUNCT1 th))) THEN
      DISCH_THEN(X_CHOOSE_THEN `x:A`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `u:A`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN EXISTS_TAC `IMAGE (group_mul G (y:A)) U` THEN
      CONJ_TAC THENL
       [EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `group_id G:A` THEN
        ASM_SIMP_TAC[GROUP_MUL_RID]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`mu:A measure_space`; `\k:A->bool. k`;
                 `{left_coset G (x:A) U | x | x IN M}`]
    MEASURE_VALUE_FINITE_DISJOINT_UNIONS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC CBDOI_COMPACT_IN_LEFT_COSET THEN ASM_SIMP_TAC[];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[DISJOINT_LEFT_COSETS]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IMAGE_ID] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[GSYM SUM_CONST] THEN
  MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `mu:A measure_space`;
                 `U:A->bool`; `x:A`] HAAR_MEASURE_LEFT_COSET) THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* Test functions on a topological space.                                    *)
(* ========================================================================= *)

let IS_TEST_FN_ON_REGULAR = prove
 (`!(top:A topology) (f:A->complex).
   hausdorff_space top /\ is_test_fn_on top f
   ==> continuous_map (top,euclidean) f /\
       borel_measurable_map (top,euclidean) f /\
       compact_in top (top closure_of {x | ~(f x = Cx(&0))}) /\
       (?b. !x. x IN topspace top ==> norm(f x) <= b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_test_fn_on; GSYM COMPLEX_VEC_0] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `c:A->bool` STRIP_ASSUME_TAC))) THEN
  MATCH_MP_TAC LOCALLY_CONSTANT_COMPACT_SUPPORT_TEST_FN THEN
  EXISTS_TAC `c:A->bool` THEN ASM_REWRITE_TAC[]);;

let IS_TEST_FN_ON_ADD = prove
 (`!(top:A topology) (f:A->complex) (g:A->complex).
   is_test_fn_on top f /\ is_test_fn_on top g
   ==> is_test_fn_on top (\x. f x + g x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_test_fn_on] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "f")
     (X_CHOOSE_THEN `c1:A->bool` STRIP_ASSUME_TAC))
   (CONJUNCTS_THEN2 (LABEL_TAC "g")
     (X_CHOOSE_THEN `c2:A->bool` STRIP_ASSUME_TAC))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    USE_THEN "f" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v1:A->bool` STRIP_ASSUME_TAC) THEN
    USE_THEN "g" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v2:A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `v1 INTER v2:A->bool` THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_INTER THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[IN_INTER];
      X_GEN_TAC `y:A` THEN REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
      BINOP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    EXISTS_TAC `c1 UNION c2:A->bool` THEN
    ASM_SIMP_TAC[COMPACT_IN_UNION; IN_UNION; DE_MORGAN_THM;
                 COMPLEX_ADD_LID]]);;

let IS_TEST_FN_ON_RESTRICT_CLOPEN = prove
 (`!(top:A topology) (f:A->complex) (c:A->bool).
   is_test_fn_on top f /\ open_in top c /\ closed_in top c
   ==> is_test_fn_on top (\x. if x IN c then f x else Cx(&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_test_fn_on] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "f")
     (X_CHOOSE_THEN `k:A->bool` STRIP_ASSUME_TAC))
   STRIP_ASSUME_TAC) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    USE_THEN "f" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:A->bool` STRIP_ASSUME_TAC) THEN
    ASM_CASES_TAC `(x:A) IN c` THENL
     [EXISTS_TAC `v INTER c:A->bool` THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC OPEN_IN_INTER THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[IN_INTER];
        X_GEN_TAC `y:A` THEN REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      EXISTS_TAC `v INTER (topspace top DIFF c):A->bool` THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC OPEN_IN_INTER THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC OPEN_IN_DIFF THEN ASM_REWRITE_TAC[OPEN_IN_TOPSPACE];
        ASM_REWRITE_TAC[IN_INTER; IN_DIFF];
        X_GEN_TAC `y:A` THEN REWRITE_TAC[IN_INTER; IN_DIFF] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[]]];
    EXISTS_TAC `k:A->bool` THEN ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]]);;

(* The absolute value of a test function, and the sum of two absolute        *)
(* values (it vanishes only where both functions do).                        *)

let CBDOI_IS_TEST_FN_ON_NORM = prove
 (`!(top:A topology) (f:A->complex).
     is_test_fn_on top f ==> is_test_fn_on top (\x. Cx(norm(f x)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_test_fn_on] THEN
  MATCH_MP_TAC MONO_AND THEN CONJ_TAC THENL
   [MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN
    MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN MESON_TAC[];
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN
    MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
    SIMP_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM]]);;

let CBDOI_NORM_SUM_EQ_0 = prove
 (`!(a:complex) (b:complex).
     Cx(norm a) + Cx(norm b) = vec 0 <=> a = vec 0 /\ b = vec 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM CX_ADD; COMPLEX_VEC_0; CX_INJ] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; GSYM NORM_EQ_0] THEN
  MP_TAC(ISPEC `a:complex` NORM_POS_LE) THEN
  MP_TAC(ISPEC `b:complex` NORM_POS_LE) THEN REAL_ARITH_TAC);;

(* A locally constant section weight with compact support is a test          *)
(* function.                                                                 *)

let CBDOI_SECTION_FN_TEST_FN = prove
 (`!(top:A topology) (w:A->real).
     compact_in top (top closure_of {x | ~(w x = &0)}) /\
     (!x. x IN topspace top
          ==> ?u. open_in top u /\ x IN u /\ !y. y IN u ==> w y = w x)
     ==> is_test_fn_on top (\x. Cx(w x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[is_test_fn_on; CX_INJ] THEN
  ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `top closure_of {x:A | ~(w x = &0)}` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:A` THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  UNDISCH_TAC `~((g:A) IN top closure_of {x | ~(w x = &0)})` THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(SET_RULE
   `!s:A->bool. s SUBSET t /\ x IN s ==> x IN t`) THEN
  EXISTS_TAC `topspace top INTER {x:A | ~(w x = &0)}` THEN
  REWRITE_TAC[CLOSURE_OF_SUBSET_INTER] THEN
  ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM]);;

(* A (twisted) section function for psi serves every function that           *)
(* vanishes where psi does.                                                  *)

let CBDOI_TWISTED_SECTION_FN_MONO = prove
 (`!(G:A group) (top:A topology) (s:A->A) (d:A) (nu:A measure_space)
    (psi:A->real^M) (psi':A->real^N) (w:A->real).
     twisted_section_fn_on G top s d nu psi w /\
     (!y. ~(psi' y = vec 0) ==> ~(psi y = vec 0))
     ==> twisted_section_fn_on G top s d nu psi' w`,
  REWRITE_TAC[twisted_section_fn_on] THEN SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Continuity of the maps of the descent.                                    *)
(* ------------------------------------------------------------------------- *)

let CBDOI_CONTINUOUS_TWISTED_ACTION = prove
 (`!(G:A group) (top:A topology) (s:A->A) (d0:A).
     topological_group G top /\ continuous_map (top,top) s /\
     d0 IN group_carrier G
     ==> continuous_map (prod_topology top top,top)
           (\z. group_mul G (group_inv G (FST z))
                  (group_mul G (group_mul G (SND z) d0) (s (FST z)))) /\
         continuous_map (prod_topology top top,top)
           (\z. group_mul G (group_mul G (FST z) (SND z))
                  (group_mul G (group_inv G (s (FST z)))
                               (group_inv G d0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
   [topological_group]) THEN
  SUBGOAL_THEN
   `continuous_map (prod_topology top top,top) (\z:A#A. (s:A->A)(FST z))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(\z:A#A. (s:A->A)(FST z)) = s o FST` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `top:A topology` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_FST];
    ALL_TAC] THEN
  REPEAT(FIRST [CONJ_TAC; MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL;
                MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV]) THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND;
                  CONTINUOUS_MAP_CONST; ETA_AX] THEN
  ASM_SIMP_TAC[GROUP_INV]);;

(* The same map for a fixed first or second argument.                        *)

let CBDOI_CONTINUOUS_TWISTED_ORBIT = prove
 (`!(G:A group) (top:A topology) (s:A->A) (d:A).
     topological_group G top /\ continuous_map (top,top) s /\
     d IN group_carrier G
     ==> continuous_map (top,top)
           (\x. group_mul G (group_inv G x) (group_mul G d (s x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
   [topological_group]) THEN
  REPEAT(FIRST [CONJ_TAC; MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL;
                MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV]) THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* The fibre integral of a test function is a test function on H.            *)
(* ------------------------------------------------------------------------- *)

let CBDOI_DESCENT_TEST_FN = prove
 (`!(G:A group) (top:A topology) (s:A->A) (mu:A measure_space) (H:A->bool)
    (d0:A) (ph:A->complex) (al:A->real).
     topological_group G top /\ hausdorff_space top /\
     group_homomorphism (G,G) s /\ continuous_map (top,top) s /\
     measure_carrier mu = group_carrier G /\
     closed_in top H /\ d0 IN group_carrier G /\
     is_test_fn_on top ph /\ is_test_fn_on top (\x. Cx(al x))
     ==> is_test_fn_on (subtopology top H)
           (\u. measure_integral mu
                 (\x. al x % ph(group_mul G (group_inv G x)
                                 (group_mul G (group_mul G u d0) (s x)))))`,
  let zero_lemma = prove
   (`!(m:C measure_space) (h:C->complex).
       (!x. x IN measure_carrier m ==> h x = Cx(&0))
       ==> measure_integral m h = Cx(&0)`,
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    MESON_TAC[MEASURE_INTEGRAL_ZERO_ON])
  and eq_lemma = prove
   (`!(m:C measure_space) (f:C->complex) g.
       (!x. x IN measure_carrier m ==> f x = g x)
       ==> measure_integral m f = measure_integral m g`,
    MESON_TAC[MEASURE_INTEGRAL_EQ_ON]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[is_test_fn_on; CX_INJ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `ka:A->bool` STRIP_ASSUME_TAC o check
   (fun th -> is_exists(concl th) && free_in `al:A->real` (concl th))) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `kp:A->bool` STRIP_ASSUME_TAC o check
   (is_exists o concl)) THEN
  FIRST_ASSUM(fun th ->
    let th' = CONJUNCT1(GEN_REWRITE_RULE I [topological_group] th) in
    RULE_ASSUM_TAC(PURE_REWRITE_RULE[th']) THEN ASSUME_TAC th') THEN
  SUBGOAL_THEN `!x. x IN group_carrier G ==> (s:A->A) x IN group_carrier G`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism (G,G) (s:A->A)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `s:A->A`; `d0:A`]
    CBDOI_CONTINUOUS_TWISTED_ACTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER] THEN CONJ_TAC THENL
   [(* locally constant *)
    X_GEN_TAC `u:A` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`top:A topology`; `top:A topology`; `top:A topology`; `ka:A->bool`;
      `\(x:A) (u:A). group_mul G (group_inv G x)
                       (group_mul G (group_mul G u d0) ((s:A->A) x))`;
      `ph:A->complex`; `u:A`] CBDOI_TUBE_CONTINUOUS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `H INTER w:A->bool` THEN
    ASM_SIMP_TAC[OPEN_IN_SUBTOPOLOGY_INTER_OPEN; IN_INTER] THEN
    X_GEN_TAC `u':A` THEN STRIP_TAC THEN
    MATCH_MP_TAC eq_lemma THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(x:A) IN ka` THENL
     [AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `(al:A->real) x = &0`
       (fun th -> REWRITE_TAC[th; VECTOR_MUL_LZERO]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    (* compact support *)
    EXISTS_TAC
     `H INTER
      IMAGE (\z:A#A. group_mul G (group_mul G (FST z) (SND z))
                       (group_mul G (group_inv G ((s:A->A) (FST z)))
                                    (group_inv G d0)))
            (ka CROSS kp)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; INTER_SUBSET] THEN
      MATCH_MP_TAC CLOSED_INTER_COMPACT_IN THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `prod_topology (top:A topology) top` THEN
      ASM_REWRITE_TAC[COMPACT_IN_CROSS];
      X_GEN_TAC `u:A` THEN
      REWRITE_TAC[IN_INTER; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
      ASM_REWRITE_TAC[NOT_EXISTS_THM] THEN DISCH_TAC THEN
      MATCH_MP_TAC zero_lemma THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(s:A->A) x IN group_carrier G` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_CASES_TAC `(x:A) IN ka` THENL
       [SUBGOAL_THEN
         `(ph:A->complex)
           (group_mul G (group_inv G x)
             (group_mul G (group_mul G u d0) ((s:A->A) x))) = Cx(&0)`
         (fun th -> REWRITE_TAC[th; COMPLEX_CMUL; COMPLEX_MUL_RZERO]) THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPECL
         [`x:A`;
          `group_mul G (group_inv G x)
            (group_mul G (group_mul G u d0) ((s:A->A) x))`]) THEN
        ASM_REWRITE_TAC[] THEN GROUP_TAC;
        SUBGOAL_THEN `(al:A->real) x = &0`
         (fun th -> REWRITE_TAC[th; VECTOR_MUL_LZERO; COMPLEX_VEC_0]) THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]]);;

let DESCENT_TEST_FN = prove
 (`!(G:A group) (top:A topology) (s:A->A) (mu:A measure_space) (H:A->bool)
    (d0:A) (ph:A->complex) (al:A->real).
   topological_group G top /\ hausdorff_space top /\
   locally_compact_space top /\ second_countable top /\
   (!v. open_in top v /\ group_id G IN v
        ==> ?u. u subgroup_of G /\
                open_in top u /\
                compact_in top u /\
                u SUBSET v) /\
   group_homomorphism (G,G) s /\ continuous_map (top,top) s /\
   haar_measure G top mu /\
   H subgroup_of G /\ closed_in top H /\
   d0 IN group_carrier G /\
   is_test_fn_on top ph /\
   (!x. &0 <= al x) /\ is_test_fn_on top (\x. Cx(al x))
   ==> is_test_fn_on (subtopology top H)
         (\u. measure_integral mu
               (\x. al x % ph(group_mul G (group_inv G x)
                               (group_mul G (group_mul G u d0) (s x))))) /\
       is_test_fn_on (subtopology top H)
         (\u. measure_integral mu
               (\x. al x % Cx(norm(ph(group_mul G (group_inv G x)
                                       (group_mul G (group_mul G u d0)
                                        (s x)))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `mu:A measure_space`]
    CBDOI_HAAR_MEASURE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CBDOI_DESCENT_TEST_FN THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`G:A group`; `top:A topology`; `s:A->A`; `mu:A measure_space`;
      `H:A->bool`; `d0:A`; `\g:A. Cx(norm((ph:A->complex) g))`;
      `al:A->real`] CBDOI_DESCENT_TEST_FN) THEN
    ASM_SIMP_TAC[CBDOI_IS_TEST_FN_ON_NORM]]);;

(* ------------------------------------------------------------------------- *)
(* Tonelli for a subgroup tt of a subgroup H: if the nu-integral of          *)
(* t |-> w(t h) is 1 wherever g(h) is not zero, then                         *)
(* INT_tt INT_H w(t h) g(h) = INT_H g, and h |-> w(t h) g(h) is integrable   *)
(* for almost every t. Only the left invariance of the measures is used.     *)
(* ------------------------------------------------------------------------- *)

let CBDOI_SUBGROUP_TONELLI = prove
 (`!(G:A group) (top:A topology) (H:A->bool) (tt:A->bool)
    (et:A measure_space) (nu:A measure_space) (w:A->real) (g:A->real).
     topological_group G top /\ second_countable top /\
     H subgroup_of G /\ tt subgroup_of G /\ tt SUBSET H /\
     haar_measure (subgroup_generated G H) (subtopology top H) et /\
     haar_measure (subgroup_generated G tt) (subtopology top tt) nu /\
     (!x. &0 <= w x) /\
     borel_measurable_map (subtopology top H,euclideanreal) w /\
     (!x. &0 <= g x) /\ measure_real_integrable et g /\
     (!h. h IN H /\ ~(g h = &0)
          ==> measure_real_integral nu (\t. w(group_mul G t h)) = &1)
     ==> measure_ae nu
           (\t. measure_real_integrable et
                  (\h. w(group_mul G t h) * g h)) /\
         measure_real_integrable nu
           (\t. measure_real_integral et (\h. w(group_mul G t h) * g h)) /\
         measure_real_integral nu
           (\t. measure_real_integral et (\h. w(group_mul G t h) * g h)) =
         measure_real_integral et g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `sigma_finite_measure (et:A measure_space) /\
    sigma_finite_measure (nu:A measure_space)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THENL
     [MAP_EVERY EXISTS_TAC [`subgroup_generated G (H:A->bool)`;
                            `subtopology top (H:A->bool)`];
      MAP_EVERY EXISTS_TAC [`subgroup_generated G (tt:A->bool)`;
                            `subtopology top (tt:A->bool)`]] THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY];
    ALL_TAC] THEN
  CBDOI_FACTS_TAC
   (ISPECL [`G:A group`; `top:A topology`; `H:A->bool`; `et:A measure_space`]
     CBDOI_HAAR_SUBGROUP_FACTS) [0; 1; 5] THEN
  CBDOI_FACTS_TAC
   (ISPECL [`G:A group`; `top:A topology`; `tt:A->bool`; `nu:A measure_space`]
     CBDOI_HAAR_SUBGROUP_FACTS) [0; 1; 5] THEN
  (* measurability on the product *)
  SUBGOAL_THEN
   `measure_measurable (prod_measure nu et)
     (lift o (\z:A#A. (w:A->real)(group_mul G (FST z) (SND z)) *
                      (g:A->real)(SND z)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CBDOI_MEASURE_MEASURABLE_REAL_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC CBDOI_PROD_BOREL_IMP_MEASURE_MEASURABLE THEN
      MAP_EVERY EXISTS_TAC
       [`subtopology top (tt:A->bool)`; `subtopology top (H:A->bool)`] THEN
      ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY] THEN
      SUBGOAL_THEN
       `(\z:A#A. (w:A->real)(group_mul G (FST z) (SND z))) =
        w o (\z. group_mul G (FST z) (SND z))`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
      EXISTS_TAC `subtopology top (H:A->bool)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
      MATCH_MP_TAC CONTINUOUS_MAP_INTO_SUBTOPOLOGY THEN CONJ_TAC THENL
       [REWRITE_TAC[PROD_TOPOLOGY_SUBTOPOLOGY] THEN
        REPEAT(MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY) THEN
        UNDISCH_TAC `topological_group (G:A group) top` THEN
        SIMP_TAC[topological_group];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM;
                    TOPSPACE_PROD_TOPOLOGY; IN_CROSS] THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(H:A->bool) subgroup_of G` THEN
        UNDISCH_TAC `(tt:A->bool) SUBSET H` THEN
        REWRITE_TAC[subgroup_of; SUBSET] THEN MESON_TAC[]];
      (* the second factor depends on h only: rectangles *)
      REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN X_GEN_TAC `r:real` THEN
      SUBGOAL_THEN
       `{z:A#A | z IN measure_carrier (prod_measure nu et) /\
                 r < (g:A->real)(SND z)} =
        tt CROSS {h | h IN H /\ r < g h}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS;
                    PROD_MEASURE_CARRIER] THEN
        ASM_REWRITE_TAC[CONJ_ASSOC];
        MATCH_MP_TAC PROD_RECTANGLE_SETS_SIGMA THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [MP_TAC(ISPEC `nu:A measure_space` MEASURE_SETS_CARRIER) THEN
          ASM_REWRITE_TAC[];
          FIRST_ASSUM(MP_TAC o SPEC `r:real` o
            GEN_REWRITE_RULE I [MEASURE_MEASURABLE_REAL] o
            MATCH_MP MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE) THEN
          ASM_REWRITE_TAC[]]]];
    ALL_TAC] THEN
  (* the inner integral over tt *)
  SUBGOAL_THEN
   `!h. h IN H
        ==> measure_real_integrable nu
              (\t. (w:A->real)(group_mul G t h) * (g:A->real) h) /\
            measure_real_integral nu (\t. w(group_mul G t h) * g h) = g h`
  ASSUME_TAC THENL
   [X_GEN_TAC `h:A` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(g:A->real) h = &0` THENL
     [ASM_REWRITE_TAC[REAL_MUL_RZERO; MEASURE_REAL_INTEGRAL_ZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_real_integral nu (\t. (w:A->real)(group_mul G t h)) = &1`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_real_integrable nu (\t. (w:A->real)(group_mul G t h))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CBDOI_MEASURE_REAL_INTEGRAL_NONZERO_IMP_INTEGRABLE THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
    MP_TAC(ISPECL [`nu:A measure_space`;
                   `\t. (w:A->real)(group_mul G t h)`; `(g:A->real) h`]
      MEASURE_REAL_INTEGRAL_LMUL) THEN
    ASM_REWRITE_TAC[REAL_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p1 p2. p1 IN tt /\ p2 IN H
            ==> &0 <= (w:A->real)(group_mul G p1 p2) * (g:A->real) p2`
  ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_LE_MUL]; ALL_TAC] THEN
  (* Tonelli: the function is integrable on the product *)
  MP_TAC(ISPECL
   [`nu:A measure_space`; `et:A measure_space`;
    `\z:A#A. (w:A->real)(group_mul G (FST z) (SND z)) * (g:A->real)(SND z)`]
   PROD_TONELLI_SWAP) THEN
  ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL
       [`et:A measure_space`;
        `\h. measure_real_integral nu
               (\t. (w:A->real)(group_mul G t h) * (g:A->real) h)`;
        `g:A->real`] MEASURE_REAL_INTEGRAL_EQ_ON) THEN
      ASM_SIMP_TAC[]];
    DISCH_TAC] THEN
  (* Fubini in both orders *)
  MP_TAC(ISPECL
   [`nu:A measure_space`; `et:A measure_space`;
    `\z:A#A. (w:A->real)(group_mul G (FST z) (SND z)) * (g:A->real)(SND z)`]
   PROD_FUBINI_POS) THEN
  MP_TAC(ISPECL
   [`nu:A measure_space`; `et:A measure_space`;
    `\z:A#A. (w:A->real)(group_mul G (FST z) (SND z)) * (g:A->real)(SND z)`]
   PROD_FUBINI_POS_SWAP) THEN
  ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o CONJUNCT2) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`et:A measure_space`;
    `\h. measure_real_integral nu
           (\t. (w:A->real)(group_mul G t h) * (g:A->real) h)`;
    `g:A->real`] MEASURE_REAL_INTEGRAL_EQ_ON) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The weight of the descent: al = 1_V / b, V = c u for a compact open       *)
(* subgroup u, b(x) = et{h | h^-1 x IN V}. The integral over H of            *)
(* h |-> al(h^-1 x) is 1 for x in H c; only left invariance of et is used.   *)
(* ------------------------------------------------------------------------- *)

let DESCENT_WEIGHT_EXISTS = prove
 (`!(G:A group) (top:A topology) (H:A->bool) (etam:A measure_space)
    (c:A->bool).
   topological_group G top /\ hausdorff_space top /\
   locally_compact_space top /\ second_countable top /\
   (!v. open_in top v /\ group_id G IN v
        ==> ?u. u subgroup_of G /\
                open_in top u /\
                compact_in top u /\
                u SUBSET v) /\
   H subgroup_of G /\ closed_in top H /\
   haar_measure (subgroup_generated G H) (subtopology top H) etam /\
   compact_in top c
   ==> ?al. (!x. &0 <= al x) /\ is_test_fn_on top (\x. Cx(al x)) /\
            !h y. h IN H /\ y IN c
                  ==> measure_real_integral etam
                        (\h'. al(group_mul G (group_inv G h')
                          (group_mul G h y))) = &1`,
  MAP_EVERY X_GEN_TAC
   [`G:A group`; `top:A topology`; `H:A->bool`; `et:A measure_space`;
    `c:A->bool`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
   [topological_group]) THEN
  SUBGOAL_THEN `open_in top (group_carrier (G:A group))` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[OPEN_IN_TOPSPACE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `group_carrier (G:A group)`) THEN
  ASM_REWRITE_TAC[GROUP_ID] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(!x:A. x IN u ==> x IN group_carrier G) /\ group_id G IN u /\
    (!x:A. x IN u ==> group_inv G x IN u) /\
    (!x y:A. x IN u /\ y IN u ==> group_mul G x y IN u)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(u:A->bool) subgroup_of G` THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:A. x IN H ==> x IN group_carrier G) /\ group_id G IN H /\
    (!x:A. x IN H ==> group_inv G x IN H) /\
    (!x y:A. x IN H /\ y IN H ==> group_mul G x y IN H)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(H:A->bool) subgroup_of G` THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subgroup_generated G (H:A->bool)`;
                 `subtopology top (H:A->bool)`; `et:A measure_space`]
    CBDOI_HAAR_MEASURE_FACTS) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN STRIP_TAC THEN
  (* the compact open set V = c u *)
  ABBREV_TAC `V:A->bool = group_setmul G c u` THEN
  SUBGOAL_THEN `compact_in top (V:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN MATCH_MP_TAC COMPACT_IN_GROUP_SETMUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:A. x IN c ==> x IN group_carrier G) /\
    (!x:A. x IN V ==> x IN group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN GEN_TAC THEN
    MATCH_MP_TAC(SET_RULE
     `(s:A->bool) SUBSET t ==> x IN s ==> x IN t`) THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `group_carrier (G:A group)`)) THEN
    MATCH_MP_TAC COMPACT_IN_SUBSET_TOPSPACE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN V <=> ?y k. y IN c /\ k IN u /\ x = group_mul G y k`
  (LABEL_TAC "inV") THENL
   [EXPAND_TAC "V" THEN REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:A. y IN c ==> y IN V` ASSUME_TAC THENL
   [X_GEN_TAC `y:A` THEN DISCH_TAC THEN USE_THEN "inV" (fun th ->
      REWRITE_TAC[th]) THEN
    MAP_EVERY EXISTS_TAC [`y:A`; `group_id G:A`] THEN
    ASM_SIMP_TAC[GROUP_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v k:A. v IN group_carrier G /\ k IN u
            ==> (group_mul G v k IN V <=> v IN V)`
  (LABEL_TAC "Vu") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "inV" (fun th -> REWRITE_TAC[th]) THEN
    EQ_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` (X_CHOOSE_THEN `k1:A`
      STRIP_ASSUME_TAC)) THEN
    (SUBGOAL_THEN
      `(y:A) IN group_carrier G /\ k1 IN group_carrier G /\
       k IN group_carrier G`
     STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
    EXISTS_TAC `y:A` THENL
     [EXISTS_TAC `group_mul G k1 (group_inv G k):A` THEN
      ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `group_mul G v k:A = group_mul G y k1` THEN GROUP_TAC;
      EXISTS_TAC `group_mul G k1 k:A` THEN
      ASM_SIMP_TAC[] THEN GROUP_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `open_in top (V:A->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN `V = UNIONS {left_coset G (y:A) u | y IN c}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_UNIONS; IN_ELIM_THM;
                  LEFT_COSET_AS_IMAGE] THEN
      USE_THEN "inV" (fun th -> REWRITE_TAC[th]) THEN
      MESON_TAC[IN_IMAGE];
      MATCH_MP_TAC OPEN_IN_UNIONS THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES]];
    ALL_TAC] THEN
  REMOVE_THEN "inV" (K ALL_TAC) THEN
  (* the sections S x = {h in H | h^-1 x in V} *)
  ABBREV_TAC
   `S = \x:A. {h:A | h IN H /\ group_mul G (group_inv G h) x IN V}` THEN
  SUBGOAL_THEN
   `!x h:A. h IN S x <=> h IN H /\ group_mul G (group_inv G h) x IN V`
  (LABEL_TAC "inS") THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier G
          ==> compact_in (subtopology top H) ((S:A->A->bool) x) /\
              open_in (subtopology top H) (S x)`
  (LABEL_TAC "Stop") THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `(S:A->A->bool) x =
        H INTER IMAGE (\v. group_mul G x (group_inv G v)) V`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_INTER; IN_IMAGE] THEN
        USE_THEN "inS" (fun th -> REWRITE_TAC[th]) THEN
        X_GEN_TAC `h:A` THEN
        ASM_CASES_TAC `(h:A) IN H` THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `(h:A) IN group_carrier G` ASSUME_TAC THENL
         [ASM_SIMP_TAC[]; ALL_TAC] THEN
        EQ_TAC THENL
         [DISCH_TAC THEN
          EXISTS_TAC `group_mul G (group_inv G h) (x:A)` THEN
          ASM_REWRITE_TAC[] THEN GROUP_TAC;
          DISCH_THEN(X_CHOOSE_THEN `v:A`
           (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
          SUBGOAL_THEN `(v:A) IN group_carrier G` ASSUME_TAC THENL
           [ASM_SIMP_TAC[]; ALL_TAC] THEN
          SUBGOAL_THEN
           `group_mul G (group_inv G (group_mul G x (group_inv G v))) x =
            v:A`
           (fun th -> ASM_REWRITE_TAC[th]) THEN
          GROUP_TAC];
        REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; INTER_SUBSET] THEN
        MATCH_MP_TAC CLOSED_INTER_COMPACT_IN THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_ID]];
      SUBGOAL_THEN
       `(S:A->A->bool) x =
        H INTER {h | h IN topspace top /\
                     group_mul G (group_inv G h) x IN V}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
        USE_THEN "inS" (fun th -> REWRITE_TAC[th]) THEN
        ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
        MATCH_MP_TAC OPEN_IN_SUBTOPOLOGY_INTER_OPEN THEN
        MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
        EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_ID]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier G ==> (S:A->A->bool) x IN measure_finite et`
  (LABEL_TAC "Sfin") THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x h0:A. x IN group_carrier G /\ h0 IN H
             ==> measure_value et ((S:A->A->bool) (group_mul G h0 x)) =
                 measure_value et (S x)`
  (LABEL_TAC "Sinv") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`subgroup_generated G (H:A->bool)`;
                   `et:A measure_space`; `h0:A`; `(S:A->A->bool) x`]
      LEFT_INVARIANT_MEASURE_TRANSLATE) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SUBSET] THEN
      USE_THEN "inS" (fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o CONJUNCT2)] THEN
    AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; LEFT_COSET_AS_IMAGE; IN_IMAGE;
                CONJUNCT2 SUBGROUP_GENERATED] THEN
    USE_THEN "inS" (fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `h:A` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      EXISTS_TAC `group_mul G (group_inv G h0) h:A` THEN
      SUBGOAL_THEN
       `(h:A) IN group_carrier G /\ h0 IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN CONJ_TAC THENL
       [GROUP_TAC;
        UNDISCH_TAC
         `group_mul G (group_inv G h) (group_mul G h0 x):A IN V` THEN
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        GROUP_TAC];
      DISCH_THEN(X_CHOOSE_THEN `h1:A` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN
       `(h1:A) IN group_carrier G /\ h0 IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `group_mul G (group_inv G h1) x:A IN V` THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      GROUP_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x k:A. x IN group_carrier G /\ k IN u
            ==> (S:A->A->bool) (group_mul G x k) = S x`
  (LABEL_TAC "Su") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION] THEN
    USE_THEN "inS" (fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `h:A` THEN
    ASM_CASES_TAC `(h:A) IN H` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G h) (group_mul G x k):A =
      group_mul G (group_mul G (group_inv G h) x) k`
    SUBST1_TAC THENL
     [MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_SIMP_TAC[GROUP_INV];
      USE_THEN "Vu" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN V ==> &0 < measure_value et ((S:A->A->bool) x)`
  (LABEL_TAC "Spos") THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`subgroup_generated G (H:A->bool)`;
                   `subtopology top (H:A->bool)`; `et:A measure_space`;
                   `(S:A->A->bool) x`] HAAR_MEASURE_OPEN_POS) THEN
    ASM_SIMP_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
      EXISTS_TAC `group_id G:A` THEN
      USE_THEN "inS" (fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID];
      REWRITE_TAC[measure_null] THEN ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`et:A measure_space`; `(S:A->A->bool) x`]
        MEASURE_VALUE_POS) THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* the weight *)
  EXISTS_TAC
   `\x:A. if x IN V then inv(measure_value et ((S:A->A->bool) x))
          else &0` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL] THEN
    MATCH_MP_TAC REAL_LE_INV THEN REWRITE_TAC[MEASURE_VALUE_POS];
    REWRITE_TAC[is_test_fn_on; CX_INJ] THEN CONJ_TAC THENL
     [X_GEN_TAC `g:A` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      EXISTS_TAC `left_coset G (g:A) u` THEN
      ASM_SIMP_TAC[OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES] THEN
      REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
      REWRITE_TAC[IN_IMAGE] THEN CONJ_TAC THENL
       [EXISTS_TAC `group_id G:A` THEN ASM_SIMP_TAC[GROUP_MUL_RID];
        X_GEN_TAC `k:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[]];
      EXISTS_TAC `V:A->bool` THEN ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`h:A`; `y:A`] THEN STRIP_TAC THEN
    ABBREV_TAC `x:A = group_mul G h y` THEN
    SUBGOAL_THEN `(h:A) IN group_carrier G /\ y IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
     [EXPAND_TAC "x" THEN ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < measure_value et ((S:A->A->bool) x)`
    ASSUME_TAC THENL
     [EXPAND_TAC "x" THEN
      USE_THEN "Sinv" (fun th -> ASM_SIMP_TAC[th]);
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`et:A measure_space`;
      `\h':A. if group_mul G (group_inv G h') x IN V
              then inv(measure_value et
                        ((S:A->A->bool) (group_mul G (group_inv G h') x)))
              else &0`;
      `\h':A. if h' IN (S:A->A->bool) x
              then inv(measure_value et (S x)) else &0`]
     MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `h':A` THEN DISCH_TAC THEN
      USE_THEN "inS" (fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
      AP_TERM_TAC THEN USE_THEN "Sinv" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    MP_TAC(ISPECL [`et:A measure_space`; `(S:A->A->bool) x`;
                   `inv(measure_value et ((S:A->A->bool) x))`]
      MEASURE_REAL_INTEGRAL_INDICATOR_CONST) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    MATCH_MP_TAC REAL_MUL_LINV THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ]]);;

(* ------------------------------------------------------------------------- *)
(* Fubini on G x H for (x,h) |-> w(h) al(h^-1 x) F0(x).                      *)
(* ------------------------------------------------------------------------- *)

let CBDOI_DESCENT_FUBINI = prove
 (`!(G:A group) (top:A topology) (H:A->bool) (mu:A measure_space)
    (et:A measure_space) (w:A->real) (al:A->real) (F0:A->complex).
     topological_group G top /\ second_countable top /\ H subgroup_of G /\
     haar_measure G top mu /\
     haar_measure (subgroup_generated G H) (subtopology top H) et /\
     (!x. &0 <= w x) /\
     borel_measurable_map (subtopology top H,euclideanreal) w /\
     (!x. &0 <= al x) /\ continuous_map (top,euclideanreal) al /\
     continuous_map (top,euclidean) F0 /\
     (!h. h IN H
          ==> measure_real_integrable mu
                (\x. al(group_mul G (group_inv G h) x) * norm(F0 x))) /\
     measure_real_integrable et
       (\h. w h * measure_real_integral mu
                    (\x. al(group_mul G (group_inv G h) x) * norm(F0 x)))
     ==> measure_integral mu
           (\x. measure_real_integral et
                  (\h. w h * al(group_mul G (group_inv G h) x)) % F0 x) =
         measure_integral et
           (\h. w h % measure_integral mu
                        (\x. al(group_mul G (group_inv G h) x) % F0 x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `sigma_finite_measure (mu:A measure_space) /\
    sigma_finite_measure (et:A measure_space)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THENL
     [MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`];
      MAP_EVERY EXISTS_TAC [`subgroup_generated G (H:A->bool)`;
                            `subtopology top (H:A->bool)`]] THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY];
    ALL_TAC] THEN
  CBDOI_FACTS_TAC
   (ISPECL [`G:A group`; `top:A topology`; `mu:A measure_space`]
     CBDOI_HAAR_MEASURE_FACTS) [1; 2; 7] THEN
  CBDOI_FACTS_TAC
   (ISPECL [`G:A group`; `top:A topology`; `H:A->bool`; `et:A measure_space`]
     CBDOI_HAAR_SUBGROUP_FACTS) [0; 1; 5] THEN
  (* Borel functions on the product are measurable *)
  SUBGOAL_THEN
   `!f:A#A->real.
       borel_measurable_map
         (prod_topology top (subtopology top H),euclideanreal) f
       ==> measure_measurable (prod_measure mu et) (lift o f)`
  (LABEL_TAC "bor") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CBDOI_PROD_BOREL_IMP_MEASURE_MEASURABLE THEN
    MAP_EVERY EXISTS_TAC [`top:A topology`; `subtopology top (H:A->bool)`] THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_measurable (prod_measure mu et)
     (lift o (\z:A#A. (w:A->real)(SND z)))`
  ASSUME_TAC THENL
   [USE_THEN "bor" MATCH_MP_TAC THEN
    SUBGOAL_THEN `(\z:A#A. (w:A->real)(SND z)) = w o SND` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
    EXISTS_TAC `subtopology top (H:A->bool)` THEN
    ASM_SIMP_TAC[CONTINUOUS_IMP_BOREL_MEASURABLE_MAP; CONTINUOUS_MAP_SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_measurable (prod_measure mu et)
     (lift o (\z:A#A. (al:A->real)
                       (group_mul G (group_inv G (SND z)) (FST z))))`
  ASSUME_TAC THENL
   [USE_THEN "bor" MATCH_MP_TAC THEN
    MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
    SUBGOAL_THEN
     `(\z:A#A. (al:A->real)(group_mul G (group_inv G (SND z)) (FST z))) =
      al o (\z. group_mul G (group_inv G (SND z)) (FST z))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `top:A topology` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[PROD_TOPOLOGY_SUBTOPOLOGY] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_FST; ETA_AX] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_SND; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (prod_topology top (subtopology top H),euclidean)
      (\z:A#A. (F0:A->complex)(FST z))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(\z:A#A. (F0:A->complex)(FST z)) = F0 o FST`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `top:A topology` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_FST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_measurable (prod_measure mu et)
      (lift o (\z:A#A. norm((F0:A->complex)(FST z))))`
  ASSUME_TAC THENL
   [USE_THEN "bor" MATCH_MP_TAC THEN
    MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
    MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. measure_measurable (prod_measure mu et)
          (lift o (\z:A#A. (F0:A->complex)(FST z)$i))`
  ASSUME_TAC THENL
   [GEN_TAC THEN USE_THEN "bor" MATCH_MP_TAC THEN
    MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
    MATCH_MP_TAC CONTINUOUS_MAP_EUCLIDEAN_COMPONENT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_measurable (prod_measure mu et)
     (lift o (\z:A#A. (w:A->real)(SND z) *
                      (al:A->real)
                        (group_mul G (group_inv G (SND z)) (FST z))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CBDOI_MEASURE_MEASURABLE_REAL_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the absolute value is integrable on the product (Tonelli) *)
  SUBGOAL_THEN
   `measure_real_integrable (prod_measure mu et)
     (\z:A#A. ((w:A->real)(SND z) *
               (al:A->real)(group_mul G (group_inv G (SND z)) (FST z))) *
              norm((F0:A->complex)(FST z)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PROD_TONELLI_SWAP THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CBDOI_MEASURE_MEASURABLE_REAL_MUL THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[REAL_LE_MUL; NORM_POS_LE];
      MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `h:A` THEN DISCH_TAC THEN
      REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
      MP_TAC(ISPECL
       [`mu:A measure_space`;
        `\x. (al:A->real)(group_mul G (group_inv G h) x) *
             norm((F0:A->complex) x)`; `(w:A->real) h`]
       MEASURE_REAL_INTEGRAL_LMUL) THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL
       [`et:A measure_space`;
        `\h. measure_real_integral mu
              (\x. ((w:A->real) h *
                    (al:A->real)(group_mul G (group_inv G h) x)) *
                   norm((F0:A->complex) x))`;
        `\h. (w:A->real) h *
             measure_real_integral mu
              (\x. (al:A->real)(group_mul G (group_inv G h) x) *
                   norm((F0:A->complex) x))`]
       MEASURE_REAL_INTEGRAL_EQ_ON) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `h:A` THEN DISCH_TAC THEN
        REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
        MP_TAC(ISPECL
         [`mu:A measure_space`;
          `\x. (al:A->real)(group_mul G (group_inv G h) x) *
               norm((F0:A->complex) x)`; `(w:A->real) h`]
         MEASURE_REAL_INTEGRAL_LMUL) THEN
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  (* hence the function itself *)
  SUBGOAL_THEN
   `measure_integrable (prod_measure mu et)
     (\z:A#A. ((w:A->real)(SND z) *
               (al:A->real)(group_mul G (group_inv G (SND z)) (FST z))) %
              (F0:A->complex)(FST z))`
  ASSUME_TAC THENL
   [REWRITE_TAC[measure_integrable] THEN X_GEN_TAC `i:num` THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`prod_measure (mu:A measure_space) (et:A measure_space)`;
      `\z:A#A. ((w:A->real)(SND z) *
                (al:A->real)(group_mul G (group_inv G (SND z)) (FST z))) %
               (F0:A->complex)(FST z)`; `i:num`]
     MEASURE_REAL_INTEGRABLE_COMPONENT_NORM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[VECTOR_MUL_COMPONENT] THEN
      MATCH_MP_TAC CBDOI_MEASURE_MEASURABLE_REAL_MUL THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[NORM_MUL; REAL_ABS_MUL] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`]];
    ALL_TAC] THEN
  (* the two iterated integrals in terms of the function on the product *)
  SUBGOAL_THEN
   `!x. measure_real_integral et
          (\h. (w:A->real) h *
               (al:A->real)(group_mul G (group_inv G h) x)) %
        (F0:A->complex) x =
        measure_integral et
          (\h. (w h * al(group_mul G (group_inv G h) x)) % F0 x)`
   (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `x:A` THEN
    REWRITE_TAC[COMPLEX_CMUL] THEN ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
    REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN; MEASURE_INTEGRAL_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. (w:A->real) h %
        measure_integral mu
          (\x. (al:A->real)(group_mul G (group_inv G h) x) %
               (F0:A->complex) x) =
        measure_integral mu
          (\x. (w h * al(group_mul G (group_inv G h) x)) % F0 x)`
   (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `h:A` THEN
    REWRITE_TAC[COMPLEX_CMUL; CX_MUL; GSYM COMPLEX_MUL_ASSOC] THEN
    REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`mu:A measure_space`; `et:A measure_space`;
    `\z:A#A. ((w:A->real)(SND z) *
              (al:A->real)(group_mul G (group_inv G (SND z)) (FST z))) %
             (F0:A->complex)(FST z)`] PROD_FUBINI_VECTOR) THEN
  MP_TAC(ISPECL
   [`mu:A measure_space`; `et:A measure_space`;
    `\z:A#A. ((w:A->real)(SND z) *
              (al:A->real)(group_mul G (group_inv G (SND z)) (FST z))) %
             (F0:A->complex)(FST z)`] PROD_FUBINI_VECTOR_SWAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2));;

(* ------------------------------------------------------------------------- *)
(* Integrability of w p on H for a section weight w (Borel, >= 0, compact    *)
(* support, perhaps unbounded) and a bounded p that is locally constant      *)
(* under small left translations from tt, uniformly on the support of w.     *)
(* ------------------------------------------------------------------------- *)

let CBDOI_SECTION_WEIGHT_INTEGRABLE = prove
 (`!(G:A group) (top:A topology) (H:A->bool) (tt:A->bool)
    (et:A measure_space) (nu:A measure_space) (w:A->real) (p:A->real)
    (kw:A->bool) (n:A->bool) (b:real).
     topological_group G top /\ hausdorff_space top /\
     locally_compact_space top /\ second_countable top /\
     H subgroup_of G /\ closed_in top H /\
     tt subgroup_of G /\ tt SUBSET H /\
     haar_measure (subgroup_generated G H) (subtopology top H) et /\
     haar_measure (subgroup_generated G tt) (subtopology top tt) nu /\
     (!x. &0 <= w x) /\
     borel_measurable_map (subtopology top H,euclideanreal) w /\
     compact_in top kw /\ kw SUBSET H /\
     (!h. h IN H /\ ~(h IN kw) ==> w h = &0) /\
     (!h. &0 <= p h) /\ (!h. h IN H ==> p h <= b) /\
     borel_measurable_map (subtopology top H,euclideanreal) p /\
     open_in top n /\ group_id G IN n /\
     (!t h. t IN n /\ t IN tt /\ h IN kw
            ==> p(group_mul G (group_inv G t) h) = p h) /\
     (!h. h IN H /\ ~(p h = &0)
          ==> measure_real_integral nu (\t. w(group_mul G t h)) = &1)
     ==> measure_real_integrable et (\h. w h * p h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
   [topological_group]) THEN
  SUBGOAL_THEN
   `(!x:A. x IN H ==> x IN group_carrier G) /\ group_id G IN H /\
    (!x:A. x IN H ==> group_inv G x IN H) /\
    (!x y:A. x IN H /\ y IN H ==> group_mul G x y IN H)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(H:A->bool) subgroup_of G` THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:A. x IN tt ==> x IN H) /\ group_id G IN tt /\
    (!x:A. x IN kw ==> x IN H)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(tt:A->bool) subgroup_of G` THEN
    UNDISCH_TAC `(tt:A->bool) SUBSET H` THEN
    UNDISCH_TAC `(kw:A->bool) SUBSET H` THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subgroup_generated G (H:A->bool)`;
                 `subtopology top (H:A->bool)`; `et:A measure_space`]
    CBDOI_HAAR_MEASURE_FACTS) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier (nu:A measure_space) = tt` ASSUME_TAC THENL
   [MATCH_MP_TAC CBDOI_HAAR_SUBGROUP_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* a compact neighbourhood of the identity *)
  FIRST_ASSUM(MP_TAC o SPEC `group_id G:A` o
    GEN_REWRITE_RULE I [locally_compact_space]) THEN
  ASM_REWRITE_TAC[GROUP_ID] THEN
  DISCH_THEN(X_CHOOSE_THEN `u1:A->bool` (X_CHOOSE_THEN `c1:A->bool`
    STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC
   `M = H INTER
        IMAGE (\z:A#A. group_mul G (group_inv G (FST z)) (SND z))
              (c1 CROSS kw)` THEN
  SUBGOAL_THEN `compact_in (subtopology top H) (M:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN
    REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; INTER_SUBSET] THEN
    MATCH_MP_TAC CLOSED_INTER_COMPACT_IN THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `prod_topology (top:A topology) top` THEN
    ASM_REWRITE_TAC[COMPACT_IN_CROSS] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_SND; ETA_AX] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_FST; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `(M:A->bool) IN measure_finite et` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t h:A. t IN c1 /\ t IN H /\ h IN kw
            ==> group_mul G (group_inv G t) h IN M`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "M" THEN
    REWRITE_TAC[IN_INTER; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN
    ASM_SIMP_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`t:A`; `h:A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the auxiliary function g = p 1_M *)
  ABBREV_TAC `g = \h:A. if h IN M then (p:A->real) h else &0` THEN
  SUBGOAL_THEN `measure_measurable et (lift o (p:A->real))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CBDOI_BOREL_IMP_MEASURE_MEASURABLE THEN
    EXISTS_TAC `subtopology top (H:A->bool)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_real_integrable et (g:A->real)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`et:A measure_space`; `g:A->real`;
                   `\h:A. if h IN M then abs b else &0`]
      MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "g" THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_REAL_CASES_ZERO THEN
      ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS];
      MP_TAC(ISPECL [`et:A measure_space`; `M:A->bool`; `abs b:real`]
        MEASURE_REAL_INTEGRAL_INDICATOR_CONST) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `h:A` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      EXPAND_TAC "g" THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_LE_REFL] THEN
      MATCH_MP_TAC(REAL_ARITH `x <= b ==> x <= abs b`) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  (* Tonelli on tt x H *)
  MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `H:A->bool`; `tt:A->bool`;
    `et:A measure_space`; `nu:A measure_space`; `w:A->real`; `g:A->real`]
   CBDOI_SUBGROUP_TONELLI) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "g" THEN REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_LE_REFL];
      X_GEN_TAC `h:A` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  REWRITE_TAC[measure_ae] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A->bool` STRIP_ASSUME_TAC) THEN
  (* a point t of tt near the identity outside the null set *)
  SUBGOAL_THEN
   `?t:A. t IN tt /\ t IN n /\ t IN u1 /\ ~(t IN z)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`subgroup_generated G (tt:A->bool)`;
                   `subtopology top (tt:A->bool)`; `nu:A measure_space`;
                   `tt INTER (n INTER u1):A->bool`]
      HAAR_MEASURE_OPEN_POS) THEN
    ASM_SIMP_TAC[OPEN_IN_SUBTOPOLOGY_INTER_OPEN; OPEN_IN_INTER] THEN
    REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `group_id G:A` THEN
      ASM_REWRITE_TAC[IN_INTER];
      MATCH_MP_TAC MEASURE_NULL_SUBSET THEN EXISTS_TAC `z:A->bool` THEN
      ASM_REWRITE_TAC[SUBSET; IN_INTER] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable et
      (\h. (w:A->real)(group_mul G t h) * (g:A->real) h)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(t:A) IN H` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(t:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(t:A) IN c1` ASSUME_TAC THENL
   [UNDISCH_TAC `(u1:A->bool) SUBSET c1` THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* translate by t *)
  MP_TAC(ISPECL
   [`subgroup_generated G (H:A->bool)`; `et:A measure_space`; `t:A`;
    `\h. (w:A->real) h * (g:A->real)(group_mul G (group_inv G t) h)`]
   LEFT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC(TAUT `a /\ (b ==> c) ==> (a <=> b) ==> c`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`et:A measure_space`;
      `\x. (w:A->real)(group_mul G t x) *
           (g:A->real)(group_mul G (group_inv G t) (group_mul G t x))`;
      `\h. (w:A->real)(group_mul G t h) * (g:A->real) h`]
     MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `h:A` THEN DISCH_TAC THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN
      SUBGOAL_THEN `(h:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      GROUP_TAC;
      ASM_SIMP_TAC[]];
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`et:A measure_space`;
      `\h. (w:A->real) h * (g:A->real)(group_mul G (group_inv G t) h)`;
      `\h. (w:A->real) h * (p:A->real) h`]
     MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `h:A` THEN DISCH_TAC THEN
      ASM_CASES_TAC `(h:A) IN kw` THENL
       [AP_TERM_TAC THEN EXPAND_TAC "g" THEN REWRITE_TAC[] THEN
        ASM_SIMP_TAC[];
        SUBGOAL_THEN `(w:A->real) h = &0`
         (fun th -> REWRITE_TAC[th; REAL_MUL_LZERO]) THEN
        ASM_SIMP_TAC[]];
      ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The section function W(x) = INT_H w(h) al(h^-1 x) of the descent is       *)
(* locally constant and has compact support.                                 *)
(* ------------------------------------------------------------------------- *)

let CBDOI_DESCENT_SECTION_REGULAR = prove
 (`!(G:A group) (top:A topology) (H:A->bool) (et:A measure_space)
    (w:A->real) (al:A->real) (kw:A->bool) (ka:A->bool).
     topological_group G top /\ hausdorff_space top /\
     H SUBSET group_carrier G /\ measure_carrier et = H /\
     compact_in top kw /\ kw SUBSET H /\
     (!h. h IN H /\ ~(h IN kw) ==> w h = &0) /\
     (!x. x IN group_carrier G
          ==> ?v. open_in top v /\ x IN v /\ !y. y IN v ==> al y = al x) /\
     compact_in top ka /\
     (!x. x IN group_carrier G /\ ~(x IN ka) ==> al x = &0)
     ==> borel_measurable_map (top,euclideanreal)
           (\x. measure_real_integral et
                  (\h. w h * al(group_mul G (group_inv G h) x))) /\
         compact_in top
           (top closure_of
             {x | ~(measure_real_integral et
                      (\h. w h * al(group_mul G (group_inv G h) x)) =
                    &0)})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
   [topological_group]) THEN
  SUBGOAL_THEN
   `(!x:A. x IN H ==> x IN group_carrier G) /\ (!x:A. x IN kw ==> x IN H)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(H:A->bool) SUBSET group_carrier G` THEN
    UNDISCH_TAC `(kw:A->bool) SUBSET H` THEN
    REWRITE_TAC[SUBSET] THEN SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
    MATCH_MP_TAC CONTINUOUS_MAP_LOCALLY_CONSTANT THEN
    REWRITE_TAC[TOPSPACE_EUCLIDEANREAL; IN_UNIV] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x0:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`top:A topology`; `top:A topology`; `top:A topology`; `kw:A->bool`;
      `\(h:A) (x:A). group_mul G (group_inv G h) x`; `al:A->real`; `x0:A`]
     CBDOI_TUBE_CONTINUOUS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_SND; ETA_AX] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_FST; ETA_AX];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w0:A->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC(MESON[MEASURE_REAL_INTEGRAL_EQ_ON]
     `(!h. h IN measure_carrier m ==> f h = g h)
      ==> measure_real_integral (m:A measure_space) f =
          measure_real_integral m g`) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `h:A` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(h:A) IN kw` THENL
     [AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `(w:A->real) h = &0`
       (fun th -> REWRITE_TAC[th; REAL_MUL_LZERO]) THEN
      ASM_SIMP_TAC[]];
    MATCH_MP_TAC CLOSED_COMPACT_IN THEN
    EXISTS_TAC `group_setmul G (kw:A->bool) ka` THEN
    REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN
    SUBGOAL_THEN `compact_in top (group_setmul G (kw:A->bool) ka)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC COMPACT_IN_GROUP_SETMUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[CLOSURE_OF_RESTRICT] THEN
    MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN
    ASM_SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC I [TAUT `a /\ ~b ==> c <=> a /\ ~c ==> b`] THEN
    REWRITE_TAC[group_setmul; IN_ELIM_THM; NOT_EXISTS_THM] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(MESON[MEASURE_REAL_INTEGRAL_ZERO_ON]
     `(!h. h IN measure_carrier m ==> f h = &0)
      ==> measure_real_integral (m:A measure_space) f = &0`) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `h:A` THEN DISCH_TAC THEN
    REWRITE_TAC[REAL_ENTIRE] THEN
    ASM_CASES_TAC `(h:A) IN kw` THENL
     [DISJ2_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`h:A`; `group_mul G (group_inv G h) x:A`]) THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                   GROUP_MUL_LID];
      DISJ1_TAC THEN ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The integrand of the fibre integral of |ph|: continuous, integrable.      *)
(* ------------------------------------------------------------------------- *)

let CBDOI_DESCENT_INTEGRAND = prove
 (`!(G:A group) (top:A topology) (s:A->A) (mu:A measure_space)
    (ph:A->complex) (al:A->real) (d:A) (ka:A->bool) (ba:real) (bp:real).
     topological_group G top /\ continuous_map (top,top) s /\
     (!x. x IN group_carrier G ==> s x IN group_carrier G) /\
     haar_measure G top mu /\ d IN group_carrier G /\
     continuous_map (top,euclidean) ph /\
     (!x. x IN group_carrier G ==> norm(ph x) <= bp) /\
     continuous_map (top,euclideanreal) al /\
     (!x. x IN group_carrier G ==> abs(al x) <= ba) /\
     compact_in top ka /\
     (!x. x IN group_carrier G /\ ~(x IN ka) ==> al x = &0)
     ==> continuous_map (top,euclideanreal)
           (\x. al x *
                norm(ph(group_mul G (group_inv G x)
                          (group_mul G d (s x))))) /\
         measure_real_integrable mu
           (\x. al x *
                norm(ph(group_mul G (group_inv G x)
                          (group_mul G d (s x)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `mu:A measure_space`]
    CBDOI_HAAR_MEASURE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN
    SUBGOAL_THEN
     `(\x. (ph:A->complex)
            (group_mul G (group_inv G x) (group_mul G d ((s:A->A) x)))) =
      ph o (\x. group_mul G (group_inv G x) (group_mul G d (s x)))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `top:A topology` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CBDOI_CONTINUOUS_TWISTED_ORBIT THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    MATCH_MP_TAC CBDOI_MEASURE_REAL_INTEGRABLE_BOUNDED_COMPACT THEN
    MAP_EVERY EXISTS_TAC [`top:A topology`; `ka:A->bool`; `ba * bp:real`] THEN
    ASM_SIMP_TAC[CONTINUOUS_IMP_BOREL_MEASURABLE_MAP; REAL_MUL_LZERO] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NORM] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    SUBGOAL_THEN `(s:A->A) x IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ABS_POS; NORM_POS_LE; GROUP_MUL; GROUP_INV]]);;

(* ------------------------------------------------------------------------- *)
(* The descent: a twisted orbital integral on G at u0 d0 from an             *)
(* orbital integral on H at u0 of the fibre integral.                        *)
(* ------------------------------------------------------------------------- *)

let DESCENT_TWISTED_ORBITAL_INTEGRAL = prove
 (`!(G:A group) (top:A topology) (s:A->A) (mu:A measure_space) (H:A->bool)
    (etam:A measure_space) (d0:A) (ph:A->complex) (al:A->real) (ys:A->bool)
    (tt:A->bool) (nu:A measure_space) (u0:A) (w:A->real).
   topological_group G top /\ hausdorff_space top /\
   locally_compact_space top /\ second_countable top /\
   group_homomorphism (G,G) s /\ continuous_map (top,top) s /\
   haar_measure G top mu /\
   H subgroup_of G /\ closed_in top H /\
   haar_measure (subgroup_generated G H) (subtopology top H) etam /\
   d0 IN group_carrier G /\ H SUBSET twisted_centralizer G s d0 /\
   is_test_fn_on top ph /\
   (!x. &0 <= al x) /\ is_test_fn_on top (\x. Cx(al x)) /\
   ys SUBSET group_carrier G /\
   (!h y. h IN H /\ y IN ys ==> group_mul G h y IN ys) /\
   (!x. x IN ys
        ==> measure_real_integral etam
              (\h. al(group_mul G (group_inv G h) x)) = &1) /\
   tt subgroup_of G /\ tt SUBSET H /\ closed_in top tt /\
   haar_measure (subgroup_generated G tt) (subtopology top tt) nu /\
   u0 IN H /\
   (!x. x IN group_carrier G /\
        ~(ph(group_mul G (group_inv G x)
               (group_mul G (group_mul G u0 d0) (s x))) = Cx(&0))
        ==> x IN ys) /\
   section_fn_on (subgroup_generated G H) (subtopology top H) u0 nu
     (\u. measure_integral mu
           (\x. al x % Cx(norm(ph(group_mul G (group_inv G x)
                                   (group_mul G (group_mul G u d0) (s x)))))))
     w
   ==> is_twisted_orbital_integral_on G top s (group_mul G u0 d0) mu nu ph
         (measure_integral etam
           (\h. w h %
                measure_integral mu
                 (\x. al x %
                      ph(group_mul G (group_inv G x)
                          (group_mul G
                            (group_mul G
                              (group_mul G (group_inv G h)
                                (group_mul G u0 h)) d0)
                            (s x))))))`,
  let ctac =
    REPEAT(FIRST [CONJ_TAC; MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL;
                  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV]) THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST;
                    CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND; ETA_AX]
  and eq_real = prove
   (`!(m:C measure_space) (f:C->real) g.
       (!x. x IN measure_carrier m ==> f x = g x)
       ==> measure_real_integral m f = measure_real_integral m g`,
    MESON_TAC[MEASURE_REAL_INTEGRAL_EQ_ON])
  and eq_vec = prove
   (`!(m:C measure_space) (f:C->complex) g.
       (!x. x IN measure_carrier m ==> f x = g x)
       ==> measure_integral m f = measure_integral m g`,
    MESON_TAC[MEASURE_INTEGRAL_EQ_ON]) in
  MAP_EVERY X_GEN_TAC
   [`G:A group`; `top:A topology`; `s:A->A`; `mu:A measure_space`;
    `H:A->bool`; `et:A measure_space`; `d0:A`; `ph:A->complex`;
    `al:A->real`; `ys:A->bool`; `tt:A->bool`; `nu:A measure_space`; `u0:A`;
    `w:A->real`] THEN
  STRIP_TAC THEN
  (* ---- 0. the data ---- *)
  FIRST_ASSUM(fun th ->
    let th' = CONJUNCT1(GEN_REWRITE_RULE I [topological_group] th) in
    ASSUME_TAC th') THEN
  MP_TAC(ISPECL [`top:A topology`; `ph:A->complex`] IS_TEST_FN_ON_REGULAR) THEN
  MP_TAC(ISPECL [`top:A topology`; `\x:A. Cx((al:A->real) x)`]
    IS_TEST_FN_ON_REGULAR) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_CX] THEN
  DISCH_THEN(X_CHOOSE_THEN `ba:real` ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o
    CONJUNCT2) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `bp:real` ASSUME_TAC o CONJUNCT2 o CONJUNCT2)) THEN
  MP_TAC(ASSUME `is_test_fn_on top (\x:A. Cx((al:A->real) x))`) THEN
  REWRITE_TAC[is_test_fn_on; CX_INJ] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "all")
   (X_CHOOSE_THEN `ka:A->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "al0")))) THEN
  SUBGOAL_THEN `continuous_map (top,euclideanreal) (al:A->real)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_LOCALLY_CONSTANT THEN
    ASM_REWRITE_TAC[TOPSPACE_EUCLIDEANREAL; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:A. x IN H ==> x IN group_carrier G) /\ group_id G IN H /\
    (!x:A. x IN H ==> group_inv G x IN H) /\
    (!x y:A. x IN H /\ y IN H ==> group_mul G x y IN H)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(H:A->bool) subgroup_of G` THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN tt ==> x IN H` ASSUME_TAC THENL
   [UNDISCH_TAC `(tt:A->bool) SUBSET H` THEN REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier G ==> (s:A->A) x IN group_carrier G) /\
    (!x. x IN group_carrier G ==> s(group_inv G x) = group_inv G (s x)) /\
    (!x y. x IN group_carrier G /\ y IN group_carrier G
           ==> s(group_mul G x y) = group_mul G (s x) (s y))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism (G,G) (s:A->A)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h:A. h IN H
          ==> group_mul G (group_mul G h d0) (group_inv G (s h)) = d0`
  (LABEL_TAC "tc") THENL
   [UNDISCH_TAC `(H:A->bool) SUBSET twisted_centralizer G s d0` THEN
    REWRITE_TAC[SUBSET; twisted_centralizer; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u0:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `mu:A measure_space`]
    CBDOI_HAAR_MEASURE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CBDOI_FACTS_TAC
   (ISPECL [`G:A group`; `top:A topology`; `H:A->bool`; `et:A measure_space`]
     CBDOI_HAAR_SUBGROUP_FACTS) [0; 1; 3] THEN
  SUBGOAL_THEN `measure_carrier (nu:A measure_space) = tt` ASSUME_TAC THENL
   [MATCH_MP_TAC CBDOI_HAAR_SUBGROUP_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* ---- 1. the key identity ---- *)
  SUBGOAL_THEN
   `!h x:A.
      h IN H /\ x IN group_carrier G
      ==> group_mul G (group_inv G (group_mul G (group_inv G h) x))
            (group_mul G
              (group_mul G (group_mul G (group_inv G h) (group_mul G u0 h))
                           d0)
              ((s:A->A) (group_mul G (group_inv G h) x))) =
          group_mul G (group_inv G x) (group_mul G (group_mul G u0 d0) (s x))`
  (LABEL_TAC "ID") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(h:A) IN group_carrier G /\ (s:A->A) h IN group_carrier G /\
      s x IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV] THEN
    USE_THEN "tc" (MP_TAC o SPEC `h:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    GROUP_TAC;
    ALL_TAC] THEN
  (* ---- 2. the fibre integral P of |ph| ---- *)
  ABBREV_TAC
   `P = \u:A. measure_real_integral mu
               (\x. (al:A->real) x *
                    norm((ph:A->complex)
                      (group_mul G (group_inv G x)
                        (group_mul G (group_mul G u d0) ((s:A->A) x)))))` THEN
  SUBGOAL_THEN
   `!u:A. measure_integral mu
           (\x. (al:A->real) x %
                Cx(norm((ph:A->complex)
                    (group_mul G (group_inv G x)
                      (group_mul G (group_mul G u d0) ((s:A->A) x)))))) =
          Cx((P:A->real) u)`
  (LABEL_TAC "Pdef") THENL
   [GEN_TAC THEN EXPAND_TAC "P" THEN
    REWRITE_TAC[COMPLEX_CMUL; GSYM CX_MUL; MEASURE_INTEGRAL_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN `!u:A. &0 <= (P:A->real) u` (LABEL_TAC "Ppos") THENL
   [GEN_TAC THEN EXPAND_TAC "P" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC CBDOI_MEASURE_REAL_INTEGRAL_POS THEN
    ASM_SIMP_TAC[REAL_LE_MUL; NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:A. u IN group_carrier G
          ==> continuous_map (top,euclideanreal)
                (\x. (al:A->real) x *
                     norm((ph:A->complex)
                       (group_mul G (group_inv G x)
                         (group_mul G (group_mul G u d0) ((s:A->A) x))))) /\
              measure_real_integrable mu
                (\x. al x *
                     norm(ph
                       (group_mul G (group_inv G x)
                         (group_mul G (group_mul G u d0) (s x)))))`
  (LABEL_TAC "I1") THENL
   [X_GEN_TAC `u:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC CBDOI_DESCENT_INTEGRAND THEN
    MAP_EVERY EXISTS_TAC [`ka:A->bool`; `ba:real`; `bp:real`] THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  (* translated form: INT al(h^-1 x) |F0 x| = P(h^-1 u0 h) *)
  SUBGOAL_THEN
   `!h:A. h IN H
          ==> measure_real_integrable mu
                (\x. (al:A->real)(group_mul G (group_inv G h) x) *
                     norm((ph:A->complex)
                       (group_mul G (group_inv G x)
                         (group_mul G (group_mul G u0 d0) ((s:A->A) x))))) /\
              measure_real_integral mu
                (\x. al(group_mul G (group_inv G h) x) *
                     norm(ph
                       (group_mul G (group_inv G x)
                         (group_mul G (group_mul G u0 d0) (s x))))) =
              (P:A->real) (group_mul G (group_inv G h) (group_mul G u0 h))`
  (LABEL_TAC "I1h") THENL
   [X_GEN_TAC `h:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(h:A) IN group_carrier G /\
      group_mul G (group_inv G h) (group_mul G u0 h) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`G:A group`; `mu:A measure_space`; `group_inv G h:A`;
      `\x. (al:A->real) x *
           norm((ph:A->complex)
             (group_mul G (group_inv G x)
               (group_mul G
                 (group_mul G
                   (group_mul G (group_inv G h) (group_mul G u0 h)) d0)
                 ((s:A->A) x))))`]
     LEFT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN
    USE_THEN "I1" (MP_TAC o SPEC
     `group_mul G (group_inv G h) (group_mul G u0 h):A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`mu:A measure_space`;
      `\x. (al:A->real)(group_mul G (group_inv G h) x) *
           norm((ph:A->complex)
             (group_mul G (group_inv G (group_mul G (group_inv G h) x))
               (group_mul G
                 (group_mul G
                   (group_mul G (group_inv G h) (group_mul G u0 h)) d0)
                 ((s:A->A) (group_mul G (group_inv G h) x)))))`;
      `\x. (al:A->real)(group_mul G (group_inv G h) x) *
           norm((ph:A->complex)
             (group_mul G (group_inv G x)
               (group_mul G (group_mul G u0 d0) ((s:A->A) x))))`]
     MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      USE_THEN "ID" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
      EXPAND_TAC "P" THEN SIMP_TAC[]];
    ALL_TAC] THEN
  (* ---- 3. the section function w on H ---- *)
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [section_fn_on]) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED] THEN
  USE_THEN "Pdef" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[COMPLEX_VEC_0; CX_INJ] THEN
  ABBREV_TAC
   `kw = subtopology top (H:A->bool) closure_of {x:A | ~(w x = &0)}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "w0")
   (CONJUNCTS_THEN2 (LABEL_TAC "w1")
     (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "w3")))) THEN
  REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:A. x IN kw ==> x IN H` ASSUME_TAC THENL
   [UNDISCH_TAC `(kw:A->bool) SUBSET H` THEN REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!h:A. h IN H /\ ~(h IN kw) ==> (w:A->real) h = &0`
  (LABEL_TAC "w2") THENL
   [X_GEN_TAC `h:A` THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    UNDISCH_TAC `~((h:A) IN kw)` THEN EXPAND_TAC "kw" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(SET_RULE
     `!s:A->bool. s SUBSET t /\ x IN s ==> x IN t`) THEN
    EXISTS_TAC
     `topspace(subtopology top (H:A->bool)) INTER {x:A | ~(w x = &0)}` THEN
    REWRITE_TAC[CLOSURE_OF_SUBSET_INTER] THEN
    ASM_SIMP_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER; IN_ELIM_THM];
    ALL_TAC] THEN
  (* ---- 3b. w(h) P(h^-1 u0 h) is integrable on H ---- *)
  SUBGOAL_THEN
   `measure_real_integrable et
      (\h. (w:A->real) h *
           (P:A->real)(group_mul G (group_inv G h) (group_mul G u0 h)))`
  (LABEL_TAC "wP") THENL
   [(* P is a test function on H: bounded, locally constant *)
    MP_TAC(ISPECL
     [`G:A group`; `top:A topology`; `s:A->A`; `mu:A measure_space`;
      `H:A->bool`; `d0:A`; `\g:A. Cx(norm((ph:A->complex) g))`;
      `al:A->real`] CBDOI_DESCENT_TEST_FN) THEN
    ASM_SIMP_TAC[CBDOI_IS_TEST_FN_ON_NORM] THEN
    USE_THEN "Pdef" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(LABEL_TAC "PT") THEN
    MP_TAC(ISPECL [`subtopology top (H:A->bool)`; `\u:A. Cx((P:A->real) u)`]
      IS_TEST_FN_ON_REGULAR) THEN
    ASM_SIMP_TAC[HAUSDORFF_SPACE_SUBTOPOLOGY; COMPLEX_NORM_CX] THEN
    REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:real` ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o
      CONJUNCT2) THEN
    USE_THEN "PT" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
     [is_test_fn_on]) THEN
    REWRITE_TAC[CX_INJ] THEN DISCH_THEN(LABEL_TAC "Pl") THEN
    SUBGOAL_THEN
     `continuous_map (subtopology top H,euclideanreal) (P:A->real)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_LOCALLY_CONSTANT THEN
      ASM_REWRITE_TAC[TOPSPACE_EUCLIDEANREAL; IN_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!h:A. h IN H
            ==> group_mul G (group_inv G h) (group_mul G u0 h) IN H`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    (* the uniform neighbourhood of the identity *)
    MP_TAC(ISPECL
     [`subtopology top (H:A->bool)`; `subtopology top (H:A->bool)`;
      `subtopology top (H:A->bool)`; `kw:A->bool`;
      `\(h:A) (t:A).
          group_mul G (group_inv G (group_mul G (group_inv G t) h))
                      (group_mul G u0 (group_mul G (group_inv G t) h))`;
      `P:A->real`; `group_id G:A`] CBDOI_TUBE_CONTINUOUS) THEN
    ASM_REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY] THEN
    REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER] THEN
    ASM_REWRITE_TAC[GROUP_ID] THEN ANTS_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_INTO_SUBTOPOLOGY THEN CONJ_TAC THENL
       [REWRITE_TAC[PROD_TOPOLOGY_SUBTOPOLOGY] THEN
        REPEAT(MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY) THEN
        ctac;
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM;
                    TOPSPACE_PROD_TOPOLOGY; IN_CROSS; TOPSPACE_SUBTOPOLOGY;
                    IN_INTER] THEN
        MAP_EVERY X_GEN_TAC [`p1:A`; `p2:A`] THEN STRIP_TAC THEN
        SUBGOAL_THEN `group_mul G (group_inv G p2) (p1:A) IN H`
        ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `w0:A->bool` (CONJUNCTS_THEN2 MP_TAC
      STRIP_ASSUME_TAC)) THEN
    REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
    DISCH_THEN(X_CHOOSE_THEN `n0:A->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    MATCH_MP_TAC(REWRITE_RULE[]
     (ISPECL
       [`G:A group`; `top:A topology`; `H:A->bool`; `tt:A->bool`;
        `et:A measure_space`; `nu:A measure_space`; `w:A->real`;
        `\h:A. (P:A->real)
                 (group_mul G (group_inv G h) (group_mul G u0 h))`;
        `kw:A->bool`; `n0:A->bool`; `b:real`]
       CBDOI_SECTION_WEIGHT_INTEGRABLE)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `h:A` THEN DISCH_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `abs x <= b ==> x <= b`) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
      SUBGOAL_THEN
       `(\h:A. (P:A->real)
                 (group_mul G (group_inv G h) (group_mul G u0 h))) =
        P o (\h. group_mul G (group_inv G h) (group_mul G u0 h))`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `subtopology top (H:A->bool)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_INTO_SUBTOPOLOGY THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN ctac;
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_SUBTOPOLOGY;
                    IN_INTER] THEN
        ASM_SIMP_TAC[]];
      UNDISCH_TAC `(group_id G:A) IN n0 INTER H` THEN SIMP_TAC[IN_INTER];
      MAP_EVERY X_GEN_TAC [`t:A`; `h:A`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(h:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`h:A`; `t:A`]) THEN
      ASM_SIMP_TAC[IN_INTER; GROUP_INV_ID; GROUP_MUL_LID]];
    ALL_TAC] THEN
  (* ---- 4. the section function W on G ---- *)
  REWRITE_TAC[is_twisted_orbital_integral_on] THEN
  EXISTS_TAC
   `\x:A. measure_real_integral et
            (\h. (w:A->real) h *
                 (al:A->real)(group_mul G (group_inv G h) x))` THEN
  REWRITE_TAC[twisted_section_fn_on] THEN
  MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `H:A->bool`; `et:A measure_space`;
    `w:A->real`; `al:A->real`; `kw:A->bool`; `ka:A->bool`]
   CBDOI_DESCENT_SECTION_REGULAR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THENL
   [(* nonnegative *)
    GEN_TAC THEN MATCH_MP_TAC CBDOI_MEASURE_REAL_INTEGRAL_POS THEN
    ASM_SIMP_TAC[REAL_LE_MUL];
    (* the section property *)
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:A) IN ys` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[GSYM COMPLEX_VEC_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_real_integral et
        (\h. (al:A->real)(group_mul G (group_inv G h) x)) = &1`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`G:A group`; `top:A topology`; `H:A->bool`; `tt:A->bool`;
      `et:A measure_space`; `nu:A measure_space`; `w:A->real`;
      `\h. (al:A->real)(group_mul G (group_inv G h) x)`]
     CBDOI_SUBGROUP_TONELLI) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC CBDOI_MEASURE_REAL_INTEGRAL_NONZERO_IMP_INTEGRABLE THEN
        ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      X_GEN_TAC `h:A` THEN STRIP_TAC THEN
      USE_THEN "w3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      (* P(h^-1 u0 h) is not zero *)
      SUBGOAL_THEN
       `(h:A) IN group_carrier G /\
        group_mul G (group_inv G h) (group_mul G u0 h) IN group_carrier G /\
        group_mul G (group_inv G h) x IN group_carrier G`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
      EXPAND_TAC "P" THEN REWRITE_TAC[] THEN
      USE_THEN "I1" (MP_TAC o SPEC
       `group_mul G (group_inv G h) (group_mul G u0 h):A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
      MATCH_MP_TAC CBDOI_HAAR_INTEGRAL_NONZERO THEN
      MAP_EVERY EXISTS_TAC
       [`G:A group`; `top:A topology`;
        `{x':A | x' IN topspace top /\
                 &0 < (al:A->real) x' *
                      norm((ph:A->complex)
                        (group_mul G (group_inv G x')
                          (group_mul G
                            (group_mul G
                              (group_mul G (group_inv G h)
                                           (group_mul G u0 h)) d0)
                            ((s:A->A) x'))))}`] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_MUL; NORM_POS_LE];
        MP_TAC(ISPECL
         [`\x':A. (al:A->real) x' *
                  norm((ph:A->complex)
                    (group_mul G (group_inv G x')
                      (group_mul G
                        (group_mul G
                          (group_mul G (group_inv G h) (group_mul G u0 h))
                          d0)
                        ((s:A->A) x'))))`;
          `top:A topology`; `euclideanreal`; `{y:real | &0 < y}`]
         OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
        ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
        REWRITE_TAC[GSYM REAL_OPEN_IN;
                    REWRITE_RULE[real_gt] REAL_OPEN_HALFSPACE_GT];
        REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
        EXISTS_TAC `group_mul G (group_inv G h) x:A` THEN
        ASM_REWRITE_TAC[] THEN
        USE_THEN "ID" (fun th -> ASM_SIMP_TAC[th]) THEN
        MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
         [ASM_REWRITE_TAC[REAL_LT_LE] THEN CONV_TAC(RAND_CONV SYM_CONV) THEN
          ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[NORM_POS_LT]];
        SIMP_TAC[IN_ELIM_THM; REAL_LT_IMP_NZ]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC eq_real THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `t:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t:A) IN H /\ t IN group_carrier G` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`subgroup_generated G (H:A->bool)`; `et:A measure_space`; `t:A`;
      `\h. (w:A->real) h *
           (al:A->real)(group_mul G (group_inv G h) (group_mul G t x))`]
     LEFT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    MATCH_MP_TAC eq_real THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `h:A` THEN DISCH_TAC THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `(h:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    GROUP_TAC;
    (* the value *)
    ALL_TAC] THEN
  (* ---- 5. the value: Fubini on G x H ---- *)
  MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `H:A->bool`; `mu:A measure_space`;
    `et:A measure_space`; `w:A->real`; `al:A->real`;
    `\x. (ph:A->complex)
           (group_mul G (group_inv G x)
             (group_mul G (group_mul G u0 d0) ((s:A->A) x)))`]
   CBDOI_DESCENT_FUBINI) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [(* F0 continuous *)
      SUBGOAL_THEN
       `(\x. (ph:A->complex)
              (group_mul G (group_inv G x)
                (group_mul G (group_mul G u0 d0) ((s:A->A) x)))) =
        ph o (\x. group_mul G (group_inv G x)
                    (group_mul G (group_mul G u0 d0) (s x)))`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CBDOI_CONTINUOUS_TWISTED_ORBIT THEN
      ASM_SIMP_TAC[GROUP_MUL];
      (* inner integrability *)
      ASM_SIMP_TAC[];
      (* w(h) P(h^-1 u0 h) is integrable on H *)
      MP_TAC(ISPECL
       [`et:A measure_space`;
        `\h. (w:A->real) h *
             measure_real_integral mu
              (\x. (al:A->real)(group_mul G (group_inv G h) x) *
                   norm((ph:A->complex)
                     (group_mul G (group_inv G x)
                       (group_mul G (group_mul G u0 d0) ((s:A->A) x)))))`;
        `\h. (w:A->real) h *
             (P:A->real)
               (group_mul G (group_inv G h) (group_mul G u0 h))`]
       MEASURE_REAL_INTEGRAL_EQ_ON) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC eq_vec THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `h:A` THEN DISCH_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `(h:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\y:A. group_mul G (group_inv G h) y`; `group_carrier (G:A group)`;
    `mu:A measure_space`;
    `\x. (al:A->real) x %
         (ph:A->complex)
           (group_mul G (group_inv G x)
             (group_mul G
               (group_mul G
                 (group_mul G (group_inv G h) (group_mul G u0 h)) d0)
               ((s:A->A) x)))`]
   MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  REWRITE_TAC[o_DEF] THEN
  MATCH_MP_TAC eq_vec THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  USE_THEN "ID" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

the_interface := cbd_bad_descent_saved_interface;;
type_invention_error := cbd_bad_descent_saved_tie;;
