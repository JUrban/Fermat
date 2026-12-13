(* ========================================================================= *)
(* The seven corollaries of the tensor rule at a prime that splits           *)
(* completely in a cyclic extension of number fields of prime degree         *)
(* (Langlands-Tunnell).                                                      *)
(*                                                                           *)
(* k a number field, l a cyclic extension of prime degree with generator sg  *)
(* of the Galois group, v a nonzero prime of k that splits completely, K_v   *)
(* and L_q the completions, GL2(K_v) with the Haar measure local_haar k v.   *)
(*                                                                           *)
(*   LS_LOCAL_CONVOLUTION_UNIT   f * 1_U = vol(U) f for an open subgroup U   *)
(*                               of the integral group and f right U-        *)
(*                               invariant (part C)                          *)
(*   LS_SPHERICAL_CONVOLUTION    on the spherical Hecke algebra of K_v the   *)
(*                               Hecke convolution is cbd_local_convolution, *)
(*                               commutative, and stays spherical (part E)   *)
(*   LS_REGULAR_IWAHORI_SPLIT    the Iwahori group is an open subgroup, the  *)
(*                               regular Iwahori function a right invariant  *)
(*                               test function, and both are carried from    *)
(*                               L_q to K_v by the isomorphism (part D)      *)
(*   LS_SPLIT_TENSOR             f1 at one prime above v and 1_U at the      *)
(*                               others match vol(U)^(n-1) f1 (part G)       *)
(*   LS_SPLIT_UNIT               the indicators of the integral groups       *)
(*                               match (part H)                              *)
(*   LS_REGULAR_PAIR             the tensor of the regular Iwahori functions *)
(*                               matches a multiple of the regular Iwahori   *)
(*                               function (part I)                           *)
(*   LS_SPLIT_SPHERICAL          the partner of a tensor of spherical        *)
(*                               functions is the Hecke product of the       *)
(*                               transported components (part J)             *)
(*                                                                           *)
(* FROM FLT/cbd_split_tensor.ml (the fibre integral), four theorems:         *)
(* LS_SPLIT_TENSOR_GENERAL (the tensor rule for a list of test functions     *)
(* along the orbit list of the primes above v), ARE_MATCHING_ON_EQ_ON_GROUP  *)
(* (matching depends on the functions only through their values on the       *)
(* groups), LS_SPLIT_ISO (the isomorphisms L_q -> K_v that invert the        *)
(* completion maps), LS_SPLIT_ISO_GROUP (they give isomorphisms and          *)
(* homeomorphisms of the groups GL2 that carry integral points onto          *)
(* integral points and commute with sg).                                     *)
(*                                                                           *)
(* Method: the convolution with the indicator of a subgroup is the integral  *)
(* of the indicator of a left coset (A1); the Hecke convolution of a pair    *)
(* (G,u) is the convolution integral for a left invariant measure with       *)
(* measure(u) = 1 (A2); the tensor rule is applied to the list w0, sg^(n-1)  *)
(* w0, .., sg w0 of part F with f1 at w0 and indicators elsewhere (parts G   *)
(* to I), and to the transported spherical components after a permutation   *)
(* of the list, the spherical algebra being commutative (part J).            *)
(* Part A holds the general lemmas.                                          *)
(* ========================================================================= *)
(* Pruned for this repository: 52 of the 53 theorems of this file are kept.  *)

let cbd_split_corollaries_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "FLT/localhaar.ml";;
type_invention_error := false;;
needs "FLT/splitfibre.ml";;
type_invention_error := false;;
needs "FLT/localgl2iwahori.ml";;
type_invention_error := false;;
needs "FLT/cbd_split_tensor.ml";;
type_invention_error := true;;

let cbd_split_corollaries_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* PART A. General lemmas on Haar integrals, Hecke functions, lists          *)
(* and double cosets (no notion of this proof).                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A1. A left invariant measure, a subgroup u of finite measure and a        *)
(* function f with f(x w) = f(x) for w in u: the integral of                 *)
(* f(y) 1_u(y^-1 x) over y is measure(u) f(x) (the integrand is f(x) times   *)
(* the indicator of the coset x u).                                          *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRAL_RIGHT_INVARIANT_LEFT_COSET = prove
 (`!(G:A group) (m:A measure_space) (u:A->bool) (f:A->complex) (x:A).
        left_invariant_measure G m /\ u subgroup_of G /\
        u IN measure_finite m /\ x IN group_carrier G /\
        (!w. w IN u ==> f(group_mul G x w) = f x)
        ==> measure_integrable m
              (\y. f y * (if group_mul G (group_inv G y) x IN u
                          then Cx(&1) else Cx(&0))) /\
            measure_integral m
              (\y. f y * (if group_mul G (group_inv G y) x IN u
                          then Cx(&1) else Cx(&0))) =
            Cx(measure_value m u) * f x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [left_invariant_measure]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `x:A`; `u:A->bool`]
    LEFT_INVARIANT_MEASURE_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `left_coset G (x:A) u`;
                 `(f:A->complex) x`] MEASURE_INTEGRAL_INDICATOR_CONST) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\y:A. (f:A->complex) y *
           (if group_mul G (group_inv G y) x IN u
            then Cx(&1) else Cx(&0))`;
    `\y:A. if y IN left_coset G x u then (f:A->complex) x else vec 0`]
   MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[IN_LEFT_COSET] THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G x) y IN u <=>
      group_mul G (group_inv G y) (x:A) IN u`
    SUBST1_TAC THENL
     [EQ_TAC THEN DISCH_TAC THENL
       [SUBGOAL_THEN
         `group_mul G (group_inv G y) (x:A) =
          group_inv G (group_mul G (group_inv G x) y)`
        SUBST1_TAC THENL
         [ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV; GROUP_INV_INV];
          ASM_MESON_TAC[IN_SUBGROUP_INV]];
        SUBGOAL_THEN
         `group_mul G (group_inv G x) (y:A) =
          group_inv G (group_mul G (group_inv G y) x)`
        SUBST1_TAC THENL
         [ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV; GROUP_INV_INV];
          ASM_MESON_TAC[IN_SUBGROUP_INV]]];
      ALL_TAC] THEN
    COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_VEC_0] THEN
    SUBGOAL_THEN
     `y:A = group_mul G x (group_inv G (group_mul G (group_inv G y) x))`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])
    THENL
     [CONV_TAC SYM_CONV THEN
      ASM_SIMP_TAC[GROUP_RULE
       `group_mul G x (group_inv G (group_mul G (group_inv G y) x)):A = y`];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[IN_SUBGROUP_INV]];
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[COMPLEX_CMUL]]);;

(* ------------------------------------------------------------------------- *)
(* A3. A Hecke function of a pair (G,u), u a compact open subgroup of a      *)
(* topological group, is locally constant with compact support. This is      *)
(* HECKE_FUNCTIONS_LOCALLY_CONSTANT_COMPACT_SUPPORT of work/cbd_inert_place  *)
(* .ml (same proof), repeated here because that file needs the closure of    *)
(* local class field theory; it goes when the two files meet.                *)
(* ------------------------------------------------------------------------- *)

let S2B_HECKE_FUNCTIONS_TEST_FN = prove
 (`!(G:A group) (top:A topology) (u:A->bool) (f:A->complex).
        topological_group G top /\ u subgroup_of G /\ open_in top u /\
        compact_in top u /\
        f IN hecke_functions G u complex_ring
        ==> (!x. x IN topspace top
                 ==> ?t. open_in top t /\ x IN t /\
                         !y. y IN t ==> f y = f x) /\
            (?c. compact_in top c /\
                 !x. x IN topspace top /\ ~(x IN c) ==> f x = Cx(&0))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[hecke_functions; IN_ELIM_THM; COMPLEX_RING_CLAUSES] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [topological_group]) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    EXISTS_TAC `left_coset G (x:A) u` THEN
    ASM_SIMP_TAC[OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES; IN_LEFT_COSET_SELF] THEN
    REWRITE_TAC[LEFT_COSET_AS_IMAGE; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    EXISTS_TAC
     `UNIONS {left_coset G (x:A) u | x |
              x IN group_carrier G /\ ~((f:A->complex) x = Cx(&0))}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC COMPACT_IN_UNIONS THEN
      ASM_REWRITE_TAC[FORALL_IN_GSPEC] THEN
      X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN
      MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC HOMEOMORPHIC_IMP_CONTINUOUS_MAP THEN
      MP_TAC(ISPECL [`G:A group`; `top:A topology`; `x:A`]
        TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `x:A` THEN ASM_REWRITE_TAC[IN_UNIONS; IN_ELIM_THM] THEN
      ASM_SMT_TAC[IN_LEFT_COSET_SELF]]]);;

(* ------------------------------------------------------------------------- *)
(* A4. In a topological group with an open subgroup u, only finitely many    *)
(* left cosets x u meet a compact set: so a function that vanishes off a     *)
(* compact set is supported on finitely many left cosets (the converse of    *)
(* A3 for invariant functions).                                              *)
(* ------------------------------------------------------------------------- *)

let FINITE_LEFT_COSETS_COMPACT_SUPPORT = prove
 (`!(G:A group) (top:A topology) (u:A->bool) (c:A->bool) (P:A->bool).
        topological_group G top /\ u subgroup_of G /\ open_in top u /\
        compact_in top c /\
        (!x. x IN group_carrier G /\ P x ==> x IN c)
        ==> FINITE {left_coset G x u | x | x IN group_carrier G /\ P x}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [topological_group]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [compact_in]) THEN
  SUBGOAL_THEN `!x:A. x IN c ==> x IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `{left_coset G (x:A) u | x | x IN c}`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_IN_GSPEC] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES];
      REWRITE_TAC[SUBSET; IN_UNIONS; IN_ELIM_THM] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      EXISTS_TAC `left_coset G (x:A) u` THEN CONJ_TAC THENL
       [EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC IN_LEFT_COSET_SELF THEN ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `vs:(A->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "sub") (LABEL_TAC "cov")))) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `vs:(A->bool)->bool` THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN c` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "cov" (MP_TAC o SPEC `x:A` o REWRITE_RULE[SUBSET; IN_UNIONS])
      THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A->bool` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "sub" (MP_TAC o SPEC `w:A->bool` o
    REWRITE_RULE[SUBSET; IN_ELIM_THM]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))
      THEN
  SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `left_coset G (x:A) u = left_coset G y u`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[LEFT_COSET_EQ] THEN
  UNDISCH_TAC `(x:A) IN left_coset G y u` THEN
  ASM_SIMP_TAC[IN_LEFT_COSET]);;

(* ------------------------------------------------------------------------- *)
(* A2. The convolution of the Hecke algebra of a pair (G,u) (a sum over the  *)
(* left cosets of u) is the convolution integral for a left invariant        *)
(* measure that gives u the measure 1. First: an element of a left coset     *)
(* generates it; the integral of a function that is constant on finitely     *)
(* many disjoint sets of finite measure and 0 elsewhere.                     *)
(* ------------------------------------------------------------------------- *)

let LEFT_COSET_EQ_OF_MEMBER = prove
 (`!(G:A group) (u:A->bool) z y.
        u subgroup_of G /\ z IN group_carrier G /\ y IN left_coset G z u
        ==> y IN group_carrier G /\ left_coset G y u = left_coset G z u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `z:A`] LEFT_COSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  ASM_SIMP_TAC[LEFT_COSET_EQ] THEN
  UNDISCH_TAC `(y:A) IN left_coset G z u` THEN
  ASM_SIMP_TAC[IN_LEFT_COSET]);;

let MEASURE_INTEGRAL_FINITE_DISJOINT_FAMILY = prove
 (`!(m:A measure_space) (cs:(A->bool)->bool) (v:(A->bool)->real^N)
    (h:A->real^N).
        FINITE cs /\ (!c. c IN cs ==> c IN measure_finite m) /\
        (!c d y. y IN measure_carrier m /\ c IN cs /\ d IN cs /\
                 y IN c /\ y IN d ==> c = d) /\
        (!c y. y IN measure_carrier m /\ c IN cs /\ y IN c ==> h y = v c) /\
        (!y. y IN measure_carrier m /\ (!c. c IN cs ==> ~(y IN c))
             ==> h y = vec 0)
        ==> measure_integrable m h /\
            measure_integral m h = vsum cs (\c. measure_value m c % v c)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fin")
   (CONJUNCTS_THEN2 (LABEL_TAC "dis") (CONJUNCTS_THEN2 (LABEL_TAC "val")
     (LABEL_TAC "zero"))))) THEN
  MP_TAC(ISPECL
   [`m:A measure_space`; `h:A->real^N`;
    `\y:A. vsum cs (\c:A->bool. if y IN c then (v:(A->bool)->real^N) c
                                else vec 0)`]
   MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `y:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    ASM_CASES_TAC `?c:A->bool. c IN cs /\ y IN c` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `c0:A->bool` STRIP_ASSUME_TAC) THEN
      TRANS_TAC EQ_TRANS
       `vsum cs (\c:A->bool. if c = c0 then (v:(A->bool)->real^N) c0
                             else vec 0)` THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[VSUM_DELTA] THEN
        USE_THEN "val" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `c:A->bool` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN
        ASM_CASES_TAC `c:A->bool = c0` THEN ASM_REWRITE_TAC[] THEN
        COND_CASES_TAC THEN REWRITE_TAC[] THEN
        REMOVE_THEN "dis" (MP_TAC o SPECL [`c:A->bool`; `c0:A->bool`; `y:A`])
            THEN
        ASM_REWRITE_TAC[]];
      TRANS_TAC EQ_TRANS `vec 0:real^N` THEN CONJ_TAC THENL
       [USE_THEN "zero" MATCH_MP_TAC THEN ASM_MESON_TAC[];
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_EQ_0 THEN
        X_GEN_TAC `c:A->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_MESON_TAC[]]];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\(c:A->bool) (y:A). if y IN c then (v:(A->bool)->real^N) c else vec 0`;
    `cs:(A->bool)->bool`] MEASURE_INTEGRAL_VSUM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `c:A->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "fin" (MP_TAC o SPEC `c:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[MATCH_MP MEASURE_INTEGRAL_INDICATOR_CONST th]);
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `c:A->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    REMOVE_THEN "fin" (MP_TAC o SPEC `c:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[MATCH_MP MEASURE_INTEGRAL_INDICATOR_CONST th])]);;

let HECKE_CONVOLUTION_EQ_MEASURE_INTEGRAL = prove
 (`!(G:A group) (m:A measure_space) (u:A->bool) (f1:A->complex)
    (f2:A->complex) (x:A).
        left_invariant_measure G m /\ u subgroup_of G /\
        u IN measure_finite m /\ measure_value m u = &1 /\
        f1 IN hecke_functions G u complex_ring /\
        f2 IN hecke_functions G u complex_ring /\
        x IN group_carrier G
        ==> measure_integrable m
              (\y. f1 y * f2(group_mul G (group_inv G y) x)) /\
            measure_integral m
              (\y. f1 y * f2(group_mul G (group_inv G y) x)) =
            hecke_convolution G u complex_ring f1 f2 x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `(f1:A->complex) IN hecke_functions G u complex_ring`) THEN
  MP_TAC(ASSUME `(f2:A->complex) IN hecke_functions G u complex_ring`) THEN
  REWRITE_TAC[hecke_functions; IN_ELIM_THM; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "inv2") (K ALL_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "z1")
   (CONJUNCTS_THEN2 (LABEL_TAC "inv1") (LABEL_TAC "fin1"))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [left_invariant_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  SUBGOAL_THEN
   `!z:A. z IN group_carrier G
          ==> ?b. b IN u /\ (@y. y IN left_coset G z u) = group_mul G z b`
  (LABEL_TAC "rep") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN
    SUBGOAL_THEN
     `(@y. y IN IMAGE (group_mul G z) u) IN IMAGE (group_mul G (z:A)) u`
    MP_TAC THENL
     [CONV_TAC SELECT_CONV THEN REWRITE_TAC[IN_IMAGE] THEN
      MAP_EVERY EXISTS_TAC [`z:A`; `group_id G:A`] THEN
      ASM_SIMP_TAC[GROUP_MUL_RID];
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:A. z IN group_carrier G
          ==> f1(@y. y IN left_coset G z u) *
              f2(group_mul G (group_inv G (@y. y IN left_coset G z u)) x) =
              (f1:A->complex) z *
              (f2:A->complex)(group_mul G (group_inv G z) x)`
  (LABEL_TAC "valrep") THENL
   [X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    REMOVE_THEN "rep" (MP_TAC o SPEC `z:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    SUBGOAL_THEN `(b:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    BINOP_TAC THENL
     [REMOVE_THEN "inv1" (MP_TAC o SPECL [`b:A`; `z:A`]) THEN ASM_SIMP_TAC[];
      SUBGOAL_THEN
       `group_mul G (group_inv G (group_mul G z b)) (x:A) =
        group_mul G (group_inv G b) (group_mul G (group_inv G z) x)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_RULE
         `group_mul G (group_inv G (group_mul G z b)) (x:A) =
          group_mul G (group_inv G b) (group_mul G (group_inv G z) x)`];
        REMOVE_THEN "inv2" (MP_TAC o SPECL
         [`group_inv G b:A`; `group_mul G (group_inv G z) x:A`]) THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:A. z IN group_carrier G
          ==> left_coset G z u IN measure_finite m /\
              measure_value m (left_coset G z u) = &1`
  (LABEL_TAC "cm") THENL
   [X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `z:A`; `u:A->bool`]
      LEFT_INVARIANT_MEASURE_TRANSLATE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `{left_coset G (z:A) u | z |
      z IN group_carrier G /\ ~((f1:A->complex) z = Cx(&0))}`;
    `\c:A->bool. (f1:A->complex)(@y. y IN c) *
                 (f2:A->complex)(group_mul G (group_inv G (@y. y IN c)) x)`;
    `\y:A. (f1:A->complex) y *
           (f2:A->complex)(group_mul G (group_inv G y) x)`]
   MEASURE_INTEGRAL_FINITE_DISJOINT_FAMILY) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [USE_THEN "fin1" ACCEPT_TAC;
      REWRITE_TAC[FORALL_IN_GSPEC] THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`c:A->bool`; `d:A->bool`; `y:A`] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `z1:A` STRIP_ASSUME_TAC)
       (CONJUNCTS_THEN2 (X_CHOOSE_THEN `z2:A` STRIP_ASSUME_TAC)
         STRIP_ASSUME_TAC))) THEN
      UNDISCH_TAC `(y:A) IN d` THEN UNDISCH_TAC `(y:A) IN c` THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `z1:A`; `y:A`]
        LEFT_COSET_EQ_OF_MEMBER) THEN
      MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `z2:A`; `y:A`]
        LEFT_COSET_EQ_OF_MEMBER) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      MAP_EVERY X_GEN_TAC [`c:A->bool`; `y:A`] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
      UNDISCH_TAC `(y:A) IN c` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `z:A`; `y:A`]
        LEFT_COSET_EQ_OF_MEMBER) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
      CONV_TAC SYM_CONV THEN USE_THEN "valrep" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `y:A` THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "none")) THEN
      SUBGOAL_THEN `(f1:A->complex) y = Cx(&0)`
       (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LZERO; COMPLEX_VEC_0]) THEN
      MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      REMOVE_THEN "none" (MP_TAC o SPEC `y:A`) THEN
      ASM_SIMP_TAC[IN_LEFT_COSET_SELF]];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  REWRITE_TAC[hecke_convolution] THEN ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES]
      THEN
  TRANS_TAC EQ_TRANS
   `vsum {left_coset G (z:A) u | z |
          z IN group_carrier G /\ ~((f1:A->complex) z = Cx(&0))}
         (\c:A->bool. (f1:A->complex)(@y. y IN c) *
              (f2:A->complex)(group_mul G (group_inv G (@y. y IN c)) x))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
    X_GEN_TAC `z:A` THEN STRIP_TAC THEN ASM_SIMP_TAC[VECTOR_MUL_LID];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS
   `ring_sum complex_ring
     {left_coset G (z:A) u | z |
      z IN group_carrier G /\ ~((f1:A->complex) z = Cx(&0))}
     (\c:A->bool. (f1:A->complex)(@y. y IN c) *
          (f2:A->complex)(group_mul G (group_inv G (@y. y IN c)) x))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_SUPERSET THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_ELIM_THM] THEN MESON_TAC[];
      REWRITE_TAC[IMP_CONJ; FORALL_IN_GSPEC; COMPLEX_RING_CLAUSES] THEN
      X_GEN_TAC `z:A` THEN DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_TAC THEN USE_THEN "valrep" (fun th -> ASM_SIMP_TAC[th]) THEN
      SUBGOAL_THEN `(f1:A->complex) z = Cx(&0)`
       (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LZERO]) THEN
      ASM_SMT_TAC[]];
    MATCH_MP_TAC COMPLEX_RING_SUM THEN USE_THEN "fin1" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A5. Lists: the fold of an operation that is commutative and associative   *)
(* on a set s closed under it does not depend on the enumeration of a        *)
(* finite set without repetitions; a fold as a fold over BUTLAST; lists of   *)
(* distinct elements made by list_of_seq.                                    *)
(* ------------------------------------------------------------------------- *)

let ITLIST_COMMUTATIVE_SET_OF_LIST_EQ = prove
 (`!(op:B->B->B) (s:B->bool) (f:A->B) e.
        (!x y. x IN s /\ y IN s ==> op x y IN s) /\
        (!x y. x IN s /\ y IN s ==> op x y = op y x) /\
        (!x y z. x IN s /\ y IN s /\ z IN s
                 ==> op x (op y z) = op (op x y) z) /\
        e IN s
        ==> !l m. PAIRWISE (\a b. ~(a = b)) l /\
                  PAIRWISE (\a b. ~(a = b)) m /\
                  set_of_list l = set_of_list m /\
                  (!a. MEM a l ==> f a IN s)
                  ==> ITLIST (\a b. op (f a) b) l e =
                      ITLIST (\a b. op (f a) b) m e`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "clo") (CONJUNCTS_THEN2
   (LABEL_TAC "comm") (CONJUNCTS_THEN2 (LABEL_TAC "assoc") ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!(l:A list) b. b IN s /\ (!a. MEM a l ==> (f:A->B) a IN s)
          ==> ITLIST (\a b. (op:B->B->B) (f a) b) l b IN s`
  (LABEL_TAC "itclo") THENL
   [LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST; MEM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(l:A list) b c.
        c IN s /\ b IN s /\ (!a. MEM a l ==> (f:A->B) a IN s)
        ==> ITLIST (\a b. (op:B->B->B) (f a) b) l (op c b) =
            op c (ITLIST (\a b. op (f a) b) l b)`
  (LABEL_TAC "move") THENL
   [LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST; MEM] THEN
    POP_ASSUM(LABEL_TAC "ih") THEN
    MAP_EVERY X_GEN_TAC [`b:B`; `c:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(f:A->B) h IN s /\ (!a. MEM a t ==> f a IN s)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ITLIST (\a b. (op:B->B->B) ((f:A->B) a) b) t b IN s`
    ASSUME_TAC THENL
     [USE_THEN "itclo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "ih" (MP_TAC o SPECL [`b:B`; `c:B`]) THEN ASM_REWRITE_TAC[]
        THEN
    DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
     `(op:B->B->B) (op ((f:A->B) h) c) (ITLIST (\a b. op (f a) b) t b)` THEN
    CONJ_TAC THENL
     [USE_THEN "assoc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(op:B->B->B) (op c ((f:A->B) h)) (ITLIST (\a b. op (f a) b) t b)` THEN
    CONJ_TAC THENL
     [AP_THM_TAC THEN AP_TERM_TAC THEN USE_THEN "comm" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      CONV_TAC SYM_CONV THEN USE_THEN "assoc" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  LIST_INDUCT_TAC THENL
   [X_GEN_TAC `m:A list` THEN REWRITE_TAC[set_of_list] THEN STRIP_TAC THEN
    SUBGOAL_THEN `m:A list = []` SUBST1_TAC THENL
     [ASM_SMT_TAC[SET_OF_LIST_EQ_EMPTY]; REWRITE_TAC[]];
    POP_ASSUM(LABEL_TAC "ih")] THEN
  X_GEN_TAC `m:A list` THEN
  REWRITE_TAC[PAIRWISE; set_of_list; MEM; ITLIST; GSYM ALL_MEM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "hnt") ASSUME_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "pm")
     (CONJUNCTS_THEN2 (LABEL_TAC "seteq") (LABEL_TAC "fs")))) THEN
  SUBGOAL_THEN `?m1 m2:A list. m = APPEND m1 (CONS h m2)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM MEM_APPEND_DECOMPOSE; GSYM IN_SET_OF_LIST] THEN
    USE_THEN "seteq" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_INSERT];
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  USE_THEN "pm" (MP_TAC o
    REWRITE_RULE[PAIRWISE_APPEND; PAIRWISE; MEM; GSYM ALL_MEM]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "p1") (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "hn2") (LABEL_TAC "p2"))
   (LABEL_TAC "cross"))) THEN
  USE_THEN "seteq" (LABEL_TAC "mem" o
    REWRITE_RULE[EXTENSION; IN_INSERT; IN_SET_OF_LIST; MEM_APPEND; MEM]) THEN
  REWRITE_TAC[ITLIST_APPEND; ITLIST] THEN
  SUBGOAL_THEN
   `(f:A->B) h IN s /\ (!a. MEM a t ==> f a IN s) /\
    (!a. MEM a m1 ==> f a IN s) /\ (!a. MEM a m2 ==> f a IN s)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["fs"; "mem"] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ITLIST (\a b. (op:B->B->B) ((f:A->B) a) b) m2 e IN s`
  ASSUME_TAC THENL
   [USE_THEN "itclo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "move" (MP_TAC o SPECL
   [`m1:A list`; `ITLIST (\a b. (op:B->B->B) ((f:A->B) a) b) m2 e`;
    `(f:A->B) h`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM ITLIST_APPEND] THEN
  USE_THEN "ih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[PAIRWISE_APPEND] THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "cross" MP_TAC THEN MESON_TAC[];
    REWRITE_TAC[EXTENSION; IN_SET_OF_LIST; MEM_APPEND] THEN
    MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["mem"; "hnt"; "hn2"; "cross"] THEN
    MESON_TAC[]]);;

let ITLIST_BUTLAST_LAST = prove
 (`!(f:A->B->B) l b.
        ~(l = []) ==> ITLIST f l b = ITLIST f (BUTLAST l) (f (LAST l) b)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV)
    [GSYM(MATCH_MP APPEND_BUTLAST_LAST th)]) THEN
  REWRITE_TAC[ITLIST_APPEND; ITLIST]);;

let MEM_BUTLAST_LAST = prove
 (`!(l:A list) x.
        ~(l = []) ==> (MEM x l <=> MEM x (BUTLAST l) \/ x = LAST l)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
    [GSYM(MATCH_MP APPEND_BUTLAST_LAST th)]) THEN
  REWRITE_TAC[MEM_APPEND; MEM]);;

let PAIRWISE_DISTINCT_LIST_OF_SEQ = prove
 (`!(f:num->A) n.
        PAIRWISE (\a b. ~(a = b)) (list_of_seq f n) <=>
        !i j. i < j /\ j < n ==> ~(f i = f j)`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[list_of_seq; PAIRWISE; PAIRWISE_APPEND; ALL; LT; MEM;
                  GSYM IN_SET_OF_LIST; SET_OF_LIST_LIST_OF_SEQ; set_of_list;
                  IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A6. A function on a topological group that is right invariant under an    *)
(* open subgroup is locally constant.                                        *)
(* ------------------------------------------------------------------------- *)

let LOCALLY_CONSTANT_RIGHT_INVARIANT_OPEN_SUBGROUP = prove
 (`!(G:A group) (top:A topology) (u:A->bool) (f:A->B).
        topological_group G top /\ u subgroup_of G /\ open_in top u /\
        (!x w. x IN group_carrier G /\ w IN u ==> f(group_mul G x w) = f x)
        ==> !x. x IN group_carrier G
                ==> ?t. open_in top t /\ x IN t /\ !y. y IN t ==> f y = f x`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `left_coset G (x:A) u` THEN
  ASM_SIMP_TAC[OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES; IN_LEFT_COSET_SELF] THEN
  REWRITE_TAC[LEFT_COSET_AS_IMAGE; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* PART B. The group GL2 of the completion K_v of a number field k at a      *)
(* nonzero prime v: the facts of the tree in one statement, and local test   *)
(* functions.                                                                *)
(* ========================================================================= *)

let S2B_LOCAL_SETUP = prove
 (`!(k:A ring) (v:A->bool).
        number_field k /\ prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0 k})
        ==> DVR(adic_completion_ring (ring_of_integers k) v) /\
            field_of_fractions
             (adic_completion_ring (ring_of_integers k) v,
              fraction_ring(adic_completion_ring (ring_of_integers k) v))
             (ring_fractionate (adic_completion_ring (ring_of_integers k) v)
               {a | ring_regular
                     (adic_completion_ring (ring_of_integers k) v) a}) /\
            haar_measure
             (general_linear_group
               (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
             (general_linear_topology
               (fraction_ring(adic_completion_ring (ring_of_integers k) v))
               (adic_completion_field_topology (ring_of_integers k) v))
             (local_haar k v) /\
            local_integral_set k v IN measure_finite (local_haar k v) /\
            measure_value (local_haar k v) (local_integral_set k v) = &1 /\
            topological_group
             (general_linear_group
               (fraction_ring(adic_completion_ring (ring_of_integers k) v))
              :(((num->A->bool)#(num->A->bool)->bool)^2^2)group)
             (general_linear_topology
               (fraction_ring(adic_completion_ring (ring_of_integers k) v))
               (adic_completion_field_topology (ring_of_integers k) v)) /\
            local_integral_set k v subgroup_of
            general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers k) v)) /\
            compact_in
             (general_linear_topology
               (fraction_ring(adic_completion_ring (ring_of_integers k) v))
               (adic_completion_field_topology (ring_of_integers k) v))
             (local_integral_set k v) /\
            open_in
             (general_linear_topology
               (fraction_ring(adic_completion_ring (ring_of_integers k) v))
               (adic_completion_field_topology (ring_of_integers k) v))
             (local_integral_set k v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `dedekind_domain(ring_of_integers(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `~(v = {ring_0(ring_of_integers(k:A ring))})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `v:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] LOCAL_HAAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] COMPACT_OPEN_LOCAL_INTEGRAL_SET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN] THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN SIMP_TAC[];
    REWRITE_TAC[LOCAL_INTEGRAL_SET_EQ_IMAGE] THEN
    MATCH_MP_TAC RING_MATRIX_MAP_GL_SUBGROUP THEN
    REWRITE_TAC[RING_HOMOMORPHISM_FRACTION_RING]]);;

let S2B_IS_LOCAL_TEST_FN = prove
 (`!(k:A ring) (v:A->bool) fv.
        is_local_test_fn k v fv <=>
        (!x. x IN group_carrier
                    (general_linear_group
                      (fraction_ring
                        (adic_completion_ring (ring_of_integers k) v)))
             ==> ?t. open_in
                      (general_linear_topology
                        (fraction_ring
                          (adic_completion_ring (ring_of_integers k) v))
                        (adic_completion_field_topology (ring_of_integers k)
                            v))
                      t /\
                     x IN t /\ !y. y IN t ==> fv y = fv x) /\
        (?c. compact_in
              (general_linear_topology
                (fraction_ring(adic_completion_ring (ring_of_integers k) v))
                (adic_completion_field_topology (ring_of_integers k) v)) c /\
             !x. x IN group_carrier
                       (general_linear_group
                         (fraction_ring
                           (adic_completion_ring (ring_of_integers k) v))) /\
                 ~(x IN c)
                 ==> fv x = Cx(&0))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_local_test_fn; LET_DEF; LET_END_DEF;
              TOPSPACE_GENERAL_LINEAR_TOPOLOGY]);;

(* Abbreviations for the long types and terms of this file: the element      *)
(* types of the completions of k and of l (removed at the end of the file),  *)
(* and, for instantiation lists only, GL2 of K_v with its topology (the      *)
(* names k, v) and GL2 of L_q (the names l, q).                              *)

new_type_abbrev("s2b_ka",`:(num->A->bool)#(num->A->bool)->bool`);;
new_type_abbrev("s2b_lb",`:(num->B->bool)#(num->B->bool)->bool`);;

let s2b_gkv =
 `general_linear_group
    (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
                                        (v:A->bool))):(s2b_ka^2^2)group`;;

let s2b_topkv =
 `general_linear_topology
    (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
                                        (v:A->bool)))
    (adic_completion_field_topology (ring_of_integers k) v)
  :(s2b_ka^2^2)topology`;;

let s2b_glq =
 `general_linear_group
    (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
                                        (q:B->bool))):(s2b_lb^2^2)group`;;

let s2b_toplq =
 `general_linear_topology
    (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
                                        (q:B->bool)))
    (adic_completion_field_topology (ring_of_integers l) q)
  :(s2b_lb^2^2)topology`;;

let S2B_GL_GROUP_MUL = prove
 (`!r:A ring. group_mul(general_linear_group r:(A^N^N)group) =
              ring_matrix_mul r`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP]);;

(* A function on GL2(K_v) that is right invariant under an open subgroup     *)
(* and vanishes off a compact set is a local test function.                  *)

let S2B_LOCAL_RIGHT_INVARIANT_TEST_FN = prove
 (`!(k:A ring) (v:A->bool) uv c fv.
        number_field k /\ prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0 k}) /\
        uv subgroup_of
        general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers k) v)) /\
        open_in
         (general_linear_topology
           (fraction_ring(adic_completion_ring (ring_of_integers k) v))
           (adic_completion_field_topology (ring_of_integers k) v)) uv /\
        (!x w. x IN group_carrier
                     (general_linear_group
                       (fraction_ring
                         (adic_completion_ring (ring_of_integers k) v))) /\
               w IN uv
               ==> fv(group_mul
                       (general_linear_group
                         (fraction_ring
                           (adic_completion_ring (ring_of_integers k) v)))
                       x w) = fv x) /\
        compact_in
         (general_linear_topology
           (fraction_ring(adic_completion_ring (ring_of_integers k) v))
           (adic_completion_field_topology (ring_of_integers k) v)) c /\
        (!x. x IN group_carrier
                   (general_linear_group
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) v))) /\
             ~(x IN c)
             ==> fv x = Cx(&0))
        ==> is_local_test_fn k v fv`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `v:A->bool`] S2B_LOCAL_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[S2B_IS_LOCAL_TEST_FN] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LOCALLY_CONSTANT_RIGHT_INVARIANT_OPEN_SUBGROUP THEN
    EXISTS_TAC `uv:s2b_ka^2^2->bool` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `c:s2b_ka^2^2->bool` THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* PART C. LS_LOCAL_CONVOLUTION_UNIT: the indicator of an open subgroup uv   *)
(* of the integral group is a test function, and f * 1_uv = vol(uv) f for    *)
(* every f that is right invariant under uv (A1).                            *)
(* ========================================================================= *)

let S2B_INDICATOR_TEST_FN = prove
 (`!(k:A ring) (v:A->bool) uv.
        number_field k /\ prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0 k}) /\
        uv subgroup_of
        general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers k) v)) /\
        uv SUBSET local_integral_set k v /\
        open_in
         (general_linear_topology
           (fraction_ring(adic_completion_ring (ring_of_integers k) v))
           (adic_completion_field_topology (ring_of_integers k) v)) uv
        ==> is_local_test_fn k v (\x. if x IN uv then Cx(&1) else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `v:A->bool`] S2B_LOCAL_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC S2B_LOCAL_RIGHT_INVARIANT_TEST_FN THEN
  MAP_EVERY EXISTS_TAC
   [`uv:s2b_ka^2^2->bool`; `local_integral_set (k:A ring) v`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:s2b_ka^2^2`; `w:s2b_ka^2^2`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [s2b_gkv; `uv:s2b_ka^2^2->bool`; `x:s2b_ka^2^2`;
                   `w:s2b_ka^2^2`] IN_SUBGROUP_MUL_CANCEL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN REFL_TAC];
    X_GEN_TAC `x:s2b_ka^2^2` THEN STRIP_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[] THEN ASM_SMT_TAC[SUBSET]]);;

let S2B_LOCAL_CONVOLUTION_INDICATOR = prove
 (`!(k:A ring) (v:A->bool) uv f.
        number_field k /\ prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0 k}) /\
        uv subgroup_of
        general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers k) v)) /\
        uv SUBSET local_integral_set k v /\
        open_in
         (general_linear_topology
           (fraction_ring(adic_completion_ring (ring_of_integers k) v))
           (adic_completion_field_topology (ring_of_integers k) v)) uv /\
        (!x y. x IN group_carrier
                     (general_linear_group
                       (fraction_ring
                         (adic_completion_ring (ring_of_integers k) v))) /\
               y IN uv
               ==> f(ring_matrix_mul
                      (fraction_ring
                        (adic_completion_ring (ring_of_integers k) v)) x y) =
                   f x)
        ==> !x. x IN group_carrier
                      (general_linear_group
                        (fraction_ring
                          (adic_completion_ring (ring_of_integers k) v)))
                ==> cbd_local_convolution k v f
                      (\x. if x IN uv then Cx(&1) else Cx(&0)) x =
                    Cx(measure_value (local_haar k v) uv) * f x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `x:s2b_ka^2^2` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `v:A->bool`] S2B_LOCAL_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  SUBGOAL_THEN `uv IN measure_finite (local_haar (k:A ring) v)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
    EXISTS_TAC `local_integral_set (k:A ring) v` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HAAR_MEASURE_OPEN_IN_MEASURE_SETS THEN
    MAP_EVERY EXISTS_TAC [s2b_gkv; s2b_topkv] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[cbd_local_convolution] THEN
  MP_TAC(ISPECL
   [s2b_gkv; `local_haar (k:A ring) v`; `uv:s2b_ka^2^2->bool`;
    `f:s2b_ka^2^2->complex`; `x:s2b_ka^2^2`]
   MEASURE_INTEGRAL_RIGHT_INVARIANT_LEFT_COSET) THEN
  REWRITE_TAC[S2B_GL_GROUP_MUL] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]);;

(* ========================================================================= *)
(* PART E. LS_SPHERICAL_CONVOLUTION: on the spherical Hecke algebra of       *)
(* GL2(K_v) the convolution of the Hecke algebra is the convolution integral *)
(* for local_haar (A2: the integral group has measure 1), it is commutative  *)
(* (GL2_LOCAL_HECKE_MUL_COMM of FLT/localgl2.ml) and closed.                 *)
(* ========================================================================= *)

let LS_SPHERICAL_CONVOLUTION = prove
 (`!(k:A ring) (v:A->bool) f1 f2.
   number_field k /\ prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
   f1 IN cbd_local_spherical k v /\ f2 IN cbd_local_spherical k v
   ==> hecke_convolution
       (general_linear_group(fraction_ring(adic_completion_ring
       (ring_of_integers k)
       v)):(((num->A->bool)#(num->A->bool)->bool)^2^2)group)
       (local_integral_set k v) complex_ring f1 f2 =
       cbd_local_convolution k v f1 f2 /\
       hecke_convolution
           (general_linear_group(fraction_ring(adic_completion_ring
           (ring_of_integers k)
           v)):(((num->A->bool)#(num->A->bool)->bool)^2^2)group)
           (local_integral_set k v) complex_ring f1 f2 =
       hecke_convolution
           (general_linear_group(fraction_ring(adic_completion_ring
           (ring_of_integers k)
           v)):(((num->A->bool)#(num->A->bool)->bool)^2^2)group)
           (local_integral_set k v) complex_ring f2 f1 /\
       hecke_convolution
           (general_linear_group(fraction_ring(adic_completion_ring
           (ring_of_integers k)
           v)):(((num->A->bool)#(num->A->bool)->bool)^2^2)group)
           (local_integral_set k v) complex_ring f1 f2 IN
       cbd_local_spherical k v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_local_spherical] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `v:A->bool`] S2B_LOCAL_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:s2b_ka^2^2` THEN
    ASM_CASES_TAC
     `(x:s2b_ka^2^2) IN
      group_carrier
       (general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
                                             v)))`
    THENL
     [ASM_REWRITE_TAC[cbd_local_convolution] THEN CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL
       [s2b_gkv; `local_haar (k:A ring) v`; `local_integral_set (k:A ring) v`;
        `f1:s2b_ka^2^2->complex`; `f2:s2b_ka^2^2->complex`; `x:s2b_ka^2^2`]
       HECKE_CONVOLUTION_EQ_MEASURE_INTEGRAL) THEN
      REWRITE_TAC[S2B_GL_GROUP_MUL] THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ASM_REWRITE_TAC[hecke_convolution; cbd_local_convolution;
                      COMPLEX_RING_CLAUSES]];
    REWRITE_TAC[LOCAL_INTEGRAL_SET_EQ_IMAGE] THEN
    MATCH_MP_TAC GL2_LOCAL_HECKE_MUL_COMM THEN
    ASM_REWRITE_TAC[GSYM LOCAL_INTEGRAL_SET_EQ_IMAGE];
    MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* PART D. The Iwahori group and the regular Iwahori functions               *)
(* (LS_REGULAR_IWAHORI_SPLIT).                                               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Two rings embedded in a third with the same image are isomorphic,         *)
(* compatibly with the embeddings.                                           *)
(* ------------------------------------------------------------------------- *)

let RING_ISOMORPHISM_OF_EQUAL_IMAGES = prove
 (`!(r1:A ring) (r2:B ring) (k:C ring) (g1:A->C) (g2:B->C).
        ring_monomorphism (r1,k) g1 /\ ring_monomorphism (r2,k) g2 /\
        IMAGE g1 (ring_carrier r1) = IMAGE g2 (ring_carrier r2)
        ==> ?psi. ring_isomorphism (r1,r2) psi /\
                  !a. a IN ring_carrier r1 ==> g2(psi a) = g1 a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "h1") (LABEL_TAC "i1"))
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "h2") (LABEL_TAC "i2"))
     (LABEL_TAC "img"))) THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier r1
          ==> ?b:B. b IN ring_carrier r2 /\ (g2:B->C) b = (g1:A->C) a`
  (LABEL_TAC "ex") THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    USE_THEN "img" (MP_TAC o SPEC `(g1:A->C) a` o
      GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[IN_IMAGE] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `psi = \a:A. @b:B. b IN ring_carrier r2 /\ (g2:B->C) b = (g1:A->C) a` THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier r1
          ==> (psi:A->B) a IN ring_carrier r2 /\
              (g2:B->C)(psi a) = (g1:A->C) a`
  (LABEL_TAC "p0") THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN EXPAND_TAC "psi" THEN
    REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN
    USE_THEN "ex" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `psi:A->B` THEN CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  REWRITE_TAC[RING_ISOMORPHISM; RING_HOMOMORPHISM] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    USE_THEN "i2" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_1] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_1];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    USE_THEN "i2" MATCH_MP_TAC THEN
    USE_THEN "h1" (fun h1 -> USE_THEN "h2" (fun h2 ->
      ASM_SIMP_TAC[RING_ADD; MATCH_MP RING_HOMOMORPHISM_ADD h1;
                   MATCH_MP RING_HOMOMORPHISM_ADD h2]));
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    USE_THEN "i2" MATCH_MP_TAC THEN
    USE_THEN "h1" (fun h1 -> USE_THEN "h2" (fun h2 ->
      ASM_SIMP_TAC[RING_MUL; MATCH_MP RING_HOMOMORPHISM_MUL h1;
                   MATCH_MP RING_HOMOMORPHISM_MUL h2]));
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `b:B` THEN DISCH_TAC THEN
      USE_THEN "img" (MP_TAC o SPEC `(g2:B->C) b` o
        GEN_REWRITE_RULE I [EXTENSION]) THEN
      REWRITE_TAC[IN_IMAGE] THEN
      MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> ((p <=> q) ==> r)`) THEN
      CONJ_TAC THENL
       [EXISTS_TAC `b:B` THEN ASM_REWRITE_TAC[];
        DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "i2" MATCH_MP_TAC THEN ASM_SIMP_TAC[]]];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    USE_THEN "i1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "p0" (fun th ->
      MP_TAC(SPEC `x:A` th) THEN MP_TAC(SPEC `y:A` th)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* If an entrywise map e carries the image of GL2(r1) onto the image of      *)
(* GL2(r2), it carries the image of r1 onto the image of r2 (read off the    *)
(* upper right entries of the unipotent matrices).                           *)
(* ------------------------------------------------------------------------- *)

let S2B_GL2_IMAGE_INTEGERS = prove
 (`!(r1:A ring) (h1:A->B) (r2:C ring) (h2:C->D) (e:B->D).
        IMAGE (ring_matrix_map e)
              (IMAGE (ring_matrix_map h1)
                     (group_carrier(general_linear_group r1:(A^2^2)group))) =
        IMAGE (ring_matrix_map h2)
              (group_carrier(general_linear_group r2:(C^2^2)group))
        ==> IMAGE (e o h1) (ring_carrier r1) = IMAGE h2 (ring_carrier r2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(LABEL_TAC "pt" o REWRITE_RULE[EXTENSION; IN_IMAGE; o_THM] o
    REWRITE_RULE[GSYM IMAGE_o]) THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; o_THM] THEN X_GEN_TAC `d:D` THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `a:A`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    USE_THEN "pt" (MP_TAC o SPEC
     `ring_matrix_map (e:B->D)
        (ring_matrix_map (h1:A->B)
          (ring_mat2 (ring_1 r1) a (ring_0 r1) (ring_1 r1)))`) THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> ((p <=> q) ==> r)`) THEN
    CONJ_TAC THENL
     [EXISTS_TAC `ring_mat2 (ring_1 r1) (a:A) (ring_0 r1) (ring_1 r1)` THEN
      ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1];
      DISCH_THEN(X_CHOOSE_THEN `z:C^2^2`
       (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
      DISCH_THEN(MP_TAC o AP_TERM `\m:D^2^2. m$1$2`) THEN
      REWRITE_TAC[RING_MATRIX_MAP_MAT2; RING_MAT2_COMPONENT] THEN
      SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
      DISCH_TAC THEN EXISTS_TAC `(z:C^2^2)$1$2` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r2:C ring`; `z:C^2^2`]
        GENERAL_LINEAR_GROUP_IMP_RING_MATRIX) THEN
      ASM_REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
      DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC];
    DISCH_THEN(X_CHOOSE_THEN `b:C`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    USE_THEN "pt" (MP_TAC o SPEC
     `ring_matrix_map (h2:C->D)
        (ring_mat2 (ring_1 r2) b (ring_0 r2) (ring_1 r2))`) THEN
    MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> ((p <=> q) ==> r)`) THEN
    CONJ_TAC THENL
     [EXISTS_TAC `ring_mat2 (ring_1 r2) (b:C) (ring_0 r2) (ring_1 r2)` THEN
      ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1];
      DISCH_THEN(X_CHOOSE_THEN `y:A^2^2`
       (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
      DISCH_THEN(MP_TAC o AP_TERM `\m:D^2^2. m$1$2`) THEN
      REWRITE_TAC[RING_MATRIX_MAP_MAT2; RING_MAT2_COMPONENT] THEN
      SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
      DISCH_TAC THEN EXISTS_TAC `(y:A^2^2)$1$2` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r1:A ring`; `y:A^2^2`]
        GENERAL_LINEAR_GROUP_IMP_RING_MATRIX) THEN
      ASM_REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
      DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The Iwahori group of a DVR r whose field of fractions carries a ring      *)
(* topology in which the image of r is open: it is open in GL2 when the      *)
(* image of GL2(r) is (the integral matrices whose lower left entry lies in  *)
(* the image of the maximal ideal, an open set).                             *)
(* ------------------------------------------------------------------------- *)

let S2B_IWAHORI_OPEN = prove
 (`!(r:A ring) (top:(A#A->bool)topology) p.
        DVR r /\ ring_irreducible r p /\
        topological_ring (fraction_ring r) top /\
        open_in top (IMAGE (ring_fractionate r {a | ring_regular r a})
                           (ring_carrier r)) /\
        open_in (general_linear_topology (fraction_ring r) top)
                (IMAGE (ring_matrix_map
                         (ring_fractionate r {a | ring_regular r a}))
                       (group_carrier(general_linear_group r:(A^2^2)group)))
        ==> open_in (general_linear_topology (fraction_ring r) top)
                    (local_congruence_subgroup_0 r
                      (ring_fractionate r {a | ring_regular r a}) p 1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "oint") (LABEL_TAC "ok"))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IRREDUCIBLE_IN_CARRIER) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [topological_ring]) THEN
  SUBGOAL_THEN
   `local_congruence_subgroup_0 r
      (ring_fractionate r {a | ring_regular r a}) (p:A) 1 =
    IMAGE (ring_matrix_map (ring_fractionate r {a | ring_regular r a}))
          (group_carrier(general_linear_group r:(A^2^2)group)) INTER
    {m:(A#A->bool)^2^2 |
       m IN topspace(general_linear_topology (fraction_ring r) top) /\
       (\y:(A#A->bool)^2^2. y$2$1) m IN
       IMAGE (ring_fractionate r {a | ring_regular r a})
             (ideal_generated r {p})}`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[local_congruence_subgroup_0; RING_POW_1] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_INTER; IN_IMAGE; IN_ELIM_THM;
                TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    X_GEN_TAC `m:(A#A->bool)^2^2` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `y:A^2^2` STRIP_ASSUME_TAC) THEN
      REPEAT CONJ_TAC THENL
       [EXISTS_TAC `y:A^2^2` THEN ASM_REWRITE_TAC[];
        USE_THEN "ok" (MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
        REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET;
                    FORALL_IN_IMAGE] THEN
        ASM_SIMP_TAC[];
        EXISTS_TAC `(y:A^2^2)$2$1` THEN ASM_REWRITE_TAC[] THEN
        SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH]];
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `y:A^2^2` STRIP_ASSUME_TAC)
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC))) THEN
      EXISTS_TAC `y:A^2^2` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(y:A^2^2)$2$1 = z` (fun th -> ASM_REWRITE_TAC[th]) THEN
      MP_TAC(ISPEC `r:A ring` RING_MONOMORPHISM_FRACTIONATE) THEN
      REWRITE_TAC[ring_monomorphism] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `y:A^2^2`]
          GENERAL_LINEAR_GROUP_IMP_RING_MATRIX) THEN
        ASM_REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
        DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC;
        ASM_SMT_TAC[IDEAL_GENERATED_SUBSET; SUBSET];
        UNDISCH_TAC
         `(m:(A#A->bool)^2^2)$2$1 =
          ring_fractionate r {a | ring_regular r a} (z:A)` THEN
        ASM_REWRITE_TAC[] THEN
        SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH]]];
    ALL_TAC] THEN
  MATCH_MP_TAC OPEN_IN_INTER THEN CONJ_TAC THENL
   [USE_THEN "ok" ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
  EXISTS_TAC `top:(A#A->bool)topology` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`fraction_ring (r:A ring)`; `top:(A#A->bool)topology`; `2`; `1`]
     (INST_TYPE [`:2`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY)) THEN
    ASM_REWRITE_TAC[DIMINDEX_2; ARITH] THEN SIMP_TAC[];
    MATCH_MP_TAC OPEN_IN_FRACTION_IDEAL_IMAGE THEN EXISTS_TAC `p:A` THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[DVR_IMP_DEDEKIND; DEDEKIND_IMP_INTEGRAL_DOMAIN];
      ASM_SIMP_TAC[IDEAL_GENERATED_SING; IN_ELIM_THM; RING_DIVIDES_REFL];
      ASM_SMT_TAC[ring_irreducible]]]);;

(* ------------------------------------------------------------------------- *)
(* The Iwahori group at a prime of a number field: the chosen element is     *)
(* irreducible; the group is an open subgroup of GL2(K_v) inside the         *)
(* integral group (as CBD_IWAHORI_OPEN_SUBGROUP).                            *)
(* ------------------------------------------------------------------------- *)

let S2B_IWAHORI_OPEN_SUBGROUP = prove
 (`!(k:A ring) (v:A->bool).
        number_field k /\ prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0 k})
        ==> ring_irreducible (adic_completion_ring (ring_of_integers k) v)
             (@wq. ring_irreducible
                    (adic_completion_ring (ring_of_integers k) v) wq) /\
            cbd_iwahori k v subgroup_of
            general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers k) v)) /\
            cbd_iwahori k v SUBSET local_integral_set k v /\
            open_in
             (general_linear_topology
               (fraction_ring(adic_completion_ring (ring_of_integers k) v))
               (adic_completion_field_topology (ring_of_integers k) v))
             (cbd_iwahori k v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `v:A->bool`] S2B_LOCAL_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP DVR_EXISTS_IRREDUCIBLE) THEN
  DISCH_THEN(ASSUME_TAC o SELECT_RULE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[cbd_iwahori] THEN MATCH_MP_TAC LOCAL_CONGRUENCE_SUBGROUP_0 THEN
    REWRITE_TAC[RING_HOMOMORPHISM_FRACTION_RING];
    REWRITE_TAC[cbd_iwahori; LOCAL_INTEGRAL_SET_EQ_IMAGE;
                LOCAL_CONGRUENCE_SUBGROUPS_SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[cbd_iwahori] THEN MATCH_MP_TAC S2B_IWAHORI_OPEN THEN
  ASM_REWRITE_TAC[GSYM LOCAL_INTEGRAL_SET_EQ_IMAGE] THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `v:A->bool`]
    ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]);;

(* The indicator of a double coset uv t uv of an open subgroup uv of the     *)
(* integral group is a local test function: it is right invariant and its    *)
(* support lies in the compact set K t K.                                    *)

let S2B_HECKE_INDICATOR_TEST_FN = prove
 (`!(k:A ring) (v:A->bool) uv t.
        number_field k /\ prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0 k}) /\
        uv subgroup_of
        general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers k) v)) /\
        uv SUBSET local_integral_set k v /\
        open_in
         (general_linear_topology
           (fraction_ring(adic_completion_ring (ring_of_integers k) v))
           (adic_completion_field_topology (ring_of_integers k) v)) uv /\
        t IN group_carrier
              (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
        ==> is_local_test_fn k v
             (hecke_indicator
               (general_linear_group
                 (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
               uv complex_ring t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `v:A->bool`] S2B_LOCAL_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC S2B_LOCAL_RIGHT_INVARIANT_TEST_FN THEN
  MAP_EVERY EXISTS_TAC
   [`uv:s2b_ka^2^2->bool`;
    `group_setmul
      (general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v)))
      (right_coset
        (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
        (local_integral_set k v) (t:s2b_ka^2^2))
      (local_integral_set k v)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:s2b_ka^2^2`; `w:s2b_ka^2^2`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [s2b_gkv; `uv:s2b_ka^2^2->bool`; `complex_ring`; `t:s2b_ka^2^2`;
      `w:s2b_ka^2^2`; `x:s2b_ka^2^2`] HECKE_INDICATOR_INVARIANT) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    MATCH_MP_TAC COMPACT_IN_GROUP_SETMUL THEN ASM_REWRITE_TAC[right_coset] THEN
    MATCH_MP_TAC COMPACT_IN_GROUP_SETMUL THEN
    ASM_REWRITE_TAC[COMPACT_IN_SING; TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    X_GEN_TAC `x:s2b_ka^2^2` THEN STRIP_TAC THEN
    REWRITE_TAC[hecke_indicator; COMPLEX_RING_CLAUSES] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_DOUBLE_COSET]) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [IN_DOUBLE_COSET]) THEN
    ASM_SMT_TAC[SUBSET]]);;

(* The regular Iwahori function at a prime of a number field (the first six  *)
(* clauses of LS_REGULAR_IWAHORI_SPLIT; no extension is involved).           *)

let S2B_REGULAR_IWAHORI = prove
 (`!(k:A ring) (v:A->bool) n.
        number_field k /\ prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0 k})
        ==> is_local_test_fn k v (cbd_regular_iwahori k v n) /\
            cbd_iwahori k v subgroup_of
            general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers k) v)) /\
            cbd_iwahori k v SUBSET local_integral_set k v /\
            open_in
             (general_linear_topology
               (fraction_ring(adic_completion_ring (ring_of_integers k) v))
               (adic_completion_field_topology (ring_of_integers k) v))
             (cbd_iwahori k v) /\
            (!x y. x IN group_carrier
                         (general_linear_group
                           (fraction_ring
                             (adic_completion_ring (ring_of_integers k) v))) /\
                   y IN cbd_iwahori k v
                   ==> cbd_regular_iwahori k v n
                        (ring_matrix_mul
                          (fraction_ring
                            (adic_completion_ring (ring_of_integers k) v))
                          x y) =
                       cbd_regular_iwahori k v n x) /\
            (!x. cbd_regular_iwahori k v 0 x =
                 if x IN cbd_iwahori k v then Cx(&1) else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `v:A->bool`] S2B_LOCAL_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `v:A->bool`] S2B_IWAHORI_OPEN_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun ff -> FIRST_ASSUM(fun ir ->
    MP_TAC(MATCH_MP GL2_IWAHORI_ELEMENTS (CONJ ff ir)))) THEN
  DISCH_THEN(ASSUME_TAC o SPEC `n:num` o CONJUNCT1 o CONJUNCT2) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[cbd_regular_iwahori] THEN
    MATCH_MP_TAC S2B_HECKE_INDICATOR_TEST_FN THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[cbd_regular_iwahori; GSYM S2B_GL_GROUP_MUL] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(MESON[HECKE_INDICATOR_INVARIANT]
     `!(G:A group) u (r0:R ring) t y x.
          u subgroup_of G /\ t IN group_carrier G /\ y IN u /\
          x IN group_carrier G
          ==> hecke_indicator G u r0 t (group_mul G x y) =
              hecke_indicator G u r0 t x`) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[cbd_regular_iwahori; hecke_indicator; ring_pow;
                GSYM RING_MATRIX_1_MAT2;
                GSYM(el 1 (CONJUNCTS GENERAL_LINEAR_GROUP));
                COMPLEX_RING_CLAUSES] THEN
    ASM_SIMP_TAC[DOUBLE_COSET_ID]]);;

(* ------------------------------------------------------------------------- *)
(* Transport of the Iwahori group and of its double cosets of diag(p^n,1)    *)
(* along an isomorphism of the fields of fractions of two DVRs that is       *)
(* induced by an isomorphism of the rings: by the explicit descriptions      *)
(* GL2_IWAHORI_SUBGROUP and GL2_IWAHORI_DOUBLE_COSET_DIAG of work/           *)
(* localgl2iwahori.ml, which do not depend on the irreducible element.       *)
(* ------------------------------------------------------------------------- *)

let S2B_DVR_UNIT_POW_IRREDUCIBLE =
  let lemma = prove
   (`!(r:A ring) p q a n.
          DVR r /\ ring_irreducible r p /\ ring_irreducible r q /\
          (?u. ring_unit r u /\ a = ring_mul r (ring_pow r p n) u)
          ==> ?u. ring_unit r u /\ a = ring_mul r (ring_pow r q n) u`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `u:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))) THEN
    MP_TAC(ISPECL [`r:A ring`; `q:A`; `p:A`] DVR_IRREDUCIBLE_ASSOCIATES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
        THEN
    EXISTS_TAC `ring_mul r (ring_pow r e n) (u:A)` THEN
    SUBGOAL_THEN
     `(q:A) IN ring_carrier r /\ e IN ring_carrier r /\ u IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_IRREDUCIBLE_IN_CARRIER; RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_POW; RING_MUL_POW; RING_MUL_ASSOC;
                 RING_POW]) in
  prove
   (`!(r:A ring) p q a n.
          DVR r /\ ring_irreducible r p /\ ring_irreducible r q
          ==> ((?u. ring_unit r u /\ a = ring_mul r (ring_pow r p n) u) <=>
               (?u. ring_unit r u /\ a = ring_mul r (ring_pow r q n) u))`,
    REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THEN MATCH_MP_TAC lemma THENL
     [EXISTS_TAC `p:A`; EXISTS_TAC `q:A`] THEN
    ASM_REWRITE_TAC[]);;

let S2B_IWAHORI_TRANSPORT_LEMMA = prove
 (`!(r1:A ring) (k1:B ring) (h1:A->B) (r2:C ring) (k2:D ring) (h2:C->D)
    (e:B->D) (psi:A->C) (c1:A^2^2->bool) (c2:C^2^2->bool).
        ring_homomorphism (r1,k1) h1 /\ ring_monomorphism (k1,k2) e /\
        ring_isomorphism (r1,r2) psi /\
        (!a. a IN ring_carrier r1 ==> h2 (psi a) = e (h1 a)) /\
        (!y. ring_matrix r1 y ==> (c2 (ring_matrix_map psi y) <=> c1 y))
        ==> !x. ring_matrix k1 x
                ==> ((?y. (ring_matrix r1 y /\ c1 y) /\
                          x = ring_matrix_map h1 y) <=>
                     (?z. (ring_matrix r2 z /\ c2 z) /\
                          ring_matrix_map e x = ring_matrix_map h2 z))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "iso")
     (CONJUNCTS_THEN2 (LABEL_TAC "compat") (LABEL_TAC "cc"))))) THEN
  X_GEN_TAC `x:B^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!y:A^2^2. ring_matrix r1 y
              ==> ring_matrix_map (e:B->D) (ring_matrix_map (h1:A->B) y) =
                  ring_matrix_map (h2:C->D) (ring_matrix_map (psi:A->C) y)`
  (LABEL_TAC "f1") THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_matrix_map ((e:B->D) o (h1:A->B)) (y:A^2^2)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
      EXISTS_TAC `r1:A ring` THEN ASM_REWRITE_TAC[o_THM];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
      EXISTS_TAC `r1:A ring` THEN ASM_SIMP_TAC[o_THM]];
    ALL_TAC] THEN
  USE_THEN "iso" (MP_TAC o GEN_REWRITE_RULE I [ring_isomorphism]) THEN
  DISCH_THEN(X_CHOOSE_THEN `psi':C->A`
   (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms])) THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:A^2^2`
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)) THEN
    EXISTS_TAC `ring_matrix_map (psi:A->C) (y:A^2^2)` THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_MATRIX_MAP THEN
    EXISTS_TAC `r1:A ring` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `z:C^2^2`
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC)) THEN
    EXISTS_TAC `ring_matrix_map (psi':C->A) (z:C^2^2)` THEN
    SUBGOAL_THEN `ring_matrix r1 (ring_matrix_map (psi':C->A) (z:C^2^2))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `r2:C ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_map (psi:A->C) (ring_matrix_map (psi':C->A) (z:C^2^2)) = z`
    ASSUME_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM RING_MATRIX_MAP_ID] THEN
      MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
      EXISTS_TAC `r2:C ring` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      REMOVE_THEN "cc" (MP_TAC o SPEC
       `ring_matrix_map (psi':C->A) (z:C^2^2)`) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`k1:B ring`; `k2:D ring`; `e:B->D`; `x:B^2^2`;
        `ring_matrix_map (h1:A->B) (ring_matrix_map (psi':C->A) (z:C^2^2))`]
       RING_MATRIX_MAP_INJECTIVE) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `r1:A ring` THEN
        ASM_REWRITE_TAC[];
        USE_THEN "f1" (fun th -> ASM_SIMP_TAC[th])]]]);;

let S2B_IWAHORI_TRANSPORT = prove
 (`!(r1:A ring) (k1:B ring) (h1:A->B) (p1:A)
    (r2:C ring) (k2:D ring) (h2:C->D) (p2:C) (e:B->D) (psi:A->C).
        DVR r1 /\ field_of_fractions (r1,k1) h1 /\ ring_irreducible r1 p1 /\
        DVR r2 /\ field_of_fractions (r2,k2) h2 /\ ring_irreducible r2 p2 /\
        ring_isomorphism (k1,k2) e /\ ring_isomorphism (r1,r2) psi /\
        (!a. a IN ring_carrier r1 ==> h2 (psi a) = e (h1 a))
        ==> !x:B^2^2.
              x IN group_carrier(general_linear_group k1)
              ==> (x IN local_congruence_subgroup_0 r1 h1 p1 1 <=>
                   ring_matrix_map e x IN
                   local_congruence_subgroup_0 r2 h2 p2 1) /\
                  (!n. x IN group_setmul (general_linear_group k1)
                             (right_coset (general_linear_group k1)
                               (local_congruence_subgroup_0 r1 h1 p1 1)
                               (ring_mat2 (ring_pow k1 (h1 p1) n) (ring_0 k1)
                                          (ring_0 k1) (ring_1 k1)))
                             (local_congruence_subgroup_0 r1 h1 p1 1) <=>
                       ring_matrix_map e x IN
                       group_setmul (general_linear_group k2)
                             (right_coset (general_linear_group k2)
                               (local_congruence_subgroup_0 r2 h2 p2 1)
                               (ring_mat2 (ring_pow k2 (h2 p2) n) (ring_0 k2)
                                          (ring_0 k2) (ring_1 k2)))
                             (local_congruence_subgroup_0 r2 h2 p2 1))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "eiso")
         (CONJUNCTS_THEN2 (LABEL_TAC "iso") (LABEL_TAC "compat"))))))))) THEN
  X_GEN_TAC `x:B^2^2` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GL2_IWAHORI_SUBGROUP; GL2_IWAHORI_DOUBLE_COSET_DIAG] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GENERAL_LINEAR_GROUP_IMP_RING_MATRIX) THEN
  EVERY_ASSUM(fun th ->
    try STRIP_ASSUME_TAC(MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM th)
    with Failure _ -> ALL_TAC) THEN
  USE_THEN "eiso" (ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_MONOMORPHISM)
      THEN
  USE_THEN "iso" (LABEL_TAC "hpsi" o
    MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(p1:A) IN ring_carrier r1` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IRREDUCIBLE_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier r1
          ==> (psi:A->C) a IN ring_carrier r2 /\
              (ring_unit r2 (psi a) <=> ring_unit r1 a)`
  (LABEL_TAC "f2") THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "iso" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [RING_ISOMORPHISM]) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_UNIT_ISOMORPHIC_IMAGE_EQ THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier r1
          ==> (ring_divides r2 p2 ((psi:A->C) a) <=> ring_divides r1 p1 a)`
  (LABEL_TAC "f3") THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r1:A ring`; `p1:A`; `a:A`] DVR_UNIT_EQ_NOT_DIVIDES) THEN
    MP_TAC(ISPECL [`r2:C ring`; `p2:C`; `(psi:A->C) a`]
      DVR_UNIT_EQ_NOT_DIVIDES) THEN
    REMOVE_THEN "f2" (MP_TAC o SPEC `a:A`) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(y:A^2^2) n.
        ring_matrix r1 y
        ==> ((?u. ring_unit r2 u /\
                  ring_matrix_det r2 (ring_matrix_map (psi:A->C) y) =
                  ring_mul r2 (ring_pow r2 p2 n) u) <=>
             (?u. ring_unit r1 u /\
                  ring_matrix_det r1 y = ring_mul r1 (ring_pow r1 p1 n) u))`
  (LABEL_TAC "f4") THENL
   [MAP_EVERY X_GEN_TAC [`y:A^2^2`; `n:num`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r1:A ring`; `r2:C ring`; `psi:A->C`; `y:A^2^2`]
      RING_MATRIX_DET_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ABBREV_TAC `d = ring_matrix_det r1 (y:A^2^2)` THEN
    SUBGOAL_THEN `(d:A) IN ring_carrier r1` ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN REWRITE_TAC[RING_MATRIX_DET]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_irreducible r2 ((psi:A->C) p1)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r1:A ring`; `r2:C ring`; `psi:A->C`; `p1:A`]
        RING_IRREDUCIBLE_ISOMORPHIC_IMAGE_EQ) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r2:C ring`; `p2:C`; `(psi:A->C) p1`; `(psi:A->C) d`;
                   `n:num`] S2B_DVR_UNIT_POW_IRREDUCIBLE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `w:C` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `?u':A. u' IN ring_carrier r1 /\ (psi:A->C) u' = w`
      STRIP_ASSUME_TAC THENL
       [USE_THEN "iso" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
          GEN_REWRITE_RULE I [RING_ISOMORPHISM]) THEN
        REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
        DISCH_THEN(MP_TAC o SPEC `w:C`) THEN
        ASM_SMT_TAC[RING_UNIT_IN_CARRIER];
        ALL_TAC] THEN
      EXISTS_TAC `u':A` THEN CONJ_TAC THENL
       [REMOVE_THEN "f2" (MP_TAC o SPEC `u':A`) THEN ASM_REWRITE_TAC[] THEN
        SIMP_TAC[];
        USE_THEN "iso" (MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o
          GEN_REWRITE_RULE I [RING_ISOMORPHISM]) THEN
        USE_THEN "hpsi" (fun th ->
          ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                       MATCH_MP RING_HOMOMORPHISM_POW th;
                       RING_MUL; RING_POW])];
      DISCH_THEN(X_CHOOSE_THEN `u':A` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(u':A) IN ring_carrier r1` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
      EXISTS_TAC `(psi:A->C) u'` THEN
      USE_THEN "hpsi" (fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                     MATCH_MP RING_HOMOMORPHISM_POW th;
                     RING_MUL; RING_POW])];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r1:A ring`; `k1:B ring`; `h1:A->B`; `r2:C ring`; `k2:D ring`;
      `h2:C->D`; `e:B->D`; `psi:A->C`;
      `\y:A^2^2. ring_unit r1 (y$1$1) /\ ring_divides r1 p1 (y$2$1) /\
                 ring_unit r1 (y$2$2)`;
      `\z:C^2^2. ring_unit r2 (z$1$1) /\ ring_divides r2 p2 (z$2$1) /\
                 ring_unit r2 (z$2$2)`]
     S2B_IWAHORI_TRANSPORT_LEMMA);
    X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL
     [`r1:A ring`; `k1:B ring`; `h1:A->B`; `r2:C ring`; `k2:D ring`;
      `h2:C->D`; `e:B->D`; `psi:A->C`;
      `\y:A^2^2. ring_divides r1 p1 (y$2$1) /\ ring_unit r1 (y$2$2) /\
                 ?u. ring_unit r1 u /\
                     ring_matrix_det r1 y =
                     ring_mul r1 (ring_pow r1 p1 n) u`;
      `\z:C^2^2. ring_divides r2 p2 (z$2$1) /\ ring_unit r2 (z$2$2) /\
                 ?u. ring_unit r2 u /\
                     ring_matrix_det r2 z =
                     ring_mul r2 (ring_pow r2 p2 n) u`]
     S2B_IWAHORI_TRANSPORT_LEMMA)] THEN
  REWRITE_TAC[] THEN
  (ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:A^2^2` THEN DISCH_TAC THEN
     FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_MATRIX_2_ENTRIES) THEN
     SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
     ASM_SIMP_TAC[];
     DISCH_THEN(MP_TAC o SPEC `x:B^2^2`) THEN ASM_REWRITE_TAC[] THEN
     DISCH_THEN ACCEPT_TAC]));;

(* ------------------------------------------------------------------------- *)
(* LS_REGULAR_IWAHORI_SPLIT. The first six clauses are S2B_REGULAR_IWAHORI.  *)
(* For the seventh: by LS_SPLIT_ISO_GROUP (of cbd_split_tensor.ml) the       *)
(* isomorphism iso q carries the integral group of L_q onto that of K_u, so  *)
(* the integers onto the integers (S2B_GL2_IMAGE_INTEGERS); it is therefore  *)
(* induced by an isomorphism of the completion rings (RING_ISOMORPHISM_OF_   *)
(* EQUAL_IMAGES), and S2B_IWAHORI_TRANSPORT applies.                         *)
(* ------------------------------------------------------------------------- *)

let LS_REGULAR_IWAHORI_SPLIT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (u:A->bool)
(iso:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
         ->((num->A->bool)#(num->A->bool)->bool))
     (n:num).
   cbd_cyclic_extension (k,l) h sg /\
   prime_ideal (ring_of_integers k) u /\ ~(u = {ring_0 k}) /\
   ~(?w. prime_fibre (k,l) h u = {w}) /\
   (!q. q IN prime_fibre (k,l) h u
        ==> ring_isomorphism
              (fraction_ring(adic_completion_ring (ring_of_integers l) q),
               fraction_ring(adic_completion_ring (ring_of_integers k) u))
              (iso q) /\
            (!a. a IN ring_carrier
                       (fraction_ring(adic_completion_ring (ring_of_integers k)
                           u))
                 ==> iso q (adic_completion_field_hom
                            (ring_of_integers k,ring_of_integers l) h u q a) =
                              a))
   ==> is_local_test_fn k u (cbd_regular_iwahori k u n) /\
       cbd_iwahori k u subgroup_of
           (general_linear_group(fraction_ring(adic_completion_ring
           (ring_of_integers k)
           u)):(((num->A->bool)#(num->A->bool)->bool)^2^2)group) /\
       cbd_iwahori k u SUBSET local_integral_set k u /\
       open_in (general_linear_topology (fraction_ring(adic_completion_ring
           (ring_of_integers k) u))
        (adic_completion_field_topology (ring_of_integers k)
            u):(((num->A->bool)#(num->A->bool)->bool)^2^2)topology)
            (cbd_iwahori k u) /\
       (!x y. x IN group_carrier
           (general_linear_group(fraction_ring(adic_completion_ring
           (ring_of_integers k)
           u)):(((num->A->bool)#(num->A->bool)->bool)^2^2)group) /\ y IN
           cbd_iwahori k u
              ==> cbd_regular_iwahori k u n (ring_matrix_mul
                  (fraction_ring(adic_completion_ring (ring_of_integers k) u))
                  x y) =
                  cbd_regular_iwahori k u n x) /\
       (!x. cbd_regular_iwahori k u 0 x = if x IN cbd_iwahori k u then Cx(&1)
           else Cx(&0)) /\
       (!q x. q IN prime_fibre (k,l) h u /\ x IN group_carrier
           (general_linear_group(fraction_ring(adic_completion_ring
           (ring_of_integers l)
           q)):(((num->B->bool)#(num->B->bool)->bool)^2^2)group)
              ==> cbd_regular_iwahori l q n x =
                  cbd_regular_iwahori k u n (ring_matrix_map (iso q) x) /\
                  (x IN cbd_iwahori l q <=> ring_matrix_map (iso q) x IN
                      cbd_iwahori k u))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "isos"))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
      THEN
  MP_TAC(SPECL [`k:A ring`; `u:A->bool`; `n:num`] S2B_REGULAR_IWAHORI) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`q:B->bool`; `x:s2b_lb^2^2`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `u:A->bool`; `q:B->bool`]
    PRIME_FIBRE_NONZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; STRIP_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `u:A->bool`] S2B_LOCAL_SETUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1))] THEN
  MP_TAC(ISPECL [`l:B ring`; `q:B->bool`] S2B_LOCAL_SETUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1))] THEN
  MP_TAC(SPECL [`k:A ring`; `u:A->bool`] S2B_IWAHORI_OPEN_SUBGROUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`l:B ring`; `q:B->bool`] S2B_IWAHORI_OPEN_SUBGROUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(SPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`;
    `iso:(B->bool)->s2b_lb->s2b_ka`] LS_SPLIT_ISO_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `q:B->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[LOCAL_INTEGRAL_SET_EQ_IMAGE] THEN
  DISCH_THEN(LABEL_TAC "oimg" o MATCH_MP S2B_GL2_IMAGE_INTEGERS) THEN
  REMOVE_THEN "isos" (MP_TAC o SPEC `q:B->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[cbd_regular_iwahori; cbd_iwahori; hecke_indicator] THEN
  ABBREV_TAC `rq = adic_completion_ring (ring_of_integers (l:B ring)) q` THEN
  ABBREV_TAC `ru = adic_completion_ring (ring_of_integers (k:A ring)) u` THEN
  ABBREV_TAC
   `hq = ring_fractionate (rq:(num->B->bool)ring) {a | ring_regular rq a}` THEN
  ABBREV_TAC
   `hu = ring_fractionate (ru:(num->A->bool)ring) {a | ring_regular ru a}` THEN
  ABBREV_TAC `pq = @wq. ring_irreducible (rq:(num->B->bool)ring) wq` THEN
  ABBREV_TAC `pu = @wq. ring_irreducible (ru:(num->A->bool)ring) wq` THEN
  EVERY_ASSUM(fun th ->
    try STRIP_ASSUME_TAC(MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM th)
    with Failure _ -> ALL_TAC) THEN
  MP_TAC(ISPECL
   [`rq:(num->B->bool)ring`; `ru:(num->A->bool)ring`;
    `fraction_ring (ru:(num->A->bool)ring)`;
    `(iso:(B->bool)->s2b_lb->s2b_ka) q o (hq:(num->B->bool)->s2b_lb)`;
    `hu:(num->A->bool)->s2b_ka`] RING_ISOMORPHISM_OF_EQUAL_IMAGES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
    EXISTS_TAC `fraction_ring (rq:(num->B->bool)ring)` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_ISOMORPHISM_IMP_MONOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `psi:(num->B->bool)->(num->A->bool)`
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o REWRITE_RULE[o_THM]))) THEN
  MP_TAC(ISPECL
   [`rq:(num->B->bool)ring`; `fraction_ring (rq:(num->B->bool)ring)`;
    `hq:(num->B->bool)->s2b_lb`; `pq:num->B->bool`;
    `ru:(num->A->bool)ring`; `fraction_ring (ru:(num->A->bool)ring)`;
    `hu:(num->A->bool)->s2b_ka`; `pu:num->A->bool`;
    `(iso:(B->bool)->s2b_lb->s2b_ka) q`;
    `psi:(num->B->bool)->(num->A->bool)`] S2B_IWAHORI_TRANSPORT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x:s2b_lb^2^2`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ========================================================================= *)
(* PART F. The primes above a split prime as a list in the order of the      *)
(* orbit of the generator, and a consequence of the isomorphisms.            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* If the completion of l at a prime w0 above v is isomorphic to K_v by an   *)
(* inverse of the completion map, then w0 is not the only prime above v      *)
(* (the local degree e f is 1, and for a single prime above it is the        *)
(* degree of the extension, a prime number).                                 *)
(* ------------------------------------------------------------------------- *)

let S2B_SPLIT_ISO_NOT_SINGLETON = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (w0:B->bool)
    (e:s2b_lb->s2b_ka).
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        prime(extension_degree (k,l) h) /\
        prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
        w0 IN prime_fibre (k,l) h v /\
        ring_isomorphism
         (fraction_ring(adic_completion_ring (ring_of_integers l) w0),
          fraction_ring(adic_completion_ring (ring_of_integers k) v)) e /\
        (!a. a IN ring_carrier
                   (fraction_ring
                     (adic_completion_ring (ring_of_integers k) v))
             ==> e (adic_completion_field_hom
                     (ring_of_integers k,ring_of_integers l) h v w0 a) = a)
        ==> ~(?w. prime_fibre (k,l) h v = {w})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "eiso") (LABEL_TAC "eh"))))))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B->bool` (LABEL_TAC "sing")) THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers (l:B ring)) w0 /\
    IMAGE (h:A->B) v SUBSET w0`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [prime_fibre]) THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `w:B->bool = w0` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `(w0:B->bool) IN prime_fibre (k:A ring,l:B ring) h v` THEN
    ASM_REWRITE_TAC[IN_SING] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism(ring_of_integers k,ring_of_integers l) (h:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_RING_OF_INTEGERS THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 k:A`) THEN REWRITE_TAC[RING_1] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1
     (ASSUME `ring_homomorphism(k,l) (h:A->B)`)] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `w0:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `w0:B->bool`]
    NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    NUMBER_FIELD_FUNDAMENTAL_IDENTITY) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  USE_THEN "sing" (SUBST1_TAC o REWRITE_RULE[prime_fibre]) THEN
  REWRITE_TAC[NSUM_SING] THEN DISCH_THEN(LABEL_TAC "fund") THEN
  MP_TAC(SPECL [`k:A ring`; `v:A->bool`] S2B_LOCAL_SETUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
      MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM o
      CONJUNCT1 o CONJUNCT2)] THEN
  EVERY_ASSUM(fun th ->
    try ASSUME_TAC(MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM th)
    with Failure _ -> ALL_TAC) THEN
  SUBGOAL_THEN
   `ramification_index (ring_of_integers k,ring_of_integers l) (h:A->B) w0 *
    residue_degree (ring_of_integers k,ring_of_integers l) h w0 = 1`
  MP_TAC THENL
   [ALL_TAC;
    USE_THEN "fund" SUBST1_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `prime(extension_degree (k:A ring,l:B ring) (h:A->B))` THEN
    ASM_REWRITE_TAC[PRIME_1]] THEN
  TRANS_TAC EQ_TRANS
   `extension_degree
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v),
      fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) w0))
     (adic_completion_field_hom
       (ring_of_integers k,ring_of_integers l) (h:A->B) v w0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FREE_BASIS_EXTENSION_DEGREE THEN
    MP_TAC(ISPECL
     [`ring_of_integers (k:A ring)`; `ring_of_integers (l:B ring)`;
      `h:A->B`; `w0:B->bool`; `v:A->bool`]
     DEDEKIND_ADIC_COMPLETION_FIELD_FREE_BASIS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS;
                   ARITH_RULE `~(n = 0) <=> 1 <= n`];
      DISCH_THEN(X_CHOOSE_THEN `b:num->num->B->bool`
       (ASSUME_TAC o CONJUNCT2)) THEN
      FIRST_ASSUM(fun th -> EXISTS_TAC (rand(concl th))) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC EXTENSION_DEGREE_ISOMORPHISM THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RING_ISOMORPHISM_MONOMORPHISM_ALT] THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "eiso" (fun th ->
    let th' = GEN_REWRITE_RULE I [RING_ISOMORPHISM] th in
    ASSUME_TAC(CONJUNCT1 th') THEN
    LABEL_TAC "einj" (CONJUNCT2(CONJUNCT2 th'))) THEN
  REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `y:s2b_lb` THEN DISCH_TAC THEN
  EXISTS_TAC `(e:s2b_lb->s2b_ka) y` THEN
  SUBGOAL_THEN
   `(e:s2b_lb->s2b_ka) y IN
    ring_carrier
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC
     `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) w0)`
         THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "einj" MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC
     `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v)` THEN
    ASM_REWRITE_TAC[];
    CONV_TAC SYM_CONV THEN USE_THEN "eh" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The primes above a prime that is not below a single prime, as a list      *)
(* that starts at a given prime w0 and satisfies the order condition of      *)
(* LS_SPLIT_TENSOR_GENERAL: w0, sg^(n-1) w0, .., sg w0 (n the degree; sg^n   *)
(* is the identity and the sg^j w0, j < n, are the primes above, by          *)
(* PRIME_FIBRE_GALOIS_ORBIT of FLT/splitfibre.ml).                           *)
(* ------------------------------------------------------------------------- *)

let S2B_FIBRE_ORBIT_LIST = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool) (w0:B->bool).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
        sg IN group_carrier(galois_group(k,l) h) /\
        subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
        prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
        ~(?w. prime_fibre (k,l) h v = {w}) /\ w0 IN prime_fibre (k,l) h v
        ==> ?ts. LENGTH(CONS w0 ts) = extension_degree(k,l) h /\
                 set_of_list(CONS w0 ts) = prime_fibre (k,l) h v /\
                 PAIRWISE (\q q'. ~(q = q')) (CONS w0 ts) /\
                 (!i. i + 1 < LENGTH(CONS w0 ts)
                      ==> IMAGE sg (EL (i + 1) (CONS w0 ts)) =
                          EL i (CONS w0 ts))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
                 `w0:B->bool`] PRIME_FIBRE_GALOIS_ORBIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "orb") (LABEL_TAC "inj")) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    NUMBER_FIELD_GALOIS_GROUP_CYCLIC_ITER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`extension_degree (k:A ring,l:B ring) (h:A->B)`; `0`] o CONJUNCT2) THEN
  REWRITE_TAC[NUMBER_RULE `((n:num) == 0) (mod n)`] THEN
  DISCH_THEN(LABEL_TAC "itn") THEN
  SUBGOAL_THEN `~(extension_degree (k:A ring,l:B ring) (h:A->B) = 0)`
  ASSUME_TAC THENL [ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
  ABBREV_TAC `n = extension_degree (k:A ring,l:B ring) (h:A->B)` THEN
  SUBGOAL_THEN `IMAGE (ITER 0 (sg:B->B)) w0 = w0` (LABEL_TAC "w00") THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; ITER] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (ITER n (sg:B->B)) w0 = w0` (LABEL_TAC "wn") THENL
   [REMOVE_THEN "itn" SUBST1_TAC THEN USE_THEN "w00" ACCEPT_TAC; ALL_TAC] THEN
  REMOVE_THEN "itn" (K ALL_TAC) THEN
  EXISTS_TAC
   `list_of_seq ((\i. IMAGE (ITER (n - i) (sg:B->B)) (w0:B->bool)) o SUC)
                (n - 1)` THEN
  SUBGOAL_THEN
   `CONS (w0:B->bool)
         (list_of_seq ((\i. IMAGE (ITER (n - i) (sg:B->B)) w0) o SUC)
                      (n - 1)) =
    list_of_seq (\i. IMAGE (ITER (n - i) sg) w0) n`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `n = SUC(n - 1)`
     (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th])
    THENL [UNDISCH_TAC `~((n:num) = 0)` THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[LIST_OF_SEQ; SUB_0] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[LENGTH_LIST_OF_SEQ; SET_OF_LIST_LIST_OF_SEQ;
              PAIRWISE_DISTINCT_LIST_OF_SEQ] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> IMAGE (ITER (n - i) (sg:B->B)) (w0:B->bool) =
            IMAGE (ITER (if i = 0 then 0 else n - i) sg) w0`
  (LABEL_TAC "fg") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[SUB_0];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "orb" SUBST1_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `q:B->bool` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `i:num`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      EXISTS_TAC `if i = 0 then 0 else n - i` THEN CONJ_TAC THENL
       [USE_THEN "fg" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        UNDISCH_TAC `(i:num) < n` THEN ARITH_TAC];
      DISCH_THEN(X_CHOOSE_THEN `j:num`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      EXISTS_TAC `if j = 0 then 0 else n - j` THEN
      SUBGOAL_THEN `(if j = 0 then 0 else n - j) < n` ASSUME_TAC THENL
       [UNDISCH_TAC `(j:num) < n` THEN ARITH_TAC; ALL_TAC] THEN
      REMOVE_THEN "fg" (MP_TAC o SPEC `if j = 0 then 0 else n - j`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      UNDISCH_TAC `(j:num) < n` THEN ARITH_TAC];
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(i:num) < n` ASSUME_TAC THENL
     [UNDISCH_TAC `(i:num) < j` THEN UNDISCH_TAC `(j:num) < n` THEN ARITH_TAC;
      ALL_TAC] THEN
    REMOVE_THEN "fg" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(i:num) < n`);
                  MATCH_MP th (ASSUME `(j:num) < n`)]) THEN
    REMOVE_THEN "inj" (MP_TAC o SPECL
     [`if i = 0 then 0 else n - i`; `if j = 0 then 0 else n - j`]) THEN
    MATCH_MP_TAC(TAUT `p /\ q /\ ~r ==> (p /\ q /\ s ==> r) ==> ~s`) THEN
    UNDISCH_TAC `(i:num) < j` THEN UNDISCH_TAC `(j:num) < n` THEN ARITH_TAC;
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(i:num) < n` ASSUME_TAC THENL
     [UNDISCH_TAC `i + 1 < n` THEN ARITH_TAC; ALL_TAC] THEN
    REMOVE_THEN "inj" (K ALL_TAC) THEN REMOVE_THEN "fg" (K ALL_TAC) THEN
    ASM_SIMP_TAC[EL_LIST_OF_SEQ] THEN
    SUBGOAL_THEN `n - i = SUC(n - (i + 1))` SUBST1_TAC THENL
     [UNDISCH_TAC `i + 1 < n` THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM IMAGE_o] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM; ITER]]);;

(* ========================================================================= *)
(* PART G. LS_SPLIT_TENSOR: the tensor rule for f1 at w0 and the indicators  *)
(* of an open subgroup Uv at the other primes above v.                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Matching depends on the two functions only through their values on the    *)
(* groups (ARE_MATCHING_ON_EQ_ON_GROUP of cbd_split_tensor.ml), here for     *)
(* are_matching_local.                                                       *)
(* ------------------------------------------------------------------------- *)

let S2B_ARE_MATCHING_ON_TRANSFER = prove
 (`!(rk:A ring) topk (rl:B ring) topl (j:A->B) (s:B->B) (n:num)
    (mul:(B^2^2)measure_space) (muk:(A^2^2)measure_space)
    (ph:B^2^2->complex) (ph':B^2^2->complex)
    (f:A^2^2->complex) (f':A^2^2->complex).
        haar_measure (general_linear_group rl)
                     (general_linear_topology rl topl) mul /\
        haar_measure (general_linear_group rk)
                     (general_linear_topology rk topk) muk /\
        ring_homomorphism (rl,rl) s /\
        (!x. x IN group_carrier(general_linear_group rl) ==> ph' x = ph x) /\
        (!x. x IN group_carrier(general_linear_group rk) ==> f' x = f x) /\
        are_matching_on rk topk rl topl j s n mul muk ph f
        ==> are_matching_on rk topk rl topl j s n mul muk ph' f'`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ARE_MATCHING_ON_EQ_ON_GROUP) THEN ASM_REWRITE_TAC[]);;

let S2B_ARE_MATCHING_LOCAL_EQ = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool) ph ph' f f'.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        sg IN group_carrier(galois_group (k,l) h) /\
        prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
        (!x. x IN group_carrier
                    (general_linear_group(completion_fibre (k,l) h v))
             ==> ph' x = ph x) /\
        (!x. x IN group_carrier
                    (general_linear_group
                      (fraction_ring
                        (adic_completion_ring (ring_of_integers k) v)))
             ==> f' x = f x) /\
        are_matching_local (k,l) h v sg ph f
        ==> are_matching_local (k,l) h v sg ph' f'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[are_matching_local] THEN STRIP_TAC THEN
  MATCH_MP_TAC(INST_TYPE
   [`:s2b_ka`,`:A`; `:(B->bool)->s2b_lb`,`:B`]
   S2B_ARE_MATCHING_ON_TRANSFER) THEN
  MAP_EVERY EXISTS_TAC
   [`ph:((B->bool)->s2b_lb)^2^2->complex`; `f:s2b_ka^2^2->complex`] THEN
  ASM_SIMP_TAC[SEMILOCAL_HAAR; LOCAL_HAAR; SIGMA_TENSOR_RING_HOMOMORPHISM;
               RING_OF_INTEGERS]);;

(* ------------------------------------------------------------------------- *)
(* Convolution with a multiple of the indicator of uv, and the iterated      *)
(* convolution of indicators of uv.                                          *)
(* ------------------------------------------------------------------------- *)

let S2B_GL_SUBGROUP_MUL_RIGHT = prove
 (`!(r:A ring) (u:A^N^N->bool) x y.
        u subgroup_of general_linear_group r /\
        x IN group_carrier(general_linear_group r) /\ y IN u
        ==> (ring_matrix_mul r x y IN u <=> x IN u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group (r:A ring):(A^N^N)group`; `u:A^N^N->bool`;
    `x:A^N^N`; `y:A^N^N`] IN_SUBGROUP_MUL_CANCEL) THEN
  REWRITE_TAC[S2B_GL_GROUP_MUL] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]]);;

let S2B_LOCAL_CONVOLUTION_SCALED = prove
 (`!(k:A ring) (v:A->bool) uv f.
        number_field k /\ prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0 k}) /\
        uv subgroup_of
        general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers k) v)) /\
        uv SUBSET local_integral_set k v /\
        open_in
         (general_linear_topology
           (fraction_ring(adic_completion_ring (ring_of_integers k) v))
           (adic_completion_field_topology (ring_of_integers k) v)) uv /\
        (!x y. x IN group_carrier
                     (general_linear_group
                       (fraction_ring
                         (adic_completion_ring (ring_of_integers k) v))) /\
               y IN uv
               ==> f(ring_matrix_mul
                      (fraction_ring
                        (adic_completion_ring (ring_of_integers k) v)) x y) =
                   f x)
        ==> !a x. x IN group_carrier
                        (general_linear_group
                          (fraction_ring
                            (adic_completion_ring (ring_of_integers k) v)))
                  ==> cbd_local_convolution k v f
                        (\x. Cx a * (if x IN uv then Cx(&1) else Cx(&0))) x =
                      Cx(measure_value (local_haar k v) uv * a) * f x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`a:real`; `x:s2b_ka^2^2`] THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `cbd_local_convolution k v (\y. Cx a * (f:s2b_ka^2^2->complex) y)
      (\x. if x IN (uv:s2b_ka^2^2->bool) then Cx(&1) else Cx(&0))
      (x:s2b_ka^2^2)` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[cbd_local_convolution] THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
    MP_TAC(ISPECL
     [`k:A ring`; `v:A->bool`; `uv:s2b_ka^2^2->bool`;
      `\y. Cx a * (f:s2b_ka^2^2->complex) y`]
     S2B_LOCAL_CONVOLUTION_INDICATOR) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `x:s2b_ka^2^2`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[CX_MUL; COMPLEX_MUL_ASSOC]]);;

let S2B_UNIT_FOLD = prove
 (`!(k:A ring) (v:A->bool) uv (fq:C->s2b_ka^2^2->complex).
        number_field k /\ prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0 k}) /\
        uv subgroup_of
        general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers k) v)) /\
        uv SUBSET local_integral_set k v /\
        open_in
         (general_linear_topology
           (fraction_ring(adic_completion_ring (ring_of_integers k) v))
           (adic_completion_field_topology (ring_of_integers k) v)) uv
        ==> !ts. ~(ts = []) /\
                 ALL (\q. fq q = (\x. if x IN uv then Cx(&1) else Cx(&0))) ts
                 ==> ITLIST (\q acc. cbd_local_convolution k v (fq q) acc)
                            (BUTLAST ts) (fq (LAST ts)) =
                     (\x. Cx(measure_value (local_haar k v) uv pow
                             (LENGTH ts - 1)) *
                          (if x IN uv then Cx(&1) else Cx(&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!a. cbd_local_convolution k v
          (\x. if x IN (uv:s2b_ka^2^2->bool) then Cx(&1) else Cx(&0))
          (\x. Cx a * (if x IN uv then Cx(&1) else Cx(&0))) =
        (\x. Cx(measure_value (local_haar (k:A ring) v) uv * a) *
             (if x IN uv then Cx(&1) else Cx(&0)))`
  (LABEL_TAC "u") THENL
   [X_GEN_TAC `a:real` THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `x:s2b_ka^2^2` THEN
    ASM_CASES_TAC
     `(x:s2b_ka^2^2) IN
      group_carrier
       (general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
                                             v)))`
    THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `v:A->bool`; `uv:s2b_ka^2^2->bool`;
        `\x:s2b_ka^2^2. if x IN (uv:s2b_ka^2^2->bool)
                        then Cx(&1) else Cx(&0)`]
       S2B_LOCAL_CONVOLUTION_SCALED) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
        AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        MATCH_MP_TAC S2B_GL_SUBGROUP_MUL_RIGHT THEN ASM_REWRITE_TAC[];
        DISCH_THEN(MP_TAC o SPECL [`a:real`; `x:s2b_ka^2^2`]) THEN
        ASM_REWRITE_TAC[]];
      SUBGOAL_THEN `~((x:s2b_ka^2^2) IN uv)` ASSUME_TAC THENL
       [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
      ASM_REWRITE_TAC[cbd_local_convolution; COMPLEX_MUL_RZERO]];
    ALL_TAC] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[NOT_CONS_NIL; ALL; BUTLAST; LAST; LENGTH]
      THEN
  POP_ASSUM(LABEL_TAC "ih") THEN STRIP_TAC THEN
  ASM_CASES_TAC `t:C list = []` THENL
   [ASM_REWRITE_TAC[ITLIST; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[real_pow; COMPLEX_MUL_LID];
    ASM_REWRITE_TAC[ITLIST] THEN
    REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "u" (fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN `SUC(LENGTH (t:C list)) - 1 = SUC(LENGTH t - 1)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `~(t:C list = [])` THEN
      REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ARITH_TAC;
      REWRITE_TAC[real_pow]]]);;

(* A finite product with one distinguished factor and factors 1 or 0         *)
(* elsewhere.                                                                *)

let S2B_CPRODUCT_ONE_FACTOR = prove
 (`!(s:C->bool) w (u:C->complex) (c:complex) P.
        FINITE s /\ w IN s /\ u w = c /\
        (!q. q IN s /\ ~(q = w) ==> u q = if P q then Cx(&1) else Cx(&0))
        ==> cproduct s u =
            c * (if !q. q IN s /\ ~(q = w) ==> P q
                 then Cx(&1) else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`u:C->complex`; `s:C->bool`; `w:C`] CPRODUCT_DELETE_GEN) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN
  TRANS_TAC EQ_TRANS
   `cproduct (s DELETE (w:C)) (\q. if P q then Cx(&1) else Cx(&0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN ASM_SIMP_TAC[IN_DELETE];
    MP_TAC(ISPECL [`P:C->bool`; `s DELETE (w:C)`] CPRODUCT_INDICATOR) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_DELETE];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_DELETE]]]);;

(* ------------------------------------------------------------------------- *)
(* LS_SPLIT_TENSOR: LS_SPLIT_TENSOR_GENERAL (of cbd_split_tensor.ml) at the  *)
(* list w0, sg^(n-1) w0, .., sg w0 with f1 at w0 and the indicator of Uv     *)
(* elsewhere. The partner f1 * (1_U * (.. * 1_U)) is vol(U)^(n-1) f1 on the  *)
(* group; the two functions of the statement agree with those of the         *)
(* general rule on the groups.                                               *)
(* ------------------------------------------------------------------------- *)

let LS_SPLIT_TENSOR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool)
   (ee:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
       ->(num->A->bool)#(num->A->bool)->bool)
   (w0:B->bool) Uv
   (f1:((num->A->bool)#(num->A->bool)->bool)^2^2->complex).
     cbd_cyclic_extension (k,l) h sg /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     (!P. P IN prime_fibre (k,l) h v
          ==> ring_isomorphism
                (fraction_ring(adic_completion_ring (ring_of_integers l) P),
                 fraction_ring(adic_completion_ring (ring_of_integers k) v))
                (ee P) /\
              (!a. a IN ring_carrier
                         (fraction_ring
                           (adic_completion_ring (ring_of_integers k) v))
                   ==> ee P (adic_completion_field_hom
                              (ring_of_integers k,ring_of_integers l) h v P
                              a) = a)) /\
     w0 IN prime_fibre (k,l) h v /\
     is_local_test_fn k v f1 /\
     Uv subgroup_of
       general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers k) v)) /\
     Uv SUBSET local_integral_set k v /\
     open_in
       (general_linear_topology
          (fraction_ring(adic_completion_ring (ring_of_integers k) v))
          (adic_completion_field_topology (ring_of_integers k) v)) Uv /\
     (!x y. x IN group_carrier
                   (general_linear_group
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) v))) /\
            y IN Uv
            ==> f1(ring_matrix_mul
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) v)) x y) =
                f1 x)
     ==> are_matching_local (k,l) h v sg
           (\g. f1 (ring_matrix_map (ee w0) (ring_matrix_map (\x. x w0) g)) *
                (if !P. P IN prime_fibre (k,l) h v /\ ~(P = w0)
                        ==> ring_matrix_map (ee P)
                              (ring_matrix_map (\x. x P) g) IN Uv
                 then Cx(&1) else Cx(&0)))
           (\x. Cx(measure_value (local_haar k v) Uv pow
                   (extension_degree (k,l) h - 1)) * f1 x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "isos")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rinv")))))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
      THEN
  SUBGOAL_THEN `~(?w. prime_fibre (k:A ring,l:B ring) (h:A->B) v = {w})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2B_SPLIT_ISO_NOT_SINGLETON THEN
    MAP_EVERY EXISTS_TAC
     [`w0:B->bool`; `(ee:(B->bool)->s2b_lb->s2b_ka) w0`] THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "isos" (MP_TAC o SPEC `w0:B->bool`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
                 `w0:B->bool`] S2B_FIBRE_ORBIT_LIST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ts:(B->bool)list`
   (CONJUNCTS_THEN2 (LABEL_TAC "len") (CONJUNCTS_THEN2 (LABEL_TAC "set")
     (CONJUNCTS_THEN2 (LABEL_TAC "pw") (LABEL_TAC "ord"))))) THEN
  SUBGOAL_THEN `~(ts:(B->bool)list = [])` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    USE_THEN "len" MP_TAC THEN REWRITE_TAC[LENGTH; GSYM ONE] THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN ASM_SMT_TAC[PRIME_1];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
    `ee:(B->bool)->s2b_lb->s2b_ka`; `CONS (w0:B->bool) ts`;
    `\q:B->bool. if q = w0 then (f1:s2b_ka^2^2->complex)
                 else (\x. if x IN (Uv:s2b_ka^2^2->bool)
                           then Cx(&1) else Cx(&0))`]
   LS_SPLIT_TENSOR_GENERAL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2B_INDICATOR_TEST_FN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  ASM_REWRITE_TAC[BUTLAST; LAST; ITLIST] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `Uv:s2b_ka^2^2->bool`;
    `\q:B->bool. if q = w0 then (f1:s2b_ka^2^2->complex)
                 else (\x. if x IN (Uv:s2b_ka^2^2->bool)
                           then Cx(&1) else Cx(&0))`]
   S2B_UNIT_FOLD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `ts:(B->bool)list`) THEN REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `q:B->bool` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `~(q:B->bool = w0)` (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "pw" (MP_TAC o REWRITE_RULE[PAIRWISE; GSYM ALL_MEM]) THEN
    ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC S2B_ARE_MATCHING_LOCAL_EQ THEN
  FIRST_ASSUM(fun th ->
    let c = concl th in
    if fst(dest_const(fst(strip_comb c))) = "are_matching_local"
    then MAP_EVERY EXISTS_TAC [rand(rator c); rand c]
    else failwith "no") THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:((B->bool)->s2b_lb)^2^2` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC S2B_CPRODUCT_ONE_FACTOR THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [USE_THEN "set" (SUBST1_TAC o SYM) THEN REWRITE_TAC[FINITE_SET_OF_LIST];
      X_GEN_TAC `q:B->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `x:s2b_ka^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `v:A->bool`; `Uv:s2b_ka^2^2->bool`;
      `f1:s2b_ka^2^2->complex`] S2B_LOCAL_CONVOLUTION_SCALED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`measure_value (local_haar (k:A ring) v) Uv pow
       (LENGTH (ts:(B->bool)list) - 1)`; `x:s2b_ka^2^2`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `extension_degree (k:A ring,l:B ring) (h:A->B) - 1 =
      SUC(LENGTH (ts:(B->bool)list) - 1)`
    SUBST1_TAC THENL
     [USE_THEN "len" (SUBST1_TAC o SYM) THEN REWRITE_TAC[LENGTH] THEN
      UNDISCH_TAC `~(ts:(B->bool)list = [])` THEN
      REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ARITH_TAC;
      REWRITE_TAC[real_pow]]]);;

(* ========================================================================= *)
(* PART H. LS_SPLIT_UNIT: the indicators of the integral groups match.       *)
(* ========================================================================= *)

let S2B_LOCAL_INTEGRAL_SET_SUBGROUP = prove
 (`!(k:A ring) (v:A->bool).
        local_integral_set k v subgroup_of
        general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers k) v))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LOCAL_INTEGRAL_SET_EQ_IMAGE] THEN
  MATCH_MP_TAC RING_MATRIX_MAP_GL_SUBGROUP THEN
  REWRITE_TAC[RING_HOMOMORPHISM_FRACTION_RING]);;

(* An isomorphism of the groups that carries the integral group onto the     *)
(* integral group detects integrality.                                       *)

let S2B_SPLIT_ISO_INTEGRAL = prove
 (`!(k:A ring) (v:A->bool) (l:B ring) (q:B->bool) (e:s2b_lb->s2b_ka).
        group_isomorphism
         (general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers l) q)),
          general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
         (ring_matrix_map e:s2b_lb^2^2->s2b_ka^2^2) /\
        IMAGE (ring_matrix_map e) (local_integral_set l q) =
        local_integral_set k v
        ==> !m. m IN group_carrier
                      (general_linear_group
                        (fraction_ring
                          (adic_completion_ring (ring_of_integers l) q)))
                ==> (ring_matrix_map e m IN local_integral_set k v <=>
                     m IN local_integral_set l q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (LABEL_TAC "gi" o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [GROUP_ISOMORPHISM])
   (LABEL_TAC "im")) THEN
  X_GEN_TAC `m:s2b_lb^2^2` THEN DISCH_TAC THEN
  USE_THEN "im" (fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
  EQ_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `m':s2b_lb^2^2` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `m:s2b_lb^2^2 = m'` (fun th -> ASM_REWRITE_TAC[th]) THEN
    USE_THEN "gi" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[S2B_LOCAL_INTEGRAL_SET_SUBGROUP; SUBGROUP_OF_IMP_SUBSET;
                  SUBSET];
    DISCH_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]]);;

let S2B_INDICATOR_AND = prove
 (`!b c. (if b /\ c then Cx(&1) else Cx(&0)) =
         (if b then Cx(&1) else Cx(&0)) * (if c then Cx(&1) else Cx(&0))`,
  REPEAT GEN_TAC THEN
  MAP_EVERY ASM_CASES_TAC [`b:bool`; `c:bool`] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC COMPLEX_RING);;

(* The component at a prime above v of an element of GL2 of the fibre ring.  *)

let S2B_FIBRE_COMPONENT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool)
    (x:((B->bool)->s2b_lb)^2^2) (q:B->bool).
        x IN group_carrier(general_linear_group(completion_fibre (k,l) h v)) /\
        q IN prime_fibre (k,l) h v
        ==> ring_matrix_map (\y. y q) x IN
            group_carrier
             (general_linear_group
               (fraction_ring(adic_completion_ring (ring_of_integers l) q)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[completion_fibre; prime_fibre;
              GENERAL_LINEAR_GROUP_PRODUCT_RING] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `q:B->bool`) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* LS_SPLIT_UNIT: LS_SPLIT_TENSOR with f1 the indicator of the integral      *)
(* group K_v and Uv = K_v, with isomorphisms from LS_SPLIT_ISO; the volume   *)
(* of K_v is 1; by LS_SPLIT_ISO_GROUP (both of cbd_split_tensor.ml) and      *)
(* SEMILOCAL_INTEGRAL_SET_PRODUCT of s1 the function over l is the           *)
(* indicator of the semilocal integral group on the group.                   *)
(* ------------------------------------------------------------------------- *)

let LS_SPLIT_UNIT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool).
     cbd_cyclic_extension (k,l) h sg /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     (!Q. Q IN prime_fibre (k,l) h v
          ==> ramification_index (ring_of_integers k,ring_of_integers l) h Q
              = 1) /\
     ~(?w. prime_fibre (k,l) h v = {w})
     ==> are_matching_local (k,l) h v sg
           (\g. if g IN semilocal_integral_set (k,l) h v
                then Cx(&1) else Cx(&0))
           (\x. if x IN local_integral_set k v then Cx(&1) else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
      THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`]
    LS_SPLIT_ISO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ee:(B->bool)->s2b_lb->s2b_ka`
    (LABEL_TAC "isos") o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN `?w0:B->bool. w0 IN prime_fibre (k:A ring,l:B ring) h v`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MEMBER_NOT_EMPTY; prime_fibre] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
      NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
    `ee:(B->bool)->s2b_lb->s2b_ka`] LS_SPLIT_ISO_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "grp")] THEN
  MP_TAC(SPECL [`k:A ring`; `v:A->bool`] S2B_LOCAL_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
    `ee:(B->bool)->s2b_lb->s2b_ka`; `w0:B->bool`;
    `local_integral_set (k:A ring) v`;
    `\x:s2b_ka^2^2. if x IN local_integral_set (k:A ring) v
                    then Cx(&1) else Cx(&0)`] LS_SPLIT_TENSOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET_REFL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC S2B_INDICATOR_TEST_FN THEN ASM_REWRITE_TAC[SUBSET_REFL];
      REPEAT STRIP_TAC THEN
      AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC S2B_GL_SUBGROUP_MUL_RIGHT THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[REAL_POW_ONE; COMPLEX_MUL_LID] THEN
  DISCH_TAC THEN MATCH_MP_TAC S2B_ARE_MATCHING_LOCAL_EQ THEN
  FIRST_ASSUM(fun th ->
    let c = concl th in
    if fst(dest_const(fst(strip_comb c))) = "are_matching_local"
    then MAP_EVERY EXISTS_TAC [rand(rator c); rand c]
    else failwith "no") THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:((B->bool)->s2b_lb)^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!P. P IN prime_fibre (k:A ring,l:B ring) (h:A->B) v
        ==> (ring_matrix_map ((ee:(B->bool)->s2b_lb->s2b_ka) P)
               (ring_matrix_map (\y:(B->bool)->s2b_lb. y P)
                                (x:((B->bool)->s2b_lb)^2^2)) IN
             local_integral_set k v <=>
             ring_matrix_map (\y:(B->bool)->s2b_lb. y P) x IN
             local_integral_set l P)`
  (LABEL_TAC "int") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "grp" (MP_TAC o SPEC `P:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP S2B_SPLIT_ISO_INTEGRAL
     (CONJ (CONJUNCT1 th) (CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))))) THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC S2B_FIBRE_COMPONENT THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `v:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SEMILOCAL_INTEGRAL_SET_PRODUCT; IN_ELIM_THM] THEN
  REWRITE_TAC[GSYM S2B_INDICATOR_AND] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    STRIP_TAC THEN X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC `q:B->bool = w0` THENL
     [ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ========================================================================= *)
(* PART I. LS_REGULAR_PAIR: LS_SPLIT_TENSOR with f1 the regular Iwahori      *)
(* function of k at u and Uv the Iwahori group, isomorphisms from            *)
(* LS_SPLIT_ISO; by LS_REGULAR_IWAHORI_SPLIT the function over l is the      *)
(* tensor of the regular Iwahori functions of l on the group.                *)
(* ========================================================================= *)

let LS_REGULAR_PAIR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (u:A->bool) (w0:B->bool) n.
     cbd_cyclic_extension (k,l) h sg /\
     prime_ideal (ring_of_integers k) u /\ ~(u = {ring_0 k}) /\
     prime_fibre (k,l) h u HAS_SIZE extension_degree (k,l) h /\
     w0 IN prime_fibre (k,l) h u
     ==> is_local_test_fn k u (cbd_regular_iwahori k u n) /\
         (!Q. Q IN prime_fibre (k,l) h u
              ==> is_local_test_fn l Q (cbd_regular_iwahori l Q n)) /\
         are_matching_local (k,l) h u sg
           (cbd_fibre_tensor (k,l) h u
              (\Q. if Q = w0 then cbd_regular_iwahori l w0 n
                   else cbd_regular_iwahori l Q 0))
           (\x. Cx(measure_value (local_haar k u) (cbd_iwahori k u) pow
                   (extension_degree (k,l) h - 1)) *
                cbd_regular_iwahori k u n x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
      THEN
  SUBGOAL_THEN `~(?w. prime_fibre (k:A ring,l:B ring) (h:A->B) u = {w})`
  ASSUME_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `w:B->bool` ASSUME_TAC) THEN
    UNDISCH_TAC
     `prime_fibre (k:A ring,l:B ring) (h:A->B) u HAS_SIZE
      extension_degree (k,l) h` THEN
    ASM_REWRITE_TAC[HAS_SIZE; CARD_SING; FINITE_SING] THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN ASM_MESON_TAC[PRIME_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(prime_fibre (k:A ring,l:B ring) (h:A->B) u)`
  ASSUME_TAC THENL [ASM_MESON_TAC[HAS_SIZE]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`]
    LS_SPLIT_ISO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ee:(B->bool)->s2b_lb->s2b_ka`
    (LABEL_TAC "isos") o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(SPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`;
    `ee:(B->bool)->s2b_lb->s2b_ka`; `0`] LS_REGULAR_IWAHORI_SPLIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "tr0" o el 6 o CONJUNCTS) THEN
  MP_TAC(SPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`;
    `ee:(B->bool)->s2b_lb->s2b_ka`; `n:num`] LS_REGULAR_IWAHORI_SPLIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "rinv")
       (CONJUNCTS_THEN2 (LABEL_TAC "r0") (LABEL_TAC "tr"))))))) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN CONJ_TAC THENL
   [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `u:A->bool`; `Q:B->bool`]
      PRIME_FIBRE_NONZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `Q:B->bool`; `n:num`] S2B_REGULAR_IWAHORI) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`;
    `ee:(B->bool)->s2b_lb->s2b_ka`; `w0:B->bool`;
    `cbd_iwahori (k:A ring) u`; `cbd_regular_iwahori (k:A ring) u n`]
   LS_SPLIT_TENSOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC S2B_ARE_MATCHING_LOCAL_EQ THEN
  FIRST_ASSUM(fun th ->
    let c = concl th in
    if fst(dest_const(fst(strip_comb c))) = "are_matching_local"
    then MAP_EVERY EXISTS_TAC [rand(rator c); rand c]
    else failwith "no") THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:((B->bool)->s2b_lb)^2^2` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[cbd_fibre_tensor] THEN
  MATCH_MP_TAC S2B_CPRODUCT_ONE_FACTOR THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!q. q IN prime_fibre (k:A ring,l:B ring) (h:A->B) u
        ==> ring_matrix_map (\y:(B->bool)->s2b_lb. y q)
                            (x:((B->bool)->s2b_lb)^2^2) IN
            group_carrier
             (general_linear_group
               (fraction_ring(adic_completion_ring (ring_of_integers l) q)))`
  (LABEL_TAC "comp") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2B_FIBRE_COMPONENT THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `u:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REMOVE_THEN "tr" (MP_TAC o SPECL
     [`w0:B->bool`;
      `ring_matrix_map (\y:(B->bool)->s2b_lb. y w0)
                       (x:((B->bool)->s2b_lb)^2^2)`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]];
    X_GEN_TAC `q:B->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "tr0" (MP_TAC o SPECL
     [`q:B->bool`;
      `ring_matrix_map (\y:(B->bool)->s2b_lb. y q)
                       (x:((B->bool)->s2b_lb)^2^2)`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    USE_THEN "r0" (fun th -> REWRITE_TAC[th])]);;

(* ========================================================================= *)
(* PART J. LS_SPLIT_SPHERICAL: the partner of a tensor of spherical          *)
(* functions is the product in the spherical Hecke algebra of K_v of the     *)
(* transported components, in any order.                                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Components of GL2 of the fibre ring; the semilocal integral group is a    *)
(* subgroup.                                                                 *)
(* ------------------------------------------------------------------------- *)

let S2B_FIBRE_COMPONENT_HOM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (q:B->bool).
        q IN prime_fibre (k,l) h v
        ==> group_homomorphism
             (general_linear_group(completion_fibre (k,l) h v),
              general_linear_group
               (fraction_ring(adic_completion_ring (ring_of_integers l) q)))
             (ring_matrix_map (\y. y q)
              :((B->bool)->s2b_lb)^2^2->s2b_lb^2^2)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
  REWRITE_TAC[completion_fibre] THEN
  MP_TAC(ISPECL
   [`\P:B->bool. fraction_ring
                  (adic_completion_ring (ring_of_integers (l:B ring)) P)`;
    `{P | prime_ideal (ring_of_integers (l:B ring)) P /\
          IMAGE (h:A->B) v SUBSET P}`;
    `q:B->bool`] RING_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC `(q:B->bool) IN prime_fibre (k:A ring,l:B ring) h v` THEN
  REWRITE_TAC[prime_fibre]);;

let S2B_SEMILOCAL_INTEGRAL_SET_SUBGROUP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k})
        ==> semilocal_integral_set (k,l) h v subgroup_of
            general_linear_group(completion_fibre (k,l) h v)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SEMILOCAL_INTEGRAL_SET_PRODUCT] THEN
  REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2B_FIBRE_COMPONENT_HOM) THEN
  REWRITE_TAC[group_homomorphism] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `q:B->bool`] S2B_LOCAL_INTEGRAL_SET_SUBGROUP) THEN
  REWRITE_TAC[subgroup_of] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The spherical Hecke algebra of GL2(K_v): the indicator of the integral    *)
(* group is its unit; its elements are local test functions; a fold of the   *)
(* Hecke convolution is the fold of cbd_local_convolution                    *)
(* (LS_SPHERICAL_CONVOLUTION).                                               *)
(* ------------------------------------------------------------------------- *)

let S2B_UNIT_SPHERICAL = prove
 (`!(k:A ring) (v:A->bool).
        number_field k /\ prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0 k})
        ==> (\x. if x IN local_integral_set k v then Cx(&1) else Cx(&0)) IN
            cbd_local_spherical k v /\
            (!f. f IN cbd_local_spherical k v
                 ==> hecke_convolution (general_linear_group
                     (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                     ring)) v)):(s2b_ka^2^2)group) (local_integral_set k v)
                       complex_ring f
                       (\x. if x IN local_integral_set k v
                            then Cx(&1) else Cx(&0)) = f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `v:A->bool`] S2B_LOCAL_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `(\x. if x IN local_integral_set (k:A ring) v then Cx(&1) else Cx(&0)) =
    hecke_indicator (general_linear_group (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) v)):(s2b_ka^2^2)group)
        (local_integral_set k v) complex_ring
      (group_id (general_linear_group (fraction_ring(adic_completion_ring
          (ring_of_integers (k:A ring)) v)):(s2b_ka^2^2)group))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[hecke_indicator; DOUBLE_COSET_ID; COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  REWRITE_TAC[cbd_local_spherical] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HECKE_INDICATOR_IN_HECKE_FUNCTIONS THEN
    ASM_REWRITE_TAC[GROUP_ID] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_SIMP_TAC[RIGHT_COSET_ID] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{local_integral_set (k:A ring) v}` THEN
    REWRITE_TAC[FINITE_SING; SUBSET; FORALL_IN_GSPEC; IN_SING] THEN
    X_GEN_TAC `y:s2b_ka^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [s2b_gkv; `local_integral_set (k:A ring) v`;
                   `y:s2b_ka^2^2`] LEFT_COSET_EQ_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[SUBSET];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_CONVOLUTION_RID THEN
    ASM_REWRITE_TAC[]]);;

let S2B_LOCAL_SPHERICAL_TEST_FN = prove
 (`!(k:A ring) (v:A->bool) f.
        number_field k /\ prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0 k}) /\ f IN cbd_local_spherical k v
        ==> is_local_test_fn k v f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_local_spherical] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `v:A->bool`] S2B_LOCAL_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [s2b_gkv; s2b_topkv; `local_integral_set (k:A ring) v`;
    `f:s2b_ka^2^2->complex`] S2B_HECKE_FUNCTIONS_TEST_FN) THEN
  ASM_REWRITE_TAC[S2B_IS_LOCAL_TEST_FN; TOPSPACE_GENERAL_LINEAR_TOPOLOGY]);;

let S2B_SPHERICAL_FOLD = prove
 (`!(k:A ring) (v:A->bool) (y:C->s2b_ka^2^2->complex).
        number_field k /\ prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0 k})
        ==> !ts a. a IN cbd_local_spherical k v /\
                   (!q. MEM q ts ==> y q IN cbd_local_spherical k v)
                   ==> ITLIST (\q acc. hecke_convolution (general_linear_group
                       (fraction_ring(adic_completion_ring (ring_of_integers
                       (k:A ring)) v)):(s2b_ka^2^2)group)
                                         (local_integral_set k v)
                                         complex_ring (y q) acc) ts a =
                       ITLIST (\q acc. cbd_local_convolution k v (y q) acc)
                              ts a /\
                       ITLIST (\q acc. hecke_convolution (general_linear_group
                           (fraction_ring(adic_completion_ring
                           (ring_of_integers (k:A ring)) v)):(s2b_ka^2^2)group)
                                         (local_integral_set k v)
                                         complex_ring (y q) acc) ts a IN
                       cbd_local_spherical k v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ITLIST; MEM] THEN SIMP_TAC[]; ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "ih") THEN REWRITE_TAC[ITLIST; MEM] THEN
  X_GEN_TAC `a:s2b_ka^2^2->complex` THEN STRIP_TAC THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC `a:s2b_ka^2^2->complex`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `(y:C->s2b_ka^2^2->complex) h`;
    `ITLIST (\q acc. hecke_convolution (general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
        v)):(s2b_ka^2^2)group)
                       (local_integral_set k v) complex_ring
                       ((y:C->s2b_ka^2^2->complex) q) acc) t
            (a:s2b_ka^2^2->complex)`] LS_SPHERICAL_CONVOLUTION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2 th)] THEN
                         ACCEPT_TAC(CONJUNCT1 th))]);;

(* ------------------------------------------------------------------------- *)
(* Transport of a spherical function of GL2(L_q) to GL2(K_v) along the       *)
(* completion map K_v -> L_q, for q above v with an isomorphism e: L_q ->    *)
(* K_v that inverts it (LS_SPLIT_ISO, LS_SPLIT_ISO_GROUP): the transported   *)
(* function is spherical, and the completion map inverts e on GL2(L_q).      *)
(* ------------------------------------------------------------------------- *)

let S2B_SPHERICAL_TRANSPORT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (q:B->bool)
    (e:s2b_lb->s2b_ka) (xq:s2b_lb^2^2->complex).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
        q IN prime_fibre (k,l) h v /\
        ring_isomorphism (fraction_ring(adic_completion_ring (ring_of_integers
            (l:B ring)) q),fraction_ring(adic_completion_ring (ring_of_integers
            (k:A ring)) v)) e /\
        (!a. a IN ring_carrier(fraction_ring(adic_completion_ring
            (ring_of_integers (k:A ring)) v)) ==> e((adic_completion_field_hom
            (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) (h:A->B)
            v q) a) = a) /\
        group_isomorphism ((general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
            q)):(s2b_lb^2^2)group),(general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v)):(s2b_ka^2^2)group)) (ring_matrix_map e) /\
        homeomorphic_map ((general_linear_topology
            (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
            q)) (adic_completion_field_topology (ring_of_integers (l:B ring))
            q):(s2b_lb^2^2)topology),(general_linear_topology
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v)) (adic_completion_field_topology (ring_of_integers (k:A ring))
            v):(s2b_ka^2^2)topology)) (ring_matrix_map e) /\
        IMAGE (ring_matrix_map e) (local_integral_set l q) =
        local_integral_set k v /\
        xq IN cbd_local_spherical l q
        ==> (\z. if z IN group_carrier (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v)):(s2b_ka^2^2)group)
                 then xq (ring_matrix_map (adic_completion_field_hom
                     (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
                     (h:A->B) v q) z) else Cx(&0)) IN
            cbd_local_spherical k v /\
            (!m. m IN group_carrier (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers (l:B
                ring)) q)):(s2b_lb^2^2)group)
                 ==> ring_matrix_map e m IN group_carrier (general_linear_group
                     (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                     ring)) v)):(s2b_ka^2^2)group) /\
                     ring_matrix_map (adic_completion_field_hom
                         (ring_of_integers (k:A ring),ring_of_integers (l:B
                         ring)) (h:A->B) v q) (ring_matrix_map e m) = m)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (fst(chop_list 7 ths)) THEN
    LABEL_TAC "eh" (el 7 ths) THEN LABEL_TAC "gi" (el 8 ths) THEN
    LABEL_TAC "ho" (el 9 ths) THEN LABEL_TAC "im" (el 10 ths) THEN
    LABEL_TAC "xq" (el 11 ths)) THEN
  (* the completion map is a ring homomorphism; q is not zero *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `q:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `(q:B->bool) IN prime_fibre (k:A ring,l:B ring) h v` THEN
    ASM_REWRITE_TAC[prime_fibre; IN_ELIM_THM];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
      CONJUNCT1 o CONJUNCT2))] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "sur") (LABEL_TAC "inj")) o
     GEN_REWRITE_RULE I [RING_ISOMORPHISM]) THEN
  (* the completion map is also a right inverse of e *)
  SUBGOAL_THEN
   `!b. b IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers
       (l:B ring)) q)) ==> (adic_completion_field_hom (ring_of_integers (k:A
       ring),ring_of_integers (l:B ring)) (h:A->B) v q) ((e:s2b_lb->s2b_ka) b)
       = b`
  (LABEL_TAC "he") THENL
   [X_GEN_TAC `b:s2b_lb` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(e:s2b_lb->s2b_ka) b IN
        ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers (k:A
        ring)) v))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `fraction_ring(adic_completion_ring (ring_of_integers (l:B
          ring)) q)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "inj" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `fraction_ring(adic_completion_ring (ring_of_integers (k:A
          ring)) v)` THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "eh" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REMOVE_THEN "inj" (K ALL_TAC) THEN REMOVE_THEN "sur" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!m. m IN group_carrier (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
       q)):(s2b_lb^2^2)group)
        ==> ring_matrix_map (e:s2b_lb->s2b_ka) m IN group_carrier
            (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers (k:A ring)) v)):(s2b_ka^2^2)group) /\
            ring_matrix_map (adic_completion_field_hom (ring_of_integers (k:A
                ring),ring_of_integers (l:B ring)) (h:A->B) v q)
                (ring_matrix_map e m) = m`
  (LABEL_TAC "back") THENL
   [X_GEN_TAC `m:s2b_lb^2^2` THEN DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "gi" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL
       [`fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) q)`;
           `\a:s2b_lb. a`; `(adic_completion_field_hom (ring_of_integers (k:A
           ring),ring_of_integers (l:B ring)) (h:A->B) v q)`;
           `e:s2b_lb->s2b_ka`;
        `m:s2b_lb^2^2`] RING_MATRIX_MAP_MAP_COMPATIBLE) THEN
      REWRITE_TAC[RING_MATRIX_MAP_ID] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX]];
    ALL_TAC] THEN
  (* the completion map on the groups: a homomorphism GL2(K_v) -> GL2(L_q)  *)
  (* that carries integral points to integral points                         *)
  MP_TAC(ISPECL [`fraction_ring(adic_completion_ring (ring_of_integers (k:A
      ring)) v)`; `fraction_ring(adic_completion_ring (ring_of_integers (l:B
      ring)) q)`; `(adic_completion_field_hom (ring_of_integers (k:A
      ring),ring_of_integers (l:B ring)) (h:A->B) v q)`]
    (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hc")
    (CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "hmul")))) THEN
  SUBGOAL_THEN
   `!y. y IN local_integral_set (k:A ring) v
        ==> ring_matrix_map (adic_completion_field_hom (ring_of_integers (k:A
            ring),ring_of_integers (l:B ring)) (h:A->B) v q) y IN
            local_integral_set (l:B ring) q`
  (LABEL_TAC "int") THENL
   [USE_THEN "im" (SUBST1_TAC o SYM) THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
    X_GEN_TAC `m:s2b_lb^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `m IN group_carrier (general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
        q)):(s2b_lb^2^2)group)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `q:B->bool`]
        S2B_LOCAL_INTEGRAL_SET_SUBGROUP) THEN
      REWRITE_TAC[subgroup_of; SUBSET] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `prime_ideal (ring_of_integers (l:B ring)) q` ASSUME_TAC THENL
   [UNDISCH_TAC `(q:B->bool) IN prime_fibre (k:A ring,l:B ring) h v` THEN
    SIMP_TAC[prime_fibre; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `v:A->bool`] S2B_LOCAL_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `q:B->bool`] S2B_LOCAL_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  (* xq vanishes off a compact set cq *)
  MP_TAC(ISPECL [s2b_glq; s2b_toplq; `local_integral_set (l:B ring) q`;
                 `xq:s2b_lb^2^2->complex`] S2B_HECKE_FUNCTIONS_TEST_FN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "xq" MP_TAC THEN
    REWRITE_TAC[cbd_local_spherical];
    DISCH_THEN(X_CHOOSE_THEN `cq:s2b_lb^2^2->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "supp")) o CONJUNCT2)] THEN
  CONJ_TAC THENL [ALL_TAC; USE_THEN "back" ACCEPT_TAC] THEN
  REWRITE_TAC[cbd_local_spherical; hecke_functions; IN_ELIM_THM;
              COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    (* invariant on both sides under the integral group *)
    MAP_EVERY X_GEN_TAC [`y:s2b_ka^2^2`; `x:s2b_ka^2^2`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(y:s2b_ka^2^2) IN group_carrier (general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
        v)):(s2b_ka^2^2)group)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [s2b_gkv; `local_integral_set (k:A ring) v`]
        SUBGROUP_OF_IMP_SUBSET) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN
    USE_THEN "xq" (MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
      REWRITE_RULE[cbd_local_spherical; hecke_functions; IN_ELIM_THM]) THEN
    DISCH_THEN(MP_TAC o SPECL
     [`ring_matrix_map (adic_completion_field_hom (ring_of_integers (k:A
         ring),ring_of_integers (l:B ring)) (h:A->B) v q) (y:s2b_ka^2^2)`;
      `ring_matrix_map (adic_completion_field_hom (ring_of_integers (k:A
          ring),ring_of_integers (l:B ring)) (h:A->B) v q) (x:s2b_ka^2^2)`])
          THEN
    ASM_SIMP_TAC[];
    (* supported on finitely many cosets: the support lies in the compact   *)
    (* image of cq                                                           *)
    MP_TAC(ISPECL
     [s2b_gkv; s2b_topkv; `local_integral_set (k:A ring) v`;
      `IMAGE (ring_matrix_map (e:s2b_lb->s2b_ka)) (cq:s2b_lb^2^2->bool)`;
      `\x:s2b_ka^2^2.
          ~((if x IN group_carrier (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
              v)):(s2b_ka^2^2)group)
             then (xq:s2b_lb^2^2->complex) (ring_matrix_map
                 (adic_completion_field_hom (ring_of_integers (k:A
                 ring),ring_of_integers (l:B ring)) (h:A->B) v q) x)
             else Cx(&0)) = Cx(&0))`]
     FINITE_LEFT_COSETS_COMPACT_SUPPORT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC s2b_toplq THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC HOMEOMORPHIC_IMP_CONTINUOUS_MAP THEN
      USE_THEN "ho" ACCEPT_TAC;
      X_GEN_TAC `x:s2b_ka^2^2` THEN
      ASM_CASES_TAC `(x:s2b_ka^2^2) IN group_carrier (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          v)):(s2b_ka^2^2)group)` THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `ring_matrix_map (adic_completion_field_hom (ring_of_integers
          (k:A ring),ring_of_integers (l:B ring)) (h:A->B) v q) (x:s2b_ka^2^2)`
          THEN CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN
        MP_TAC(ISPECL
         [`fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
             v)`; `\a:s2b_ka. a`; `e:s2b_lb->s2b_ka`;
             `(adic_completion_field_hom (ring_of_integers (k:A
             ring),ring_of_integers (l:B ring)) (h:A->B) v q)`;
          `x:s2b_ka^2^2`] RING_MATRIX_MAP_MAP_COMPATIBLE) THEN
        REWRITE_TAC[RING_MATRIX_MAP_ID] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
        MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
        REMOVE_THEN "supp" (MP_TAC o SPEC
          `ring_matrix_map (adic_completion_field_hom (ring_of_integers (k:A
              ring),ring_of_integers (l:B ring)) (h:A->B) v q) (x:s2b_ka^2^2)`)
              THEN
        ASM_SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY]]]]);;

(* ------------------------------------------------------------------------- *)
(* A tensor of spherical functions that is a semilocal test function is in   *)
(* the spherical Hecke algebra of the fibre ring.                            *)
(* ------------------------------------------------------------------------- *)

let S2B_FIBRE_TENSOR_SPHERICAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool)
    (x:(B->bool)->s2b_lb^2^2->complex).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
        (!q. q IN prime_fibre (k,l) h v ==> x q IN cbd_local_spherical l q) /\
        is_semilocal_test_fn (k,l) h v (cbd_fibre_tensor (k,l) h v x)
        ==> cbd_fibre_tensor (k,l) h v x IN cbd_semilocal_spherical (k,l) h v`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (fst(chop_list 5 ths)) THEN
    LABEL_TAC "sph" (el 5 ths) THEN LABEL_TAC "test" (el 6 ths)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    COMPACT_OPEN_SEMILOCAL_INTEGRAL_SET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; STRIP_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    S2B_SEMILOCAL_INTEGRAL_SET_SUBGROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `!y:((B->bool)->s2b_lb)^2^2.
        y IN semilocal_integral_set (k:A ring,l:B ring) h v
        ==> !q. q IN prime_fibre (k,l) h v
                ==> ring_matrix_map (\z. z q) y IN local_integral_set l q`
  (LABEL_TAC "sisq") THENL
   [ASM_SIMP_TAC[SEMILOCAL_INTEGRAL_SET_PRODUCT; IN_ELIM_THM];
    ALL_TAC] THEN
  USE_THEN "test" (MP_TAC o CONJUNCT2 o
    REWRITE_RULE[is_semilocal_test_fn; LET_DEF; LET_END_DEF;
                 TOPSPACE_GENERAL_LINEAR_TOPOLOGY]) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:((B->bool)->s2b_lb)^2^2->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "supp"))) THEN
  REWRITE_TAC[cbd_semilocal_spherical; hecke_functions; IN_ELIM_THM;
              COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[cbd_fibre_tensor];
    MAP_EVERY X_GEN_TAC
     [`y:((B->bool)->s2b_lb)^2^2`; `m:((B->bool)->s2b_lb)^2^2`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(y:((B->bool)->s2b_lb)^2^2) IN group_carrier
        (general_linear_group (completion_fibre (k:A ring,l:B ring) (h:A->B)
        v):(((B->bool)->s2b_lb)^2^2)group)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`(general_linear_group (completion_fibre (k:A ring,l:B ring) (h:A->B)
           v):(((B->bool)->s2b_lb)^2^2)group)`; `semilocal_integral_set (k:A
           ring,l:B ring) h v`]
        SUBGROUP_OF_IMP_SUBSET) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[cbd_fibre_tensor] THEN ASM_SIMP_TAC[GROUP_MUL] THEN
    CONJ_TAC THEN MATCH_MP_TAC CPRODUCT_EQ THEN
    X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `q:B->bool`]
     S2B_FIBRE_COMPONENT_HOM) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (ASSUME_TAC o CONJUNCT2 o CONJUNCT2)) THEN
    ASM_SIMP_TAC[] THEN
    USE_THEN "sph" (MP_TAC o SPEC `q:B->bool`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    REWRITE_TAC[cbd_local_spherical; hecke_functions; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`ring_matrix_map (\z:(B->bool)->s2b_lb. z (q:B->bool))
                       (y:((B->bool)->s2b_lb)^2^2)`;
      `ring_matrix_map (\z:(B->bool)->s2b_lb. z (q:B->bool))
                       (m:((B->bool)->s2b_lb)^2^2)`] o
      CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL
     [`(general_linear_group (completion_fibre (k:A ring,l:B ring) (h:A->B)
         v):(((B->bool)->s2b_lb)^2^2)group)`; `(general_linear_topology
         (completion_fibre (k:A ring,l:B ring) (h:A->B) v) (product_topology
         (prime_fibre (k:A ring,l:B ring) (h:A->B) v) (\P.
         adic_completion_field_topology (ring_of_integers l)
         P)):(((B->bool)->s2b_lb)^2^2)topology)`; `semilocal_integral_set (k:A
         ring,l:B ring) h v`;
      `c:((B->bool)->s2b_lb)^2^2->bool`;
      `\m:((B->bool)->s2b_lb)^2^2.
          ~(cbd_fibre_tensor (k:A ring,l:B ring) h v
              (x:(B->bool)->s2b_lb^2^2->complex) m = Cx(&0))`]
     FINITE_LEFT_COSETS_COMPACT_SUPPORT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `m:((B->bool)->s2b_lb)^2^2` THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    REMOVE_THEN "supp" (MP_TAC o SPEC `m:((B->bool)->s2b_lb)^2^2`) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* LS_SPLIT_SPHERICAL for a family y of functions on GL2(K_v) that is given  *)
(* by equations (so that the tensor rule is applied to a variable): the      *)
(* list qs is replaced by the orbit list CONS w0 ts (the spherical Hecke     *)
(* algebra is commutative: LS_SPHERICAL_CONVOLUTION), the fold with the      *)
(* unit by the fold over BUTLAST with LAST, the Hecke convolutions by        *)
(* cbd_local_convolution; then LS_SPLIT_TENSOR_GENERAL for the               *)
(* transported components.                                                   *)
(* ------------------------------------------------------------------------- *)

let S2B_SPLIT_SPHERICAL_LEMMA = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool)
    (x:(B->bool)->s2b_lb^2^2->complex)
    (y:(B->bool)->s2b_ka^2^2->complex) qs.
     cbd_cyclic_extension (k,l) h sg /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     ~(?w. prime_fibre (k,l) h v = {w}) /\
     (!q. q IN prime_fibre (k,l) h v ==> x q IN cbd_local_spherical l q) /\
     set_of_list qs = prime_fibre (k,l) h v /\
     PAIRWISE (\q q'. ~(q = q')) qs /\
     (!q. q IN prime_fibre (k,l) h v
          ==> y q = (\z. if z IN group_carrier (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
              v)):(s2b_ka^2^2)group)
                         then x q (ring_matrix_map (adic_completion_field_hom
                             (ring_of_integers (k:A ring),ring_of_integers (l:B
                             ring)) (h:A->B) v q) z) else Cx(&0)))
     ==> cbd_local_partner (k,l) h sg v
           (cbd_fibre_tensor (k,l) h v x)
           (ITLIST (\q acc. (hecke_convolution (general_linear_group
               (fraction_ring(adic_completion_ring (ring_of_integers (k:A
               ring)) v)):(s2b_ka^2^2)group) (local_integral_set (k:A ring) v)
               complex_ring) ((y:(B->bool)->s2b_ka^2^2->complex) q) acc) qs
               (\z:s2b_ka^2^2. if z IN local_integral_set (k:A ring) v then
               Cx(&1) else Cx(&0)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (fst(chop_list 4 ths)) THEN
    LABEL_TAC "sph" (el 4 ths) THEN LABEL_TAC "set" (el 5 ths) THEN
    LABEL_TAC "pw" (el 6 ths) THEN LABEL_TAC "ydef" (el 7 ths)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
      THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`]
    LS_SPLIT_ISO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ee:(B->bool)->s2b_lb->s2b_ka`
    (LABEL_TAC "isos") o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(SPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
    `ee:(B->bool)->s2b_lb->s2b_ka`] LS_SPLIT_ISO_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "grp")] THEN
  SUBGOAL_THEN `?w0:B->bool. w0 IN prime_fibre (k:A ring,l:B ring) h v`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MEMBER_NOT_EMPTY; prime_fibre] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
      NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
                 `w0:B->bool`] S2B_FIBRE_ORBIT_LIST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ts:(B->bool)list`
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "setL")
     (CONJUNCTS_THEN2 (LABEL_TAC "pwL") (LABEL_TAC "ord"))))) THEN
  MP_TAC(SPECL [`k:A ring`; `v:A->bool`] S2B_LOCAL_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `v:A->bool`] S2B_UNIT_SPHERICAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rid")) THEN
  (* the transported components are spherical; the completion maps invert   *)
  (* the isomorphisms on the groups                                          *)
  SUBGOAL_THEN
   `!q. q IN prime_fibre (k:A ring,l:B ring) h v
        ==> (y:(B->bool)->s2b_ka^2^2->complex) q IN cbd_local_spherical k v /\
            (!m. m IN group_carrier (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers (l:B
                ring)) q)):(s2b_lb^2^2)group)
                 ==> ring_matrix_map ((ee:(B->bool)->s2b_lb->s2b_ka) q) m IN
                     group_carrier (general_linear_group
                         (fraction_ring(adic_completion_ring (ring_of_integers
                         (k:A ring)) v)):(s2b_ka^2^2)group) /\
                     ring_matrix_map (adic_completion_field_hom
                         (ring_of_integers (k:A ring),ring_of_integers (l:B
                         ring)) (h:A->B) v q) (ring_matrix_map (ee q) m) = m)`
  (fun th ->
     let q = `q:B->bool` in
     let th1 = SPEC q th in
     let a = lhand(concl th1) in
     let th2 = UNDISCH th1 in
     LABEL_TAC "ysph" (GEN q (DISCH a (CONJUNCT1 th2))) THEN
     LABEL_TAC "yback" (GEN q (DISCH a (CONJUNCT2 th2)))) THENL
   [X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
    USE_THEN "ydef" (MP_TAC o SPEC `q:B->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `q:B->bool`;
      `(ee:(B->bool)->s2b_lb->s2b_ka) q`;
      `(x:(B->bool)->s2b_lb^2^2->complex) q`] S2B_SPHERICAL_TRANSPORT) THEN
    ANTS_TAC THENL
     [REMOVE_THEN "isos" (MP_TAC o SPEC `q:B->bool`) THEN
      REMOVE_THEN "grp" (MP_TAC o SPEC `q:B->bool`) THEN
      REMOVE_THEN "sph" (MP_TAC o SPEC `q:B->bool`) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  (* the enumeration qs may be replaced by the orbit list *)
  SUBGOAL_THEN `ITLIST (\q acc. (hecke_convolution (general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
      v)):(s2b_ka^2^2)group) (local_integral_set (k:A ring) v) complex_ring)
      ((y:(B->bool)->s2b_ka^2^2->complex) q) acc) qs (\z:s2b_ka^2^2. if z IN
      local_integral_set (k:A ring) v then Cx(&1) else Cx(&0)) = ITLIST (\q
      acc. (hecke_convolution (general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
      v)):(s2b_ka^2^2)group) (local_integral_set (k:A ring) v) complex_ring)
      ((y:(B->bool)->s2b_ka^2^2->complex) q) acc) (CONS (w0:B->bool) ts)
      (\z:s2b_ka^2^2. if z IN local_integral_set (k:A ring) v then Cx(&1) else
      Cx(&0))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`(hecke_convolution (general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
         v)):(s2b_ka^2^2)group) (local_integral_set (k:A ring) v)
         complex_ring)`; `cbd_local_spherical (k:A ring) v`;
      `y:(B->bool)->s2b_ka^2^2->complex`; `(\z:s2b_ka^2^2. if z IN
          local_integral_set (k:A ring) v then Cx(&1) else Cx(&0))`]
     ITLIST_COMMUTATIVE_SET_OF_LIST_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MAP_EVERY X_GEN_TAC
         [`f1:s2b_ka^2^2->complex`; `f2:s2b_ka^2^2->complex`] THEN
        STRIP_TAC THEN
        MP_TAC(ISPECL
         [`k:A ring`; `v:A->bool`; `f1:s2b_ka^2^2->complex`;
          `f2:s2b_ka^2^2->complex`] LS_SPHERICAL_CONVOLUTION) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[];
          DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2)];
        MAP_EVERY X_GEN_TAC
         [`f1:s2b_ka^2^2->complex`; `f2:s2b_ka^2^2->complex`] THEN
        STRIP_TAC THEN
        MP_TAC(ISPECL
         [`k:A ring`; `v:A->bool`; `f1:s2b_ka^2^2->complex`;
          `f2:s2b_ka^2^2->complex`] LS_SPHERICAL_CONVOLUTION) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[];
          DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2)];
        MAP_EVERY X_GEN_TAC
         [`f1:s2b_ka^2^2->complex`; `f2:s2b_ka^2^2->complex`;
          `f3:s2b_ka^2^2->complex`] THEN
        REWRITE_TAC[cbd_local_spherical] THEN STRIP_TAC THEN
        MATCH_MP_TAC HECKE_CONVOLUTION_ASSOC THEN ASM_REWRITE_TAC[]];
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[GSYM IN_SET_OF_LIST]];
    ALL_TAC] THEN
  (* the fold with the unit as a fold over BUTLAST that starts at LAST *)
  MP_TAC(ISPECL [`(\q acc. (hecke_convolution (general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
      v)):(s2b_ka^2^2)group) (local_integral_set (k:A ring) v) complex_ring)
      ((y:(B->bool)->s2b_ka^2^2->complex) q) acc)`; `(CONS (w0:B->bool) ts)`;
      `(\z:s2b_ka^2^2. if z IN local_integral_set (k:A ring) v then Cx(&1) else
      Cx(&0))`] ITLIST_BUTLAST_LAST) THEN
  REWRITE_TAC[NOT_CONS_NIL] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(y:(B->bool)->s2b_ka^2^2->complex) (LAST (CONS (w0:B->bool) ts)) IN
    cbd_local_spherical (k:A ring) v /\
    (!q. MEM q (BUTLAST (CONS (w0:B->bool) ts)) ==> y q IN cbd_local_spherical
        k v)`
  STRIP_ASSUME_TAC THENL
   [(CONJ_TAC THENL [ALL_TAC; X_GEN_TAC `q:B->bool` THEN DISCH_TAC]) THEN
    USE_THEN "ysph" MATCH_MP_TAC THEN
    USE_THEN "setL" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_SET_OF_LIST] THEN
    ASM_SIMP_TAC[MEM_BUTLAST_LAST; NOT_CONS_NIL];
    ALL_TAC] THEN
  USE_THEN "rid" (MP_TAC o SPEC
   `(y:(B->bool)->s2b_ka^2^2->complex) (LAST (CONS (w0:B->bool) ts))`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  (* Hecke convolutions as convolutions for the measure of matching *)
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `y:(B->bool)->s2b_ka^2^2->complex`]
    S2B_SPHERICAL_FOLD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`BUTLAST (CONS (w0:B->bool) ts)`; `(y:(B->bool)->s2b_ka^2^2->complex) (LAST
       (CONS (w0:B->bool) ts))`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fold" o SYM) ASSUME_TAC) THEN
  (* the tensor rule for the transported components along the orbit list *)
  MP_TAC(SPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
    `ee:(B->bool)->s2b_lb->s2b_ka`; `(CONS (w0:B->bool) ts)`;
    `y:(B->bool)->s2b_ka^2^2->complex`] LS_SPLIT_TENSOR_GENERAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC S2B_LOCAL_SPHERICAL_TEST_FN THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "ysph" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* its function over l is the tensor of the components x q *)
  W(fun (asl,w) ->
     SUBGOAL_THEN
      (mk_eq(rand(lhand(lhand w)),
             `cbd_fibre_tensor (k:A ring,l:B ring) h v
                (x:(B->bool)->s2b_lb^2^2->complex)`))
      SUBST1_TAC) THENL
   [REWRITE_TAC[cbd_fibre_tensor; FUN_EQ_THM] THEN
    X_GEN_TAC `m:((B->bool)->s2b_lb)^2^2` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_matrix_map (\z:(B->bool)->s2b_lb. z (q:B->bool))
                      (m:((B->bool)->s2b_lb)^2^2) IN
      group_carrier (general_linear_group (fraction_ring(adic_completion_ring
          (ring_of_integers (l:B ring)) q)):(s2b_lb^2^2)group)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC S2B_FIBRE_COMPONENT THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `v:A->bool`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "ydef" (MP_TAC o SPEC `q:B->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[] THEN
    USE_THEN "yback" (MP_TAC o SPEC `q:B->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC
     `ring_matrix_map (\z:(B->bool)->s2b_lb. z (q:B->bool))
                      (m:((B->bool)->s2b_lb)^2^2)`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "fold" SUBST1_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[cbd_local_partner] THEN
  MATCH_MP_TAC S2B_FIBRE_TENSOR_SPHERICAL THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* LS_SPLIT_SPHERICAL: the lemma for the family of the transported           *)
(* components.                                                               *)
(* ------------------------------------------------------------------------- *)

let LS_SPLIT_SPHERICAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool)
   (x:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex) qs.
     cbd_cyclic_extension (k,l) h sg /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     ~(?w. prime_fibre (k,l) h v = {w}) /\
     (!Q. Q IN prime_fibre (k,l) h v ==> x Q IN cbd_local_spherical l Q) /\
     set_of_list qs = prime_fibre (k,l) h v /\
     PAIRWISE (\Q Q'. ~(Q = Q')) qs
     ==> cbd_local_partner (k,l) h sg v
           (cbd_fibre_tensor (k,l) h v x)
           (ITLIST
              (\Q acc.
                  hecke_convolution
                    (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
                    (local_integral_set k v) complex_ring
                    (\g. if g IN group_carrier
                                   (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
                         then x Q (ring_matrix_map
                                     (adic_completion_field_hom
                                        (ring_of_integers k,
                                         ring_of_integers l) h v Q) g)
                         else Cx(&0))
                    acc)
              qs
              (\g. if g IN local_integral_set k v
                   then Cx(&1) else Cx(&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
    `x:(B->bool)->s2b_lb^2^2->complex`;
    `\(q:B->bool) (z:s2b_ka^2^2).
        if z IN group_carrier (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
            v)):(s2b_ka^2^2)group)
        then (x:(B->bool)->s2b_lb^2^2->complex) q (ring_matrix_map
            (adic_completion_field_hom (ring_of_integers (k:A
            ring),ring_of_integers (l:B ring)) (h:A->B) v q) z)
        else Cx(&0)`;
    `qs:(B->bool)list`] S2B_SPLIT_SPHERICAL_LEMMA) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* End: the abbreviations of this file go; interface and flag restored.      *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "s2b_ka";;
remove_type_abbrev "s2b_lb";;
the_interface := cbd_split_corollaries_saved_interface;;
type_invention_error := cbd_split_corollaries_saved_tie;;
