(* ========================================================================= *)
(* General Haar theory.                                                      *)
(*                                                                           *)
(* HAAR_INTEGRAL_COSET_AVERAGE.                                              *)
(* For a Haar measure m with measure_value m (group_carrier G) = &1 on       *)
(* a compact topological group G and an open subgroup H, the left            *)
(* cosets of H are finite in number, n = CARD of them is positive,           *)
(* there are representatives r i (i < n), one in each coset, and the         *)
(* integral of every complex function constant on the left cosets of H       *)
(* is Cx(inv(&n)) times the sum of its values at the r i.                    *)
(*                                                                           *)
(* Helpers in themed sections: finiteness of left cosets and coset           *)
(* representatives (COMPACT_TOPOLOGICAL_GROUP_FINITE_LEFT_COSETS,            *)
(* LEFT_COSET_REPRESENTATIVES); vector-valued integrals                      *)
(* (MEASURE_INTEGRAL_INDICATOR_CONST, MEASURE_INTEGRAL_EQ_ON,                *)
(* MEASURE_INTEGRAL_FINITE_PARTITION); Haar measure of left cosets           *)
(* (HAAR_MEASURE_LEFT_COSET).                                                *)
(*                                                                           *)
(* Needs FLT/measureproduct.ml. The real-valued                              *)
(* MEASURE_REAL_INTEGRAL_INDICATOR_CONST after its vector twin; a fourth     *)
(* section with topology and Haar helpers, the uniqueness theorem            *)
(* LEFT_INVARIANT_MEASURE_HAAR_MULTIPLE (Haar measure is unique up to a      *)
(* constant factor) and HAAR_PROD_OF_LEFT_INVARIANT (left invariant measures *)
(* on products with a Haar factor).                                          *)
(*                                                                           *)
(* A fifth section on the modulus haar_modulus (defined in                   *)
(* FLT/measurespace.ml): HAAR_MODULUS_TWISTED, HAAR_MODULUS,                 *)
(* HAAR_MODULUS_RIGHT_MUL, HAAR_MODULUS_UNIQUE, HAAR_MODULUS_ID,             *)
(* HAAR_MODULUS_COMPOSE and HAAR_MODULUS_EQ_1, with the helpers              *)
(* RADON_MEASURE_NULL_BOREL_HULL, PUSHFORWARD_MEASURE_EQ_SELF,               *)
(* LEFT_INVARIANT_MEASURE_PREIMAGE and HAAR_MEASURE_OPEN_FINITE_POS; a sixth *)
(* section with HOMOGENEOUS_INVARIANT_MEASURE_HAAR_MULTIPLE (on a            *)
(* homogeneous space with a compact stabilizer, an invariant measure that is *)
(* finite on compact sets is a multiple of the image of Haar measure under   *)
(* the orbit map), with the generic MEASURE_SCALE_INCREASING_UNIONS_PAIR,    *)
(* PROD_MEASURE_SWAP_PREIMAGE and PROD_MEASURE_SECTIONS_SCALE.               *)
(*                                                                           *)
(* In the fifth section, after HAAR_MODULUS_EQ_1:                            *)
(* HAAR_MEASURE_PUSHFORWARD_INVOLUTIVE_EQ_SELF (a continuous involutive      *)
(* automorphism preserves a Haar measure).                                   *)
(* ========================================================================= *)
(* Pruned for this repository: 34 of the 37 theorems of this file are kept.  *)

needs "FLT/measureintegral.ml";;
needs "FLT/measureproduct.ml";;

(* ------------------------------------------------------------------------- *)
(* Finiteness of left cosets; coset representatives.                         *)
(* ------------------------------------------------------------------------- *)

let LEFT_COSET_REPRESENTATIVES = prove
 (`!G (H:A->bool).
        H subgroup_of G /\ FINITE {left_coset G x H |x| x IN group_carrier G}
        ==> ?r. 0 < CARD {left_coset G x H |x| x IN group_carrier G} /\
                (!i. i < CARD {left_coset G x H |x| x IN group_carrier G}
                     ==> r i IN group_carrier G) /\
                (!v. v IN group_carrier G
                     ==> ?i. i < CARD {left_coset G x H |x|
                                       x IN group_carrier G} /\
                             group_mul G (group_inv G (r i)) v IN H) /\
                (!i j. i < CARD {left_coset G x H |x| x IN group_carrier G} /\
                       j < CARD {left_coset G x H |x| x IN group_carrier G} /\
                       group_mul G (group_inv G (r i)) (r j) IN H
                       ==> i = j)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `C = {left_coset G x H |x| (x:A) IN group_carrier G}` THEN
  ABBREV_TAC `n = CARD(C:(A->bool)->bool)` THEN
  MP_TAC(ISPECL [`C:(A->bool)->bool`; `n:num`] HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->A->bool`
    (CONJUNCTS_THEN2 (LABEL_TAC "in") (LABEL_TAC "un"))) THEN
  SUBGOAL_THEN
   `!i. (i:num) < n ==> ?x:A. x IN group_carrier G /\ f i = left_coset G x H`
  MP_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "in" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "C" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num->A` (LABEL_TAC "r") o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  EXISTS_TAC `r:num->A` THEN
  SUBGOAL_THEN `!x:A. x IN group_carrier G ==> left_coset G x H IN C`
  ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[LT_NZ] THEN EXPAND_TAC "n" THEN ASM_SIMP_TAC[CARD_EQ_0] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `left_coset G (group_id G) (H:A->bool)` THEN
    ASM_SIMP_TAC[GROUP_ID];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "r" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    X_GEN_TAC `v:A` THEN DISCH_TAC THEN
    USE_THEN "un" (MP_TAC o SPEC `left_coset G (v:A) H`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC o
               GEN_REWRITE_RULE I [EXISTS_UNIQUE]) THEN
    EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "r" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `H:A->bool`; `(r:num->A) i`; `v:A`]
                  LEFT_COSET_EQ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    UNDISCH_TAC `(f:num->A->bool) i = left_coset G v H` THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    USE_THEN "r" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "r" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `H:A->bool`; `(r:num->A) i`; `(r:num->A) j`]
                  LEFT_COSET_EQ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "un" (MP_TAC o SPEC `(f:num->A->bool) i`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Integrals of indicator-type and step functions.                           *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRAL_INDICATOR_CONST = prove
 (`!m s (c:real^N).
        s IN measure_finite m
        ==> measure_integrable m (\x:A. if x IN s then c else vec 0) /\
            measure_integral m (\x:A. if x IN s then c else vec 0) =
            measure_value m s % c`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `measure_real_integrable m (\x:A. if x IN s then &1 else &0) /\
    measure_real_integral m (\x:A. if x IN s then &1 else &0) =
    measure_value m s`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`m:A measure_space`; `\x:A. (&0:real)`; `s:A->bool`;
                   `&1:real`] MEASURE_REAL_INTEGRAL_POS_STEP) THEN
    ASM_REWRITE_TAC[MEASURE_REAL_INTEGRAL_ZERO; REAL_LE_REFL; REAL_LT_01;
                    REAL_ADD_LID; REAL_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. (\x:A. (if x IN s then c else vec 0:real^N)$i) =
        (\x. c$i * (if x IN s then &1 else &0))`
  ASSUME_TAC THENL
   [GEN_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN
    REWRITE_TAC[VEC_COMPONENT; REAL_MUL_RID; REAL_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integrable m (\x:A. if x IN s then c else vec 0:real^N)`
  ASSUME_TAC THENL
   [REWRITE_TAC[measure_integrable] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_EQ_COMPONENTS; MEASURE_REAL_INTEGRAL_LMUL;
               VECTOR_MUL_COMPONENT] THEN
  REWRITE_TAC[REAL_MUL_AC]);;

let MEASURE_REAL_INTEGRAL_INDICATOR_CONST = prove
 (`!m s (c:real).
        s IN measure_finite m
        ==> measure_real_integrable m (\x:A. if x IN s then c else &0) /\
            measure_real_integral m (\x:A. if x IN s then c else &0) =
            c * measure_value m s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. (&0:real)`; `s:A->bool`;
                 `&1:real`] MEASURE_REAL_INTEGRAL_POS_STEP) THEN
  ASM_REWRITE_TAC[MEASURE_REAL_INTEGRAL_ZERO; REAL_LE_REFL; REAL_LT_01;
                  REAL_ADD_LID; REAL_MUL_LID] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. if x IN s then &1 else (&0:real)`;
                 `c:real`] MEASURE_REAL_INTEGRAL_LMUL) THEN
  ASM_REWRITE_TAC[COND_RAND; REAL_MUL_RID; REAL_MUL_RZERO]);;

let MEASURE_INTEGRAL_EQ_ON = prove
 (`!m (f:A->real^N) g.
        (!x. x IN measure_carrier m ==> f x = g x)
        ==> (measure_integrable m f <=> measure_integrable m g) /\
            measure_integral m f = measure_integral m g`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. (measure_real_integrable m (\x:A. (f:A->real^N) x$i) <=>
         measure_real_integrable m (\x. (g:A->real^N) x$i)) /\
        measure_real_integral m (\x. f x$i) =
        measure_real_integral m (\x. g x$i)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[measure_integrable; measure_integral]);;

(* ------------------------------------------------------------------------- *)
(* Haar measure of left cosets of an open subgroup; averaging over           *)
(* the cosets of an open subgroup of a compact group.                        *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_LEFT_COSET = prove
 (`!G (top:A topology) m h a.
        haar_measure G top m /\ h subgroup_of G /\ open_in top h /\
        a IN group_carrier G
        ==> left_coset G a h IN measure_sets m /\
            measure_value m (left_coset G a h) = measure_value m h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[haar_measure] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [left_invariant_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [topological_group])
  THEN SUBGOAL_THEN `open_in top (left_coset G (a:A) h)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `top:A topology`; `a:A`; `h:A->bool`]
                  OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `!s:A->bool. borel_in top s ==> s IN measure_sets m` THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[OPEN_IMP_BOREL_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN `left_coset G (a:A) h SUBSET group_carrier G` ASSUME_TAC THENL
   [REWRITE_TAC[LEFT_COSET_AS_IMAGE; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[GROUP_MUL; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN measure_carrier m /\
         group_mul G a x IN left_coset G a h} = (h:A->bool)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    X_GEN_TAC `x:A` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC `(x:A) IN group_carrier G` THENL
     [ASM_SIMP_TAC[IN_LEFT_COSET; GROUP_MUL; GROUP_MUL_ASSOC; GROUP_INV;
                   GROUP_MUL_LINV; GROUP_MUL_LID];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier G /\
         group_mul G a x IN left_coset G a h} = (h:A->bool)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    X_GEN_TAC `x:A` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC `(x:A) IN group_carrier G` THENL
     [ASM_SIMP_TAC[IN_LEFT_COSET; GROUP_MUL; GROUP_MUL_ASSOC; GROUP_INV;
                   GROUP_MUL_LINV; GROUP_MUL_LID];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`group_mul G (a:A)`; `group_carrier G:A->bool`;
                 `m:A measure_space`] PUSHFORWARD_MEASURE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  UNDISCH_TAC
   `!a:A. a IN group_carrier G
          ==> pushforward_measure (group_mul G a) (group_carrier G) m = m` THEN
  DISCH_THEN(MP_TAC o C MATCH_MP (ASSUME `(a:A) IN group_carrier G`)) THEN
  DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(MP_TAC o C AP_THM `left_coset G (a:A) h` o CONJUNCT2 o
             CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Uniqueness of Haar measure up to a constant factor; left invariant        *)
(* measures on products with a Haar factor.                                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Topology: right sections of compact sets, Borel superlevel sets and       *)
(* preimages.                                                                *)
(* ------------------------------------------------------------------------- *)

let COMPACT_IN_TOPOLOGICAL_GROUP_RIGHT_SECTION = prove
 (`!G (top:A topology) k x.
        topological_group G top /\ compact_in top k /\ x IN group_carrier G
        ==> {y | y IN group_carrier G /\ group_mul G y x IN k} =
            IMAGE (\z. group_mul G z (group_inv G x)) k /\
            compact_in top {y | y IN group_carrier G /\ group_mul G y x IN k}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
  SUBGOAL_THEN `(k:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`top:A topology`; `k:A->bool`]
      COMPACT_IN_SUBSET_TOPSPACE) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{y | y IN group_carrier G /\ group_mul G y x IN k} =
    IMAGE (\z. group_mul G z (group_inv G x)) (k:A->bool)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `y:A` THEN
    REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC `group_mul G y (x:A)` THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GSYM GROUP_MUL_ASSOC;
                   GROUP_MUL_RINV; GROUP_MUL_RID];
      DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(z:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GSYM GROUP_MUL_ASSOC;
                   GROUP_MUL_LINV; GROUP_MUL_RID]];
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST] THEN
    ASM_SIMP_TAC[GROUP_INV]]);;

let BOREL_IN_CONTINUOUS_MAP_SUPERLEVEL = prove
 (`!top (top':B topology) (f:A->B) (h:B->real) t.
        continuous_map (top,top') f /\
        borel_in top' {z | z IN topspace top' /\ t < h z}
        ==> borel_in top {x | x IN topspace top /\ t < h(f x)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`top:A topology`; `top':B topology`; `f:A->B`;
                 `{z | z IN topspace top' /\ t < (h:B->real) z}`]
    BOREL_IN_CONTINUOUS_MAP_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [continuous_map]) THEN
  MESON_TAC[]);;

let BOREL_IN_PREIMAGE_BOREL_CLOSED = prove
 (`!top0 (top:A topology) (phi1:B->A) phi2 e k.
        continuous_map (top0,top) phi1 /\ continuous_map (top0,top) phi2 /\
        borel_in top e /\ closed_in top k
        ==> borel_in top0 {z | z IN topspace top0 /\ phi1 z IN e /\
                               phi2 z IN k}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{z | z IN topspace top0 /\ (phi1:B->A) z IN e /\ (phi2:B->A) z IN k} =
    {z | z IN topspace top0 /\ phi1 z IN e} INTER
    {z | z IN topspace top0 /\ phi2 z IN k}`
  SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC BOREL_IN_INTER THEN CONJ_TAC THENL
   [MATCH_MP_TAC BOREL_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
    MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[]]);;

(* OPEN_MAP_SIGMA_COMPACT_GROUP_EPIMORPHISM (open mapping theorem, with a
   Hausdorff source). A continuous epimorphism from a sigma
   compact locally compact Hausdorff group onto a locally compact Hausdorff
   group is an open map (by Baire category; the compact case is
   OPEN_MAP_COMPACT_GROUP_EPIMORPHISM in FLT/twtower.ml). *)
let OPEN_MAP_SIGMA_COMPACT_GROUP_EPIMORPHISM =
  let hm_o_nbhd = prove
   (`!G (top:A topology) u.
       topological_group G top /\ locally_compact_space top /\
       hausdorff_space top /\ open_in top u /\ group_id G IN u
       ==> ?w v. open_in top w /\ compact_in top v /\ group_id G IN w /\
                 w SUBSET v /\
                 (!x y. x IN v /\ y IN v
                        ==> group_mul G (group_inv G x) y IN u)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `topspace top = group_carrier(G:A group)` ASSUME_TAC THENL
     [ASM_MESON_TAC[topological_group]; ALL_TAC] THEN
    SUBGOAL_THEN
     `continuous_map (prod_topology top top,top)
        (\z:A#A. group_mul G (group_inv G (FST z)) (SND z))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_SND] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_FST];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `open_in (prod_topology top top)
        {z | z IN topspace (prod_topology top top) /\
             (\z:A#A. group_mul G (group_inv G (FST z)) (SND z)) z IN u}`
    MP_TAC THENL
     [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[OPEN_IN_PROD_TOPOLOGY_ALT] THEN
    DISCH_THEN(MP_TAC o SPECL [`group_id G:A`; `group_id G:A`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[IN_ELIM_THM; TOPSPACE_PROD_TOPOLOGY; IN_CROSS; FST; SND;
                   GROUP_ID; GROUP_INV_ID; GROUP_MUL_LID];
      ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:A->bool`; `b:A->bool`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `regular_space (top:A topology)` ASSUME_TAC THENL
     [ASM_MESON_TAC[LOCALLY_COMPACT_HAUSDORFF_IMP_REGULAR_SPACE]; ALL_TAC] THEN
    MP_TAC(ISPEC `top:A topology`
      LOCALLY_COMPACT_REGULAR_SPACE_NEIGHBOURHOOD_BASE) THEN
    ASM_REWRITE_TAC[NEIGHBOURHOOD_BASE_OF] THEN
    DISCH_THEN(MP_TAC o SPECL [`a INTER b:A->bool`; `group_id G:A`]) THEN
    ASM_SIMP_TAC[OPEN_IN_INTER; IN_INTER] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:A->bool` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:A->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_PAIR_THM; IN_CROSS;
                                IN_ELIM_THM; IN_INTER; FST; SND]) THEN
    ASM_MESON_TAC[]) in
  let hm_o_cover = prove
   (`!G (top:A topology) k w.
       topological_group G top /\ COUNTABLE k /\
       (!c. c IN k ==> compact_in top c) /\ UNIONS k = topspace top /\
       open_in top w /\ group_id G IN w
       ==> ?d. COUNTABLE d /\ d SUBSET group_carrier G /\
               group_carrier G SUBSET UNIONS {left_coset G g w | g IN d}`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `topspace top = group_carrier(G:A group)` ASSUME_TAC THENL
     [ASM_MESON_TAC[topological_group]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!c. c IN k ==> ?e. FINITE e /\ e SUBSET c /\
                         c SUBSET UNIONS {left_coset G (g:A) w | g IN e}`
    MP_TAC THENL
     [X_GEN_TAC `c:A->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `compact_in top (c:A->bool)` MP_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[compact_in] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (MP_TAC o SPEC `{left_coset G (g:A) w | g IN c}`)) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[FORALL_IN_GSPEC; UNIONS_GSPEC; SUBSET; IN_ELIM_THM] THEN
        CONJ_TAC THENL
         [ASM_MESON_TAC[OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES; SUBSET];
          X_GEN_TAC `x:A` THEN DISCH_TAC THEN EXISTS_TAC `x:A` THEN
          ASM_REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
          EXISTS_TAC `group_id G:A` THEN ASM_REWRITE_TAC[] THEN
          CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_RID THEN
          ASM SET_TAC[]];
        REWRITE_TAC[SIMPLE_IMAGE; EXISTS_FINITE_SUBSET_IMAGE] THEN MESON_TAC[]];
      ALL_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
    REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `e:(A->bool)->(A->bool)` THEN DISCH_TAC THEN
    EXISTS_TAC `UNIONS (IMAGE (e:(A->bool)->(A->bool)) k)` THEN
    SUBGOAL_THEN `!x:A. x IN group_carrier G ==> ?c. c IN k /\ x IN c`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC COUNTABLE_UNIONS THEN
      ASM_SIMP_TAC[COUNTABLE_IMAGE; FORALL_IN_IMAGE; FINITE_IMP_COUNTABLE];
      REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_IMAGE] THEN ASM SET_TAC[];
      RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; UNIONS_GSPEC; IN_ELIM_THM]) THEN
      REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIONS;
                  EXISTS_IN_IMAGE] THEN
      ASM_MESON_TAC[]]) in
  let hm_o_baire = prove
   (`!top:A topology g.
       locally_compact_space top /\ hausdorff_space top /\
       ~(topspace top = {}) /\ COUNTABLE g /\
       (!t. t IN g ==> closed_in top t) /\ UNIONS g = topspace top
       ==> ?t. t IN g /\ ~(top interior_of t = {})`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`top:A topology`; `g:(A->bool)->bool`]
      BAIRE_CATEGORY_ALT) THEN
    ASM_REWRITE_TAC[INTERIOR_OF_TOPSPACE] THEN ASM_MESON_TAC[]) in
  let hm_o_alg = prove
   (`!G g a b:A.
       g IN group_carrier G /\ a IN group_carrier G /\ b IN group_carrier G
       ==> group_mul G (group_inv G (group_mul G g a)) (group_mul G g b) =
           group_mul G (group_inv G a) b`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV; GROUP_MUL] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL] THEN
    AP_TERM_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID; GROUP_INV]) in
  let hm_o_idnbhd = prove
   (`!(G:A group) (top:A topology) (H:B group) (top':B topology) (f:A->B) k u.
      topological_group G top /\ topological_group H top' /\
      locally_compact_space top /\ hausdorff_space top /\
      COUNTABLE k /\ (!c. c IN k ==> compact_in top c) /\
      UNIONS k = topspace top /\
      locally_compact_space top' /\ hausdorff_space top' /\
      group_epimorphism (G,H) f /\ continuous_map (top,top') f /\
      open_in top u /\ group_id G IN u
      ==> ?t. open_in top' t /\ group_id H IN t /\ t SUBSET IMAGE f u`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `topspace top = group_carrier(G:A group) /\
                  topspace top' = group_carrier(H:B group)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[topological_group]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_epimorphism]) THEN
    SUBGOAL_THEN `!y:A. y IN group_carrier G ==> (f:A->B) y IN group_carrier H`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!c e:A. c IN group_carrier G /\ e IN group_carrier G
              ==> group_mul H (group_inv H (f c)) (f e) =
                  (f:A->B) (group_mul G (group_inv G c) e)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism (G,H) (f:A->B)` THEN
      REWRITE_TAC[group_homomorphism] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_INV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:A->bool`] hm_o_nbhd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `w:A->bool`
      (X_CHOOSE_THEN `v:A->bool` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `k:(A->bool)->bool`;
                   `w:A->bool`] hm_o_cover) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(v:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[COMPACT_IN_SUBSET_TOPSPACE]; ALL_TAC] THEN
    SUBGOAL_THEN `!g:A. left_coset G g w SUBSET left_coset G g v`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[LEFT_COSET_AS_IMAGE; IMAGE_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!g. g IN d ==> compact_in top' (IMAGE (f:A->B) (left_coset G g v))`
    ASSUME_TAC THENL
     [X_GEN_TAC `g:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(g:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
      ASM_REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN
      MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS;
                    HOMEOMORPHIC_IMP_CONTINUOUS_MAP];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`top':B topology`;
      `{IMAGE (f:A->B) (left_coset G g v) | g IN d}`] hm_o_baire) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FORALL_IN_GSPEC] THEN REPEAT CONJ_TAC THENL
       [MESON_TAC[GROUP_ID; NOT_IN_EMPTY];
        ASM_SIMP_TAC[SIMPLE_IMAGE; COUNTABLE_IMAGE];
        ASM_SMT_TAC[COMPACT_IN_IMP_CLOSED_IN];
        MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
         [REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC] THEN
          ASM_SMT_TAC[COMPACT_IN_SUBSET_TOPSPACE];
          REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM] THEN
          X_GEN_TAC `y:B` THEN DISCH_TAC THEN
          SUBGOAL_THEN `?x:A. x IN group_carrier G /\ (f:A->B) x = y`
          STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[IN_IMAGE]; ALL_TAC] THEN
          SUBGOAL_THEN `?g:A. g IN d /\ x IN left_coset G g w`
          STRIP_ASSUME_TAC THENL
           [UNDISCH_TAC
             `group_carrier G SUBSET
              UNIONS {left_coset G (g:A) w | g IN d}` THEN
            REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM] THEN ASM_SMT_TAC[];
            ALL_TAC] THEN
          EXISTS_TAC `g:A` THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "y" THEN
          MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SMT_TAC[SUBSET]]];
      ALL_TAC] THEN
    REWRITE_TAC[EXISTS_IN_GSPEC] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(g:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    ABBREV_TAC `t0 = top' interior_of (IMAGE (f:A->B) (left_coset G g v))` THEN
    SUBGOAL_THEN
     `open_in top' (t0:B->bool) /\ t0 SUBSET IMAGE (f:A->B) (left_coset G g v)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "t0" THEN REWRITE_TAC[OPEN_IN_INTERIOR_OF; INTERIOR_OF_SUBSET];
      ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `z:B` o
      GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
    SUBGOAL_THEN `?a:A. a IN v /\ z = (f:A->B) (group_mul G g a)`
    (X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THENL
     [UNDISCH_TAC `(z:B) IN t0` THEN
      UNDISCH_TAC `(t0:B->bool) SUBSET IMAGE (f:A->B) (left_coset G g v)` THEN
      REWRITE_TAC[LEFT_COSET_AS_IMAGE; SUBSET; IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(a:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `(f:A->B) (group_mul G g a) IN group_carrier H` ASSUME_TAC
    THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    EXISTS_TAC `left_coset H (group_inv H ((f:A->B) (group_mul G g a))) t0` THEN
    ASM_SIMP_TAC[OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES; GROUP_INV] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
      EXISTS_TAC `(f:A->B) (group_mul G g a)` THEN
      CONJ_TAC THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_LINV;
                      ALL_TAC] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; LEFT_COSET_AS_IMAGE; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?b:A. b IN v /\ y = (f:A->B) (group_mul G g b)`
    (X_CHOOSE_THEN `b:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THENL
     [UNDISCH_TAC `(y:B) IN t0` THEN
      UNDISCH_TAC `(t0:B->bool) SUBSET IMAGE (f:A->B) (left_coset G g v)` THEN
      REWRITE_TAC[LEFT_COSET_AS_IMAGE; SUBSET; IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(b:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `group_mul G (group_inv G a) (b:A)` THEN
    ASM_SIMP_TAC[hm_o_alg; GROUP_MUL]) in
  let hm_o_transl = prove
   (`!G (top:A topology) H (top':B topology) f.
       topological_group G top /\ topological_group H top' /\
       group_homomorphism (G,H) f /\
       (!u. open_in top u /\ group_id G IN u
            ==> ?t. open_in top' t /\ group_id H IN t /\ t SUBSET IMAGE f u)
       ==> open_map (top,top') f`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `topspace top = group_carrier(G:A group) /\
                  topspace top' = group_carrier(H:B group)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[topological_group]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    SUBGOAL_THEN `!y:A. y IN group_carrier G ==> (f:A->B) y IN group_carrier H`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[open_map] THEN X_GEN_TAC `u:A->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
    ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
      `left_coset G (group_inv G x) (u:A->bool)`) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES; GROUP_INV] THEN
      REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN EXISTS_TAC `x:A` THEN
      ASM_SIMP_TAC[GROUP_MUL_LINV];
      DISCH_THEN(X_CHOOSE_THEN `t:B->bool` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC `left_coset H ((f:A->B) x) t` THEN
    ASM_SIMP_TAC[OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES] THEN CONJ_TAC THENL
     [REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
      EXISTS_TAC `group_id H:B` THEN ASM_SIMP_TAC[GROUP_MUL_RID];
      REWRITE_TAC[SUBSET; LEFT_COSET_AS_IMAGE; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(z:B) IN IMAGE f (left_coset G (group_inv G x) (u:A->bool))`
      MP_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:A` (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC))) THEN
      EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(a:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_RINV;
                   GROUP_MUL_LID]]) in
  prove
   (`!(G:A group) (top:A topology) (H:B group) (top':B topology) (f:A->B).
      topological_group G top /\ topological_group H top' /\
      locally_compact_space top /\ hausdorff_space top /\
      (?k. COUNTABLE k /\ (!c. c IN k ==> compact_in top c) /\
           UNIONS k = topspace top) /\
      locally_compact_space top' /\ hausdorff_space top' /\
      group_epimorphism (G,H) f /\ continuous_map (top,top') f
      ==> open_map (top,top') f`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC hm_o_transl THEN
    MAP_EVERY EXISTS_TAC [`G:A group`; `H:B group`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[group_epimorphism]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `H:B group`;
                   `top':B topology`; `f:A->B`; `k:(A->bool)->bool`;
                   `u:A->bool`] hm_o_idnbhd) THEN
    ASM_REWRITE_TAC[]);;

(* OPEN_MAP_SIGMA_COMPACT_GROUP_HOMOMORPHISM_OPEN_IMAGE: the open mapping
   theorem for a continuous homomorphism with open image (the form used by
   the quotient Haar measure of an open image). *)
let OPEN_MAP_SIGMA_COMPACT_GROUP_HOMOMORPHISM_OPEN_IMAGE = prove
 (`!(G:A group) (top:A topology) (H:B group) (top':B topology) (f:A->B).
    topological_group G top /\ topological_group H top' /\
    locally_compact_space top /\ hausdorff_space top /\
    (?k. COUNTABLE k /\ (!c. c IN k ==> compact_in top c) /\
         UNIONS k = topspace top) /\
    locally_compact_space top' /\ hausdorff_space top' /\
    group_homomorphism (G,H) f /\ continuous_map (top,top') f /\
    open_in top' (IMAGE f (group_carrier G))
    ==> open_map (top,top') f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `topspace top = group_carrier(G:A group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[topological_group]; ALL_TAC] THEN
  ABBREV_TAC `s = IMAGE (f:A->B) (group_carrier G)` THEN
  SUBGOAL_THEN `(s:B->bool) subgroup_of H` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `G:A group` THEN ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN `open_map (top,subtopology top' s) (f:A->B)` MP_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[OPEN_MAP_IN_SUBTOPOLOGY]] THEN
  MATCH_MP_TAC OPEN_MAP_SIGMA_COMPACT_GROUP_EPIMORPHISM THEN
  MAP_EVERY EXISTS_TAC [`G:A group`; `subgroup_generated H (s:B->bool)`] THEN
  ASM_SIMP_TAC[TOPOLOGICAL_GROUP_SUBGROUP; HAUSDORFF_SPACE_SUBTOPOLOGY;
               LOCALLY_COMPACT_SPACE_OPEN_SUBSET; SUBSET_REFL;
               GROUP_EPIMORPHISM_INTO_SUBGROUP_EQ;
               CONTINUOUS_MAP_INTO_SUBTOPOLOGY] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Haar measures: translates, open sets, right sections; the uniqueness      *)
(* theorem.                                                                  *)
(* ------------------------------------------------------------------------- *)

let LEFT_INVARIANT_MEASURE_TRANSLATE = prove
 (`!G (m:A measure_space) a s.
        left_invariant_measure G m /\ a IN group_carrier G /\
        s SUBSET group_carrier G
        ==> (left_coset G a s IN measure_sets m <=> s IN measure_sets m) /\
            (left_coset G a s IN measure_finite m <=>
             s IN measure_finite m) /\
            measure_value m (left_coset G a s) = measure_value m s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[left_invariant_measure] THEN STRIP_TAC THEN
  SUBGOAL_THEN `left_coset G (a:A) s SUBSET group_carrier G` ASSUME_TAC THENL
   [REWRITE_TAC[LEFT_COSET_AS_IMAGE; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[GROUP_MUL; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier G /\
         group_mul G a x IN left_coset G a s} = (s:A->bool)`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    X_GEN_TAC `x:A` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC `(x:A) IN group_carrier G` THENL
     [ASM_SIMP_TAC[IN_LEFT_COSET; GROUP_MUL; GROUP_MUL_ASSOC; GROUP_INV;
                   GROUP_MUL_LINV; GROUP_MUL_LID];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`group_mul G (a:A)`; `group_carrier G:A->bool`;
                 `m:A measure_space`] PUSHFORWARD_MEASURE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(a:A) IN group_carrier G`)) THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let th1,th23 = CONJ_PAIR th in
    let th2,th3 = CONJ_PAIR th23 in
    let tm = `left_coset G (a:A) s` in
    let inn = mk_comb(`(IN):(A->bool)->((A->bool)->bool)->bool`,tm) in
    MP_TAC(CONJ (AP_TERM inn th1) (CONJ (AP_TERM inn th2) (AP_THM th3 tm))))
  THEN ASM_REWRITE_TAC[IN_ELIM_THM]);;

let HAAR_MEASURE_OPEN_POS = prove
 (`!G (top:A topology) (m:A measure_space) u.
        haar_measure G top m /\ open_in top u /\ ~(u = {})
        ==> ~measure_null m u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[haar_measure] THEN STRIP_TAC THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [topological_group]) THEN
  SUBGOAL_THEN `(u:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[OPEN_IN_SUBSET]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `z:A` o
    GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  SUBGOAL_THEN `(z:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> open_in top (left_coset G (group_mul G g (group_inv G z)) u) /\
            measure_null m (left_coset G (group_mul G g (group_inv G z)) u) /\
            (g:A) IN left_coset G (group_mul G g (group_inv G z)) u`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `group_mul G (g:A) (group_inv G z) IN group_carrier G`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES];
      MP_TAC(ISPECL [`G:A group`; `m:A measure_space`;
                     `group_mul G g (group_inv G z):A`; `u:A->bool`]
                    LEFT_INVARIANT_MEASURE_TRANSLATE) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REWRITE_TAC[measure_null] THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[measure_null];
      REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN EXISTS_TAC `z:A` THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_RID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. compact_in top k ==> measure_null m (k:A->bool)`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:A->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [compact_in]) THEN
    DISCH_THEN(MP_TAC o SPEC
     `IMAGE (\g. left_coset G (group_mul G g (group_inv G z)) u)
            (k:A->bool)` o CONJUNCT2) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FORALL_IN_IMAGE; UNIONS_IMAGE; SUBSET; IN_ELIM_THM] THEN
      ASM_SMT_TAC[compact_in; SUBSET];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC MEASURE_NULL_SUBSET THEN EXISTS_TAC `UNIONS v:A->bool` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `!s:A->bool. s IN v ==> measure_null m s` MP_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(s:A->bool) IN
        IMAGE (\g. left_coset G (group_mul G g (group_inv G z)) u) k`
      MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[compact_in; SUBSET];
      ALL_TAC] THEN
    UNDISCH_TAC `FINITE (v:(A->bool)->bool)` THEN
    SPEC_TAC(`v:(A->bool)->bool`,`v:(A->bool)->bool`) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    SIMP_TAC[UNIONS_0; UNIONS_INSERT; MEASURE_NULL_EMPTY; IN_INSERT] THEN
    MESON_TAC[MEASURE_NULL_UNION];
    ALL_TAC] THEN
  MP_TAC(ASSUME
   `!u b. open_in top u /\
          (u IN measure_finite m ==> b < measure_value m u)
          ==> ?k. compact_in top k /\ k SUBSET u /\
                  b < measure_value m (k:A->bool)`) THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[OPEN_IN_TOPSPACE] o
             SPECL [`topspace top:A->bool`; `&0:real`]) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `~measure_null m (group_carrier G:A->bool)` THEN
    REWRITE_TAC[measure_null; DE_MORGAN_THM] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `group_carrier G:A->bool`]
                  MEASURE_VALUE_POS) THEN
    ASM_CASES_TAC `group_carrier G IN measure_finite (m:A measure_space)` THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `measure_null m (k:A->bool)` MP_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[measure_null] THEN STRIP_TAC THEN ASM_REAL_ARITH_TAC);;

let LEFT_INVARIANT_MEASURE_REAL_INTEGRAL = prove
 (`!G (m:A measure_space) a h.
        left_invariant_measure G m /\ a IN group_carrier G
        ==> (measure_real_integrable m (\x. h(group_mul G a x)) <=>
             measure_real_integrable m h) /\
            measure_real_integral m (\x. h(group_mul G a x)) =
            measure_real_integral m h`,
  REWRITE_TAC[left_invariant_measure] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`group_mul G (a:A)`; `group_carrier G:A->bool`;
                 `m:A measure_space`; `h:A->real`]
    MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN
  REWRITE_TAC[o_DEF] THEN MESON_TAC[]);;

let RADON_MEASURE_RIGHT_SECTION_UPPER_SEMICONTINUOUS = prove
 (`!G (top:A topology) (m:A measure_space) k a.
        topological_group G top /\ radon_measure top m /\ compact_in top k
        ==> open_in top
             {x | x IN group_carrier G /\
                  measure_value m
                   {y | y IN group_carrier G /\ group_mul G y x IN k} < a}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
  SUBGOAL_THEN `(k:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`top:A topology`; `k:A->bool`]
      COMPACT_IN_SUBSET_TOPSPACE) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [OPEN_IN_SUBOPEN] THEN
  X_GEN_TAC `x0:A` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `k:A->bool`; `x0:A`]
    COMPACT_IN_TOPOLOGICAL_GROUP_RIGHT_SECTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `{y | y IN group_carrier G /\ group_mul G y (x0:A) IN k} IN
    measure_finite m`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o el 3 o CONJUNCTS o
      GEN_REWRITE_RULE I [radon_measure]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`{y | y IN group_carrier G /\ group_mul G y (x0:A) IN k}`;
    `a - measure_value m
           {y | y IN group_carrier G /\ group_mul G y (x0:A) IN k}`] o
    el 4 o CONJUNCTS o GEN_REWRITE_RULE I [radon_measure]) THEN
  ASM_REWRITE_TAC[REAL_SUB_LT] THEN
  REWRITE_TAC[REAL_ARITH `(v:real) + (a - v) = a`] THEN
  DISCH_THEN(X_CHOOSE_THEN `w0:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`top:A topology`; `top:A topology`; `k:A->bool`; `x0:A`;
    `{z | z IN topspace(prod_topology top top) /\
          group_mul G (FST z) (group_inv G (SND z)) IN (w0:A->bool)}`]
    TUBE_LEMMA_LEFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_FST] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
      ASM_REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_SND];
      REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_SING; IN_ELIM_THM;
                  TOPSPACE_PROD_TOPOLOGY; FST; SND] THEN
      MAP_EVERY X_GEN_TAC [`p:A`; `q:A`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(p:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GSYM GROUP_MUL_ASSOC;
                   GROUP_MUL_LINV; GROUP_MUL_RID]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A->bool`
   (X_CHOOSE_THEN `v:A->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(v:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`top:A topology`; `v:A->bool`] OPEN_IN_SUBSET) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `v:A->bool` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC `measure_value m (w0:A->bool)` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MEASURE_VALUE_MONO THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_FINITE_IMP_SETS THEN
    FIRST_ASSUM(MATCH_MP_TAC o el 3 o CONJUNCTS o
      GEN_REWRITE_RULE I [radon_measure]) THEN
    ASM_SMT_TAC[COMPACT_IN_TOPOLOGICAL_GROUP_RIGHT_SECTION];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `y:A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(group_mul G y x,x):A#A` o
      REWRITE_RULE[SUBSET]) THEN
    REWRITE_TAC[IN_CROSS; IN_ELIM_THM; FST; SND; TOPSPACE_PROD_TOPOLOGY] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GSYM GROUP_MUL_ASSOC;
                 GROUP_MUL_RINV; GROUP_MUL_RID]]);;

let HAAR_MEASURE_RIGHT_SECTION_POS = prove
 (`!G (top:A topology) (m:A measure_space) k u x.
        haar_measure G top m /\ compact_in top k /\ open_in top u /\
        u SUBSET k /\ group_id G IN u /\ x IN group_carrier G
        ==> {y | y IN group_carrier G /\ group_mul G y (x:A) IN k} IN
            measure_finite m /\
            &0 < measure_value m
                  {y | y IN group_carrier G /\ group_mul G y (x:A) IN k}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
  SUBGOAL_THEN
   `{y | y IN group_carrier G /\ group_mul G y (x:A) IN k} IN measure_finite m`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o el 3 o CONJUNCTS o
      GEN_REWRITE_RULE I [radon_measure]) THEN
    ASM_MESON_TAC[COMPACT_IN_TOPOLOGICAL_GROUP_RIGHT_SECTION];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `open_in top {y | y IN group_carrier G /\ group_mul G y (x:A) IN u}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\y:A. group_mul G y x`; `top:A topology`;
                   `top:A topology`; `u:A->bool`]
      OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                 `{y | y IN group_carrier G /\ group_mul G y (x:A) IN u}`]
    HAAR_MEASURE_OPEN_POS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    EXISTS_TAC `group_inv G x:A` THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_LINV];
    ALL_TAC] THEN
  REWRITE_TAC[measure_null] THEN
  SUBGOAL_THEN
   `{y | y IN group_carrier G /\ group_mul G y (x:A) IN u} IN measure_sets m /\
    {y | y IN group_carrier G /\ group_mul G y (x:A) IN u} SUBSET
    {y | y IN group_carrier G /\ group_mul G y (x:A) IN k}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o el 1 o CONJUNCTS o
        GEN_REWRITE_RULE I [radon_measure]) THEN
      MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{y | y IN group_carrier G /\ group_mul G y (x:A) IN u} IN measure_finite m`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
    EXISTS_TAC `{y | y IN group_carrier G /\ group_mul G y (x:A) IN k}` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_LTE_TRANS THEN
  EXISTS_TAC
   `measure_value m {y | y IN group_carrier G /\ group_mul G y (x:A) IN u}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= (a:real) /\ ~(a = &0) ==> &0 < a`) THEN
    ASM_REWRITE_TAC[MEASURE_VALUE_POS];
    MATCH_MP_TAC MEASURE_VALUE_MONO THEN ASM_REWRITE_TAC[]]);;

let LEFT_INVARIANT_ITERATED_INTEGRAL_SHEAR = prove
 (`!G (n:A measure_space) (m:A measure_space) (f:A#A->real).
        sigma_finite_measure n /\ sigma_finite_measure m /\
        left_invariant_measure G n /\ measure_carrier m = group_carrier G /\
        measure_measurable (prod_measure n m) (lift o f) /\
        measure_measurable (prod_measure n m)
         (lift o (\z. f(group_mul G (group_inv G (SND z)) (FST z),SND z))) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> &0 <= f(x,y)) /\
        (!x. x IN group_carrier G
             ==> measure_real_integrable m (\y. f(x,y))) /\
        measure_real_integrable n
         (\x. measure_real_integral m (\y. f(x,y)))
        ==> measure_real_integral n
             (\x. measure_real_integral m
                   (\y. f(group_mul G (group_inv G y) x,y))) =
            measure_real_integral n
             (\x. measure_real_integral m (\y. f(x,y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [left_invariant_measure]) THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier G /\ y IN group_carrier G
          ==> group_mul G (group_inv G y) x IN group_carrier (G:A group)`
  ASSUME_TAC THENL [SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:A#A. z IN measure_carrier (prod_measure n m)
            ==> &0 <= (f:A#A->real)
                       (group_mul G (group_inv G (SND z)) (FST z),SND z)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; PROD_MEASURE_CARRIER; IN_CROSS;
                FST; SND] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:A#A. z IN measure_carrier (prod_measure n m) ==> &0 <= (f:A#A->real) z`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; PROD_MEASURE_CARRIER; IN_CROSS] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_real_integrable (prod_measure n m) (f:A#A->real)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PROD_TONELLI THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`n:A measure_space`; `m:A measure_space`; `f:A#A->real`]
    PROD_FUBINI_POS) THEN
  MP_TAC(ISPECL [`n:A measure_space`; `m:A measure_space`; `f:A#A->real`]
    PROD_FUBINI_POS_SWAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier G
        ==> (measure_real_integrable n
              (\x. (f:A#A->real)(group_mul G (group_inv G y) x,y)) <=>
             measure_real_integrable n (\x. f(x,y))) /\
            measure_real_integral n
              (\x. f(group_mul G (group_inv G y) x,y)) =
            measure_real_integral n (\x. f(x,y))`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `n:A measure_space`; `group_inv G y:A`;
                   `\x:A. (f:A#A->real)(x,y)`]
      LEFT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
    ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(measure_real_integrable m
      (\y. measure_real_integral n
            (\x. (f:A#A->real)(group_mul G (group_inv G y) x,y))) <=>
     measure_real_integrable m
      (\y. measure_real_integral n (\x. f(x,y)))) /\
    measure_real_integral m
      (\y. measure_real_integral n
            (\x. f(group_mul G (group_inv G y) x,y))) =
    measure_real_integral m (\y. measure_real_integral n (\x. f(x,y)))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable (prod_measure n m)
     (\z. (f:A#A->real)(group_mul G (group_inv G (SND z)) (FST z),SND z))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PROD_TONELLI_SWAP THEN ASM_REWRITE_TAC[FST; SND] THEN
    MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC `\y. measure_real_integrable n (\x. (f:A#A->real)(x,y))` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`n:A measure_space`; `m:A measure_space`;
    `\z. (f:A#A->real)(group_mul G (group_inv G (SND z)) (FST z),SND z)`]
    PROD_FUBINI_POS) THEN
  MP_TAC(ISPECL [`n:A measure_space`; `m:A measure_space`;
    `\z. (f:A#A->real)(group_mul G (group_inv G (SND z)) (FST z),SND z)`]
    PROD_FUBINI_POS_SWAP) THEN
  ASM_REWRITE_TAC[FST; SND] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let LEFT_INVARIANT_MEASURE_HAAR_MULTIPLE = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (m':A measure_space).
        haar_measure G top m /\ second_countable top /\
        left_invariant_measure G m' /\
        (!s. borel_in top s ==> s IN measure_sets m') /\
        (!k. compact_in top k ==> k IN measure_finite m')
        ==> ?c. &0 <= c /\
                !s. borel_in top s
                    ==> (s IN measure_finite m' <=>
                         c = &0 \/ s IN measure_finite m) /\
                        measure_value m' s = c * measure_value m s`,
  let HAAR_MEASURE_RIGHT_SECTION_INV_LOWER_SEMICONTINUOUS = prove
   (`!G (top:A topology) (m:A measure_space) k u t.
          haar_measure G top m /\ compact_in top k /\ open_in top u /\
          u SUBSET k /\ group_id G IN u
          ==> open_in top
               {x | x IN group_carrier G /\
                    t < inv(measure_value m
                         {y | y IN group_carrier G /\ group_mul G y x IN k})}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
    SUBGOAL_THEN
     `!x:A. x IN group_carrier G
            ==> &0 < measure_value m
                      {y | y IN group_carrier G /\ group_mul G y x IN k}`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                     `k:A->bool`; `u:A->bool`; `x:A`]
        HAAR_MEASURE_RIGHT_SECTION_POS) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `(t:real) <= &0` THENL
     [MATCH_MP_TAC(MESON[OPEN_IN_TOPSPACE]
       `!top (s:A->bool). s = topspace top ==> open_in top s`) THEN
      ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
      X_GEN_TAC `x:A` THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_CASES_TAC `(x:A) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `&0:real` THEN
      ASM_SIMP_TAC[REAL_LT_INV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                   `k:A->bool`; `inv t:real`]
      RADON_MEASURE_RIGHT_SECTION_UPPER_SEMICONTINUOUS) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:A` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC `(x:A) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(prove
     (`!d e:real. &0 < d /\ &0 < e ==> (d < inv e <=> e < inv d)`,
      REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
       [MP_TAC(SPECL [`d:real`; `inv e:real`] REAL_LT_INV2);
        MP_TAC(SPECL [`e:real`; `inv d:real`] REAL_LT_INV2)] THEN
      ASM_REWRITE_TAC[REAL_INV_INV])) THEN
    ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC) in
  let LEFT_INVARIANT_MEASURE_SECTION_FORMULA = prove
   (`!G (top:A topology) (m:A measure_space) (n:A measure_space) k d e.
          topological_group G top /\ second_countable top /\
          sigma_finite_measure m /\ sigma_finite_measure n /\
          left_invariant_measure G m /\ left_invariant_measure G n /\
          (!s. borel_in top s ==> s IN measure_sets m) /\
          (!s. borel_in top s ==> s IN measure_sets n) /\
          closed_in top k /\ k IN measure_finite n /\
          (!x. &0 <= d x) /\
          (!x. x IN group_carrier G
               ==> {y | y IN group_carrier G /\ group_mul G y x IN k} IN
                   measure_finite m /\
                   measure_value m
                     {y | y IN group_carrier G /\ group_mul G y x IN k} = d x /\
                   &0 < d x) /\
          (!t. open_in top {x | x IN group_carrier G /\ t < inv(d x)}) /\
          borel_in top e /\ e IN measure_finite n
          ==> measure_value n e =
              measure_value n k *
              measure_real_integral m
               (\y. if group_inv G y IN e then inv(d(group_inv G y)) else &0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
    SUBGOAL_THEN `measure_carrier m = group_carrier G /\
                  measure_carrier n = group_carrier (G:A group)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM(MATCH_ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [left_invariant_measure]);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y. x IN group_carrier G /\ y IN group_carrier G
            ==> group_mul G (group_inv G y) x IN group_carrier G /\
                group_mul G y (group_mul G (group_inv G y) x) = x /\
                group_inv G (group_mul G (group_inv G x) y) =
                group_mul G (group_inv G y) (x:A)`
    ASSUME_TAC THENL
     [SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_RINV;
               GROUP_MUL_LID; GROUP_INV_MUL; GROUP_INV_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!s. borel_in (prod_topology top top) s
          ==> s IN measure_sets (prod_measure n m:(A#A)measure_space)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC BOREL_IN_PROD_MEASURE_SETS THEN
      EXISTS_TAC `top:A topology` THEN EXISTS_TAC `top:A topology` THEN
      ASM_SIMP_TAC[OPEN_IMP_BOREL_IN];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `continuous_map (prod_topology top top,top)
        (\z:A#A. group_mul G (SND z) (FST z)) /\
      continuous_map (prod_topology top top,top)
        (\z:A#A. group_mul G (group_inv G (SND z)) (FST z))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_GROUP_INV; CONTINUOUS_MAP_FST;
                   CONTINUOUS_MAP_SND; ETA_AX];
      ALL_TAC] THEN
    ABBREV_TAC
     `r = measure_real_integral m
           (\y:A. if group_inv G y IN e then inv(d(group_inv G y))
                 else &0)` THEN
    ABBREV_TAC
     `w = {z:A#A | z IN topspace(prod_topology top top) /\ FST z IN e /\
                   group_mul G (SND z) (FST z) IN k}` THEN
    SUBGOAL_THEN
     `!x y. x IN group_carrier G /\ y IN group_carrier G
            ==> ((x,y) IN w <=> x IN e /\ group_mul G y (x:A) IN k)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN EXPAND_TAC "w" THEN
      REWRITE_TAC[IN_ELIM_THM; TOPSPACE_PROD_TOPOLOGY; IN_CROSS; FST; SND] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:A. x IN group_carrier G ==> inv(d x) * d x = &1`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN MATCH_MP_TAC REAL_MUL_LINV THEN
      MATCH_MP_TAC REAL_LT_IMP_NZ THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN group_carrier G
          ==> measure_real_integrable m
                (\y:A. if (x,y) IN w then inv(d x) else &0) /\
              measure_real_integral m
                (\y:A. if (x,y) IN w then inv(d(x:A)) else &0) =
              (if x IN e then &1 else &0)`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN ASM_CASES_TAC `(x:A) IN e` THENL
       [MP_TAC(ISPECL [`m:A measure_space`;
          `\y:A. if (x,y) IN w then inv(d(x:A)) else &0`;
          `\y. if y IN {y | y IN group_carrier G /\ group_mul G y (x:A) IN k}
               then inv(d x) else &0`] MEASURE_REAL_INTEGRAL_EQ_ON) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
        ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_INDICATOR_CONST];
        MP_TAC(ISPECL [`m:A measure_space`;
          `\y:A. if (x,y) IN w then inv(d(x:A)) else &0`]
          MEASURE_REAL_INTEGRAL_ZERO_ON) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN group_carrier G
          ==> measure_real_integral m
               (\y. if (group_mul G (group_inv G y) x,y) IN w
                    then inv(d(group_mul G (group_inv G y) x)) else &0) =
              (if (x:A) IN k then r else &0)`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      ASM_CASES_TAC `(x:A) IN k` THEN ASM_REWRITE_TAC[] THENL
       [MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `group_inv G x:A`;
          `\y. if group_inv G y IN e then inv(d(group_inv G y:A)) else &0`]
          LEFT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
        ASM_SIMP_TAC[GROUP_INV] THEN
        DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
        MATCH_MP_TAC(MESON[MEASURE_REAL_INTEGRAL_EQ_ON]
         `!m f (g:A->real). (!x. x IN measure_carrier m ==> f x = g x)
                  ==> measure_real_integral m f
                      = measure_real_integral m g`) THEN
        ASM_SIMP_TAC[GROUP_INV];
        MP_TAC(ISPECL [`m:A measure_space`;
          `\y. if (group_mul G (group_inv G y) x,y) IN w
               then inv(d(group_mul G (group_inv G y) (x:A))) else &0`]
          MEASURE_REAL_INTEGRAL_ZERO_ON) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_measurable (prod_measure n m)
       (lift o (\z:A#A. if z IN w then inv(d(FST z)) else &0))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`prod_topology top top:(A#A)topology`;
        `prod_measure n m:(A#A)measure_space`; `w:A#A->bool`;
        `\z:A#A. inv(d(FST z):real)`] MEASURE_MEASURABLE_BOREL_CASES) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; TOPSPACE_PROD_TOPOLOGY];
        ASM_REWRITE_TAC[];
        EXPAND_TAC "w" THEN MATCH_MP_TAC BOREL_IN_PREIMAGE_BOREL_CLOSED THEN
        EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[CONTINUOUS_MAP_FST];
        X_GEN_TAC `t:real` THEN
        MP_TAC(ISPECL [`prod_topology top top:(A#A)topology`; `top:A topology`;
          `FST:A#A->A`; `\x:A. inv(d x:real)`; `t:real`]
          BOREL_IN_CONTINUOUS_MAP_SUPERLEVEL) THEN
        ASM_SIMP_TAC[CONTINUOUS_MAP_FST; OPEN_IMP_BOREL_IN]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_measurable (prod_measure n m)
       (lift o (\z:A#A.
          if (group_mul G (group_inv G (SND z)) (FST z),SND z) IN w
                        then inv(d(group_mul G (group_inv G (SND z)) (FST z)))
                        else &0))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_EQ_ON THEN
      EXISTS_TAC
       `lift o (\z:A#A. if z IN {z | z IN topspace(prod_topology top top) /\
                                    group_mul G (group_inv G (SND z)) (FST z)
                                    IN e /\ FST z IN k}
                        then inv(d(group_mul G (group_inv G (SND z)) (FST z)))
                        else &0)` THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`prod_topology top top:(A#A)topology`;
          `prod_measure n m:(A#A)measure_space`;
          `{z:A#A | z IN topspace(prod_topology top top) /\
                    group_mul G (group_inv G (SND z)) (FST z) IN e /\
                    FST z IN k}`;
          `\z:A#A. inv(d(group_mul G (group_inv G (SND z)) (FST z)):real)`]
          MEASURE_MEASURABLE_BOREL_CASES) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
         [ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; TOPSPACE_PROD_TOPOLOGY];
          ASM_REWRITE_TAC[];
          MATCH_MP_TAC BOREL_IN_PREIMAGE_BOREL_CLOSED THEN
          EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[CONTINUOUS_MAP_FST];
          X_GEN_TAC `t:real` THEN
          MP_TAC(ISPECL [`prod_topology top top:(A#A)topology`;
            `top:A topology`;
            `\z:A#A. group_mul G (group_inv G (SND z)) (FST z)`;
            `\x:A. inv(d x:real)`; `t:real`]
            BOREL_IN_CONTINUOUS_MAP_SUPERLEVEL) THEN
          ASM_SIMP_TAC[OPEN_IMP_BOREL_IN]];
        REWRITE_TAC[FORALL_PAIR_THM; PROD_MEASURE_CARRIER; IN_CROSS; o_THM;
                    FST; SND] THEN
        ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
        REWRITE_TAC[IN_ELIM_THM; TOPSPACE_PROD_TOPOLOGY;
                    IN_CROSS; FST; SND] THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y. x IN group_carrier G /\ y IN group_carrier G
            ==> &0 <= (if (x,y) IN w then inv(d(x:A)) else &0)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[REAL_LE_REFL; REAL_LE_INV_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_real_integrable n
       (\x. measure_real_integral m
             (\y:A. if (x,y) IN w then inv(d(x:A)) else &0)) /\
      measure_real_integral n
       (\x. measure_real_integral m
             (\y:A. if (x,y) IN w then inv(d(x:A)) else &0)) =
      measure_value n e`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`n:A measure_space`;
        `\x. measure_real_integral m
              (\y:A. if (x,y) IN w then inv(d(x:A)) else &0)`;
        `\x:A. if x IN e then &1 else (&0:real)`]
       MEASURE_REAL_INTEGRAL_EQ_ON) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_INDICATOR_CONST; REAL_MUL_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_real_integral n
       (\x. measure_real_integral m
             (\y. if (group_mul G (group_inv G y) x,y) IN w
                  then inv(d(group_mul G (group_inv G y) x)) else &0)) =
      r * measure_value n (k:A->bool)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`n:A measure_space`;
        `\x. measure_real_integral m
              (\y. if (group_mul G (group_inv G y) x,y) IN w
                   then inv(d(group_mul G (group_inv G y) (x:A))) else &0)`;
        `\x:A. if x IN k then (r:real) else &0`]
       MEASURE_REAL_INTEGRAL_EQ_ON) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_INDICATOR_CONST];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `n:A measure_space`; `m:A measure_space`;
      `\z:A#A. if z IN w then inv(d(FST z)) else &0`]
      LEFT_INVARIANT_ITERATED_INTEGRAL_SHEAR) THEN
    REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
  FIRST_ASSUM(MP_TAC o SPEC `group_id G:A` o
    GEN_REWRITE_RULE I [locally_compact_space]) THEN
  ASM_REWRITE_TAC[GROUP_ID] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A->bool` (X_CHOOSE_THEN `k:A->bool`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `measure_carrier m = group_carrier G /\
                measure_carrier m' = group_carrier (G:A group)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM(MATCH_ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [left_invariant_measure]);
    ALL_TAC] THEN
  SUBGOAL_THEN `(!s. borel_in top s ==> s IN measure_sets m) /\
                (!c. compact_in top c
                    ==> c IN measure_finite (m:A measure_space))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o el 1 o CONJUNCTS o
        GEN_REWRITE_RULE I [radon_measure]);
      FIRST_ASSUM(ACCEPT_TAC o el 3 o CONJUNCTS o
        GEN_REWRITE_RULE I [radon_measure])];
    ALL_TAC] THEN
  SUBGOAL_THEN `sigma_finite_measure (m:A measure_space) /\
                sigma_finite_measure (m':A measure_space)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SIGMA_FINITE_COMPACTS_FINITE THEN
    EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier G
          ==> {y | y IN group_carrier G /\ group_mul G y x IN k} IN
              measure_finite m /\
              &0 < measure_value m
                    {y | y IN group_carrier G /\ group_mul G y x IN k}`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAAR_MEASURE_RIGHT_SECTION_POS THEN
    EXISTS_TAC `top:A topology` THEN EXISTS_TAC `u:A->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. open_in top
         {x | x IN group_carrier G /\
              t < inv(measure_value m
                   {y | y IN group_carrier G /\ group_mul G y (x:A) IN k})}`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MATCH_MP_TAC HAAR_MEASURE_RIGHT_SECTION_INV_LOWER_SEMICONTINUOUS THEN
    EXISTS_TAC `u:A->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < measure_value m (k:A->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `{y | y IN group_carrier G /\ group_mul G y (group_id G) IN k} =
      (k:A->bool)`
    (fun th -> FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[th] o
                 SPEC `group_id G:A`)) THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `y:A` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_CASES_TAC `(y:A) IN group_carrier G` THEN
      ASM_SIMP_TAC[GROUP_MUL_RID] THEN
      ASM_SMT_TAC[COMPACT_IN_SUBSET_TOPSPACE; SUBSET];
      ASM_SIMP_TAC[GROUP_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. borel_in top e /\ e IN measure_finite m' /\ e IN measure_finite m
        ==> measure_value m' e =
            measure_value m' k / measure_value m k *
            measure_value m (e:A->bool)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
      `m':A measure_space`; `k:A->bool`;
      `\x:A. measure_value m {y | y IN group_carrier G /\
                                  group_mul G y x IN k}`; `e:A->bool`]
      LEFT_INVARIANT_MEASURE_SECTION_FORMULA) THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
      `m:A measure_space`; `k:A->bool`;
      `\x:A. measure_value m {y | y IN group_carrier G /\
                                  group_mul G y x IN k}`; `e:A->bool`]
      LEFT_INVARIANT_MEASURE_SECTION_FORMULA) THEN
    REWRITE_TAC[] THEN
    ASM_SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN; MEASURE_VALUE_POS] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(REAL_FIELD `&0 < b ==> a * r = a / b * (b * r)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`top:A topology`; `topspace top:A->bool`]
    OPEN_IN_COMPACT_EXHAUSTION) THEN
  REWRITE_TAC[OPEN_IN_TOPSPACE] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num->A->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `measure_value m' k / measure_value m (k:A->bool)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[MEASURE_VALUE_POS];
    ALL_TAC] THEN
  X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BOREL_IN_SUBSET_TOPSPACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`m':A measure_space`; `m:A measure_space`;
    `\j:num. (s:A->bool) INTER q j`;
    `measure_value m' k / measure_value m (k:A->bool)`]
    MEASURE_SCALE_INCREASING_UNIONS) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `UNIONS {(s:A->bool) INTER q j | j IN (:num)} = s`
  SUBST1_TAC THENL
   [UNDISCH_TAC `UNIONS {(q:num->A->bool) n | n IN (:num)} =
                 group_carrier G` THEN
    UNDISCH_TAC `(s:A->bool) SUBSET group_carrier G` THEN SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[MEASURE_VALUE_POS];
    X_GEN_TAC `j:num` THEN
    SUBGOAL_THEN `borel_in top ((s:A->bool) INTER (q:num->A->bool) j)`
      ASSUME_TAC THENL
     [MATCH_MP_TAC BOREL_IN_INTER THEN
      ASM_SIMP_TAC[CLOSED_IMP_BOREL_IN; COMPACT_IN_IMP_CLOSED_IN];
      ALL_TAC] THEN
    SUBGOAL_THEN `(s:A->bool) INTER (q:num->A->bool) j IN measure_finite m' /\
                  s INTER q j IN measure_finite m` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
      EXISTS_TAC `(q:num->A->bool) j` THEN ASM_SIMP_TAC[INTER_SUBSET];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    GEN_TAC THEN
    MATCH_MP_TAC(SET_RULE
     `t SUBSET u ==> (s:A->bool) INTER t SUBSET s INTER u`) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The modulus of a topological group automorphism: haar_modulus scales      *)
(* Haar measure.                                                             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Measure helpers: pushforwards equal to the measure, left invariance by    *)
(* preimages, Borel hulls of null sets; Haar measure of open sets.           *)
(* ------------------------------------------------------------------------- *)

let RADON_MEASURE_NULL_BOREL_HULL = prove
 (`!top (m:A measure_space) n.
     radon_measure top m /\ measure_null m n
     ==> ?b. borel_in top b /\ n SUBSET b /\ measure_null m b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [measure_null]) THEN
  SUBGOAL_THEN
   `!k. ?u. open_in top u /\ (n:A->bool) SUBSET u /\
            u IN measure_finite m /\ measure_value m u < inv(&k + &1)`
  MP_TAC THENL
   [X_GEN_TAC `k:num` THEN
    FIRST_ASSUM(MP_TAC o SPECL [`n:A->bool`; `inv(&k + &1):real`] o
      el 4 o CONJUNCTS o GEN_REWRITE_RULE I [radon_measure]) THEN
    ASM_REWRITE_TAC[REAL_ADD_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[REAL_LT_INV_EQ; REAL_OF_NUM_ADD; REAL_OF_NUM_LT] THEN
    ARITH_TAC;
    REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `u:num->A->bool` THEN STRIP_TAC] THEN
  EXISTS_TAC `INTERS (IMAGE (u:num->A->bool) (:num))` THEN
  SUBGOAL_THEN `borel_in top (INTERS (IMAGE (u:num->A->bool) (:num)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BOREL_IN_INTERS THEN
    SIMP_TAC[COUNTABLE_IMAGE; NUM_COUNTABLE; IMAGE_EQ_EMPTY; UNIV_NOT_EMPTY;
             FORALL_IN_IMAGE; IN_UNIV] THEN
    ASM_SIMP_TAC[OPEN_IMP_BOREL_IN];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[SUBSET_INTERS; FORALL_IN_IMAGE; IN_UNIV] THEN
  SUBGOAL_THEN `INTERS (IMAGE (u:num->A->bool) (:num)) IN measure_finite m`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
    EXISTS_TAC `(u:num->A->bool) 0` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o el 1 o CONJUNCTS o
        GEN_REWRITE_RULE I [radon_measure]) THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; INTERS_IMAGE; IN_ELIM_THM; IN_UNIV] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[measure_null] THEN
  SUBGOAL_THEN
   `!x:real. &0 <= x /\ (!k. x <= inv(&k + &1)) ==> x = &0`
  MATCH_MP_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN
    ASM_REWRITE_TAC[GSYM REAL_NOT_LT] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [REAL_ARCH_INV]) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `N:num`) THEN
    MATCH_MP_TAC(REAL_ARITH
     `(y:real) <= inv(&N) /\ inv(&N) < x ==> x <= y ==> F`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
    ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[MEASURE_VALUE_POS] THEN X_GEN_TAC `k:num` THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `measure_value m ((u:num->A->bool) k)` THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN MATCH_MP_TAC MEASURE_VALUE_MONO THEN
  ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS] THEN
  REWRITE_TAC[SUBSET; INTERS_IMAGE; IN_ELIM_THM; IN_UNIV] THEN MESON_TAC[]);;

let PUSHFORWARD_MEASURE_EQ_SELF = prove
 (`!(m:A measure_space) (f:A->A) (u:A->bool).
     measure_carrier m = u /\
     (!x. x IN u ==> f x IN u)
     ==> (pushforward_measure f u m = m <=>
          !t. t SUBSET u
              ==> ({x | x IN u /\ f x IN t}
                   IN measure_sets m <=> t IN measure_sets m) /\
                  ({x | x IN u /\ f x IN t}
                   IN measure_finite m <=> t IN measure_finite m) /\
                  measure_value m {x | x IN u /\ f x IN t} =
                  measure_value m t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A->A`; `u:A->bool`;
                 `m:A measure_space`] PUSHFORWARD_MEASURE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(fun th ->
      X_GEN_TAC `t:A->bool` THEN DISCH_TAC THEN
      let inn = `(IN) (t:A->bool)` in
      MP_TAC(CONJ
       (AP_TERM inn
         (AP_TERM `measure_sets:A measure_space->(A->bool)->bool` th))
       (CONJ
        (AP_TERM inn
          (AP_TERM `measure_finite:A measure_space->(A->bool)->bool` th))
        (AP_THM
          (AP_TERM `measure_value:A measure_space->(A->bool)->real` th)
          `t:A->bool`)))) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    DISCH_TAC THEN MATCH_MP_TAC MEASURE_SPACE_EQ THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `t:A->bool` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SMT_TAC[MEASURE_SETS_SUBSET_CARRIER];
      GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `t:A->bool` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SMT_TAC[MEASURE_FINITE_SUBSET_CARRIER];
      GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `t:A->bool` THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC MEASURE_VALUE_NOT_FINITE THEN
      DISCH_THEN(MP_TAC o MATCH_MP MEASURE_FINITE_SUBSET_CARRIER) THEN
      ASM_REWRITE_TAC[]]]);;

let LEFT_INVARIANT_MEASURE_PREIMAGE = prove
 (`!G (m:A measure_space).
     left_invariant_measure G m <=>
     measure_carrier m = group_carrier G /\
     (!a t. a IN group_carrier G /\ t SUBSET group_carrier G
            ==> ({x | x IN group_carrier G /\ group_mul G a x IN t}
                 IN measure_sets m <=> t IN measure_sets m) /\
                ({x | x IN group_carrier G /\ group_mul G a x IN t}
                 IN measure_finite m <=> t IN measure_finite m) /\
                measure_value m
                  {x | x IN group_carrier G /\ group_mul G a x IN t} =
                measure_value m t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[left_invariant_measure] THEN
  ASM_CASES_TAC `measure_carrier (m:A measure_space) = group_carrier G` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!a:A. a IN group_carrier G
          ==> (pushforward_measure (group_mul G a) (group_carrier G) m = m <=>
               !t. t SUBSET group_carrier G
                   ==> ({x | x IN group_carrier G /\ group_mul G a x IN t}
                        IN measure_sets m <=> t IN measure_sets m) /\
                       ({x | x IN group_carrier G /\ group_mul G a x IN t}
                        IN measure_finite m <=> t IN measure_finite m) /\
                       measure_value m
                        {x | x IN group_carrier G /\ group_mul G a x IN t} =
                       measure_value m t)`
  (fun th -> SIMP_TAC[th; RIGHT_IMP_FORALL_THM; IMP_IMP]) THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC PUSHFORWARD_MEASURE_EQ_SELF THEN ASM_SIMP_TAC[GROUP_MUL]);;

let HAAR_MEASURE_OPEN_FINITE_POS = prove
 (`!G top (m:A measure_space).
     haar_measure G top m
     ==> ?u. open_in top u /\ u IN measure_finite m /\
             &0 < measure_value m u`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
  FIRST_ASSUM(MP_TAC o SPEC `group_id G:A` o
    GEN_REWRITE_RULE I [locally_compact_space]) THEN
  ASM_REWRITE_TAC[GROUP_ID] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A->bool`
    (X_CHOOSE_THEN `k:A->bool` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `u:A->bool` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(u:A->bool) IN measure_finite m` ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN EXISTS_TAC `k:A->bool` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
    ASM_SIMP_TAC[OPEN_IMP_BOREL_IN];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                 `u:A->bool`] HAAR_MEASURE_OPEN_POS) THEN
  ASM_REWRITE_TAC[measure_null] THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= (x:real) /\ ~(x = &0) ==> &0 < x`) THEN
  ASM_SIMP_TAC[MEASURE_VALUE_POS]);;

(* ------------------------------------------------------------------------- *)
(* The modulus: twisted images, right multiplication, uniqueness, the        *)
(* identity, composition and conjugations.                                   *)
(* ------------------------------------------------------------------------- *)

let HAAR_MODULUS_TWISTED = prove
 (`!G top (m:A measure_space) (f:A->A) (psi:A->A).
     haar_measure G top m /\ second_countable top /\
     homeomorphic_map (top,top) f /\
     (!a. a IN group_carrier G ==> psi a IN group_carrier G) /\
     (!a x. a IN group_carrier G /\ x IN group_carrier G
            ==> f(group_mul G a x) = group_mul G (psi a) (f x))
     ==> &0 < haar_modulus G top f /\
         !s. s IN measure_sets m
             ==> IMAGE f s IN measure_sets m /\
                 (IMAGE f s IN measure_finite m <=>
                  s IN measure_finite m) /\
                 measure_value m (IMAGE f s) =
                 haar_modulus G top f * measure_value m s`,
  let HAAR_MEASURE_TWISTED_IMAGE_BOREL = prove
   (`!G top (m:A measure_space) (f:A->A) (psi:A->A).
       haar_measure G top m /\ second_countable top /\
       homeomorphic_map (top,top) f /\
       (!a. a IN group_carrier G ==> psi a IN group_carrier G) /\
       (!a x. a IN group_carrier G /\ x IN group_carrier G
              ==> f(group_mul G a x) = group_mul G (psi a) (f x))
       ==> ?c. &0 < c /\
               !s. borel_in top s
                   ==> (IMAGE f s IN measure_finite m <=>
                        s IN measure_finite m) /\
                       measure_value m (IMAGE f s) = c * measure_value m s`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(X_CHOOSE_THEN `g:A->A` MP_TAC o
      GEN_REWRITE_RULE I [HOMEOMORPHIC_MAP_MAPS]) THEN
    REWRITE_TAC[homeomorphic_maps] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = `topspace top = group_carrier (G:A group)`
      then RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th
      else NO_TAC) THEN
    SUBGOAL_THEN
     `!x:A. x IN group_carrier G
            ==> f x IN group_carrier G /\ g x IN group_carrier G /\
                g(f x) = x /\ f(g x) = x`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`top:A topology`; `top:A topology`; `f:A->A`]
        CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
      MP_TAC(ISPECL [`top:A topology`; `top:A topology`; `g:A->A`]
        CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      REPEAT DISCH_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t. t SUBSET group_carrier G
          ==> {x | x IN group_carrier G /\ (g:A->A) x IN t} = IMAGE f t`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
      X_GEN_TAC `y:A` THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
      EQ_TAC THENL
       [STRIP_TAC THEN EXISTS_TAC `(g:A->A) y` THEN ASM_SIMP_TAC[];
        DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
        SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
         [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a t. a IN group_carrier G /\ t SUBSET group_carrier G
            ==> IMAGE (f:A->A)
                  {x | x IN group_carrier G /\ group_mul G a x IN t} =
                {y | y IN group_carrier G /\
                     group_mul G (psi a) y IN IMAGE f t}`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
      X_GEN_TAC `y:A` THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
      EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `x:A`
          (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
        ASM_SIMP_TAC[] THEN EXISTS_TAC `group_mul G a (x:A)` THEN
        ASM_SIMP_TAC[];
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC)) THEN
        SUBGOAL_THEN `(w:A) IN group_carrier G` ASSUME_TAC THENL
         [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
        EXISTS_TAC `(g:A->A) y` THEN ASM_SIMP_TAC[] THEN
        SUBGOAL_THEN `group_mul G a ((g:A->A) y) IN group_carrier G`
        ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
        SUBGOAL_THEN `group_mul G a ((g:A->A) y) = w`
          (fun th -> ASM_REWRITE_TAC[th]) THEN
        SUBGOAL_THEN `(f:A->A)(group_mul G a ((g:A->A) y)) = f w` MP_TAC
        THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o AP_TERM `g:A->A`) THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`g:A->A`; `group_carrier G:A->bool`; `m:A measure_space`]
      PUSHFORWARD_MEASURE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `m1 = pushforward_measure (g:A->A) (group_carrier G) m` THEN
    DISCH_THEN(fun th ->
      ASSUME_TAC(CONJUNCT1 th) THEN
      SUBGOAL_THEN
       `!t. t SUBSET group_carrier G
            ==> (t IN measure_sets m1 <=> IMAGE (f:A->A) t IN measure_sets m) /\
                (t IN measure_finite m1 <=> IMAGE f t IN measure_finite m) /\
                measure_value m1 t = measure_value m (IMAGE f t)`
      ASSUME_TAC THENL
       [REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[th; IN_ELIM_THM];
        ALL_TAC]) THEN
    SUBGOAL_THEN
     `!s. borel_in top s
          ==> s SUBSET group_carrier G /\
              borel_in top (IMAGE (f:A->A) s)`
    ASSUME_TAC THENL
     [X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o MATCH_MP BOREL_IN_SUBSET_TOPSPACE) THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC BOREL_IN_HOMEOMORPHIC_MAP_IMAGE THEN
        EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                   `m1:A measure_space`]
      LEFT_INVARIANT_MEASURE_HAAR_MULTIPLE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[LEFT_INVARIANT_MEASURE_PREIMAGE] THEN REPEAT CONJ_TAC
       THENL
       [MAP_EVERY X_GEN_TAC [`a:A`; `t:A->bool`] THEN STRIP_TAC THEN
        SUBGOAL_THEN
         `{x | x IN group_carrier G /\ group_mul G a x IN t} SUBSET
          group_carrier (G:A group)`
        ASSUME_TAC THENL [SET_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[] THEN
        MP_TAC(ISPECL [`G:A group`; `m:A measure_space`]
          LEFT_INVARIANT_MEASURE_PREIMAGE) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL [`(psi:A->A) a`; `IMAGE (f:A->A) t`]) THEN
        ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
        ASM_SIMP_TAC[] THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SMT_TAC[SUBSET];
        X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
        X_GEN_TAC `k:A->bool` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(k:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
         [FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN `compact_in top (IMAGE (f:A->A) k)` MP_TAC THENL
         [MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
          ASM_REWRITE_TAC[];
          DISCH_TAC THEN ASM_SIMP_TAC[]]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!s. borel_in top s
          ==> (IMAGE (f:A->A) s IN measure_finite m <=>
               c = &0 \/ s IN measure_finite m) /\
              measure_value m (IMAGE f s) = c * measure_value m s`
    ASSUME_TAC THENL
     [X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `s:A->bool`) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (c:real)` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_LT_LE] THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(ASSUME_TAC o SYM) THEN
      MP_TAC(ISPECL [`top:A topology`; `top:A topology`; `f:A->A`]
        HOMEOMORPHIC_IMP_SURJECTIVE_MAP) THEN
      MP_TAC(ISPEC `top:A topology` BOREL_IN_TOPSPACE) THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `group_carrier G:A->bool`) THEN
      ASM_REWRITE_TAC[REAL_MUL_LZERO] THEN
      UNDISCH_TAC `~measure_null m (group_carrier G:A->bool)` THEN
      REWRITE_TAC[measure_null] THEN MESON_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `c:real` THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ]) in
  let HAAR_MEASURE_TWISTED_IMAGE = prove
   (`!G top (m:A measure_space) (f:A->A) (psi:A->A).
       haar_measure G top m /\ second_countable top /\
       homeomorphic_map (top,top) f /\
       (!a. a IN group_carrier G ==> psi a IN group_carrier G) /\
       (!a x. a IN group_carrier G /\ x IN group_carrier G
              ==> f(group_mul G a x) = group_mul G (psi a) (f x))
       ==> ?c. &0 < c /\
               !s. s IN measure_sets m
                   ==> IMAGE f s IN measure_sets m /\
                       (IMAGE f s IN measure_finite m <=>
                        s IN measure_finite m) /\
                       measure_value m (IMAGE f s) = c * measure_value m s`,
    REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
      STRIP_ASSUME_TAC th THEN MP_TAC(MATCH_MP HAAR_MEASURE_TWISTED_IMAGE_BOREL
        th)) THEN
    DISCH_THEN(X_CHOOSE_THEN `c:real`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tw"))) THEN
    EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
    FIRST_ASSUM(LABEL_TAC "rb" o el 1 o CONJUNCTS o
      GEN_REWRITE_RULE I [radon_measure]) THEN
    FIRST_ASSUM(ASSUME_TAC o el 0 o CONJUNCTS o
      GEN_REWRITE_RULE I [radon_measure]) THEN
    FIRST_ASSUM(X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC o
      C MATCH_MP (ASSUME `(s:A->bool) IN measure_sets m`) o el 2 o
      CONJUNCTS o GEN_REWRITE_RULE I [radon_measure]) THEN
    MP_TAC(ISPECL [`top:A topology`; `m:A measure_space`;
                   `(s DIFF t) UNION (t DIFF s):A->bool`]
                     RADON_MEASURE_NULL_BOREL_HULL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(s:A->bool) SUBSET group_carrier G /\ t SUBSET group_carrier G /\
      b SUBSET group_carrier G`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`m:A measure_space`; `s:A->bool`]
        MEASURE_SETS_SUBSET_CARRIER) THEN
      MP_TAC(ISPECL [`top:A topology`; `t:A->bool`]
        BOREL_IN_SUBSET_TOPSPACE) THEN
      MP_TAC(ISPECL [`top:A topology`; `b:A->bool`]
        BOREL_IN_SUBSET_TOPSPACE) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `t DIFF b = (s:A->bool) DIFF b` ASSUME_TAC THENL
     [UNDISCH_TAC `(s DIFF t) UNION (t DIFF s) SUBSET (b:A->bool)` THEN
      SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!u:A->bool. u SUBSET group_carrier G
                  ==> IMAGE (f:A->A) u DIFF IMAGE f b = IMAGE f (u DIFF b)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC IMAGE_DIFF_INJ THEN
      MP_TAC(ISPECL [`top:A topology`; `top:A topology`; `f:A->A`]
        HOMEOMORPHIC_IMP_INJECTIVE_MAP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `y:A`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SMT_TAC[SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_null m (IMAGE (f:A->A) b)` ASSUME_TAC THENL
     [UNDISCH_TAC `measure_null m (b:A->bool)` THEN
      REWRITE_TAC[measure_null] THEN STRIP_TAC THEN
      USE_THEN "tw" (fun th -> MP_TAC(MATCH_MP (SPEC `b:A->bool` th)
      (ASSUME `borel_in top (b:A->bool)`))) THEN
      ASM_REWRITE_TAC[REAL_MUL_RZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `borel_in top (IMAGE (f:A->A) t) /\ IMAGE f s SUBSET group_carrier G`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC BOREL_IN_HOMEOMORPHIC_MAP_IMAGE THEN
        EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`top:A topology`; `top:A topology`; `f:A->A`]
          HOMEOMORPHIC_IMP_SURJECTIVE_MAP) THEN
        ASM_REWRITE_TAC[] THEN ASM SET_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `IMAGE (f:A->A) t`;
                   `IMAGE (f:A->A) s`; `IMAGE (f:A->A) b`]
      MEASURE_NULL_DIFF_EQ) THEN
    MP_TAC(ISPECL [`m:A measure_space`; `t:A->bool`; `s:A->bool`;
                   `b:A->bool`] MEASURE_NULL_DIFF_EQ) THEN
    USE_THEN "tw" (fun th -> MP_TAC(MATCH_MP (SPEC `t:A->bool` th)
      (ASSUME `borel_in top (t:A->bool)`))) THEN
    USE_THEN "rb" (fun th -> MP_TAC(MATCH_MP (SPEC `t:A->bool` th)
      (ASSUME `borel_in top (t:A->bool)`))) THEN
    USE_THEN "rb" (fun th -> MP_TAC(MATCH_MP (SPEC `IMAGE (f:A->A) t` th)
      (ASSUME `borel_in top (IMAGE (f:A->A) t)`))) THEN
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!s. borel_in top s ==> (s:A->bool) IN measure_sets m`
  (LABEL_TAC "bm") THENL
  [UNDISCH_TAC `haar_measure G top (m:A measure_space)` THEN
   SIMP_TAC[haar_measure; radon_measure]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                 `f:A->A`; `psi:A->A`] HAAR_MEASURE_TWISTED_IMAGE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pc"))) THEN
  SUBGOAL_THEN `haar_modulus G top (f:A->A) = c` SUBST1_TAC THENL
  [ALL_TAC; CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC] THEN
  REWRITE_TAC[haar_modulus] THEN MATCH_MP_TAC SELECT_UNIQUE THEN
  X_GEN_TAC `y:real` THEN BETA_TAC THEN EQ_TAC THENL
  [X_CHOOSE_THEN `u:A->bool` STRIP_ASSUME_TAC
     (MATCH_MP HAAR_MEASURE_OPEN_FINITE_POS (ASSUME `haar_measure G top (m:A
       measure_space)`)) THEN
   USE_THEN "pc" (fun th -> STRIP_ASSUME_TAC(MATCH_MP (SPEC `u:A->bool` th)
     (MATCH_MP MEASURE_FINITE_IMP_SETS
       (ASSUME `(u:A->bool) IN measure_finite m`)))) THEN
   DISCH_THEN(MP_TAC o SPECL [`m:A measure_space`; `u:A->bool`] o CONJUNCT2)
     THEN
   ASM_REWRITE_TAC[] THEN
   MP_TAC(SPEC `measure_value m (u:A->bool)` REAL_LT_IMP_NZ) THEN
   ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING;
   ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]
    THEN
  MAP_EVERY X_GEN_TAC [`m2:A measure_space`; `s:A->bool`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m2:A measure_space`;
                 `f:A->A`; `psi:A->A`] HAAR_MEASURE_TWISTED_IMAGE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c2:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pc2"))) THEN
  SUBGOAL_THEN `c2:real = c` SUBST_ALL_TAC THENL
  [MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                  `m2:A measure_space`] LEFT_INVARIANT_MEASURE_HAAR_MULTIPLE)
                    THEN
   ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `haar_measure G top (m2:A measure_space)` THEN
    SIMP_TAC[haar_measure; radon_measure]; ALL_TAC] THEN
   DISCH_THEN(X_CHOOSE_THEN `k:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "km"))) THEN
   X_CHOOSE_THEN `v:A->bool` STRIP_ASSUME_TAC
     (MATCH_MP HAAR_MEASURE_OPEN_FINITE_POS (ASSUME `haar_measure G top (m2:A
       measure_space)`)) THEN
   ASSUME_TAC(MATCH_MP OPEN_IMP_BOREL_IN
     (ASSUME `open_in top (v:A->bool)`)) THEN
   ASSUME_TAC(MATCH_MP BOREL_IN_HOMEOMORPHIC_MAP_IMAGE
     (CONJ (ASSUME `homeomorphic_map (top,top) (f:A->A)`)
           (ASSUME `borel_in top (v:A->bool)`))) THEN
   MATCH_MP_TAC(REAL_RING
    `!a b d e k:real. a = c2 * e /\ a = k * b /\ b = c * d /\ e = k * d /\
                 ~(e = &0) ==> c2 = c`) THEN
   MAP_EVERY EXISTS_TAC
    [`measure_value m2 (IMAGE (f:A->A) v)`;
     `measure_value m (IMAGE (f:A->A) v)`;
     `measure_value m (v:A->bool)`; `measure_value m2 (v:A->bool)`;
     `k:real`] THEN
   REPEAT CONJ_TAC THENL
   [USE_THEN "pc2" (fun th -> ACCEPT_TAC(CONJUNCT2(CONJUNCT2
      (MATCH_MP (SPEC `v:A->bool` th) (MATCH_MP MEASURE_FINITE_IMP_SETS
        (ASSUME `(v:A->bool) IN measure_finite m2`))))));
    USE_THEN "km" (fun th -> ACCEPT_TAC(CONJUNCT2
      (MATCH_MP (SPEC `IMAGE (f:A->A) v` th)
        (ASSUME `borel_in top (IMAGE (f:A->A) v)`))));
    USE_THEN "bm" (fun bm -> USE_THEN "pc" (fun th -> ACCEPT_TAC(CONJUNCT2
      (CONJUNCT2(MATCH_MP (SPEC `v:A->bool` th) (MATCH_MP
        (SPEC `v:A->bool` bm) (ASSUME `borel_in top (v:A->bool)`)))))));
    USE_THEN "km" (fun th -> ACCEPT_TAC(CONJUNCT2
      (MATCH_MP (SPEC `v:A->bool` th)
        (ASSUME `borel_in top (v:A->bool)`))));
    MATCH_MP_TAC REAL_LT_IMP_NZ THEN FIRST_ASSUM ACCEPT_TAC];
   ALL_TAC] THEN
  USE_THEN "pc2" (fun th -> MP_TAC(MATCH_MP (SPEC `s:A->bool` th)
    (MATCH_MP MEASURE_FINITE_IMP_SETS
      (ASSUME `(s:A->bool) IN measure_finite m2`)))) THEN
  REWRITE_TAC[ASSUME `(s:A->bool) IN measure_finite m2`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let HAAR_MODULUS = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (f:A->A).
        haar_measure G top m /\ second_countable top /\
        group_automorphism G f /\ homeomorphic_map (top,top) f
        ==> &0 < haar_modulus G top f /\
            !s. s IN measure_sets m
                ==> IMAGE f s IN measure_sets m /\
                    (IMAGE f s IN measure_finite m <=>
                     s IN measure_finite m) /\
                    measure_value m (IMAGE f s) =
                    haar_modulus G top f * measure_value m s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HAAR_MODULUS_TWISTED THEN
  EXISTS_TAC `f:A->A` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `group_automorphism G (f:A->A)` THEN
  REWRITE_TAC[group_automorphism; GROUP_ISOMORPHISM; group_homomorphism;
              SUBSET; FORALL_IN_IMAGE] THEN
  SIMP_TAC[]);;

let HAAR_MODULUS_RIGHT_MUL = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (a:A).
        haar_measure G top m /\ second_countable top /\
        a IN group_carrier G
        ==> &0 < haar_modulus G top (\x. group_mul G x a) /\
            !s. s IN measure_sets m
                ==> IMAGE (\x. group_mul G x a) s IN measure_sets m /\
                    (IMAGE (\x. group_mul G x a) s IN measure_finite m <=>
                     s IN measure_finite m) /\
                    measure_value m (IMAGE (\x. group_mul G x a) s) =
                    haar_modulus G top (\x. group_mul G x a) *
                    measure_value m s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HAAR_MODULUS_TWISTED THEN
  EXISTS_TAC `\b:A. b` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
  [ACCEPT_TAC(CONJUNCT1(CONJUNCT2(MATCH_MP
     TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS
     (CONJ (CONJUNCT1(GEN_REWRITE_RULE I [haar_measure]
              (ASSUME `haar_measure G top (m:A measure_space)`)))
           (ASSUME `(a:A) IN group_carrier G`)))));
   ASM_SIMP_TAC[GROUP_MUL_ASSOC]]);;

let HAAR_MODULUS_UNIQUE = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (f:A->A)
    (s:A->bool) (r:real).
        haar_measure G top m /\ second_countable top /\
        group_automorphism G f /\ homeomorphic_map (top,top) f /\
        s IN measure_finite m /\ ~(measure_value m s = &0) /\
        measure_value m (IMAGE f s) = r * measure_value m s
        ==> haar_modulus G top f = r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                 `f:A->A`] HAAR_MODULUS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o
    C MATCH_MP (MATCH_MP MEASURE_FINITE_IMP_SETS
      (ASSUME `(s:A->bool) IN measure_finite m`)) o
    SPEC `s:A->bool` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(measure_value m (s:A->bool) = &0)` THEN
  CONV_TAC REAL_RING);;

let HAAR_MODULUS_ID = prove
 (`!(G:A group) (top:A topology) (m:A measure_space).
        haar_measure G top m ==> haar_modulus G top I = &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[haar_modulus; IMAGE_I] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `y:real` THEN BETA_TAC THEN
  EQ_TAC THENL
  [X_CHOOSE_THEN `u:A->bool` STRIP_ASSUME_TAC
     (MATCH_MP HAAR_MEASURE_OPEN_FINITE_POS (ASSUME `haar_measure G top (m:A
       measure_space)`)) THEN
   DISCH_THEN(MP_TAC o SPECL [`m:A measure_space`; `u:A->bool`] o
     CONJUNCT2) THEN
   ASM_REWRITE_TAC[] THEN
   MP_TAC(SPEC `measure_value m (u:A->bool)` REAL_LT_IMP_NZ) THEN
   ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING;
   DISCH_THEN SUBST1_TAC THEN SIMP_TAC[REAL_LT_01; REAL_MUL_LID]]);;

let HAAR_MODULUS_COMPOSE = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (f:A->A) (h:A->A).
        haar_measure G top m /\ second_countable top /\
        group_automorphism G f /\ homeomorphic_map (top,top) f /\
        group_automorphism G h /\ homeomorphic_map (top,top) h
        ==> haar_modulus G top (f o h) =
            haar_modulus G top f * haar_modulus G top h`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_THEN `u:A->bool` STRIP_ASSUME_TAC
    (MATCH_MP HAAR_MEASURE_OPEN_FINITE_POS (ASSUME `haar_measure G top (m:A
      measure_space)`)) THEN
  ASSUME_TAC(MATCH_MP MEASURE_FINITE_IMP_SETS
    (ASSUME `(u:A->bool) IN measure_finite m`)) THEN
  MATCH_MP_TAC HAAR_MODULUS_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`m:A measure_space`; `u:A->bool`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
  [REWRITE_TAC[group_automorphism] THEN
   MATCH_MP_TAC GROUP_ISOMORPHISM_COMPOSE THEN EXISTS_TAC `G:A group` THEN
   ASM_REWRITE_TAC[GSYM group_automorphism];
   MATCH_MP_TAC HOMEOMORPHIC_MAP_COMPOSE THEN EXISTS_TAC `top:A topology` THEN
   ASM_REWRITE_TAC[];
   MATCH_MP_TAC REAL_LT_IMP_NZ THEN FIRST_ASSUM ACCEPT_TAC;
   ALL_TAC] THEN
  REWRITE_TAC[IMAGE_o] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                 `h:A->A`] HAAR_MODULUS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `u:A->bool` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                 `f:A->A`] HAAR_MODULUS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `IMAGE (h:A->A) u` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[REAL_MUL_ASSOC]);;

let HAAR_MODULUS_EQ_1 = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (f:A->A).
        haar_measure G top m /\ second_countable top /\
        group_automorphism G f /\ homeomorphic_map (top,top) f
        ==> (haar_modulus G top f = &1 <=>
             pushforward_measure f (group_carrier G) m = m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier m = group_carrier G /\
                topspace top = group_carrier (G:A group)`
  STRIP_ASSUME_TAC THENL
  [UNDISCH_TAC `haar_measure G top (m:A measure_space)` THEN
   SIMP_TAC[haar_measure; left_invariant_measure; topological_group];
   ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_automorphism]) THEN
  REWRITE_TAC[group_isomorphism] THEN
  DISCH_THEN(X_CHOOSE_TAC `g:A->A`) THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier G
          ==> f x IN group_carrier G /\ g x IN group_carrier G /\
              g(f x) = x /\ f(g x) = x` (LABEL_TAC "fg") THENL
  [UNDISCH_TAC `group_isomorphisms (G,G) (f:A->A,g)` THEN
   REWRITE_TAC[group_isomorphisms; group_homomorphism; SUBSET;
               FORALL_IN_IMAGE] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `group_automorphism G (g:A->A)` ASSUME_TAC THENL
  [REWRITE_TAC[group_automorphism; group_isomorphism] THEN
   EXISTS_TAC `f:A->A` THEN ONCE_REWRITE_TAC[GROUP_ISOMORPHISMS_SYM] THEN
   FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `homeomorphic_map (top,top) (g:A->A)` ASSUME_TAC THENL
  [MP_TAC(ISPECL [`top:A topology`; `top:A topology`; `f:A->A`]
     HOMEOMORPHIC_MAP_MAPS) THEN
   ASM_REWRITE_TAC[] THEN
   DISCH_THEN(X_CHOOSE_THEN `k:A->A`
     (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HOMEOMORPHIC_MAPS_MAP])) THEN
   MATCH_MP_TAC HOMEOMORPHIC_MAP_EQ THEN EXISTS_TAC `k:A->A` THEN
   ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
   USE_THEN "fg" (fun th -> STRIP_ASSUME_TAC(MATCH_MP (SPEC `x:A` th)
     (ASSUME `(x:A) IN group_carrier G`))) THEN
   FIRST_X_ASSUM(MP_TAC o SPEC `(g:A->A) x` o check (fun th -> aconv
     (concl th) `!x:A. x IN topspace top ==> (k:A->A) ((f:A->A) x) = x`)) THEN
   ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t SUBSET group_carrier G
        ==> IMAGE (f:A->A) (IMAGE g t) = t /\ IMAGE g (IMAGE f t) = t /\
            {x | x IN group_carrier G /\ f x IN t} = IMAGE g t`
  (LABEL_TAC "ii") THENL
  [MP_TAC(ASSUME `!x:A. x IN group_carrier G
          ==> f x IN group_carrier G /\ g x IN group_carrier G /\
              g(f x) = x /\ f(g x) = x`) THEN
   REWRITE_TAC[SUBSET; EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
   ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:A->A`; `group_carrier G:A->bool`]
    PUSHFORWARD_MEASURE_EQ_SELF) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                 `f:A->A`] HAAR_MODULUS) THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                 `g:A->A`] HAAR_MODULUS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hg")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hf")) THEN
  USE_THEN "ii" (fun th -> SIMP_TAC[th]) THEN EQ_TAC THENL
  [DISCH_TAC THEN X_GEN_TAC `t:A->bool` THEN DISCH_TAC THEN
   ASM_CASES_TAC `IMAGE (g:A->A) t IN measure_sets m` THENL
   [USE_THEN "hf" (MP_TAC o C MATCH_MP
      (ASSUME `IMAGE (g:A->A) t IN measure_sets m`) o
      SPEC `IMAGE (g:A->A) t`) THEN
    USE_THEN "ii" (fun th -> REWRITE_TAC[CONJUNCT1(MATCH_MP
     (SPEC `t:A->bool` th) (ASSUME `t SUBSET group_carrier (G:A group)`))]) THEN
    ASM_REWRITE_TAC[REAL_MUL_LID] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
   SUBGOAL_THEN `~((t:A->bool) IN measure_sets m)` ASSUME_TAC THENL
   [DISCH_TAC THEN USE_THEN "hg" (MP_TAC o CONJUNCT1 o C MATCH_MP
      (ASSUME `(t:A->bool) IN measure_sets m`) o SPEC `t:A->bool`) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
   SUBGOAL_THEN `~(IMAGE (g:A->A) t IN measure_finite m) /\
                 ~((t:A->bool) IN measure_finite m)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP MEASURE_FINITE_IMP_SETS) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
   ASM_SIMP_TAC[MEASURE_VALUE_NOT_FINITE];
   ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "pc") THEN
  X_CHOOSE_THEN `u:A->bool` STRIP_ASSUME_TAC
    (MATCH_MP HAAR_MEASURE_OPEN_FINITE_POS (ASSUME `haar_measure G top (m:A
      measure_space)`)) THEN
  SUBGOAL_THEN `(u:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
  [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
     concl th = `topspace top = group_carrier (G:A group)`)) THEN
   MATCH_MP_TAC OPEN_IN_SUBSET THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (f:A->A) u SUBSET group_carrier G` ASSUME_TAC THENL
  [UNDISCH_TAC `(u:A->bool) SUBSET group_carrier G` THEN
   MP_TAC(ASSUME `!x:A. x IN group_carrier G
          ==> f x IN group_carrier G /\ g x IN group_carrier G /\
              g(f x) = x /\ f(g x) = x`) THEN
   REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `measure_value m (IMAGE (f:A->A) u) = &1 * measure_value m u`
  ASSUME_TAC THENL
  [REWRITE_TAC[REAL_MUL_LID] THEN
   USE_THEN "pc" (MP_TAC o CONJUNCT2 o CONJUNCT2 o C MATCH_MP
     (ASSUME `IMAGE (f:A->A) u SUBSET group_carrier G`) o
     SPEC `IMAGE (f:A->A) u`) THEN
   USE_THEN "ii" (fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2(MATCH_MP
     (SPEC `u:A->bool` th) (ASSUME `u SUBSET group_carrier (G:A group)`)))])
       THEN
   DISCH_THEN(ACCEPT_TAC o SYM); ALL_TAC] THEN
  MATCH_MP_TAC HAAR_MODULUS_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`m:A measure_space`; `u:A->bool`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* A continuous involutive automorphism f of G preserves a Haar measure.     *)
(* The modulus of f o f (the identity on the carrier) is 1 and is the square *)
(* of the positive modulus of f, so HAAR_MODULUS_EQ_1 applies.               *)
let HAAR_MEASURE_PUSHFORWARD_INVOLUTIVE_EQ_SELF = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (f:A->A).
        haar_measure G top m /\ second_countable top /\
        group_automorphism G f /\ continuous_map (top,top) f /\
        (!x. x IN group_carrier G ==> f (f x) = x)
        ==> pushforward_measure f (group_carrier G) m = m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier m = group_carrier G /\
                topspace top = group_carrier (G:A group)`
  STRIP_ASSUME_TAC THENL
  [UNDISCH_TAC `haar_measure G top (m:A measure_space)` THEN
   SIMP_TAC[haar_measure; left_invariant_measure; topological_group];
   ALL_TAC] THEN
  SUBGOAL_THEN `homeomorphic_map (top,top) (f:A->A)` ASSUME_TAC THENL
  [REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN EXISTS_TAC `f:A->A` THEN
   ASM_SIMP_TAC[homeomorphic_maps];
   ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                 `f:A->A`] HAAR_MODULUS_EQ_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `group_automorphism G ((f:A->A) o f) /\
                homeomorphic_map (top,top) ((f:A->A) o f)`
  STRIP_ASSUME_TAC THENL
  [ASM_SMT_TAC[group_automorphism; GROUP_ISOMORPHISM_COMPOSE;
                  HOMEOMORPHIC_MAP_COMPOSE];
   ALL_TAC] THEN
  SUBGOAL_THEN `haar_modulus G top ((f:A->A) o f) = &1` MP_TAC THENL
  [X_CHOOSE_THEN `u:A->bool` STRIP_ASSUME_TAC
    (MATCH_MP HAAR_MEASURE_OPEN_FINITE_POS
      (ASSUME `haar_measure G top (m:A measure_space)`)) THEN
   SUBGOAL_THEN `IMAGE ((f:A->A) o f) u = u` ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE
      `(!x:A. x IN u ==> (g:A->A) x = x) ==> IMAGE g u = u`) THEN
    REWRITE_TAC[o_THM] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN ASM SET_TAC[];
    ALL_TAC] THEN
   MATCH_MP_TAC HAAR_MODULUS_UNIQUE THEN
   MAP_EVERY EXISTS_TAC [`m:A measure_space`; `u:A->bool`] THEN
   ASM_SIMP_TAC[REAL_MUL_LID; REAL_LT_IMP_NZ];
   ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                 `f:A->A`; `f:A->A`] HAAR_MODULUS_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                 `f:A->A`] HAAR_MODULUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  SPEC_TAC(`haar_modulus G top (f:A->A)`,`r:real`) THEN
  GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(REAL_RING `r * r = &1 ==> r = &1 \/ r = -- &1`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REAL_ARITH_TAC);;

(* A Haar measure on G = Z C, with Z central and C compact, is right         *)
(* invariant.                                                                *)
(* The right translation modulus is multiplicative, 1 on z and bounded       *)
(* on c, so 1.                                                               *)
let HAAR_MEASURE_RIGHT_INVARIANT_CENTRAL_COMPACT = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (z:A->bool) (c:A->bool).
        haar_measure G top m /\ second_countable top /\
        z SUBSET group_carrier G /\
        (!x y. x IN z /\ y IN group_carrier G
               ==> group_mul G y x = group_mul G x y) /\
        compact_in top c /\
        (!g. g IN group_carrier G
             ==> ?x k. x IN z /\ k IN c /\ g = group_mul G x k)
        ==> right_invariant_measure G m`,
  REPEAT GEN_TAC THEN INTRO_TAC "haar sc zsub zcen cpt cover" THEN
  USE_THEN "haar" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
  SUBGOAL_THEN `measure_carrier m = group_carrier (G:A group)` ASSUME_TAC THENL
  [UNDISCH_TAC `left_invariant_measure G (m:A measure_space)` THEN
   SIMP_TAC[left_invariant_measure];
   ALL_TAC] THEN
  SUBGOAL_THEN `!s:A->bool. compact_in top s ==> s IN measure_finite m`
  (LABEL_TAC "cf") THENL
  [UNDISCH_TAC `radon_measure top (m:A measure_space)` THEN
   REWRITE_TAC[radon_measure] THEN DISCH_THEN(ACCEPT_TAC o el 3 o CONJUNCTS);
   ALL_TAC] THEN
  SUBGOAL_THEN
   `?k:A->bool. compact_in top k /\ k IN measure_finite m /\
                k IN measure_sets m /\ &0 < measure_value m k`
  STRIP_ASSUME_TAC THENL
  [MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`]
     HAAR_MEASURE_OPEN_FINITE_POS) THEN
   ASM_REWRITE_TAC[] THEN
   DISCH_THEN(X_CHOOSE_THEN `u:A->bool` STRIP_ASSUME_TAC) THEN
   UNDISCH_TAC `radon_measure top (m:A measure_space)` THEN
   REWRITE_TAC[radon_measure] THEN
   DISCH_THEN(MP_TAC o SPECL [`u:A->bool`; `&0:real`] o last o CONJUNCTS) THEN
   ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
   X_GEN_TAC `k:A->bool` THEN STRIP_TAC THEN
   SUBGOAL_THEN `(k:A->bool) IN measure_finite m` ASSUME_TAC THENL
   [USE_THEN "cf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
   ASM_REWRITE_TAC[] THEN
   MP_TAC(ISPEC `m:A measure_space` MEASURE_FINITE_SUBSET_SETS) THEN
   REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
   ALL_TAC] THEN
  SUBGOAL_THEN `(c:A->bool) SUBSET group_carrier G /\
                (k:A->bool) SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
  [MP_TAC(ISPECL [`top:A topology`; `c:A->bool`]
       COMPACT_IN_SUBSET_TOPSPACE) THEN
   MP_TAC(ISPECL [`top:A topology`; `k:A->bool`]
        COMPACT_IN_SUBSET_TOPSPACE) THEN
   ASM_REWRITE_TAC[] THEN SIMP_TAC[];
   ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. b IN group_carrier G
        ==> &0 < haar_modulus G top (\x. group_mul G (x:A) b)`
  (LABEL_TAC "pos") THENL
  [REPEAT STRIP_TAC THEN
   MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`; `b:A`]
     HAAR_MODULUS_RIGHT_MUL) THEN
   ASM_SIMP_TAC[];
   ALL_TAC] THEN
  SUBGOAL_THEN
   `!b s. b IN group_carrier G /\ s IN measure_sets m
          ==> IMAGE (\x. group_mul G x b) s IN measure_sets m /\
              (IMAGE (\x. group_mul G x b) s IN measure_finite m <=>
               s IN measure_finite m) /\
              measure_value m (IMAGE (\x. group_mul G x b) s) =
              haar_modulus G top (\x. group_mul G (x:A) b) *
              measure_value m s`
  (LABEL_TAC "rm") THENL
  [REPEAT STRIP_TAC THEN
   MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`; `b:A`]
     HAAR_MODULUS_RIGHT_MUL) THEN
   ASM_SIMP_TAC[];
   ALL_TAC] THEN
  SUBGOAL_THEN
   `haar_modulus G top (\x. group_mul G (x:A) (group_id G)) = &1`
  (LABEL_TAC "id1") THENL
  [MATCH_MP_TAC REAL_EQ_RCANCEL_IMP THEN
   EXISTS_TAC `measure_value m (k:A->bool)` THEN
   CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
   USE_THEN "rm" (MP_TAC o SPECL [`group_id G:A`; `k:A->bool`]) THEN
   ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_ID]; ALL_TAC] THEN
   DISCH_THEN(SUBST1_TAC o SYM o last o CONJUNCTS) THEN
   REWRITE_TAC[REAL_MUL_LID] THEN AP_TERM_TAC THEN
   MATCH_MP_TAC(SET_RULE
     `!f s:A->bool. (!x. x IN s ==> f x = x) ==> IMAGE f s = s`) THEN
   X_GEN_TAC `y:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
   MATCH_MP_TAC GROUP_MUL_RID THEN
   MP_TAC(SET_RULE `(k:A->bool) SUBSET group_carrier G /\ y IN k
                    ==> y IN group_carrier G`) THEN
   ASM_REWRITE_TAC[];
   ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN group_carrier G /\ b IN group_carrier G
          ==> haar_modulus G top (\x. group_mul G x (group_mul G a b)) =
              haar_modulus G top (\x. group_mul G (x:A) a) *
              haar_modulus G top (\x. group_mul G x b)`
  (LABEL_TAC "mul") THENL
  [REPEAT STRIP_TAC THEN
   MATCH_MP_TAC REAL_EQ_RCANCEL_IMP THEN
   EXISTS_TAC `measure_value m (k:A->bool)` THEN
   CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
   SUBGOAL_THEN
    `IMAGE (\x. group_mul G x (group_mul G a b)) k =
     IMAGE (\x. group_mul G x b) (IMAGE (\x. group_mul G (x:A) a) k)`
   ASSUME_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN
    MATCH_MP_TAC(SET_RULE
     `!f g:A->A s. (!x. x IN s ==> f x = g x) ==> IMAGE f s = IMAGE g s`) THEN
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(SET_RULE `(k:A->bool) SUBSET group_carrier G /\ y IN k
                     ==> y IN group_carrier G`) THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC];
    ALL_TAC] THEN
   USE_THEN "rm" (MP_TAC o SPECL [`a:A`; `k:A->bool`]) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
   USE_THEN "rm" (MP_TAC o SPECL
     [`b:A`; `IMAGE (\x. group_mul G (x:A) a) k`]) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
   USE_THEN "rm" (MP_TAC o SPECL [`group_mul G a b:A`; `k:A->bool`]) THEN
   ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REAL_ARITH_TAC;
   ALL_TAC] THEN
  SUBGOAL_THEN
   `!g n. g IN group_carrier G
          ==> haar_modulus G top (\x. group_mul G x (group_pow G g n)) =
              haar_modulus G top (\x. group_mul G (x:A) g) pow n`
  (LABEL_TAC "pow") THENL
  [GEN_TAC THEN INDUCT_TAC THEN DISCH_TAC THEN
   ASM_REWRITE_TAC[group_pow; real_pow] THEN ASM_SIMP_TAC[GROUP_POW];
   ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN z ==> haar_modulus G top (\x. group_mul G (x:A) w) = &1`
  (LABEL_TAC "cen1") THENL
  [X_GEN_TAC `w:A` THEN DISCH_TAC THEN
   SUBGOAL_THEN `(w:A) IN group_carrier G` ASSUME_TAC THENL
   [MP_TAC(SET_RULE `(z:A->bool) SUBSET group_carrier G /\ w IN z
                     ==> w IN group_carrier G`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
   MATCH_MP_TAC REAL_EQ_RCANCEL_IMP THEN
   EXISTS_TAC `measure_value m (k:A->bool)` THEN
   CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
   USE_THEN "rm" (MP_TAC o SPECL [`w:A`; `k:A->bool`]) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
   DISCH_THEN(SUBST1_TAC o SYM o last o CONJUNCTS) THEN
   REWRITE_TAC[REAL_MUL_LID] THEN
   SUBGOAL_THEN `IMAGE (\x. group_mul G x w) k = left_coset G w (k:A->bool)`
   SUBST1_TAC THENL
   [REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN
    MATCH_MP_TAC(SET_RULE
     `!f g:A->A s. (!x. x IN s ==> f x = g x) ==> IMAGE f s = IMAGE g s`) THEN
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "zcen" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SET_RULE `(k:A->bool) SUBSET group_carrier G /\ y IN k
                     ==> y IN group_carrier G`) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `w:A`; `k:A->bool`]
      LEFT_INVARIANT_MEASURE_TRANSLATE) THEN
    ASM_SIMP_TAC[]];
   REMOVE_THEN "zcen" (K ALL_TAC)] THEN
  SUBGOAL_THEN
   `?M. !q. q IN c ==> haar_modulus G top (\x. group_mul G (x:A) q) <= M`
  (X_CHOOSE_THEN `M:real` (LABEL_TAC "bound")) THENL
  [ABBREV_TAC `l = IMAGE (\p. group_mul G (FST p) (SND p))
                         ((k:A->bool) CROSS (c:A->bool))` THEN
   SUBGOAL_THEN `compact_in top (l:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `prod_topology (top:A topology) top` THEN
    ASM_REWRITE_TAC[COMPACT_IN_CROSS];
    ALL_TAC] THEN
   EXISTS_TAC `measure_value m (l:A->bool) / measure_value m (k:A->bool)` THEN
   X_GEN_TAC `q:A` THEN DISCH_TAC THEN
   SUBGOAL_THEN `(q:A) IN group_carrier G` ASSUME_TAC THENL
   [MP_TAC(SET_RULE `(c:A->bool) SUBSET group_carrier G /\ q IN c
                     ==> q IN group_carrier G`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
   ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
   USE_THEN "rm" (MP_TAC o SPECL [`q:A`; `k:A->bool`]) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
   DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
                        SUBST1_TAC(SYM(last(CONJUNCTS th)))) THEN
   MATCH_MP_TAC MEASURE_VALUE_MONO THEN ASM_SIMP_TAC[] THEN
   EXPAND_TAC "l" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
   X_GEN_TAC `y:A` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
   EXISTS_TAC `(y:A,q:A)` THEN ASM_REWRITE_TAC[IN_CROSS; FST; SND];
   ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> haar_modulus G top (\x. group_mul G (x:A) g) <= &1`
  (LABEL_TAC "le1") THENL
  [X_GEN_TAC `g:A` THEN DISCH_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN
   DISCH_THEN(MP_TAC o SPEC `M:real` o MATCH_MP REAL_ARCH_POW) THEN
   DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
   USE_THEN "cover" (MP_TAC o SPEC `group_pow G g n:A`) THEN
   ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
   DISCH_THEN(X_CHOOSE_THEN `w:A` (X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC)) THEN
   SUBGOAL_THEN `(w:A) IN group_carrier G /\ (q:A) IN group_carrier G`
   STRIP_ASSUME_TAC THENL
   [MP_TAC(SET_RULE `(z:A->bool) SUBSET group_carrier G /\
                     (c:A->bool) SUBSET group_carrier G /\ w IN z /\ q IN c
                     ==> w IN group_carrier G /\ q IN group_carrier G`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
   SUBGOAL_THEN `haar_modulus G top (\x. group_mul G (x:A) w) = &1`
   ASSUME_TAC THENL
   [USE_THEN "cen1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
   USE_THEN "mul" (MP_TAC o SPECL [`w:A`; `q:A`]) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
   USE_THEN "pow" (MP_TAC o SPECL [`g:A`; `n:num`]) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
   USE_THEN "bound" (MP_TAC o SPEC `q:A`) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
   ASM_REWRITE_TAC[REAL_MUL_LID] THEN ASM_REAL_ARITH_TAC;
   ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> haar_modulus G top (\x. group_mul G (x:A) g) = &1`
  (LABEL_TAC "one") THENL
  [X_GEN_TAC `g:A` THEN DISCH_TAC THEN
   SUBGOAL_THEN `group_inv G g IN group_carrier (G:A group)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
   USE_THEN "mul" (MP_TAC o SPECL [`g:A`; `group_inv G g:A`]) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
   SUBGOAL_THEN `group_mul G g (group_inv G g) = group_id (G:A group)`
   SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_MUL_RINV]; ALL_TAC] THEN
   USE_THEN "id1" SUBST1_TAC THEN DISCH_TAC THEN
   USE_THEN "le1" (MP_TAC o SPEC `g:A`) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
   USE_THEN "le1" (MP_TAC o SPEC `group_inv G g:A`) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
   USE_THEN "pos" (MP_TAC o SPEC `g:A`) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
   MP_TAC(SPECL [`haar_modulus G top (\x. group_mul G (x:A) g)`;
                 `haar_modulus G top (\x. group_mul G (x:A) (group_inv G g))`;
                 `&1:real`] REAL_LE_LMUL) THEN
   ASM_REAL_ARITH_TAC;
   ALL_TAC] THEN
  REWRITE_TAC[right_invariant_measure] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PUSHFORWARD_MEASURE_EQ_SELF o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN X_GEN_TAC `t:A->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `group_inv G a IN group_carrier (G:A group)` ASSUME_TAC THENL
  [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier G /\ group_mul G x a IN t} =
    IMAGE (\x. group_mul G x (group_inv G a)) (t:A->bool)`
  SUBST1_TAC THENL
  [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN X_GEN_TAC `y:A` THEN
   EQ_TAC THENL
   [STRIP_TAC THEN EXISTS_TAC `group_mul G y a:A` THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_RID];
    DISCH_THEN(X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(v:A) IN group_carrier G` ASSUME_TAC THENL
    [MP_TAC(SET_RULE `(t:A->bool) SUBSET group_carrier G /\ v IN t
                      ==> v IN group_carrier G`) THEN
     ASM_REWRITE_TAC[];
     ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL; GSYM GROUP_MUL_ASSOC; GROUP_MUL_LINV;
                 GROUP_MUL_RID]];
   ALL_TAC] THEN
  ASM_CASES_TAC `(t:A->bool) IN measure_sets m` THENL
  [USE_THEN "rm" (MP_TAC o SPECL [`group_inv G a:A`; `t:A->bool`]) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
   USE_THEN "one" (MP_TAC o SPEC `group_inv G a:A`) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
   DISCH_THEN SUBST1_TAC THEN
   REWRITE_TAC[REAL_MUL_LID] THEN ASM_SIMP_TAC[REAL_MUL_LID];
   ALL_TAC] THEN
  SUBGOAL_THEN
   `~(IMAGE (\x. group_mul G x (group_inv G a)) t IN
      measure_sets (m:A measure_space))`
  ASSUME_TAC THENL
  [DISCH_TAC THEN UNDISCH_TAC `~((t:A->bool) IN measure_sets m)` THEN
   REWRITE_TAC[] THEN
   SUBGOAL_THEN
    `t = IMAGE (\x. group_mul G x a)
               (IMAGE (\x. group_mul G x (group_inv G a)) (t:A->bool))`
   SUBST1_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN
    MATCH_MP_TAC(SET_RULE
     `!f s:A->bool. (!x. x IN s ==> f x = x) ==> s = IMAGE f s`) THEN
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(SET_RULE `(t:A->bool) SUBSET group_carrier G /\ y IN t
                     ==> y IN group_carrier G`) THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_RID];
    USE_THEN "rm" (MP_TAC o SPECL
      [`a:A`; `IMAGE (\x. group_mul G x (group_inv G a)) (t:A->bool)`]) THEN
    ASM_SIMP_TAC[]];
   ALL_TAC] THEN
  SUBGOAL_THEN
   `~(IMAGE (\x. group_mul G x (group_inv G a)) t IN
      measure_finite (m:A measure_space)) /\
    ~((t:A->bool) IN measure_finite m)`
  STRIP_ASSUME_TAC THENL
  [MP_TAC(ISPEC `m:A measure_space` MEASURE_FINITE_SUBSET_SETS) THEN
   UNDISCH_TAC `~((t:A->bool) IN measure_sets m)` THEN
   UNDISCH_TAC `~(IMAGE (\x. group_mul G x (group_inv G a)) t IN
                  measure_sets (m:A measure_space))` THEN
   SET_TAC[];
   ALL_TAC] THEN
  ASM_SIMP_TAC[MEASURE_VALUE_NOT_FINITE]);;

(* ------------------------------------------------------------------------- *)
(* Invariant measures on homogeneous spaces with compact stabilizers.        *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Measure helpers: increasing unions, swaps and sections of product sets.   *)
(* ------------------------------------------------------------------------- *)

let MEASURE_SCALE_INCREASING_UNIONS_PAIR = prove
 (`!(nu:X measure_space) (m:A measure_space) (a:num->X->bool)
    (d:num->A->bool) s t c.
     &0 <= c /\
     (!n. a n IN measure_finite nu) /\ (!n. d n IN measure_finite m) /\
     (!n. a n SUBSET a(SUC n)) /\ (!n. d n SUBSET d(SUC n)) /\
     UNIONS {a n | n IN (:num)} = s /\ UNIONS {d n | n IN (:num)} = t /\
     (!n. measure_value nu (a n) = c * measure_value m (d n))
     ==> (s IN measure_finite nu <=> c = &0 \/ t IN measure_finite m) /\
         measure_value nu s = c * measure_value m t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`nu:X measure_space`; `a:num->X->bool`]
    MEASURE_INCREASING_UNIONS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `d:num->A->bool`]
    MEASURE_INCREASING_UNIONS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ft") (LABEL_TAC "lt")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fs") (LABEL_TAC "ls")) THEN
  ASM_CASES_TAC `(c:real) = &0` THENL
  [FIRST_X_ASSUM SUBST_ALL_TAC THEN
   RULE_ASSUM_TAC(REWRITE_RULE[REAL_MUL_LZERO]) THEN
   REWRITE_TAC[REAL_MUL_LZERO] THEN
   SUBGOAL_THEN `s IN measure_finite (nu:X measure_space)` ASSUME_TAC THENL
   [REMOVE_THEN "fs" (fun th -> REWRITE_TAC[th]) THEN
    EXISTS_TAC `&0:real` THEN REWRITE_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
   REMOVE_THEN "fs" (K ALL_TAC) THEN ASM_REWRITE_TAC[] THEN
   MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
   EXISTS_TAC `\n:num. (&0:real)` THEN
   ASM_SIMP_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; REALLIM_CONST];
   ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (c:real)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]
    THEN
  SUBGOAL_THEN `s IN measure_finite (nu:X measure_space) <=>
                t IN measure_finite (m:A measure_space)` (LABEL_TAC "st")
  THENL
  [REMOVE_THEN "fs" (fun th -> REWRITE_TAC[th]) THEN
   REMOVE_THEN "ft" (fun th -> REWRITE_TAC[th]) THEN
   EQ_TAC THEN DISCH_THEN(X_CHOOSE_TAC `B:real`) THENL
   [EXISTS_TAC `(B:real) / c` THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `(c:real) * B` THEN ASM_SIMP_TAC[REAL_LE_LMUL_EQ]];
   ALL_TAC] THEN
  REMOVE_THEN "fs" (K ALL_TAC) THEN REMOVE_THEN "ft" (K ALL_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `t IN measure_finite (m:A measure_space)` THENL
  [MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
   EXISTS_TAC `\n:num. (c:real) * measure_value m (d n:A->bool)` THEN
   ASM_SIMP_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; REALLIM_LMUL];
   ASM_SMT_TAC[MEASURE_VALUE_NOT_FINITE; REAL_MUL_RZERO]]);;

let PROD_MEASURE_SWAP_PREIMAGE = prove
 (`!(m1:A measure_space) (m2:B measure_space) e.
     e SUBSET measure_carrier m1 CROSS measure_carrier m2
     ==> ({q | q IN measure_carrier m2 CROSS measure_carrier m1 /\
               (SND q,FST q) IN e} IN measure_finite (prod_measure m2 m1) <=>
          e IN measure_finite (prod_measure m1 m2)) /\
         measure_value (prod_measure m2 m1)
           {q | q IN measure_carrier m2 CROSS measure_carrier m1 /\
                (SND q,FST q) IN e} =
         measure_value (prod_measure m1 m2) e`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBST1_TAC(SYM(ISPECL [`m1:A measure_space`; `m2:B measure_space`]
                   PROD_MEASURE_SWAP)) THEN
  MP_TAC(ISPECL [`\z:A#B. SND z,FST z`;
                 `measure_carrier (m2:B measure_space) CROSS
                  measure_carrier (m1:A measure_space)`;
                 `prod_measure (m1:A measure_space) (m2:B measure_space)`]
         PUSHFORWARD_MEASURE) THEN
  ANTS_TAC THENL
  [REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS; FST; SND] THEN
   MESON_TAC[];
   ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BETA_TAC THEN
  SUBGOAL_THEN
   `{x | x IN measure_carrier (prod_measure m1 m2) /\
         (SND x,FST x) IN
         {q | q IN measure_carrier m2 CROSS measure_carrier m1 /\
              (SND q,FST q) IN e}} = e:A#B->bool`
  ASSUME_TAC THENL
  [FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[SUBSET; FORALL_PAIR_THM; IN_CROSS]) THEN
   REWRITE_TAC[EXTENSION; IN_ELIM_THM; PROD_MEASURE_CARRIER; FORALL_PAIR_THM;
               IN_CROSS; FST; SND] THEN
   MESON_TAC[];
   ALL_TAC] THEN
  SUBGOAL_THEN
   `{q | q IN measure_carrier m2 CROSS measure_carrier m1 /\
         (SND q,FST q) IN e} SUBSET
    measure_carrier (m2:B measure_space) CROSS
    measure_carrier (m1:A measure_space)`
  ASSUME_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[]);;

let PROD_MEASURE_SECTIONS_SCALE = prove
 (`!(m1:A measure_space) (m2:B measure_space) e e' a b.
     e IN measure_finite (prod_measure m1 m2) /\
     e' IN measure_finite (prod_measure m1 m2) /\
     (!x. x IN measure_carrier m1
          ==> a * measure_value m2 {y | (x,y) IN e} =
              b * measure_value m2 {y | (x,y) IN e'})
     ==> a * measure_value (prod_measure m1 m2) e =
         b * measure_value (prod_measure m1 m2) e'`,
  REPEAT STRIP_TAC THEN
  MP_TAC(MATCH_MP TONELLI_SETS (ASSUME
   `e' IN measure_finite (prod_measure (m1:A measure_space)
                                       (m2:B measure_space))`)) THEN
  MP_TAC(MATCH_MP TONELLI_SETS (ASSUME
   `e IN measure_finite (prod_measure (m1:A measure_space)
                                      (m2:B measure_space))`)) THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GSYM MEASURE_REAL_INTEGRAL_LMUL] THEN
  MATCH_MP_TAC(MESON[MEASURE_REAL_INTEGRAL_EQ_ON]
   `!m f g. (!x. x IN measure_carrier m ==> f x = g x)
            ==> measure_real_integral m f =
                measure_real_integral m (g:A->real)`) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Invariant measures on homogeneous spaces are multiples of the image       *)
(* of Haar measure.                                                          *)
(* ------------------------------------------------------------------------- *)

let HOMOGENEOUS_INVARIANT_MEASURE_HAAR_MULTIPLE = prove
 (`!(G:A group) (top:A topology) (m:A measure_space)
    (topx:X topology) (act:A->X->X) (z:X) (nu:X measure_space).
        haar_measure G top m /\ second_countable top /\
        locally_compact_space topx /\ hausdorff_space topx /\
        second_countable topx /\
        group_action G (topspace topx) act /\
        continuous_map (prod_topology top topx,topx)
                       (\p:A#X. act (FST p) (SND p)) /\
        z IN topspace topx /\
        (!x. x IN topspace topx ==> ?a. a IN group_carrier G /\ act a z = x) /\
        compact_in top (group_stabilizer G act z) /\
        measure_carrier nu = topspace topx /\
        (!s. borel_in topx s ==> s IN measure_sets nu) /\
        (!k. compact_in topx k ==> k IN measure_finite nu) /\
        (!a. a IN group_carrier G
             ==> pushforward_measure (act a) (topspace topx) nu = nu)
        ==> ?c. &0 <= c /\
                !s. borel_in topx s
                    ==> (s IN measure_finite nu <=>
                         c = &0 \/
                         {a | a IN group_carrier G /\ act a z IN s} IN
                         measure_finite m) /\
                        measure_value nu s =
                        c * measure_value m
                              {a | a IN group_carrier G /\ act a z IN s}`,
  let HOMOGENEOUS_ACTION_CONTINUOUS = prove
   (`!(top:A topology) (topx:X topology) (act:A->X->X) (top0:B topology)
      f g.
       continuous_map (prod_topology top topx,topx)
                      (\p:A#X. act (FST p) (SND p)) /\
       continuous_map (top0,top) f /\ continuous_map (top0,topx) g
       ==> continuous_map (top0,topx) (\w. act (f w) (g w))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\w:B. (act:A->X->X) (f w) (g w)) =
                  (\p:A#X. act (FST p) (SND p)) o (\w. f w,g w)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; FST; SND]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `prod_topology (top:A topology) (topx:X topology)` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRED]) in
  let HOMOGENEOUS_ORBIT_CONTINUOUS = prove
   (`!(G:A group) (top:A topology) (topx:X topology) (act:A->X->X) (z:X).
       topological_group G top /\
       continuous_map (prod_topology top topx,topx)
                      (\p:A#X. act (FST p) (SND p)) /\
       z IN topspace topx
       ==> continuous_map (top,topx) (\a. act a z) /\
           continuous_map (prod_topology top topx,topx)
                          (\p:A#X. act (group_inv G (FST p)) (SND p)) /\
           continuous_map (top,topx) (\a. act (group_inv G a) z)`,
    REPEAT STRIP_TAC THENL
    [MP_TAC(BETA_RULE(ISPECL [`top:A topology`; `topx:X topology`;
       `act:A->X->X`; `top:A topology`; `\a:A. a`; `\a:A. (z:X)`]
       HOMOGENEOUS_ACTION_CONTINUOUS)) THEN
     ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST];
     MP_TAC(BETA_RULE(ISPECL [`top:A topology`; `topx:X topology`;
       `act:A->X->X`; `prod_topology (top:A topology) (topx:X topology)`;
       `\p:A#X. group_inv G (FST p)`; `\p:A#X. SND p`]
         HOMOGENEOUS_ACTION_CONTINUOUS)) THEN
     ASM_SIMP_TAC[CONTINUOUS_MAP_GROUP_INV; CONTINUOUS_MAP_FST;
                  CONTINUOUS_MAP_SND; ETA_AX];
     MP_TAC(BETA_RULE(ISPECL [`top:A topology`; `topx:X topology`;
       `act:A->X->X`; `top:A topology`; `\a:A. group_inv G a`;
       `\a:A. (z:X)`] HOMOGENEOUS_ACTION_CONTINUOUS)) THEN
     ASM_SIMP_TAC[CONTINUOUS_MAP_GROUP_INV; CONTINUOUS_MAP_ID;
                  CONTINUOUS_MAP_CONST]]) in
  let HOMOGENEOUS_COMPACT_PRODUCT = prove
   (`!(G:A group) (top:A topology) w s v.
       topological_group G top /\ compact_in top w /\ compact_in top s /\
       compact_in top v
       ==> compact_in top
            (IMAGE (\p. group_mul G (FST p)
                          (group_mul G (FST(SND p)) (group_inv G (SND(SND p)))))
                   (w CROSS (s CROSS v)))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `prod_topology (top:A topology) (prod_topology top top)` THEN
    ASM_REWRITE_TAC[COMPACT_IN_CROSS] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_FST] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
    [MATCH_MP_TAC CONTINUOUS_MAP_FST_OF THEN EXISTS_TAC `top:A topology` THEN
     REWRITE_TAC[CONTINUOUS_MAP_SND];
     MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN ASM_REWRITE_TAC[] THEN
     MATCH_MP_TAC CONTINUOUS_MAP_SND_OF THEN EXISTS_TAC `top:A topology` THEN
     REWRITE_TAC[CONTINUOUS_MAP_SND]]) in
  let HOMOGENEOUS_GROUP_SECTIONS = prove
   (`!(G:A group) (topx:X topology) (act:A->X->X) (nu:X measure_space) g s t.
       group_action G (topspace topx) act /\
       measure_carrier nu = topspace topx /\
       (!a. a IN group_carrier G
            ==> pushforward_measure (act a) (topspace topx) nu = nu) /\
       g IN group_carrier G
       ==> measure_value nu {y | y IN topspace topx /\ act g y IN s /\ y IN t} =
           measure_value nu {x | x IN topspace topx /\ x IN s /\
                                 act (group_inv G g) x IN t}`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_action]) THEN
    SUBGOAL_THEN `!y:X. y IN topspace topx
                        ==> (act:A->X->X) (group_inv G g) (act g y) = y`
    ASSUME_TAC THENL [ASM_SMT_TAC[GROUP_ACTION_LINV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `{y | y IN topspace topx /\ (act:A->X->X) g y IN s /\ y IN t} =
      {y | y IN measure_carrier nu /\
           act g y IN {x | x IN topspace topx /\ x IN s /\
                           act (group_inv G g) x IN t}}`
    SUBST1_TAC THENL
    [ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `y:X` THEN
     ASM_CASES_TAC `(y:X) IN topspace topx` THEN ASM_SIMP_TAC[];
     ALL_TAC] THEN
    SUBGOAL_THEN
     `{x | x IN topspace topx /\ x IN s /\
           (act:A->X->X) (group_inv G g) x IN t} SUBSET topspace topx`
    ASSUME_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`(act:A->X->X) g`; `topspace topx:X->bool`;
                   `nu:X measure_space`] PUSHFORWARD_MEASURE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o C AP_THM
      `{x | x IN topspace topx /\ x IN s /\
            (act:A->X->X) (group_inv G g) x IN t}` o last o CONJUNCTS) THEN
    ASM_SIMP_TAC[]) in
  let HOMOGENEOUS_POINT_SECTIONS = prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (topx:X topology)
      (act:A->X->X) (z:X) a0 s.
       haar_measure G top m /\ second_countable top /\
       group_action G (topspace topx) act /\ z IN topspace topx /\
       a0 IN group_carrier G /\
       {a | a IN group_carrier G /\ act a z IN s} IN measure_sets m
       ==> measure_value m {g | g IN group_carrier G /\ act g (act a0 z) IN s} =
           haar_modulus G top (\x. group_mul G x (group_inv G a0)) *
           measure_value m {a | a IN group_carrier G /\ act a z IN s}`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_action]) THEN
    SUBGOAL_THEN `(act:A->X->X) (group_inv G a0) (act a0 z) = z`
    ASSUME_TAC THENL [ASM_SMT_TAC[GROUP_ACTION_LINV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `{g | g IN group_carrier G /\ (act:A->X->X) g (act a0 z) IN s} =
      IMAGE (\x. group_mul G x (group_inv G a0))
            {a | a IN group_carrier G /\ act a z IN s}`
    SUBST1_TAC THENL
    [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN X_GEN_TAC `g:A` THEN
     EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC `group_mul G g a0:A` THEN
      ASM_SIMP_TAC[GROUP_MUL; GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                   GROUP_MUL_RID];
      DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]];
     ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                   `group_inv G a0:A`] HAAR_MODULUS_RIGHT_MUL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `{a | a IN group_carrier G /\
                                   (act:A->X->X) a z IN s}` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[]) in
  let HOMOGENEOUS_PRODUCT_MEMBER = prove
   (`!(G:A group) (s:X->bool) (act:A->X->X) (z:X) w v g w0 v0.
       group_action G s act /\ z IN s /\
       w SUBSET group_carrier G /\ v SUBSET group_carrier G /\
       w0 IN w /\ v0 IN v /\ g IN group_carrier G /\
       act g (act v0 z) = act w0 z
       ==> g IN IMAGE (\p. group_mul G (FST p)
                            (group_mul G (FST(SND p)) (group_inv G (SND(SND
                              p)))))
                      (w CROSS (group_stabilizer G act z CROSS v))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(w0:A) IN group_carrier G /\ (v0:A) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `group_inv G (w0:A) IN group_carrier G /\
                  group_mul G g v0 IN group_carrier G /\
                  group_inv G v0 IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN `(act:A->X->X) (group_inv G w0) (act w0 z) = z` ASSUME_TAC
      THENL
    [MATCH_MP_TAC GROUP_ACTION_LINV THEN EXISTS_TAC `s:X->bool` THEN
     ASM_REWRITE_TAC[];
     ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; group_stabilizer;
                IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC
     [`w0:A`; `group_mul G (group_inv G w0) (group_mul G g v0):A`; `v0:A`] THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN CONJ_TAC THENL
    [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV; GROUP_MUL_RINV;
                  GROUP_MUL_RID] THEN
     ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_LID; GROUP_INV];
     FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_action]) THEN
     ASM_SIMP_TAC[]]) in
  let HOMOGENEOUS_PRODUCT_SETS_FINITE = prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (topx:X topology)
      (act:A->X->X) (z:X) (nu:X measure_space) v w t.
       haar_measure G top m /\ second_countable top /\
       locally_compact_space topx /\ hausdorff_space topx /\
       second_countable topx /\
       group_action G (topspace topx) act /\
       continuous_map (prod_topology top topx,topx)
                      (\p:A#X. act (FST p) (SND p)) /\
       z IN topspace topx /\
       compact_in top (group_stabilizer G act z) /\
       measure_carrier nu = topspace topx /\
       (!s. borel_in topx s ==> s IN measure_sets nu) /\
       (!k. compact_in topx k ==> k IN measure_finite nu) /\
       compact_in top v /\ compact_in top w /\
       borel_in topx t /\ t SUBSET IMAGE (\a. act a z) w
       ==> {p | p IN topspace(prod_topology top topx) /\ SND p IN t /\
                act (group_inv G (FST p)) (SND p) IN IMAGE (\a. act a z) v}
           IN measure_finite (prod_measure m nu) /\
           {p | p IN topspace(prod_topology top topx) /\
                act (FST p) (SND p) IN t /\ SND p IN IMAGE (\a. act a z) v}
           IN measure_finite (prod_measure m nu)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `topx:X topology`;
                   `act:A->X->X`; `z:X`] HOMOGENEOUS_ORBIT_CONTINUOUS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(w:A->bool) SUBSET group_carrier G /\
                  (v:A->bool) SUBSET group_carrier G`
    STRIP_ASSUME_TAC THENL
    [REWRITE_TAC[GSYM(ASSUME `topspace top = group_carrier (G:A group)`)] THEN
     CONJ_TAC THEN MATCH_MP_TAC COMPACT_IN_SUBSET_TOPSPACE THEN
     ASM_REWRITE_TAC[];
     ALL_TAC] THEN
    SUBGOAL_THEN `compact_in topx (IMAGE (\a. (act:A->X->X) a z) v) /\
                  compact_in topx (IMAGE (\a. (act:A->X->X) a z) w)`
    STRIP_ASSUME_TAC THENL
    [CONJ_TAC THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
     EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[];
     ALL_TAC] THEN
    SUBGOAL_THEN
     `compact_in top (IMAGE (\p. group_mul G (FST p) (group_mul G (FST(SND p))
                            (group_inv G (SND(SND p)))))
                     ((w:A->bool) CROSS
                      (group_stabilizer G (act:A->X->X) z CROSS v)))`
    ASSUME_TAC THENL
    [MATCH_MP_TAC HOMOGENEOUS_COMPACT_PRODUCT THEN ASM_REWRITE_TAC[]; ALL_TAC]
      THEN
    SUBGOAL_THEN `sigma_finite_measure (m:A measure_space) /\
                  sigma_finite_measure (nu:X measure_space)`
    STRIP_ASSUME_TAC THENL
    [CONJ_TAC THEN MATCH_MP_TAC SIGMA_FINITE_COMPACTS_FINITE THENL
     [EXISTS_TAC `top:A topology`; EXISTS_TAC `topx:X topology`] THEN
     ASM_REWRITE_TAC[];
     ALL_TAC] THEN
    SUBGOAL_THEN `!p. borel_in (prod_topology top topx) p
                      ==> p IN measure_sets (prod_measure (m:A measure_space)
                                                          (nu:X measure_space))`
    ASSUME_TAC THENL
    [REPEAT STRIP_TAC THEN MATCH_MP_TAC BOREL_IN_PROD_MEASURE_SETS THEN
     MAP_EVERY EXISTS_TAC [`top:A topology`; `topx:X topology`] THEN
     ASM_SIMP_TAC[OPEN_IMP_BOREL_IN];
     ALL_TAC] THEN
    SUBGOAL_THEN `!k1 k2. compact_in top k1 /\ compact_in topx k2
                  ==> (k1:A->bool) CROSS (k2:X->bool) IN
                      measure_finite (prod_measure m nu)`
    ASSUME_TAC THENL
    [REPEAT STRIP_TAC THEN
     MP_TAC(ISPECL [`m:A measure_space`; `nu:X measure_space`;
                    `k1:A->bool`; `k2:X->bool`] PROD_MEASURE_RECTANGLE) THEN
     ASM_SIMP_TAC[];
     ALL_TAC] THEN
    SUBGOAL_THEN
     `borel_in (prod_topology top topx)
       {p | p IN topspace(prod_topology top topx) /\ SND p IN t /\
            (act:A->X->X) (group_inv G (FST p)) (SND p) IN
            IMAGE (\a. act a z) v} /\
      borel_in (prod_topology top topx)
       {p | p IN topspace(prod_topology top topx) /\
            (act:A->X->X) (FST p) (SND p) IN t /\
            SND p IN IMAGE (\a. act a z) v}`
    STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL
     [MP_TAC(ISPECL [`prod_topology (top:A topology) (topx:X topology)`;
                     `topx:X topology`; `SND:A#X->X`;
                     `\p:A#X. (act:A->X->X) (group_inv G (FST p)) (SND p)`;
                     `t:X->bool`; `IMAGE (\a. (act:A->X->X) a z) v`]
                    BOREL_IN_PREIMAGE_BOREL_CLOSED);
      MP_TAC(ISPECL [`prod_topology (top:A topology) (topx:X topology)`;
                     `topx:X topology`;
                     `\p:A#X. (act:A->X->X) (FST p) (SND p)`; `SND:A#X->X`;
                     `t:X->bool`; `IMAGE (\a. (act:A->X->X) a z) v`]
                    BOREL_IN_PREIMAGE_BOREL_CLOSED)] THEN
     ASM_SIMP_TAC[CONTINUOUS_MAP_SND; COMPACT_IN_IMP_CLOSED_IN];
     ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC MEASURE_FINITE_SUBSET THENL
    [EXISTS_TAC
      `IMAGE (\p. group_mul G (FST p) (group_mul G (FST(SND p))
                            (group_inv G (SND(SND p)))))
             ((w:A->bool) CROSS (group_stabilizer G (act:A->X->X) z CROSS v))
       CROSS IMAGE (\a. (act:A->X->X) a z) w`;
     EXISTS_TAC
      `IMAGE (\p. group_mul G (FST p) (group_mul G (FST(SND p))
                            (group_inv G (SND(SND p)))))
             ((w:A->bool) CROSS (group_stabilizer G (act:A->X->X) z CROSS v))
       CROSS IMAGE (\a. (act:A->X->X) a z) v`] THEN
    REPEAT CONJ_TAC THEN TRY(ASM_SIMP_TAC[] THEN NO_TAC) THEN
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS;
                TOPSPACE_PROD_TOPOLOGY;
                ASSUME `topspace top = group_carrier (G:A group)`] THEN
    MAP_EVERY X_GEN_TAC [`g:A`; `x:X`] THEN STRIP_TAC THENL
    [SUBGOAL_THEN `(x:X) IN IMAGE (\a. (act:A->X->X) a z) w` ASSUME_TAC THENL
     [MATCH_MP_TAC(GEN_REWRITE_RULE I [SUBSET] (ASSUME
        `(t:X->bool) SUBSET IMAGE (\a. (act:A->X->X) a z) w`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
     CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
     FIRST_X_ASSUM(X_CHOOSE_THEN `w0:A` (CONJUNCTS_THEN2 SUBST_ALL_TAC
       ASSUME_TAC) o BETA_RULE o GEN_REWRITE_RULE I [IN_IMAGE]) THEN
     FIRST_X_ASSUM(X_CHOOSE_THEN `v0:A` STRIP_ASSUME_TAC o BETA_RULE o
       GEN_REWRITE_RULE I [IN_IMAGE]) THEN
     SUBGOAL_THEN `(act:A->X->X) g (act v0 z) = act w0 z` ASSUME_TAC THENL
     [SUBST1_TAC(SYM(ASSUME
        `(act:A->X->X) (group_inv G g) (act w0 z) = act v0 z`)) THEN
      MATCH_MP_TAC GROUP_ACTION_RINV THEN
      EXISTS_TAC `topspace topx:X->bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
     MATCH_MP_TAC HOMOGENEOUS_PRODUCT_MEMBER THEN
     MAP_EVERY EXISTS_TAC [`topspace topx:X->bool`; `w0:A`; `v0:A`] THEN
     ASM_REWRITE_TAC[];
     CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
     FIRST_X_ASSUM(X_CHOOSE_THEN `v0:A` (CONJUNCTS_THEN2 SUBST_ALL_TAC
       ASSUME_TAC) o BETA_RULE o GEN_REWRITE_RULE I [IN_IMAGE]) THEN
     MP_TAC(SPEC `(act:A->X->X) g (act v0 z)` (GEN_REWRITE_RULE I [SUBSET]
       (ASSUME `(t:X->bool) SUBSET IMAGE (\a. (act:A->X->X) a z) w`))) THEN
     ASM_REWRITE_TAC[] THEN
     DISCH_THEN(X_CHOOSE_THEN `w0:A` STRIP_ASSUME_TAC o BETA_RULE o
       GEN_REWRITE_RULE I [IN_IMAGE]) THEN
     MATCH_MP_TAC HOMOGENEOUS_PRODUCT_MEMBER THEN
     MAP_EVERY EXISTS_TAC [`topspace topx:X->bool`; `w0:A`; `v0:A`] THEN
     ASM_REWRITE_TAC[]]) in
  let HOMOGENEOUS_PREIMAGES_FINITE = prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (topx:X topology)
      (act:A->X->X) (z:X) u v w t.
       haar_measure G top m /\
       hausdorff_space topx /\
       group_action G (topspace topx) act /\
       continuous_map (prod_topology top topx,topx)
                      (\p:A#X. act (FST p) (SND p)) /\
       z IN topspace topx /\
       compact_in top (group_stabilizer G act z) /\
       open_in top u /\ compact_in top v /\ group_id G IN u /\ u SUBSET v /\
       compact_in top w /\ borel_in topx t /\ t SUBSET IMAGE (\a. act a z) w
       ==> {a | a IN group_carrier G /\ act a z IN t} IN measure_finite m /\
           {k | k IN group_carrier G /\
                act (group_inv G k) z IN IMAGE (\a. act a z) v}
           IN measure_finite m /\
           &0 < measure_value m
                 {k | k IN group_carrier G /\
                      act (group_inv G k) z IN IMAGE (\a. act a z) v} /\
           &0 < measure_value m
                 {a | a IN group_carrier G /\ act a z IN IMAGE (\a. act a z)
                   v}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `topx:X topology`;
                   `act:A->X->X`; `z:X`] HOMOGENEOUS_ORBIT_CONTINUOUS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASSUME_TAC(MP (SPEC `z:X` (CONJUNCT1(CONJUNCT2(GEN_REWRITE_RULE I
      [group_action] (ASSUME `group_action G (topspace topx) (act:A->X->X)`)))))
      (ASSUME `(z:X) IN topspace topx`)) THEN
    SUBGOAL_THEN `(v:A->bool) SUBSET group_carrier G /\ group_id G IN v`
    STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL
     [REWRITE_TAC[GSYM(ASSUME `topspace top = group_carrier (G:A group)`)] THEN
      MATCH_MP_TAC COMPACT_IN_SUBSET_TOPSPACE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC(GEN_REWRITE_RULE I [SUBSET]
        (ASSUME `(u:A->bool) SUBSET v`)) THEN ASM_REWRITE_TAC[]];
     ALL_TAC] THEN
    SUBGOAL_THEN `compact_in topx (IMAGE (\a. (act:A->X->X) a z) v)`
    ASSUME_TAC THENL
    [MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
     ASM_REWRITE_TAC[];
     ALL_TAC] THEN
    SUBGOAL_THEN `borel_in topx (IMAGE (\a. (act:A->X->X) a z) v)`
    ASSUME_TAC THENL
    [MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
     MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[];
     ALL_TAC] THEN
    SUBGOAL_THEN
     `!s. borel_in topx s
          ==> {a | a IN group_carrier G /\ (act:A->X->X) a z IN s} IN
              measure_sets m /\
              {k | k IN group_carrier G /\ act (group_inv G k) z IN s} IN
              measure_sets m`
    (LABEL_TAC "meas") THENL
    [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN
     MATCH_MP_TAC(ASSUME `!s. borel_in top s ==> s IN measure_sets
                                                   (m:A measure_space)`) THENL
     [MP_TAC(ISPECL [`top:A topology`; `topx:X topology`;
                     `\a. (act:A->X->X) a z`; `s:X->bool`]
                    BOREL_IN_CONTINUOUS_MAP_PREIMAGE);
      MP_TAC(ISPECL [`top:A topology`; `topx:X topology`;
                     `\a. (act:A->X->X) (group_inv G a) z`; `s:X->bool`]
                    BOREL_IN_CONTINUOUS_MAP_PREIMAGE)] THEN
     ASM_REWRITE_TAC[];
     ALL_TAC] THEN
    SUBGOAL_THEN
     `!w'. compact_in top w'
           ==> IMAGE (\p. group_mul G (FST p) (group_mul G (FST(SND p))
                            (group_inv G (SND(SND p)))))
                     (w' CROSS (group_stabilizer G (act:A->X->X) z CROSS v))
               IN measure_finite m`
    (LABEL_TAC "cf") THENL
    [REPEAT STRIP_TAC THEN
     MATCH_MP_TAC(ASSUME `!k. compact_in top k ==> k IN measure_finite
                                                    (m:A measure_space)`) THEN
     MATCH_MP_TAC HOMOGENEOUS_COMPACT_PRODUCT THEN ASM_REWRITE_TAC[];
     ALL_TAC] THEN
    SUBGOAL_THEN
     `!s w'. compact_in top w' /\ borel_in topx s /\
             s SUBSET IMAGE (\a. (act:A->X->X) a z) w'
             ==> {a | a IN group_carrier G /\ act a z IN s} IN measure_finite m`
    (LABEL_TAC "qf") THENL
    [REPEAT STRIP_TAC THEN
     SUBGOAL_THEN `(w':A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM(ASSUME `topspace top = group_carrier (G:A group)`)] THEN
      MATCH_MP_TAC COMPACT_IN_SUBSET_TOPSPACE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
     MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
     EXISTS_TAC
      `IMAGE (\p. group_mul G (FST p) (group_mul G (FST(SND p))
                            (group_inv G (SND(SND p)))))
             (w' CROSS (group_stabilizer G (act:A->X->X) z CROSS v))` THEN
     ASM_SIMP_TAC[] THEN
     REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `a:A` THEN STRIP_TAC THEN
     MP_TAC(SPEC `(act:A->X->X) a z` (GEN_REWRITE_RULE I [SUBSET]
       (ASSUME `(s:X->bool) SUBSET IMAGE (\a. (act:A->X->X) a z) w'`))) THEN
     ASM_REWRITE_TAC[] THEN
     DISCH_THEN(X_CHOOSE_THEN `w0:A` STRIP_ASSUME_TAC o BETA_RULE o
       GEN_REWRITE_RULE I [IN_IMAGE]) THEN
     MATCH_MP_TAC HOMOGENEOUS_PRODUCT_MEMBER THEN
     MAP_EVERY EXISTS_TAC [`topspace topx:X->bool`; `w0:A`; `group_id G:A`] THEN
     ASM_REWRITE_TAC[];
     ALL_TAC] THEN
    SUBGOAL_THEN
     `{k | k IN group_carrier G /\
           (act:A->X->X) (group_inv G k) z IN IMAGE (\a. act a z) v}
      IN measure_finite m`
    ASSUME_TAC THENL
    [MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
     EXISTS_TAC
      `IMAGE (\p. group_mul G (FST p) (group_mul G (FST(SND p))
                            (group_inv G (SND(SND p)))))
             ((v:A->bool) CROSS (group_stabilizer G (act:A->X->X) z CROSS v))`
               THEN
     ASM_SIMP_TAC[] THEN
     REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `k:A` THEN STRIP_TAC THEN
     FIRST_X_ASSUM(X_CHOOSE_THEN `v0:A` STRIP_ASSUME_TAC o BETA_RULE o
       GEN_REWRITE_RULE I [IN_IMAGE]) THEN
     MATCH_MP_TAC HOMOGENEOUS_PRODUCT_MEMBER THEN
     MAP_EVERY EXISTS_TAC [`topspace topx:X->bool`; `group_id G:A`; `v0:A`] THEN
     ASM_REWRITE_TAC[] THEN
     SUBST1_TAC(SYM(ASSUME `(act:A->X->X) (group_inv G k) z = act v0 z`)) THEN
     MATCH_MP_TAC GROUP_ACTION_RINV THEN EXISTS_TAC `topspace topx:X->bool` THEN
     ASM_REWRITE_TAC[];
     ALL_TAC] THEN
    SUBGOAL_THEN
     `!u0 r. open_in (top:A topology) u0 /\ ~(u0 = {}) /\ u0 SUBSET r /\
             r IN measure_finite (m:A measure_space)
             ==> &0 < measure_value m r`
    (LABEL_TAC "pos") THENL
    [REPEAT STRIP_TAC THEN
     SUBGOAL_THEN `(u0:A->bool) IN measure_finite m` ASSUME_TAC THENL
     [MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN EXISTS_TAC `r:A->bool` THEN
      ASM_SIMP_TAC[OPEN_IMP_BOREL_IN];
      ALL_TAC] THEN
     MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                    `u0:A->bool`] HAAR_MEASURE_OPEN_POS) THEN
     ASM_REWRITE_TAC[measure_null] THEN DISCH_TAC THEN
     MP_TAC(ISPECL [`m:A measure_space`; `u0:A->bool`; `r:A->bool`]
                   MEASURE_VALUE_MONO) THEN
     ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS] THEN
     MP_TAC(ISPECL [`m:A measure_space`; `u0:A->bool`] MEASURE_VALUE_POS) THEN
     UNDISCH_TAC `~(measure_value m (u0:A->bool) = &0)` THEN REAL_ARITH_TAC;
     ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
    [USE_THEN "qf" MATCH_MP_TAC THEN EXISTS_TAC `w:A->bool` THEN
     ASM_REWRITE_TAC[];
     ASM_REWRITE_TAC[];
     USE_THEN "pos" MATCH_MP_TAC THEN
     EXISTS_TAC `{k | k IN group_carrier G /\ group_inv G k IN (u:A->bool)}`
       THEN
     ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`group_inv G:A->A`; `top:A topology`; `top:A topology`;
                     `u:A->bool`] OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      EXISTS_TAC `group_id G:A` THEN ASM_SIMP_TAC[GROUP_ID; GROUP_INV_ID];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN X_GEN_TAC `k:A` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `group_inv G k:A` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(GEN_REWRITE_RULE I [SUBSET]
        (ASSUME `(u:A->bool) SUBSET v`)) THEN ASM_REWRITE_TAC[]];
     SUBGOAL_THEN `{a | a IN group_carrier G /\
                        (act:A->X->X) a z IN IMAGE (\a. act a z) v}
                   IN measure_finite m` ASSUME_TAC THENL
     [USE_THEN "qf" MATCH_MP_TAC THEN EXISTS_TAC `v:A->bool` THEN
      ASM_REWRITE_TAC[SUBSET_REFL];
      ALL_TAC] THEN
     USE_THEN "pos" MATCH_MP_TAC THEN EXISTS_TAC `u:A->bool` THEN
     ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `group_id G:A` THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN X_GEN_TAC `a:A` THEN
      DISCH_TAC THEN CONJ_TAC THENL
      [MATCH_MP_TAC(GEN_REWRITE_RULE I [SUBSET] (REWRITE_RULE
         [ASSUME `topspace top = group_carrier (G:A group)`]
         (MATCH_MP OPEN_IN_SUBSET (ASSUME `open_in top (u:A->bool)`)))) THEN
       ASM_REWRITE_TAC[];
       EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
       MATCH_MP_TAC(GEN_REWRITE_RULE I [SUBSET]
         (ASSUME `(u:A->bool) SUBSET v`)) THEN ASM_REWRITE_TAC[]]]]) in
  let set_f = `{p | p IN topspace(prod_topology (top:A topology) (topx:X
    topology)) /\
     SND p IN (t:X->bool) /\
     (act:A->X->X) (group_inv (G:A group) (FST p)) (SND p) IN
     IMAGE (\a. act a (z:X)) (v:A->bool)}` in
  let set_e = `{p | p IN topspace(prod_topology (top:A topology) (topx:X
    topology)) /\
     (act:A->X->X) (FST p) (SND p) IN (t:X->bool) /\
     SND p IN IMAGE (\a. act a (z:X)) (v:A->bool)}` in
  let set_r = `{k | k IN group_carrier (G:A group) /\
     (act:A->X->X) (group_inv G k) (z:X) IN IMAGE (\a. act a z) (v:A->bool)}` in
  let swap_set e = vsubst [e, `e:A#X->bool`]
    `{q | q IN measure_carrier (nu:X measure_space) CROSS
               measure_carrier (m:A measure_space) /\ (SND q,FST q) IN e}` in
  let HOMOGENEOUS_PRODUCT_SET_MEASURE = prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (topx:X topology)
      (act:A->X->X) (z:X) (nu:X measure_space) u v w t.
       haar_measure G top m /\ second_countable top /\
       locally_compact_space topx /\ hausdorff_space topx /\
       second_countable topx /\
       group_action G (topspace topx) act /\
       continuous_map (prod_topology top topx,topx)
                      (\p:A#X. act (FST p) (SND p)) /\
       z IN topspace topx /\
       (!x. x IN topspace topx ==> ?a. a IN group_carrier G /\ act a z = x) /\
       compact_in top (group_stabilizer G act z) /\
       measure_carrier nu = topspace topx /\
       (!s. borel_in topx s ==> s IN measure_sets nu) /\
       (!k. compact_in topx k ==> k IN measure_finite nu) /\
       (!a. a IN group_carrier G
            ==> pushforward_measure (act a) (topspace topx) nu = nu) /\
       open_in top u /\ compact_in top v /\ group_id G IN u /\ u SUBSET v /\
       compact_in top w /\ borel_in topx t /\ t SUBSET IMAGE (\a. act a z) w
       ==> {q | q IN topspace topx CROSS group_carrier G /\
                act (SND q) (FST q) IN t /\ FST q IN IMAGE (\a. act a z) v}
           IN measure_finite (prod_measure nu m) /\
           measure_value (prod_measure nu m)
             {q | q IN topspace topx CROSS group_carrier G /\
                  act (SND q) (FST q) IN t /\ FST q IN IMAGE (\a. act a z) v} =
           measure_value nu t *
           measure_value m {k | k IN group_carrier G /\
                                act (group_inv G k) z IN IMAGE (\a. act a z)
                                  v}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
      `topx:X topology`; `act:A->X->X`; `z:X`; `nu:X measure_space`;
      `v:A->bool`; `w:A->bool`; `t:X->bool`] HOMOGENEOUS_PRODUCT_SETS_FINITE)
        THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
      `topx:X topology`; `act:A->X->X`; `z:X`; `u:A->bool`;
      `v:A->bool`; `w:A->bool`; `t:X->bool`] HOMOGENEOUS_PREIMAGES_FINITE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `topx:X topology`;
                   `act:A->X->X`; `z:X`] HOMOGENEOUS_ORBIT_CONTINUOUS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(t:X->bool) IN measure_finite nu` ASSUME_TAC THENL
    [MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
     EXISTS_TAC `IMAGE (\a. (act:A->X->X) a z) w` THEN ASM_SIMP_TAC[] THEN
     FIRST_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
     EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[];
     ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `nu:X measure_space`; set_e;
                   set_f; `&1:real`; `&1:real`] PROD_MEASURE_SECTIONS_SCALE)
                     THEN
    ASM_REWRITE_TAC[REAL_MUL_LID] THEN ANTS_TAC THENL
    [X_GEN_TAC `g:A` THEN DISCH_TAC THEN
     REWRITE_TAC[IN_ELIM_THM; TOPSPACE_PROD_TOPOLOGY; IN_CROSS] THEN
     ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HOMOGENEOUS_GROUP_SECTIONS THEN
       ASM_REWRITE_TAC[];
     DISCH_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `nu:X measure_space`; set_f]
                  PROD_MEASURE_SWAP_PREIMAGE) THEN
    ANTS_TAC THENL
    [ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM; TOPSPACE_PROD_TOPOLOGY] THEN
      MESON_TAC[];
     STRIP_TAC] THEN
    MP_TAC(ISPECL [`nu:X measure_space`; `m:A measure_space`; `t:X->bool`;
                   set_r] PROD_MEASURE_RECTANGLE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`nu:X measure_space`; `m:A measure_space`;
                   swap_set set_f;
                   vsubst [set_r, `r:A->bool`] `(t:X->bool) CROSS (r:A->bool)`;
                   `&1:real`; `&1:real`] PROD_MEASURE_SECTIONS_SCALE) THEN
    ASM_REWRITE_TAC[REAL_MUL_LID] THEN ANTS_TAC THENL
    [X_GEN_TAC `x:X` THEN DISCH_TAC THEN
     MP_TAC(MP (SPEC `x:X` (ASSUME `!x. x IN topspace topx ==> ?a. a IN
       group_carrier G /\ (act:A->X->X) a z = x`)) (ASSUME `(x:X) IN topspace
         topx`)) THEN
     DISCH_THEN(X_CHOOSE_THEN `h:A` (CONJUNCTS_THEN2 ASSUME_TAC
       (SUBST_ALL_TAC o SYM))) THEN
     ASM_CASES_TAC `(act:A->X->X) h z IN t` THENL
     [ALL_TAC;
      REWRITE_TAC[IN_ELIM_THM; IN_CROSS; TOPSPACE_PROD_TOPOLOGY] THEN
      ASM_REWRITE_TAC[]] THEN
     TRANS_TAC EQ_TRANS (vsubst [set_r, `r:A->bool`]
       `measure_value (m:A measure_space)
          {g | g IN group_carrier (G:A group) /\
               group_mul G (group_inv G (h:A)) g IN (r:A->bool)}`) THEN
     CONJ_TAC THENL
     [AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_CROSS; TOPSPACE_PROD_TOPOLOGY] THEN
      X_GEN_TAC `g:A` THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `(g:A) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_action]) THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_INV_MUL; GROUP_INV_INV];
      ALL_TAC] THEN
     TRANS_TAC EQ_TRANS (mk_comb(`measure_value (m:A measure_space)`,
                                 set_r)) THEN
     CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
       [LEFT_INVARIANT_MEASURE_PREIMAGE]) THEN
      DISCH_THEN(MP_TAC o SPECL [`group_inv G h:A`; set_r]) THEN
      ANTS_TAC THENL
      [ASM_SIMP_TAC[GROUP_INV] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
       SIMP_TAC[];
       DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2)];
      AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_CROSS] THEN
      ASM_REWRITE_TAC[]];
     DISCH_TAC] THEN
    SUBGOAL_THEN (mk_eq(`{q | q IN topspace topx CROSS group_carrier G /\
       (act:A->X->X) (SND q) (FST q) IN t /\ FST q IN IMAGE (\a. act a z) v}`,
       swap_set set_e)) SUBST1_TAC THENL
    [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS;
                 TOPSPACE_PROD_TOPOLOGY] THEN
     ASM_REWRITE_TAC[] THEN SMT_TAC[];
     ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `nu:X measure_space`; set_e]
                  PROD_MEASURE_SWAP_PREIMAGE) THEN
    ANTS_TAC THENL
    [ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM; TOPSPACE_PROD_TOPOLOGY] THEN
      MESON_TAC[];
     STRIP_TAC] THEN
    ASM_REWRITE_TAC[]) in
  let set_b = `IMAGE (\a. (act:A->X->X) a (z:X)) (v:A->bool)` in
  let set_e_of s = vsubst [s, `s:X->bool`]
    `{q | q IN topspace (topx:X topology) CROSS group_carrier (G:A group) /\
          (act:A->X->X) (SND q) (FST q) IN s /\
          FST q IN IMAGE (\a. act a (z:X)) (v:A->bool)}` in
  let value_q s = vsubst [s, `s:X->bool`]
    `measure_value (m:A measure_space)
       {a | a IN group_carrier (G:A group) /\ (act:A->X->X) a (z:X) IN s}` in
  let HOMOGENEOUS_MEASURE_RATIO = prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (topx:X topology)
      (act:A->X->X) (z:X) (nu:X measure_space) u v w t.
       haar_measure G top m /\ second_countable top /\
       locally_compact_space topx /\ hausdorff_space topx /\
       second_countable topx /\
       group_action G (topspace topx) act /\
       continuous_map (prod_topology top topx,topx)
                      (\p:A#X. act (FST p) (SND p)) /\
       z IN topspace topx /\
       (!x. x IN topspace topx ==> ?a. a IN group_carrier G /\ act a z = x) /\
       compact_in top (group_stabilizer G act z) /\
       measure_carrier nu = topspace topx /\
       (!s. borel_in topx s ==> s IN measure_sets nu) /\
       (!k. compact_in topx k ==> k IN measure_finite nu) /\
       (!a. a IN group_carrier G
            ==> pushforward_measure (act a) (topspace topx) nu = nu) /\
       open_in top u /\ compact_in top v /\ group_id G IN u /\ u SUBSET v /\
       compact_in top w /\ borel_in topx t /\ t SUBSET IMAGE (\a. act a z) w
       ==> measure_value nu t *
           measure_value m {a | a IN group_carrier G /\
                                act a z IN IMAGE (\a. act a z) v} =
           measure_value m {a | a IN group_carrier G /\ act a z IN t} *
           measure_value nu (IMAGE (\a. act a z) v)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
      `topx:X topology`; `act:A->X->X`; `z:X`; `nu:X measure_space`;
      `u:A->bool`; `v:A->bool`; `w:A->bool`; `t:X->bool`]
        HOMOGENEOUS_PRODUCT_SET_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
      `topx:X topology`; `act:A->X->X`; `z:X`; `u:A->bool`;
      `v:A->bool`; `w:A->bool`; `t:X->bool`] HOMOGENEOUS_PREIMAGES_FINITE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `topx:X topology`;
                   `act:A->X->X`; `z:X`] HOMOGENEOUS_ORBIT_CONTINUOUS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN (mk_comb(`compact_in (topx:X topology)`, set_b))
    ASSUME_TAC THENL
    [MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
     ASM_REWRITE_TAC[];
     ALL_TAC] THEN
    SUBGOAL_THEN (mk_comb(`borel_in (topx:X topology)`, set_b))
    ASSUME_TAC THENL
    [MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
     MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[];
     ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
      `topx:X topology`; `act:A->X->X`; `z:X`; `nu:X measure_space`;
      `u:A->bool`; `v:A->bool`; `v:A->bool`; set_b]
        HOMOGENEOUS_PRODUCT_SET_MEASURE) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
      `topx:X topology`; `act:A->X->X`; `z:X`; `u:A->bool`;
      `v:A->bool`; `v:A->bool`; set_b] HOMOGENEOUS_PREIMAGES_FINITE) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`nu:X measure_space`; `m:A measure_space`;
      set_e_of `t:X->bool`; set_e_of set_b;
      value_q set_b; value_q `t:X->bool`] PROD_MEASURE_SECTIONS_SCALE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
    [X_GEN_TAC `y:X` THEN DISCH_TAC THEN
     REWRITE_TAC[IN_ELIM_THM; IN_CROSS] THEN ASM_REWRITE_TAC[] THEN
     ASM_CASES_TAC (mk_comb(mk_comb(`(IN):X->(X->bool)->bool`, `y:X`),
                            set_b)) THEN
     ASM_REWRITE_TAC[] THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `v0:A` (CONJUNCTS_THEN2 SUBST_ALL_TAC
        ASSUME_TAC) o BETA_RULE o GEN_REWRITE_RULE I [IN_IMAGE]) THEN
      SUBGOAL_THEN `(v0:A) IN group_carrier G` ASSUME_TAC THENL
      [MATCH_MP_TAC(GEN_REWRITE_RULE I [SUBSET] (REWRITE_RULE
         [ASSUME `topspace top = group_carrier (G:A group)`]
         (MATCH_MP COMPACT_IN_SUBSET_TOPSPACE
                   (ASSUME `compact_in top (v:A->bool)`)))) THEN
       ASM_REWRITE_TAC[];
       ALL_TAC] THEN
      MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
        `topx:X topology`; `act:A->X->X`; `z:X`; `v0:A`; `t:X->bool`]
        HOMOGENEOUS_POINT_SECTIONS) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS];
                      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
      MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
        `topx:X topology`; `act:A->X->X`; `z:X`; `v0:A`; set_b]
        HOMOGENEOUS_POINT_SECTIONS) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS];
                      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
      MATCH_ACCEPT_TAC(REAL_RING `!a b d:real. a * (d * b) = b * (d * a)`);
      REWRITE_TAC[EMPTY_GSPEC; MEASURE_VALUE_EMPTY; REAL_MUL_RZERO]];
     DISCH_TAC] THEN
    MATCH_MP_TAC(REAL_RING `!a b c d r:real.
      ~(r = &0) /\ c * (a * r) = d * (b * r) ==> a * c = d * b`) THEN
    EXISTS_TAC (mk_comb(`measure_value (m:A measure_space)`, set_r)) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `topx:X topology`;
                 `act:A->X->X`; `z:X`] HOMOGENEOUS_ORBIT_CONTINUOUS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `group_id G:A` (GEN_REWRITE_RULE I [locally_compact_space]
    (ASSUME `locally_compact_space (top:A topology)`))) THEN
  ASM_REWRITE_TAC[GROUP_ID] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A->bool` (X_CHOOSE_THEN `v:A->bool`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`top:A topology`; `topspace top:A->bool`]
    OPEN_IN_COMPACT_EXHAUSTION) THEN
  REWRITE_TAC[OPEN_IN_TOPSPACE] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `vn:num->A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!b:A. b IN group_carrier G ==> ?n. b IN (vn:num->A->bool) n`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `UNIONS {(vn:num->A->bool) n | n IN (:num)} = group_carrier G` THEN
    REWRITE_TAC[UNIONS_GSPEC; IN_UNIV; EXTENSION; IN_ELIM_THM] THEN
    MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `compact_in topx (IMAGE (\a. (act:A->X->X) a z) v)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `borel_in topx (IMAGE (\a. (act:A->X->X) a z) v)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
    MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
    `topx:X topology`; `act:A->X->X`; `z:X`; `u:A->bool`; `v:A->bool`;
    `v:A->bool`; `IMAGE (\a. (act:A->X->X) a z) v`]
      HOMOGENEOUS_PREIMAGES_FINITE) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN STRIP_TAC THEN
  ABBREV_TAC `c = measure_value (nu:X measure_space)
                    (IMAGE (\a. (act:A->X->X) a z) v) /
                  measure_value (m:A measure_space)
                    {a | a IN group_carrier G /\
                         act a z IN IMAGE (\a. act a z) v}` THEN
  SUBGOAL_THEN `(&0:real) <= c` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN MATCH_MP_TAC REAL_LE_DIV THEN
    REWRITE_TAC[MEASURE_VALUE_POS]; ALL_TAC] THEN
  EXISTS_TAC `c:real` THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `s:X->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!n. IMAGE (\a. (act:A->X->X) a z) ((vn:num->A->bool) n) SUBSET
                    IMAGE (\a. act a z) (vn(SUC n))` (LABEL_TAC "f0") THENL
   [GEN_TAC THEN MATCH_MP_TAC IMAGE_SUBSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. compact_in topx (IMAGE (\a. (act:A->X->X) a z) ((vn:num->A->bool) n))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. borel_in topx (s INTER IMAGE (\a. (act:A->X->X) a z)
                                            ((vn:num->A->bool) n))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC BOREL_IN_INTER THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
    MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. s INTER IMAGE (\a. (act:A->X->X) a z) ((vn:num->A->bool) n)
                    IN measure_finite nu`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE (\a. (act:A->X->X) a z) ((vn:num->A->bool) n)` THEN
    REWRITE_TAC[INTER_SUBSET] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ASSUME `!s. borel_in topx s
                              ==> s IN measure_sets (nu:X measure_space)`) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC(ASSUME `!k. compact_in topx k
                              ==> k IN measure_finite (nu:X measure_space)`)
                                THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. {a | a IN group_carrier G /\
                         (act:A->X->X) a z IN
                         s INTER IMAGE (\a. act a z) ((vn:num->A->bool) n)}
                    IN measure_finite m`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
      `topx:X topology`; `act:A->X->X`; `z:X`; `u:A->bool`; `v:A->bool`;
      `(vn:num->A->bool) n`;
      `s INTER IMAGE (\a. (act:A->X->X) a z) ((vn:num->A->bool) n)`]
      HOMOGENEOUS_PREIMAGES_FINITE) THEN
    ASM_REWRITE_TAC[INTER_SUBSET] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. measure_value nu
                      (s INTER IMAGE (\a. (act:A->X->X) a z)
                                     ((vn:num->A->bool) n)) =
                    c * measure_value m
                          {a | a IN group_carrier G /\
                               act a z IN
                               s INTER IMAGE (\a. act a z) (vn n)}`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
      `topx:X topology`; `act:A->X->X`; `z:X`; `nu:X measure_space`;
      `u:A->bool`; `v:A->bool`; `(vn:num->A->bool) n`;
      `s INTER IMAGE (\a. (act:A->X->X) a z) ((vn:num->A->bool) n)`]
      HOMOGENEOUS_MEASURE_RATIO) THEN
    ASM_REWRITE_TAC[INTER_SUBSET] THEN
    MATCH_MP_TAC(REAL_FIELD `!x y p q c:real.
      &0 < p /\ q / p = c ==> x * p = y * q ==> x = c * y`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. s INTER IMAGE (\a. (act:A->X->X) a z) ((vn:num->A->bool) n)
                    SUBSET s INTER IMAGE (\a. act a z) (vn(SUC n))`
  ASSUME_TAC THENL
   [GEN_TAC THEN USE_THEN "f0" (MP_TAC o SPEC `n:num`) THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. {a | a IN group_carrier G /\
                         (act:A->X->X) a z IN
                         s INTER IMAGE (\a. act a z) ((vn:num->A->bool) n)}
                    SUBSET
                    {a | a IN group_carrier G /\
                         act a z IN s INTER IMAGE (\a. act a z) (vn(SUC n))}`
  ASSUME_TAC THENL
   [GEN_TAC THEN USE_THEN "f0" (MP_TAC o SPEC `n:num`) THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`topx:X topology`; `s:X->bool`] BOREL_IN_SUBSET_TOPSPACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `UNIONS {s INTER IMAGE (\a. (act:A->X->X) a z)
                                      ((vn:num->A->bool) n) |
                        n IN (:num)} = s`
  ASSUME_TAC THENL
   [REWRITE_TAC[UNIONS_GSPEC; IN_UNIV] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    X_GEN_TAC `x:X` THEN REWRITE_TAC[IN_ELIM_THM; IN_INTER; IN_IMAGE] THEN
    MP_TAC(ASSUME
     `!b:A. b IN group_carrier G ==> ?n. b IN (vn:num->A->bool) n`) THEN
    MP_TAC(ASSUME `!x. x IN topspace topx
                       ==> ?a. a IN group_carrier G /\ (act:A->X->X) a z = x`)
                         THEN
    MP_TAC(ASSUME `(s:X->bool) SUBSET topspace topx`) THEN
    REWRITE_TAC[SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `UNIONS {{a | a IN group_carrier G /\
                             (act:A->X->X) a z IN
                             s INTER IMAGE (\a. act a z) ((vn:num->A->bool) n)}
                               |
                        n IN (:num)} =
                {a | a IN group_carrier G /\ act a z IN s}`
  ASSUME_TAC THENL
   [REWRITE_TAC[UNIONS_GSPEC; IN_UNIV] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    X_GEN_TAC `b:A` THEN REWRITE_TAC[IN_ELIM_THM; IN_INTER; IN_IMAGE] THEN
    MP_TAC(ASSUME
     `!b:A. b IN group_carrier G ==> ?n. b IN (vn:num->A->bool) n`) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_SCALE_INCREASING_UNIONS_PAIR THEN
  MAP_EVERY EXISTS_TAC
   [`\n. s INTER IMAGE (\a. (act:A->X->X) a z) ((vn:num->A->bool) n)`;
    `\n. {a | a IN group_carrier G /\
              (act:A->X->X) a z IN
              s INTER IMAGE (\a. act a z) ((vn:num->A->bool) n)}`] THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[]);;
