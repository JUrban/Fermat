(* ========================================================================= *)
(* A prime that splits completely in a cyclic extension of number fields of  *)
(* prime degree: the primes above it, their completions, the fibre ring as   *)
(* a product, its integral points and its Haar measure, and the action of    *)
(* the generator of the Galois group on the components.                      *)
(*                                                                           *)
(* Setting: number fields k and l with h:A->B a ring homomorphism from k to  *)
(* l, a nonzero prime ideal v of ring_of_integers k, and                     *)
(*   prime_fibre (k,l) h v        the primes of l above v                    *)
(*   completion_fibre (k,l) h v   the product over them of the fraction      *)
(*                                fields of the completions (the fibre ring) *)
(* (FLT/semilocal_ideles.ml, FLT/adele_basechange.ml), with the semilocal    *)
(* notions of FLT/semilocalcomp.ml and FLT/unitfactor.ml:                    *)
(* semilocal_integral_set, semilocal_haar, sigma_tensor, local_integral_set, *)
(* local_haar. In the first and the last part the extension is Galois of     *)
(* prime degree n and sg generates galois_group (k,l) h.                     *)
(*                                                                           *)
(* Main results.                                                             *)
(*                                                                           *)
(*   PRIME_FIBRE_GALOIS_CYCLE, PRIME_FIBRE_GALOIS_ORBIT: if there is more    *)
(*     than one prime above v, then sg permutes the primes above v, and      *)
(*     each of them is IMAGE (ITER i sg) w0 for exactly one i < n (w0 any    *)
(*     prime above v). The stabilizer of a prime above v is trivial          *)
(*     (PRIME_FIBRE_STABILIZER_TRIVIAL): an automorphism other than the      *)
(*     identity generates the group, which is transitive on the fibre        *)
(*     (NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE, ANT/nf_decomposition.ml).      *)
(*   PRIME_FIBRE_SPLIT_COMPLETELY: then v splits completely: there are n     *)
(*     primes above v (PRIME_FIBRE_SPLIT_HAS_SIZE), e = f = 1 at each of     *)
(*     them (PRIME_FIBRE_SPLIT_RAMIFICATION_RESIDUE, from the fundamental    *)
(*     identity NUMBER_FIELD_FUNDAMENTAL_IDENTITY of ANT/relative_degree.ml) *)
(*     and the completion maps adic_completion_field_hom from the            *)
(*     completion at v to the completions above it are isomorphisms          *)
(*     (ADIC_COMPLETION_FIELD_HOM_ISOMORPHISM_DEGREE_1: the completed        *)
(*     extension has a free basis of size e f = 1,                           *)
(*     DEDEKIND_ADIC_COMPLETION_FIELD_FREE_BASIS), so that there are         *)
(*     isomorphisms iso q in the other direction that fix the completion     *)
(*     at v.                                                                 *)
(*   COMPLETION_FIBRE_GL_PRODUCT (every nonzero prime v): GL2 of the fibre   *)
(*     ring is the product of the GL2 of the completions above v, as a       *)
(*     group and as a space, by the map that sends a matrix to the tuple of  *)
(*     its components.                                                       *)
(*   SEMILOCAL_INTEGRAL_SET_PRODUCT: the semilocal integral points are the   *)
(*     matrices all of whose components are local integral points            *)
(*     (INTEGRAL_UNITS_SET_PRODUCT_RING for any product ring).               *)
(*   SEMILOCAL_HAAR_INTEGRAL_CPRODUCT: semilocal_haar integrates a product   *)
(*     of integrable functions of the components as the product of their     *)
(*     integrals for the measures local_haar (SEMILOCAL_HAAR_PRODUCT is the  *)
(*     same statement with the further hypothesis that the factors are       *)
(*     Borel measurable, which is not used). More generally                  *)
(*     (HAAR_MEASURE_GENERAL_LINEAR_PRODUCT_RING_INTEGRAL) this holds for a  *)
(*     Haar measure on GL_N of a finite product ring that is normalized on   *)
(*     a box of sets of measure 1 in the factors: it is the image of the     *)
(*     product measure by uniqueness of the Haar measure.                    *)
(*   SIGMA_TENSOR_COMPONENT: the component of sigma_tensor (k,l) h v sg x    *)
(*     at IMAGE sg q is the image of the component of x at q under the map   *)
(*     of completions induced by sg; PRIME_FIBRE_SPLIT_SIGMA: in the         *)
(*     coordinates iso of a prime that splits completely it is the same      *)
(*     element of the completion at v.                                       *)
(*                                                                           *)
(* General results (they do not mention number fields and form the first     *)
(* part of the file).                                                        *)
(*                                                                           *)
(*   GALOIS_GROUP_POW, GALOIS_GROUP_CYCLIC_ITER,                             *)
(*   GALOIS_GROUP_PRIME_ORDER_ITER: powers in a Galois group are iterates;   *)
(*     the elements of a cyclic Galois group, and of one of prime order.     *)
(*   RING_ISOMORPHISM_FREE_BASIS_SIZE_1: a ring homomorphism with a free     *)
(*     basis of size 1 is an isomorphism.                                    *)
(*   HAAR_MEASURE_EQ_MEASURE_SCALE, HAAR_MEASURE_UNIQUE_NORMALIZED: two Haar *)
(*     measures on a second countable group differ by a positive factor as   *)
(*     measure spaces (the measure spaces of FLT/measurespace.ml are         *)
(*     complete), so they are equal if they agree on one set of finite       *)
(*     nonzero measure (from HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE and       *)
(*     RADON_MEASURE_AGREE_ON_BOREL).                                        *)
(*   PROD_MEASURE_REAL_INTEGRAL_TENSOR_GEN,                                  *)
(*   PROD_MEASURE_INTEGRAL_COMPLEX_TENSOR: the integral of f(x) h(y) over a  *)
(*     product of sigma-finite measures is the product of the integrals,     *)
(*     for integrable real and complex functions (with                       *)
(*     MEASURE_MEASURABLE_PROD_MEASURE_FST, MEASURE_MEASURABLE_PROD_MEASURE_ *)
(*     SND and MEASURE_REAL_INTEGRAL_RMUL).                                  *)
(*   HAAR_MEASURE_PRODUCT_GROUP_INTEGRAL: the Haar measure of a finite       *)
(*     product of second countable groups (HAAR_MEASURE_PRODUCT_GROUP of     *)
(*     FLT/haarconstruct.ml) integrates products of complex integrable       *)
(*     functions of the coordinates as products.                             *)
(*                                                                           *)
(* The file sets the numeral priorities after its needs lines and restores   *)
(* the interface at the end; type_invention_error is switched off for the    *)
(* needs lines (files of the tree print such warnings) and on for the text.  *)
(* ========================================================================= *)
(* Pruned for this repository: 28 of the 29 theorems of this file are kept.  *)

let splitfibre_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/unitfactor.ml";;
type_invention_error := false;;
needs "FLT/localhaar.ml";;
type_invention_error := true;;

let splitfibre_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* Part 1. General lemmas on Galois groups, free bases, Haar measures        *)
(* and integrals over products (no number fields).                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Powers in a Galois group; a cyclic Galois group.                          *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_POW = prove
 (`!(h:A->B) k l s. group_pow (galois_group(k,l) h) s = (\n. ITER n s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[galois_group; GROUP_POW_SUBGROUP_GENERATED] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN BETA_TAC THEN
  INDUCT_TAC THEN
  ASM_REWRITE_TAC[group_pow; SYMMETRIC_GROUP; ITER_POINTLESS]);;

let GALOIS_GROUP_CYCLIC_ITER = prove
 (`!(h:A->B) k l s.
        FINITE(group_carrier(galois_group(k,l) h)) /\
        s IN group_carrier(galois_group(k,l) h) /\
        subgroup_generated (galois_group(k,l) h) {s} = galois_group(k,l) h
        ==> group_carrier(galois_group(k,l) h) =
            IMAGE (\j. ITER j s)
                  {j | j < CARD(group_carrier(galois_group(k,l) h))} /\
            (!i j. ITER i s = ITER j s <=>
                   (i == j) (mod CARD(group_carrier(galois_group(k,l) h))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`galois_group(k:A ring,l:B ring) h`; `s:B->B`]
    FINITE_CYCLIC_GROUP_POWERS) THEN
  ASM_REWRITE_TAC[GALOIS_GROUP_POW] THEN DISCH_THEN ACCEPT_TAC);;

(* A group of prime order is generated by each element other than the        *)
(* identity, so every element of a Galois group of prime order is a power    *)
(* (an iterate) of any given automorphism other than the identity.           *)

let GALOIS_GROUP_PRIME_ORDER_ITER = prove
 (`!(h:A->B) k l s.
        FINITE(group_carrier(galois_group(k,l) h)) /\
        prime(CARD(group_carrier(galois_group(k,l) h))) /\
        s IN group_carrier(galois_group(k,l) h) /\ ~(s = I)
        ==> !f. f IN group_carrier(galois_group(k,l) h)
                ==> ?j. f = ITER j s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`galois_group(k:A ring,l:B ring) h`; `s:B->B`]
    CYCLIC_PRIME_ORDER_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GALOIS_GROUP]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `s:B->B`]
    GALOIS_GROUP_CYCLIC_ITER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (BINDER_CONV o LAND_CONV o RAND_CONV)
    [CONJUNCT1 th]) THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An algebra with a free basis of size 1 is the base ring.                  *)
(* ------------------------------------------------------------------------- *)

let RING_ISOMORPHISM_FREE_BASIS_SIZE_1 = prove
 (`!(h:A->B) k l b.
        ring_homomorphism(k,l) h /\ free_basis (k,l) h 1 b
        ==> ring_isomorphism(k,l) h`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[FREE_BASIS_SIZE_1] THEN
  SPEC_TAC(`(b:num->B) 0`,`u:B`) THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "span") (LABEL_TAC "ind"))) THEN
  SUBGOAL_THEN `!a. a IN ring_carrier k ==> (h:A->B) a IN ring_carrier l`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `?a:A. a IN ring_carrier k /\ (u:B) = h a`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "span" (MP_TAC o SPEC `ring_1 (l:B ring)`) THEN
    REWRITE_TAC[RING_1] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    USE_THEN "span" (MP_TAC o SPEC `ring_mul l (u:B) u`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `u:B`; `(h:A->B) c`; `(h:A->B) a`]
     (GENL [`r:A ring`; `u:A`; `y:A`; `z:A`] (RING_RULE
       `ring_1 r = ring_mul r y u /\ ring_mul r u u = ring_mul r z u
        ==> u:A = z`))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RING_ISOMORPHISM_MONOMORPHISM_ALT; RING_MONOMORPHISM_ALT] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    USE_THEN "ind" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL_LZERO];
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "span" (MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_mul k (d:A) a` THEN ASM_SIMP_TAC[RING_MUL] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Uniqueness of the Haar measure as an equality of                          *)
(* measure spaces.                                                           *)
(* ------------------------------------------------------------------------- *)

(* A measure that agrees up to a factor with a Radon measure m on the Borel  *)
(* sets agrees with it on every measurable set of m.                         *)

let RADON_MEASURE_AGREE_ON_BOREL = prove
 (`!(top:A topology) (m:A measure_space) (m':A measure_space) c.
       radon_measure top m /\
       (!s. borel_in top s
            ==> s IN measure_sets m' /\
                (s IN measure_finite m' <=> s IN measure_finite m) /\
                measure_value m' s = c * measure_value m s)
       ==> !s. s IN measure_sets m
               ==> s IN measure_sets m' /\
                   (s IN measure_finite m' <=> s IN measure_finite m) /\
                   measure_value m' s = c * measure_value m s`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "B")) THEN
  X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  SUBGOAL_THEN
   `?t. borel_in top t /\
        measure_null (m:A measure_space) ((s DIFF t) UNION (t DIFF s))`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?b. borel_in top b /\ ((s:A->bool) DIFF t) UNION (t DIFF s) SUBSET b /\
        measure_null (m:A measure_space) b`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC RADON_MEASURE_NULL_BOREL_HULL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "B" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `borel_in top (b:A->bool)`))) THEN
  USE_THEN "B" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP th (MATCH_MP BOREL_IN_DIFF
     (CONJ (ASSUME `borel_in top (t:A->bool)`)
           (ASSUME `borel_in top (b:A->bool)`))))) THEN
  SUBGOAL_THEN `measure_null (m':A measure_space) b` ASSUME_TAC THENL
   [UNDISCH_TAC `measure_null (m:A measure_space) b` THEN
    REWRITE_TAC[measure_null] THEN ASM_SIMP_TAC[REAL_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_null (m:A measure_space) (s INTER b) /\
                measure_null (m':A measure_space) (s INTER b)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MEASURE_NULL_SUBSET; INTER_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(t DIFF b:A->bool) IN measure_sets m` ASSUME_TAC THENL
   [ASM_SMT_TAC[BOREL_IN_DIFF]; ALL_TAC] THEN
  SUBGOAL_THEN `s:A->bool = (t DIFF b) UNION (s INTER b)` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `DISJOINT (t DIFF b:A->bool) (s INTER b)` ASSUME_TAC THENL
   [SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[MEASURE_SETS_UNION; MEASURE_NULL_IMP_SETS;
               MEASURE_FINITE_DISJOINT_UNION; MEASURE_NULL_IMP_FINITE] THEN
  ASM_CASES_TAC `(t DIFF b:A->bool) IN measure_finite m` THENL
   [ASM_SIMP_TAC[MEASURE_VALUE_DISJOINT_UNION; MEASURE_NULL_IMP_FINITE] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[measure_null]) THEN
    ASM_REWRITE_TAC[REAL_ADD_RID];
    SUBGOAL_THEN
     `~((t DIFF b) UNION (s INTER b) IN measure_finite (m:A measure_space)) /\
      ~((t DIFF b) UNION (s INTER b) IN measure_finite (m':A measure_space))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[MEASURE_FINITE_DISJOINT_UNION; MEASURE_NULL_IMP_SETS];
      ASM_SIMP_TAC[MEASURE_VALUE_NOT_FINITE; REAL_MUL_RZERO]]]);;

(* Two Haar measures on a second countable group differ by a positive        *)
(* factor, as measure spaces.                                                *)

let HAAR_MEASURE_EQ_MEASURE_SCALE = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (m':A measure_space).
        haar_measure G top m /\ haar_measure G top m' /\ second_countable top
        ==> ?a. &0 < a /\ m' = measure_scale a m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                 `m':A measure_space`]
    HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rel"))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(a = &0)` ASSUME_TAC THENL
   [UNDISCH_TAC `&0 < a` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `radon_measure top (m:A measure_space) /\
    radon_measure top (m':A measure_space)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure G top (m':A measure_space)` THEN
    UNDISCH_TAC `haar_measure G top (m:A measure_space)` THEN
    SIMP_TAC[haar_measure];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. borel_in top s
        ==> (s:A->bool) IN measure_sets m /\ s IN measure_sets m'`
  (LABEL_TAC "bor") THENL
   [UNDISCH_TAC `radon_measure top (m':A measure_space)` THEN
    UNDISCH_TAC `radon_measure top (m:A measure_space)` THEN
    SIMP_TAC[radon_measure];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`top:A topology`; `m:A measure_space`;
                 `m':A measure_space`; `a:real`]
    RADON_MEASURE_AGREE_ON_BOREL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
    USE_THEN "bor" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `borel_in top (s:A->bool)`))) THEN
    USE_THEN "rel" (MP_TAC o SPEC `s:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_SIMP_TAC[];
    DISCH_THEN(LABEL_TAC "fwd")] THEN
  MP_TAC(ISPECL [`top:A topology`; `m':A measure_space`;
                 `m:A measure_space`; `inv a:real`]
    RADON_MEASURE_AGREE_ON_BOREL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
    USE_THEN "bor" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `borel_in top (s:A->bool)`))) THEN
    USE_THEN "rel" (MP_TAC o SPEC `s:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_MUL_LID];
    DISCH_THEN(LABEL_TAC "bwd")] THEN
  SUBGOAL_THEN `measure_sets (m':A measure_space) = measure_sets m`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION] THEN USE_THEN "fwd" MP_TAC THEN
    USE_THEN "bwd" MP_TAC THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_finite (m':A measure_space) = measure_finite m`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION] THEN USE_THEN "fwd" MP_TAC THEN
    USE_THEN "bwd" MP_TAC THEN MESON_TAC[MEASURE_FINITE_IMP_SETS];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_SPACE_EQ THEN
  ASM_SIMP_TAC[MEASURE_SCALE_COMPONENTS] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `s:A->bool` THEN
  ASM_CASES_TAC `(s:A->bool) IN measure_sets m` THENL
   [USE_THEN "fwd" (MP_TAC o SPEC `s:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN SIMP_TAC[];
    SUBGOAL_THEN `~((s:A->bool) IN measure_finite m)` ASSUME_TAC THENL
     [UNDISCH_TAC `~((s:A->bool) IN measure_sets m)` THEN
      MESON_TAC[MEASURE_FINITE_IMP_SETS];
      ASM_SIMP_TAC[MEASURE_VALUE_NOT_FINITE; REAL_MUL_RZERO]]]);;

(* Hence two Haar measures that give the same finite nonzero measure to one  *)
(* set are equal.                                                            *)

let HAAR_MEASURE_UNIQUE_NORMALIZED = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (m':A measure_space) u.
        haar_measure G top m /\ haar_measure G top m' /\
        second_countable top /\
        measure_value m' u = measure_value m u /\ ~(measure_value m u = &0)
        ==> m' = m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                 `m':A measure_space`] HAAR_MEASURE_EQ_MEASURE_SCALE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `a = &1` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `measure_value m' (u:A->bool) = measure_value m u` THEN
    ASM_SIMP_TAC[MEASURE_SCALE_COMPONENTS] THEN
    UNDISCH_TAC `~(measure_value m (u:A->bool) = &0)` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_SPACE_EQ THEN
  SIMP_TAC[MEASURE_SCALE_COMPONENTS; REAL_LT_01; REAL_MUL_LID; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* Integrals of products f(x) h(y) over a product measure.                   *)
(* The three lemmas of this block and the two local lemmas of the next       *)
(* theorem are local lemmas of HAAR_MEASURE_RESTRICTED_PRODUCT_BOX_INTEGRAL  *)
(* in FLT/haarconstruct.ml.                                                  *)
(* ------------------------------------------------------------------------- *)

let MEASURE_MEASURABLE_PROD_MEASURE_FST = prove
 (`!(m1:A measure_space) (m2:B measure_space) (f:A->real).
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        measure_measurable m1 (lift o f)
        ==> measure_measurable (prod_measure m1 m2) (lift o (\w. f(FST w)))`,
  REWRITE_TAC[MEASURE_MEASURABLE_REAL; PROD_MEASURE_CARRIER] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{w | w IN measure_carrier (m1:A measure_space) CROSS
              measure_carrier (m2:B measure_space) /\
         t < (f:A->real)(FST w)} =
    {x | x IN measure_carrier m1 /\ t < f x} CROSS measure_carrier m2`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; FST] THEN
    MESON_TAC[];
    MATCH_MP_TAC PROD_RECTANGLE_SETS_SIGMA THEN
    ASM_REWRITE_TAC[MEASURE_SETS_CARRIER]]);;

let MEASURE_MEASURABLE_PROD_MEASURE_SND = prove
 (`!(m1:A measure_space) (m2:B measure_space) (f:B->real).
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        measure_measurable m2 (lift o f)
        ==> measure_measurable (prod_measure m1 m2) (lift o (\w. f(SND w)))`,
  REWRITE_TAC[MEASURE_MEASURABLE_REAL; PROD_MEASURE_CARRIER] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{w | w IN measure_carrier (m1:A measure_space) CROSS
              measure_carrier (m2:B measure_space) /\
         t < (f:B->real)(SND w)} =
    measure_carrier m1 CROSS {y | y IN measure_carrier m2 /\ t < f y}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; SND] THEN
    MESON_TAC[];
    MATCH_MP_TAC PROD_RECTANGLE_SETS_SIGMA THEN
    ASM_REWRITE_TAC[MEASURE_SETS_CARRIER]]);;

let MEASURE_REAL_INTEGRAL_RMUL = prove
 (`!m (f:A->real) c.
        measure_real_integrable m f
        ==> measure_real_integrable m (\x. f x * c) /\
            measure_real_integral m (\x. f x * c) =
            measure_real_integral m f * c`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL]);;

(* The integral of f(x) h(y) over a product measure is the product of the    *)
(* integrals. For positive functions this is Tonelli (first local lemma);    *)
(* in general the absolute value is integrable by the positive case, and     *)
(* Fubini computes the integral.                                             *)

let PROD_MEASURE_REAL_INTEGRAL_TENSOR_GEN =
  let measurable_real_mul = prove
   (`!(m:A measure_space) (f:A->real) (h:A->real).
          measure_measurable m (lift o f) /\ measure_measurable m (lift o h)
          ==> measure_measurable m (lift o (\x. f x * h x))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`m:A measure_space`;
      `\x:A. pastecart ((lift o (f:A->real)) x) ((lift o (h:A->real)) x)`;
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
      REWRITE_TAC[o_DEF; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP]]) in
  let tensor_pos = prove
   (`!(m1:A measure_space) (m2:B measure_space) (f:A->real) (h:B->real).
          sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
          (!x. x IN measure_carrier m1 ==> &0 <= f x) /\
          measure_real_integrable m1 f /\
          (!y. y IN measure_carrier m2 ==> &0 <= h y) /\
          measure_real_integrable m2 h
          ==> measure_real_integrable (prod_measure m1 m2)
                (\z. f(FST z) * h(SND z)) /\
              measure_real_integral (prod_measure m1 m2)
                (\z. f(FST z) * h(SND z)) =
              measure_real_integral m1 f * measure_real_integral m2 h`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                   `\z:A#B. (f:A->real)(FST z) * (h:B->real)(SND z)`]
      PROD_TONELLI_IFF) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS] THEN
      BETA_TAC THEN REWRITE_TAC[FST; SND] THEN CONJ_TAC THENL
       [MATCH_MP_TAC measurable_real_mul THEN CONJ_TAC THENL
         [MATCH_MP_TAC MEASURE_MEASURABLE_PROD_MEASURE_FST;
          MATCH_MP_TAC MEASURE_MEASURABLE_PROD_MEASURE_SND] THEN
        ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE];
        ASM_SIMP_TAC[REAL_LE_MUL]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[FST; SND] o BETA_RULE) THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL; MEASURE_REAL_INTEGRAL_RMUL;
                 MEASURE_AE_TRIVIAL] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC) in
  prove
   (`!(m1:A measure_space) (m2:B measure_space) (f:A->real) (h:B->real).
          sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
          measure_real_integrable m1 f /\ measure_real_integrable m2 h
          ==> measure_real_integrable (prod_measure m1 m2)
                (\z. f(FST z) * h(SND z)) /\
              measure_real_integral (prod_measure m1 m2)
                (\z. f(FST z) * h(SND z)) =
              measure_real_integral m1 f * measure_real_integral m2 h`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `measure_measurable (prod_measure m1 m2)
        (lift o (\z:A#B. (f:A->real)(FST z) * (h:B->real)(SND z)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC measurable_real_mul THEN CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_MEASURABLE_PROD_MEASURE_FST;
        MATCH_MP_TAC MEASURE_MEASURABLE_PROD_MEASURE_SND] THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_real_integrable m1 (\x. abs((f:A->real) x)) /\
      measure_real_integrable m2 (\y. abs((h:B->real) y))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`m1:A measure_space`; `f:A->real`]
          MEASURE_REAL_INTEGRABLE_ABS_EQ);
        MP_TAC(ISPECL [`m2:B measure_space`; `h:B->real`]
          MEASURE_REAL_INTEGRABLE_ABS_EQ)] THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_real_integrable (prod_measure m1 m2)
        (\z:A#B. (f:A->real)(FST z) * (h:B->real)(SND z))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                     `\x. abs((f:A->real) x)`; `\y. abs((h:B->real) y)`]
        tensor_pos) THEN
      ASM_REWRITE_TAC[REAL_ABS_POS] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      GEN_REWRITE_TAC I [MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN
      ASM_REWRITE_TAC[REAL_ABS_MUL];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                   `\z:A#B. (f:A->real)(FST z) * (h:B->real)(SND z)`]
      PROD_FUBINI) THEN
    ASM_REWRITE_TAC[FST; SND] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL; MEASURE_REAL_INTEGRAL_RMUL]);;

(* The complex form.                                                         *)

let PROD_MEASURE_INTEGRAL_COMPLEX_TENSOR = prove
 (`!(m1:A measure_space) (m2:B measure_space) (f:A->complex) (h:B->complex).
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        measure_integrable m1 f /\ measure_integrable m2 h
        ==> measure_integrable (prod_measure m1 m2)
              (\z. f(FST z) * h(SND z)) /\
            measure_integral (prod_measure m1 m2)
              (\z. f(FST z) * h(SND z)) =
            measure_integral m1 f * measure_integral m2 h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!a b:complex. (a * b)$1 = a$1 * b$1 - a$2 * b$2 /\
                  (a * b)$2 = a$1 * b$2 + a$2 * b$1`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; complex_mul; RE; IM] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable m1 (\x. (f:A->complex) x$1) /\
    measure_real_integrable m1 (\x. (f:A->complex) x$2) /\
    measure_real_integrable m2 (\y. (h:B->complex) y$1) /\
    measure_real_integrable m2 (\y. (h:B->complex) y$2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPONENT; DIMINDEX_2; ARITH]; ALL_TAC] THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                 `\x. (f:A->complex) x$1`; `\y. (h:B->complex) y$1`]
    PROD_MEASURE_REAL_INTEGRAL_TENSOR_GEN) THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                 `\x. (f:A->complex) x$2`; `\y. (h:B->complex) y$2`]
    PROD_MEASURE_REAL_INTEGRAL_TENSOR_GEN) THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                 `\x. (f:A->complex) x$1`; `\y. (h:B->complex) y$2`]
    PROD_MEASURE_REAL_INTEGRAL_TENSOR_GEN) THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                 `\x. (f:A->complex) x$2`; `\y. (h:B->complex) y$1`]
    PROD_MEASURE_REAL_INTEGRAL_TENSOR_GEN) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `measure_integrable (prod_measure m1 m2)
      (\z:A#B. (f:A->complex)(FST z) * (h:B->complex)(SND z))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[measure_integrable; DIMINDEX_2; FORALL_2] THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_SUB; MEASURE_REAL_INTEGRAL_ADD];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_EQ_COMPONENTS; DIMINDEX_2; FORALL_2] THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPONENT; DIMINDEX_2; ARITH;
               MEASURE_REAL_INTEGRAL_SUB; MEASURE_REAL_INTEGRAL_ADD]);;

(* ------------------------------------------------------------------------- *)
(* The Haar measure of a finite product of groups, with the integrals of     *)
(* products of functions of the coordinates. This is                         *)
(* HAAR_MEASURE_PRODUCT_GROUP of FLT/haarconstruct.ml with a third clause    *)
(* (the same induction; the clause for positive real functions is a local    *)
(* lemma of HAAR_MEASURE_RESTRICTED_PRODUCT_BOX_INTEGRAL there).             *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_PRODUCT_GROUP_INTEGRAL =
  let re_lemma = prove
   (`!h:K->A. RESTRICTION {} h = (\i. ARB)`,
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; NOT_IN_EMPTY]) in
  let empty_lemma = prove
   (`!(G:K->A group) (top:K->A topology).
       haar_measure (product_group {} G) (product_topology {} top)
                    (counting_measure {(\i:K. ARB:A)}) /\
       !s:K->A->bool.
         cartesian_product {} s IN
         measure_finite (counting_measure {(\i:K. ARB:A)}) /\
         measure_value (counting_measure {(\i:K. ARB:A)})
                       (cartesian_product {} s) = &1`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[haar_measure; PRODUCT_TOPOLOGY_EMPTY_DISCRETE;
                CARTESIAN_PRODUCT_EMPTY; COUNTING_MEASURE; IN_ELIM_THM;
                SUBSET_REFL; FINITE_SING; CARD_SING;
                LOCALLY_COMPACT_SPACE_DISCRETE_TOPOLOGY;
                HAUSDORFF_SPACE_DISCRETE_TOPOLOGY] THEN
    REWRITE_TAC[topological_group; left_invariant_measure; measure_null;
                PRODUCT_GROUP; CARTESIAN_PRODUCT_EMPTY; COUNTING_MEASURE;
                TOPSPACE_DISCRETE_TOPOLOGY; re_lemma; CONTINUOUS_MAP_CONST;
                IN_SING; IN_ELIM_THM; SUBSET_REFL; FINITE_SING; CARD_SING;
                REAL_OF_NUM_EQ; ARITH_EQ] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[radon_measure; COUNTING_MEASURE; TOPSPACE_DISCRETE_TOPOLOGY;
                  OPEN_IN_DISCRETE_TOPOLOGY; IN_ELIM_THM] THEN
      REPEAT CONJ_TAC THENL
       [GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP BOREL_IN_SUBSET_TOPSPACE)
         THEN
        REWRITE_TAC[TOPSPACE_DISCRETE_TOPOLOGY];
        X_GEN_TAC `s:(K->A)->bool` THEN DISCH_TAC THEN
        EXISTS_TAC `s:(K->A)->bool` THEN
        REWRITE_TAC[DIFF_EQ_EMPTY; UNION_EMPTY; MEASURE_NULL_EMPTY] THEN
        FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o REWRITE_RULE[SET_RULE
          `!(s:(K->A)->bool) a. s SUBSET {a} <=> s = {} \/ s = {a}`]) THEN
        REWRITE_TAC[BOREL_IN_EMPTY] THEN
        MP_TAC(ISPEC `discrete_topology {(\i:K. ARB:A)}` BOREL_IN_TOPSPACE)
          THEN
        REWRITE_TAC[TOPSPACE_DISCRETE_TOPOLOGY];
        GEN_TAC THEN
        DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
        REWRITE_TAC[TOPSPACE_DISCRETE_TOPOLOGY] THEN
        MESON_TAC[FINITE_SUBSET; FINITE_SING];
        REPEAT STRIP_TAC THEN EXISTS_TAC `s:(K->A)->bool` THEN
        ASM_REWRITE_TAC[SUBSET_REFL; REAL_LT_ADDR];
        REPEAT STRIP_TAC THEN EXISTS_TAC `u:(K->A)->bool` THEN
        SUBGOAL_THEN `FINITE(u:(K->A)->bool)` ASSUME_TAC THENL
         [ASM_MESON_TAC[FINITE_SUBSET; FINITE_SING]; ALL_TAC] THEN
        REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC FINITE_IMP_COMPACT_IN THEN
          ASM_REWRITE_TAC[TOPSPACE_DISCRETE_TOPOLOGY];
          REWRITE_TAC[SUBSET_REFL];
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`counting_measure {(\i:K. ARB:A)}`;
                     `(\y:K->A. (\i:K. ARB:A))`; `{(\i:K. ARB:A)}`]
             PUSHFORWARD_MEASURE_EQ_SELF) THEN
      REWRITE_TAC[COUNTING_MEASURE; IN_SING] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      X_GEN_TAC `t:(K->A)->bool` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[SET_RULE `!(a:K->A) t. t SUBSET {a}
                               ==> {x | x = a /\ a IN t} = t`]]) in
  let img_lemma = prove
   (`!(c:K) (k:K->bool) (s:K->A->bool).
       ~(c IN k)
       ==> IMAGE (\x:K->A. (x c,RESTRICTION k x))
                 (cartesian_product (c INSERT k) s) =
           s c CROSS cartesian_product k s`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_IMAGE; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`y:A`; `z:K->A`] THEN EQ_TAC THENL
     [REWRITE_TAC[LEFT_IMP_EXISTS_THM; PAIR_EQ] THEN X_GEN_TAC `x:K->A` THEN
      DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)
        MP_TAC) THEN
      REWRITE_TAC[IN_CARTESIAN_PRODUCT; extensional_arb_lemma; RESTRICTION;
        IN_INSERT] THEN
      REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[];
      REWRITE_TAC[IN_CARTESIAN_PRODUCT; extensional_arb_lemma] THEN STRIP_TAC
        THEN
      EXISTS_TAC
       `RESTRICTION (c INSERT k) (\i:K. if i = c then y else z i):K->A` THEN
      REWRITE_TAC[PAIR_EQ; FUN_EQ_THM; IN_CARTESIAN_PRODUCT;
        extensional_arb_lemma;
                  RESTRICTION; IN_INSERT] THEN
      REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[]]) in
  let pg_lemma = prove
   (`!(P:B group) (Q:C group) (e:B->C) (f:C->B) (t:C->bool).
       group_isomorphisms (P,Q) (e,f) /\ t SUBSET group_carrier Q
       ==> (!x. x IN group_carrier P ==> e x IN group_carrier Q) /\
           {x | x IN group_carrier P /\ e x IN t} = IMAGE f t`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[group_isomorphisms; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `x:B` THEN EQ_TAC THEN STRIP_TAC THEN ASM_SMT_TAC[]) in
  let hc_lemma = prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (s:A->bool).
       haar_measure G top m /\ s IN measure_finite m
       ==> s SUBSET group_carrier G`,
    REPEAT GEN_TAC THEN REWRITE_TAC[haar_measure; left_invariant_measure] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    MATCH_MP_TAC MEASURE_FINITE_SUBSET_CARRIER THEN ASM_REWRITE_TAC[]) in
  let tstep = prove
   (`!(G:K->A group) (top:K->A topology) (m:K->A measure_space)
      (mm:(K->A)measure_space) (c:K) (k:K->bool) (f:K->A->complex).
       FINITE k /\ ~(c IN k) /\
       haar_measure (G c) (top c) (m c) /\ second_countable (top c) /\
       haar_measure (product_group k G) (product_topology k top) mm /\
       second_countable (product_topology k top) /\
       (!i. i IN c INSERT k ==> measure_integrable (m i) (f i)) /\
       measure_integrable mm (\z. cproduct k (\i. f i (z i))) /\
       measure_integral mm (\z. cproduct k (\i. f i (z i))) =
       cproduct k (\i. measure_integral (m i) (f i))
       ==> measure_integrable
            (pushforward_measure
              (\p:A#(K->A). RESTRICTION (c INSERT k)
                 (\i:K. if i = c then FST p else SND p i))
              (group_carrier (product_group (c INSERT k) G))
              (prod_measure (m c) mm))
            (\z. cproduct (c INSERT k) (\i. f i (z i))) /\
           measure_integral
            (pushforward_measure
              (\p:A#(K->A). RESTRICTION (c INSERT k)
                 (\i:K. if i = c then FST p else SND p i))
              (group_carrier (product_group (c INSERT k) G))
              (prod_measure (m c) mm))
            (\z. cproduct (c INSERT k) (\i. f i (z i))) =
           cproduct (c INSERT k) (\i. measure_integral (m i) (f i))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `measure_carrier ((m:K->A measure_space) c) = group_carrier (G c) /\
      measure_carrier (mm:(K->A)measure_space) =
      group_carrier (product_group k (G:K->A group))`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[haar_measure; left_invariant_measure]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\p:A#(K->A). RESTRICTION ((c:K) INSERT k)
                      (\i:K. if i = c then FST p else SND p i)`;
      `group_carrier (product_group ((c:K) INSERT k) (G:K->A group))`;
      `prod_measure ((m:K->A measure_space) c) (mm:(K->A)measure_space)`;
      `\z:K->A. cproduct (c INSERT k) (\i. (f:K->A->complex) i (z i))`]
      MEASURE_INTEGRAL_PUSHFORWARD) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`G:K->A group`; `top:K->A topology`; `c:K`; `k:K->bool`]
        product_group_insert_lemma) THEN
      ASM_REWRITE_TAC[group_isomorphisms; group_homomorphism; SUBSET;
        FORALL_IN_IMAGE; CONJUNCT1 PROD_GROUP; PROD_MEASURE_CARRIER] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[];
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    MP_TAC(ISPECL
     [`prod_measure ((m:K->A measure_space) c) (mm:(K->A)measure_space)`;
      `(\z:K->A. cproduct (c INSERT k) (\i. (f:K->A->complex) i (z i))) o
       (\p:A#(K->A). RESTRICTION ((c:K) INSERT k)
                  (\i:K. if i = c then FST p else SND p i))`;
      `\p:A#(K->A). (f:K->A->complex) c (FST p) *
                    cproduct k (\i. f i (SND p i))`]
      MEASURE_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS; o_THM] THEN
      BETA_TAC THEN REWRITE_TAC[FST; SND] THEN
      ASM_SIMP_TAC[CPRODUCT_CLAUSES] THEN
      MAP_EVERY X_GEN_TAC [`x:A`; `z:K->A`] THEN STRIP_TAC THEN BETA_TAC THEN
      REWRITE_TAC[RESTRICTION; IN_INSERT] THEN BETA_TAC THEN REWRITE_TAC[] THEN
      AP_TERM_TAC THEN MATCH_MP_TAC CPRODUCT_EQ THEN
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN BETA_TAC THEN
      SUBGOAL_THEN `~(i:K = c)` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]];
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    MP_TAC(ISPECL [`(m:K->A measure_space) c`; `mm:(K->A)measure_space`;
                   `(f:K->A->complex) c`;
                   `\z:K->A. cproduct k (\i. (f:K->A->complex) i (z i))`]
      PROD_MEASURE_INTEGRAL_COMPLEX_TENSOR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
      MATCH_MP_TAC HAAR_MEASURE_SIGMA_FINITE THEN ASM_SMT_TAC[];
      DISCH_THEN(MP_TAC o BETA_RULE)] THEN
    ASM_SIMP_TAC[CPRODUCT_CLAUSES] THEN BETA_TAC THEN ASM_SIMP_TAC[]) in
  prove
   (`!(k:K->bool) (G:K->A group) (top:K->A topology) (m:K->A measure_space).
        FINITE k /\
        (!i. i IN k
             ==> haar_measure (G i) (top i) (m i) /\ second_countable (top i))
        ==> ?mm. haar_measure (product_group k G) (product_topology k top)
                   mm /\
                 (!s:K->A->bool.
                     (!i. i IN k ==> s i IN measure_finite (m i))
                     ==> cartesian_product k s IN measure_finite mm /\
                         measure_value mm (cartesian_product k s) =
                         product k (\i. measure_value (m i) (s i))) /\
                 (!f:K->A->complex.
                     (!i. i IN k ==> measure_integrable (m i) (f i))
                     ==> measure_integrable mm
                           (\z. cproduct k (\i. f i (z i))) /\
                         measure_integral mm
                           (\z. cproduct k (\i. f i (z i))) =
                         cproduct k (\i. measure_integral (m i) (f i)))`,
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN
      EXISTS_TAC `counting_measure {(\i:K. ARB:A)}` THEN
      REWRITE_TAC[empty_lemma; NOT_IN_EMPTY; CONJUNCT1 PRODUCT_CLAUSES;
                  CONJUNCT1 CPRODUCT_CLAUSES] THEN
      MP_TAC(ISPECL [`counting_measure {(\i:K. ARB:A)}`; `Cx(&1)`]
        MEASURE_INTEGRAL_CONST) THEN
      MP_TAC(ISPECL [`G:K->A group`; `top:K->A topology`] empty_lemma) THEN
      REWRITE_TAC[CARTESIAN_PRODUCT_EMPTY; COUNTING_MEASURE] THEN
      SIMP_TAC[VECTOR_MUL_LID];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`c:K`; `k:K->bool`] THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC
     [`G:K->A group`; `top:K->A topology`; `m:K->A measure_space`] THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`G:K->A group`; `top:K->A topology`; `m:K->A measure_space`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `mm:(K->A)measure_space` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `second_countable (product_topology k (top:K->A topology))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SECOND_COUNTABLE_PRODUCT_TOPOLOGY THEN
      ASM_SIMP_TAC[FINITE_IMP_COUNTABLE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`(G:K->A group) c`; `product_group k (G:K->A group)`;
      `(top:K->A topology) c`; `product_topology k (top:K->A topology)`;
      `(m:K->A measure_space) c`; `mm:(K->A)measure_space`]
      HAAR_MEASURE_PROD_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN
      ASSUME_TAC(CONJUNCT1(REWRITE_RULE[left_invariant_measure]
       (CONJUNCT1(funpow 4 CONJUNCT2 (REWRITE_RULE[haar_measure] th)))))) THEN
    MP_TAC(ISPECL [`G:K->A group`; `top:K->A topology`; `c:K`; `k:K->bool`]
      product_group_insert_lemma) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXISTS_TAC
     `pushforward_measure
       (\p:A#(K->A). RESTRICTION (c INSERT k)
          (\i:K. if i = c then FST p else SND p i))
       (group_carrier (product_group (c INSERT k) (G:K->A group)))
       (prod_measure ((m:K->A measure_space) c) (mm:(K->A)measure_space))`
         THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN MAP_EVERY
       EXISTS_TAC
       [`prod_group ((G:K->A group) c) (product_group k G)`;
        `prod_topology ((top:K->A topology) c) (product_topology k top)`]
      THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_ISOMORPHISMS_IMP_ISOMORPHISM;
        MATCH_MP_TAC HOMEOMORPHIC_MAPS_IMP_MAP] THEN
      EXISTS_TAC `\x:K->A. (x (c:K),RESTRICTION k x)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ALL_TAC;
      X_GEN_TAC `f:K->A->complex` THEN REWRITE_TAC[FORALL_IN_INSERT] THEN
      STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `f:K->A->complex`) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MATCH_MP_TAC tstep THEN EXISTS_TAC `top:K->A topology` THEN
      ASM_REWRITE_TAC[FORALL_IN_INSERT]] THEN
    X_GEN_TAC `s:K->A->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `s:K->A->bool`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `cartesian_product ((c:K) INSERT k) (s:K->A->bool) SUBSET
      group_carrier (product_group (c INSERT k) (G:K->A group))`
    ASSUME_TAC THENL
     [REWRITE_TAC[PRODUCT_GROUP; SUBSET_CARTESIAN_PRODUCT; FORALL_IN_INSERT]
       THEN
      DISJ2_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC hc_lemma THEN MAP_EVERY EXISTS_TAC
         [`(top:K->A topology) c`; `(m:K->A measure_space) c`] THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `i:K` THEN DISCH_TAC THEN MATCH_MP_TAC hc_lemma THEN
        MAP_EVERY EXISTS_TAC
         [`(top:K->A topology) i`; `(m:K->A measure_space) i`] THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`prod_group ((G:K->A group) c) (product_group k G)`;
      `product_group ((c:K) INSERT k) (G:K->A group)`;
      `\p:A#(K->A). RESTRICTION ((c:K) INSERT k)
                      (\i:K. if i = c then FST p else SND p i)`;
      `\x:K->A. (x (c:K),RESTRICTION k x)`;
      `cartesian_product ((c:K) INSERT k) (s:K->A->bool)`] pg_lemma) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE)] THEN
    MP_TAC(ISPECL
     [`\p:A#(K->A). RESTRICTION ((c:K) INSERT k)
                      (\i:K. if i = c then FST p else SND p i)`;
      `group_carrier (product_group ((c:K) INSERT k) (G:K->A group))`;
      `prod_measure ((m:K->A measure_space) c) (mm:(K->A)measure_space)`]
     PUSHFORWARD_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[img_lemma; PROD_MEASURE_RECTANGLE; PRODUCT_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* The integral points of GL2 of a product ring are the tuples of integral   *)
(* points.                                                                   *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_UNITS_SET_PRODUCT_RING = prove
 (`!(k:K->bool) (r:K->A ring) (u:K->A->bool).
        integral_units_set (product_ring k r) (cartesian_product k u) =
        {x | x IN group_carrier(general_linear_group(product_ring k r)) /\
             !i. i IN k
                 ==> ring_matrix_map (\y:K->A. y i) x IN
                     integral_units_set (r i) (u i)}`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[EXTENSION; integral_units_set; integral_matrix_set;
              IN_ELIM_THM] THEN
  X_GEN_TAC `x:(K->A)^2^2` THEN
  ASM_CASES_TAC
   `(x:(K->A)^2^2) IN group_carrier(general_linear_group(product_ring k r))`
  THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `z = group_inv (general_linear_group(product_ring k (r:K->A ring)))
                  (x:(K->A)^2^2)` THEN
  SUBGOAL_THEN
   `(z:(K->A)^2^2) IN group_carrier(general_linear_group(product_ring k r))`
  ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN MATCH_MP_TAC GROUP_INV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN k
        ==> ring_matrix_map (\y:K->A. y i) (x:(K->A)^2^2) IN
            group_carrier(general_linear_group ((r:K->A ring) i)) /\
            ring_matrix_map (\y:K->A. y i) (z:(K->A)^2^2) IN
            group_carrier(general_linear_group (r i))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(z:(K->A)^2^2) IN
      group_carrier(general_linear_group(product_ring k r))` THEN
    UNDISCH_TAC
     `(x:(K->A)^2^2) IN
      group_carrier(general_linear_group(product_ring k r))` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP_PRODUCT_RING] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN k
        ==> group_inv (general_linear_group ((r:K->A ring) i))
                      (ring_matrix_map (\y:K->A. y i) (x:(K->A)^2^2)) =
            ring_matrix_map (\y:K->A. y i) (z:(K->A)^2^2)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    EXPAND_TAC "z" THEN
    MP_TAC(ISPECL
     [`product_ring k (r:K->A ring)`; `(r:K->A ring) i`; `\y:K->A. y i`]
     (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_PRODUCT_PROJECTION] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
    DISCH_THEN(MP_TAC o SPEC `x:(K->A)^2^2`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. 1 <= a /\ a <= 2 /\ 1 <= b /\ b <= 2
          ==> EXTENSIONAL k ((x:(K->A)^2^2)$a$b) /\
              EXTENSIONAL k ((z:(K->A)^2^2)$a$b)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(z:(K->A)^2^2) IN
      group_carrier(general_linear_group(product_ring k r))` THEN
    UNDISCH_TAC
     `(x:(K->A)^2^2) IN
      group_carrier(general_linear_group(product_ring k r))` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix; DIMINDEX_2;
                PRODUCT_RING; IN_CARTESIAN_PRODUCT] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A Haar measure on GL_N of a finite product ring that gives measure 1 to   *)
(* the box of sets u i of measure 1 (for Haar measures m i on the factors)   *)
(* integrates products of functions of the components as products.           *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_GENERAL_LINEAR_PRODUCT_RING_INTEGRAL = prove
 (`!(k:K->bool) (r:K->A ring) (top:K->A topology)
    (m:K->(A^N^N)measure_space) (u:K->A^N^N->bool)
    (nu:((K->A)^N^N)measure_space).
        FINITE k /\
        (!i. i IN k
             ==> topspace(top i) = ring_carrier(r i) /\
                 haar_measure (general_linear_group (r i))
                              (general_linear_topology (r i) (top i)) (m i) /\
                 second_countable
                  (general_linear_topology (r i) (top i):(A^N^N)topology) /\
                 u i IN measure_finite (m i) /\
                 measure_value (m i) (u i) = &1) /\
        haar_measure (general_linear_group (product_ring k r))
                     (general_linear_topology (product_ring k r)
                        (product_topology k top)) nu /\
        measure_value nu
         {x | x IN group_carrier(general_linear_group(product_ring k r)) /\
              !i. i IN k ==> ring_matrix_map (\y:K->A. y i) x IN u i} = &1
        ==> !f:K->A^N^N->complex.
                (!i. i IN k ==> measure_integrable (m i) (f i))
                ==> measure_integrable nu
                      (\x. cproduct k
                             (\i. f i (ring_matrix_map (\y:K->A. y i) x))) /\
                    measure_integral nu
                      (\x. cproduct k
                             (\i. f i (ring_matrix_map (\y:K->A. y i) x))) =
                    cproduct k (\i. measure_integral (m i) (f i))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "loc") STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC
   `GP = product_group k
          (\i. general_linear_group ((r:K->A ring) i):(A^N^N)group)` THEN
  ABBREV_TAC
   `TP = product_topology k
          (\i. general_linear_topology ((r:K->A ring) i)
                 ((top:K->A topology) i):(A^N^N)topology)` THEN
  ABBREV_TAC
   `GF = general_linear_group (product_ring k (r:K->A ring))
         :((K->A)^N^N)group` THEN
  ABBREV_TAC
   `TF = general_linear_topology (product_ring k (r:K->A ring))
           (product_topology k (top:K->A topology))
         :((K->A)^N^N)topology` THEN
  ABBREV_TAC
   `ph = \x:(K->A)^N^N.
            RESTRICTION k (\i. ring_matrix_map (\y:K->A. y i) x:A^N^N)` THEN
  MP_TAC(ISPECL [`k:K->bool`; `r:K->A ring`]
    GROUP_ISOMORPHISM_GENERAL_LINEAR_PRODUCT_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K->bool`; `r:K->A ring`; `top:K->A topology`]
    HOMEOMORPHIC_MAP_GENERAL_LINEAR_PRODUCT_RING) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `second_countable (TP:(K->A^N^N)topology)` ASSUME_TAC THENL
   [EXPAND_TAC "TP" THEN MATCH_MP_TAC SECOND_COUNTABLE_PRODUCT_TOPOLOGY THEN
    ASM_SIMP_TAC[FINITE_IMP_COUNTABLE];
    ALL_TAC] THEN
  SUBGOAL_THEN `second_countable (TF:((K->A)^N^N)topology)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP HOMEOMORPHIC_MAP_IMP_HOMEOMORPHIC_SPACE) THEN
    DISCH_THEN(MP_TAC o MATCH_MP HOMEOMORPHIC_SPACE_SECOND_COUNTABILITY) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K->bool`;
    `\i:K. general_linear_group ((r:K->A ring) i):(A^N^N)group`;
    `\i:K. general_linear_topology ((r:K->A ring) i)
             ((top:K->A topology) i):(A^N^N)topology`;
    `m:K->(A^N^N)measure_space`] HAAR_MEASURE_PRODUCT_GROUP_INTEGRAL) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `mm:(K->A^N^N)measure_space`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "box") (LABEL_TAC "int")))) THEN
  SUBGOAL_THEN
   `topspace (TF:((K->A)^N^N)topology) =
    group_carrier (GF:((K->A)^N^N)group) /\
    topspace (TP:(K->A^N^N)topology) = group_carrier (GP:(K->A^N^N)group)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["TF"; "GF"; "TP"; "GP"] THEN
    REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; TOPSPACE_PRODUCT_TOPOLOGY;
                PRODUCT_GROUP; o_DEF];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [HOMEOMORPHIC_MAP_MAPS]) THEN
  DISCH_THEN(X_CHOOSE_TAC `gi:(K->A^N^N)->(K->A)^N^N`) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [homeomorphic_maps]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "linv") (LABEL_TAC "rinv")))) THEN
  SUBGOAL_THEN
   `measure_carrier (mm:(K->A^N^N)measure_space) =
    group_carrier (GP:(K->A^N^N)group)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure (GP:(K->A^N^N)group) TP mm` THEN
    SIMP_TAC[haar_measure; left_invariant_measure];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN group_carrier (GP:(K->A^N^N)group)
        ==> (gi:(K->A^N^N)->(K->A)^N^N) p IN
            group_carrier (GF:((K->A)^N^N)group)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `continuous_map (TP,TF) (gi:(K->A^N^N)->(K->A)^N^N)` THEN
    ASM_SIMP_TAC[continuous_map];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p i. p IN group_carrier (GP:(K->A^N^N)group) /\ i IN k
          ==> ring_matrix_map (\y:K->A. y i)
                ((gi:(K->A^N^N)->(K->A)^N^N) p) = p i`
  (LABEL_TAC "comp") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "rinv" (MP_TAC o SPEC `p:K->A^N^N`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o C AP_THM `i:K`) THEN EXPAND_TAC "ph" THEN
    REWRITE_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN k
        ==> (u:K->A^N^N->bool) i SUBSET
            group_carrier (general_linear_group ((r:K->A ring) i))`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    USE_THEN "loc" (MP_TAC o SPEC `i:K`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`(m:K->(A^N^N)measure_space) i`;
                   `(u:K->A^N^N->bool) i`] MEASURE_FINITE_SUBSET_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `haar_measure (general_linear_group ((r:K->A ring) i))
        (general_linear_topology (r i) ((top:K->A topology) i))
        ((m:K->(A^N^N)measure_space) i)` THEN
    SIMP_TAC[haar_measure; left_invariant_measure];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!p. p IN group_carrier (GP:(K->A^N^N)group) ==> EXTENSIONAL k p) /\
    (!p. EXTENSIONAL k p /\ (!i. i IN k ==> p i IN (u:K->A^N^N->bool) i)
         ==> p IN group_carrier (GP:(K->A^N^N)group))`
  (CONJUNCTS_THEN2 (LABEL_TAC "ext") (LABEL_TAC "sub")) THENL
   [EXPAND_TAC "GP" THEN
    REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT] THEN
    CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `p:K->A^N^N` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(u:K->A^N^N->bool) i SUBSET
      group_carrier (general_linear_group ((r:K->A ring) i))`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{p | p IN measure_carrier (mm:(K->A^N^N)measure_space) /\
         (gi:(K->A^N^N)->(K->A)^N^N) p IN
         {x | x IN group_carrier (GF:((K->A)^N^N)group) /\
              !i. i IN k
                  ==> ring_matrix_map (\y:K->A. y i) x IN
                      (u:K->A^N^N->bool) i}} =
    cartesian_product k u`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
    X_GEN_TAC `p:K->A^N^N` THEN
    ASM_CASES_TAC `(p:K->A^N^N) IN group_carrier (GP:(K->A^N^N)group)` THENL
     [ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      UNDISCH_TAC
       `~((p:K->A^N^N) IN group_carrier (GP:(K->A^N^N)group))` THEN
      REWRITE_TAC[] THEN USE_THEN "sub" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cartesian_product k (u:K->A^N^N->bool) IN
    measure_finite (mm:(K->A^N^N)measure_space) /\
    measure_value mm (cartesian_product k u) = &1`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "box" (MP_TAC o SPEC `u:K->A^N^N->bool`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC PRODUCT_EQ_1 THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `haar_measure (GF:((K->A)^N^N)group) TF
      (pushforward_measure (gi:(K->A^N^N)->(K->A)^N^N)
         (group_carrier GF) (mm:(K->A^N^N)measure_space))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
    MAP_EVERY EXISTS_TAC
     [`GP:(K->A^N^N)group`; `TP:(K->A^N^N)topology`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_ISOMORPHISM_INVERSE THEN
      EXISTS_TAC `ph:(K->A)^N^N->K->A^N^N` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
      EXISTS_TAC `ph:(K->A)^N^N->K->A^N^N` THEN
      ONCE_REWRITE_TAC[HOMEOMORPHIC_MAPS_SYM] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_value
      (pushforward_measure (gi:(K->A^N^N)->(K->A)^N^N)
         (group_carrier (GF:((K->A)^N^N)group))
         (mm:(K->A^N^N)measure_space))
      {x | x IN group_carrier GF /\
           !i. i IN k
               ==> ring_matrix_map (\y:K->A. y i) x IN
                   (u:K->A^N^N->bool) i} = &1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`gi:(K->A^N^N)->(K->A)^N^N`; `group_carrier (GF:((K->A)^N^N)group)`;
      `mm:(K->A^N^N)measure_space`] PUSHFORWARD_MEASURE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN
     `{x | x IN group_carrier (GF:((K->A)^N^N)group) /\
           !i. i IN k
               ==> ring_matrix_map (\y:K->A. y i) x IN
                   (u:K->A^N^N->bool) i} SUBSET group_carrier GF`
     (fun th -> REWRITE_TAC[th])
    THENL [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(nu:((K->A)^N^N)measure_space) =
    pushforward_measure (gi:(K->A^N^N)->(K->A)^N^N)
      (group_carrier (GF:((K->A)^N^N)group)) (mm:(K->A^N^N)measure_space)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC HAAR_MEASURE_UNIQUE_NORMALIZED THEN
    MAP_EVERY EXISTS_TAC
     [`GF:((K->A)^N^N)group`; `TF:((K->A)^N^N)topology`;
      `{x | x IN group_carrier (GF:((K->A)^N^N)group) /\
            !i. i IN k
                ==> ring_matrix_map (\y:K->A. y i) x IN
                    (u:K->A^N^N->bool) i}`] THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  X_GEN_TAC `f:K->A^N^N->complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`gi:(K->A^N^N)->(K->A)^N^N`; `group_carrier (GF:((K->A)^N^N)group)`;
    `mm:(K->A^N^N)measure_space`;
    `\x:(K->A)^N^N.
        cproduct k (\i. (f:K->A^N^N->complex) i
                          (ring_matrix_map (\y:K->A. y i) x))`]
    MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  MP_TAC(ISPECL
   [`mm:(K->A^N^N)measure_space`;
    `(\x:(K->A)^N^N.
        cproduct k (\i. (f:K->A^N^N->complex) i
                          (ring_matrix_map (\y:K->A. y i) x))) o
     (gi:(K->A^N^N)->(K->A)^N^N)`;
    `\z:K->A^N^N. cproduct k (\i. (f:K->A^N^N->complex) i (z i))`]
    MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[o_THM] THEN X_GEN_TAC `p:K->A^N^N` THEN DISCH_TAC THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN
    USE_THEN "comp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  USE_THEN "int" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Part 2. A prime with more than one prime above it in a cyclic extension   *)
(* of prime degree, and the fibre ring above a prime as a product.           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The Galois group of a cyclic extension of number fields and its action    *)
(* on the primes above a prime.                                              *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_GALOIS_GROUP_CYCLIC_ITER = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        sg IN group_carrier(galois_group(k,l) h) /\
        subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h
        ==> group_carrier(galois_group(k,l) h) =
            IMAGE (\j. ITER j sg) {j | j < extension_degree(k,l) h} /\
            (!i j. ITER i sg = ITER j sg <=>
                   (i == j) (mod (extension_degree(k,l) h)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `finite_extension(k:A ring,l:B ring) h` ASSUME_TAC THENL
   [ASM_MESON_TAC[NUMBER_FIELD_TOWER_LAW; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(galois_group(k:A ring,l:B ring) h)) /\
    CARD(group_carrier(galois_group(k:A ring,l:B ring) h)) =
    extension_degree(k,l) h`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_GALOIS_GROUP; GALOIS_EXTENSION_EQ_CARD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `sg:B->B`]
    GALOIS_GROUP_CYCLIC_ITER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC);;

(* In a Galois extension of prime degree, a prime with more than one prime   *)
(* above it has trivial decomposition groups: an automorphism other than     *)
(* the identity generates the Galois group, which is transitive on the       *)
(* primes above.                                                             *)

let PRIME_FIBRE_STABILIZER_TRIVIAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (w:B->bool) (f:B->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
        prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
        ~(?w'. prime_fibre (k,l) h v = {w'}) /\
        w IN prime_fibre (k,l) h v /\
        f IN group_carrier(galois_group(k,l) h) /\ IMAGE f w = w
        ==> f = I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `finite_extension(k:A ring,l:B ring) h` ASSUME_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_TOWER_LAW; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(galois_group(k:A ring,l:B ring) h)) /\
    CARD(group_carrier(galois_group(k:A ring,l:B ring) h)) =
    extension_degree(k,l) h`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_GALOIS_GROUP; GALOIS_EXTENSION_EQ_CARD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `f:B->B`]
    GALOIS_GROUP_PRIME_ORDER_ITER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!j. IMAGE (ITER j (f:B->B)) (w:B->bool) = w` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[ITER_POINTLESS; IMAGE_I; IMAGE_o];
    ALL_TAC] THEN
  UNDISCH_TAC
   `~(?w':B->bool. prime_fibre (k:A ring,l:B ring) h v = {w'})` THEN
  REWRITE_TAC[] THEN EXISTS_TAC `w:B->bool` THEN
  MATCH_MP_TAC(SET_RULE
   `(w:C) IN s /\ (!q. q IN s ==> q = w) ==> s = {w}`) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`;
                 `w:B->bool`; `q:B->bool`]
    NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(q:B->bool) IN prime_fibre (k:A ring,l:B ring) h v` THEN
    UNDISCH_TAC `(w:B->bool) IN prime_fibre (k:A ring,l:B ring) h v` THEN
    SIMP_TAC[prime_fibre; IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f':B->B` STRIP_ASSUME_TAC) THEN
  ASM_MESON_TAC[]);;

(* The primes above v are the n distinct translates of any one of them by    *)
(* the powers of the generator (n the degree).                               *)

let PRIME_FIBRE_GALOIS_ORBIT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool) (w0:B->bool).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
        sg IN group_carrier(galois_group(k,l) h) /\
        subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
        prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
        ~(?w. prime_fibre (k,l) h v = {w}) /\ w0 IN prime_fibre (k,l) h v
        ==> prime_fibre (k,l) h v =
            IMAGE (\j. IMAGE (ITER j sg) w0)
                  {j | j < extension_degree(k,l) h} /\
            (!i j. i < extension_degree(k,l) h /\
                   j < extension_degree(k,l) h /\
                   IMAGE (ITER i sg) w0 = IMAGE (ITER j sg) w0
                   ==> i = j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. ITER j (sg:B->B) IN group_carrier(galois_group(k:A ring,l:B ring) h)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`galois_group(k:A ring,l:B ring) h`; `sg:B->B`; `j:num`]
      GROUP_POW) THEN
    ASM_REWRITE_TAC[GALOIS_GROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(k:A ring,l:B ring) h) /\
        IMAGE f (w0:B->bool) = w0 ==> f = I`
  (LABEL_TAC "stab") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC PRIME_FIBRE_STABILIZER_TRIVIAL THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `w0:B->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    NUMBER_FIELD_GALOIS_GROUP_CYCLIC_ITER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car") (LABEL_TAC "cong")) THEN
  SUBGOAL_THEN
   `!i j. i <= j /\ i < extension_degree(k:A ring,l:B ring) h /\
          j < extension_degree(k,l) h /\
          IMAGE (ITER i (sg:B->B)) w0 = IMAGE (ITER j sg) w0
          ==> i = j`
  (LABEL_TAC "inj1") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ITER (j - i) (sg:B->B) = I` ASSUME_TAC THENL
     [USE_THEN "stab" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPEC `ITER i (sg:B->B)` INJECTIVE_IMAGE) THEN
      MATCH_MP_TAC(TAUT `b /\ (a ==> c) ==> (a <=> b) ==> c`) THEN
      CONJ_TAC THENL
       [SUBGOAL_THEN `ITER i (sg:B->B) permutes ring_carrier l` MP_TAC THENL
         [SUBGOAL_THEN
           `ITER i (sg:B->B) IN
            group_carrier(galois_group(k:A ring,l:B ring) h)`
          MP_TAC THENL
           [ASM_REWRITE_TAC[]; SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM]];
          MESON_TAC[PERMUTES_INJECTIVE]];
        DISCH_THEN MATCH_MP_TAC THEN
        REWRITE_TAC[GSYM IMAGE_o; GSYM ITER_ADD_POINTLESS] THEN
        ASM_SIMP_TAC[ARITH_RULE `i <= j ==> i + (j - i) = j:num`]];
      ALL_TAC] THEN
    MP_TAC(SPECL [`j - i:num`; `0`; `extension_degree(k:A ring,l:B ring) h`]
      CONG_IMP_EQ) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [UNDISCH_TAC `j < extension_degree(k:A ring,l:B ring) h` THEN
        ARITH_TAC;
        UNDISCH_TAC `i < extension_degree(k:A ring,l:B ring) h` THEN
        ARITH_TAC;
        USE_THEN "cong" (fun th -> REWRITE_TAC[GSYM th]) THEN
        REWRITE_TAC[ITER_POINTLESS] THEN FIRST_ASSUM ACCEPT_TAC];
      UNDISCH_TAC `i <= j:num` THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < extension_degree(k:A ring,l:B ring) h /\
          j < extension_degree(k,l) h /\
          IMAGE (ITER i (sg:B->B)) w0 = IMAGE (ITER j sg) w0
          ==> i = j`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    DISJ_CASES_TAC(ARITH_RULE `i <= j \/ j <= i:num`) THENL
     [ALL_TAC; CONV_TAC SYM_CONV] THEN
    USE_THEN "inj1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `q:B->bool` THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`;
                   `w0:B->bool`; `q:B->bool`]
      NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(q:B->bool) IN prime_fibre (k:A ring,l:B ring) h v` THEN
      UNDISCH_TAC `(w0:B->bool) IN prime_fibre (k:A ring,l:B ring) h v` THEN
      SIMP_TAC[prime_fibre; IN_ELIM_THM];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:B->B`
     (CONJUNCTS_THEN2 MP_TAC (SUBST1_TAC o SYM))) THEN
    USE_THEN "car" SUBST1_TAC THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `m:num`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    MATCH_MP_TAC GALOIS_PRIME_FIBRE_IMAGE THEN ASM_REWRITE_TAC[]]);;

(* The statement: sg permutes the primes above v, and each of them is the    *)
(* translate of w0 by exactly one power ITER i sg with i < n.                *)

let PRIME_FIBRE_GALOIS_CYCLE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool) (w0:B->bool).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
        sg IN group_carrier(galois_group(k,l) h) /\
        subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
        prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
        ~(?w. prime_fibre (k,l) h v = {w}) /\ w0 IN prime_fibre (k,l) h v
        ==> (!q. q IN prime_fibre (k,l) h v
                 ==> IMAGE sg q IN prime_fibre (k,l) h v) /\
            (!q. q IN prime_fibre (k,l) h v
                 ==> ?!i. i < extension_degree(k,l) h /\
                          q = IMAGE (ITER i sg) w0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GALOIS_PRIME_FIBRE_IMAGE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
                 `w0:B->bool`] PRIME_FIBRE_GALOIS_ORBIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "orb") (LABEL_TAC "inj")) THEN
  X_GEN_TAC `q:B->bool` THEN
  USE_THEN "orb" (fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  CONJ_TAC THENL
   [EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    USE_THEN "inj" MATCH_MP_TAC THEN ASM_SMT_TAC[]]);;

(* There are exactly n primes above v.                                       *)

let PRIME_FIBRE_SPLIT_HAS_SIZE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
        sg IN group_carrier(galois_group(k,l) h) /\
        subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
        prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
        ~(?w. prime_fibre (k,l) h v = {w})
        ==> prime_fibre (k,l) h v HAS_SIZE extension_degree(k,l) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?w0:B->bool. w0 IN prime_fibre (k:A ring,l:B ring) h v`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MEMBER_NOT_EMPTY; prime_fibre] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
      NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
                 `w0:B->bool`] PRIME_FIBRE_GALOIS_ORBIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
  REWRITE_TAC[HAS_SIZE_NUMSEG_LT; IN_ELIM_THM] THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* So e = f = 1 at each of them, by the fundamental identity.                *)

let PRIME_FIBRE_SPLIT_RAMIFICATION_RESIDUE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool) (q:B->bool).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
        sg IN group_carrier(galois_group(k,l) h) /\
        subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
        prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
        ~(?w. prime_fibre (k,l) h v = {w}) /\ q IN prime_fibre (k,l) h v
        ==> ramification_index
              (ring_of_integers k,ring_of_integers l) h q = 1 /\
            residue_degree
              (ring_of_integers k,ring_of_integers l) h q = 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM MULT_EQ_1] THEN
  SUBGOAL_THEN
   `{P | prime_ideal (ring_of_integers (l:B ring)) P /\
         IMAGE (h:A->B) v SUBSET P} = prime_fibre (k:A ring,l) h v`
  ASSUME_TAC THENL [REWRITE_TAC[prime_fibre]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`]
    PRIME_FIBRE_SPLIT_HAS_SIZE) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    NUMBER_FIELD_FUNDAMENTAL_IDENTITY) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!P. P IN prime_fibre (k:A ring,l:B ring) h v
        ==> 1 <= ramification_index
                   (ring_of_integers k,ring_of_integers l) h P *
                 residue_degree
                   (ring_of_integers k,ring_of_integers l) h P`
  (LABEL_TAC "ge") THENL
   [X_GEN_TAC `P:B->bool` THEN REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                   `P:B->bool`] NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; MULT_EQ_0] THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\P:B->bool. 1`;
    `\P:B->bool.
        ramification_index
          (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
          (h:A->B) P *
        residue_degree (ring_of_integers k,ring_of_integers l) h P`;
    `prime_fibre (k:A ring,l:B ring) h v`] NSUM_LT) THEN
  ASM_SIMP_TAC[NSUM_CONST; MULT_CLAUSES; LT_REFL] THEN
  EXISTS_TAC `q:B->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ARITH_RULE `1 <= n /\ ~(n = 1) ==> 1 < n`) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "ge" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A prime above v with e = f = 1: the completion is the completion below.   *)
(* ------------------------------------------------------------------------- *)

let ADIC_COMPLETION_FIELD_HOM_ISOMORPHISM_DEGREE_1 = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (q:B->bool).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) q /\ IMAGE h v SUBSET q /\
        ramification_index
          (ring_of_integers k,ring_of_integers l) h q = 1 /\
        residue_degree (ring_of_integers k,ring_of_integers l) h q = 1
        ==> ring_isomorphism
             (fraction_ring(adic_completion_ring (ring_of_integers k) v),
              fraction_ring(adic_completion_ring (ring_of_integers l) q))
             (adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) h v q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `q:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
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
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`; `ring_of_integers (l:B ring)`;
    `h:A->B`; `q:B->bool`; `v:A->bool`]
   DEDEKIND_ADIC_COMPLETION_FIELD_FREE_BASIS) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS; ARITH_EQ;
               MULT_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->num->B->bool` (MP_TAC o CONJUNCT2)) THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ]
    RING_ISOMORPHISM_FREE_BASIS_SIZE_1) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* The statement: a prime with more than one prime above it in a cyclic      *)
(* extension of prime degree n splits completely: n primes above,            *)
(* unramified, and their completions are the completion below.               *)
(* ------------------------------------------------------------------------- *)

let PRIME_FIBRE_SPLIT_COMPLETELY = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
        sg IN group_carrier(galois_group(k,l) h) /\
        subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
        prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
        ~(?w. prime_fibre (k,l) h v = {w})
        ==> prime_fibre (k,l) h v HAS_SIZE extension_degree(k,l) h /\
            (!q. q IN prime_fibre (k,l) h v
                 ==> ramification_index
                       (ring_of_integers k,ring_of_integers l) h q = 1) /\
            ?iso:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
                 ->((num->A->bool)#(num->A->bool)->bool).
               (!q. q IN prime_fibre (k,l) h v
                    ==> ring_isomorphism
                         (fraction_ring
                           (adic_completion_ring (ring_of_integers l) q),
                          fraction_ring
                           (adic_completion_ring (ring_of_integers k) v))
                         (iso q) /\
                        (!a. a IN ring_carrier
                                  (fraction_ring
                                    (adic_completion_ring
                                      (ring_of_integers k) v))
                             ==> iso q (adic_completion_field_hom
                                         (ring_of_integers k,
                                          ring_of_integers l) h v q a) = a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC PRIME_FIBRE_SPLIT_HAS_SIZE THEN EXISTS_TAC `sg:B->B` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
                   `q:B->bool`] PRIME_FIBRE_SPLIT_RAMIFICATION_RESIDUE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
                   `q:B->bool`] PRIME_FIBRE_SPLIT_RAMIFICATION_RESIDUE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                   `q:B->bool`]
      ADIC_COMPLETION_FIELD_HOM_ISOMORPHISM_DEGREE_1) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(q:B->bool) IN prime_fibre (k:A ring,l:B ring) h v` THEN
      SIMP_TAC[prime_fibre; IN_ELIM_THM];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [ring_isomorphism]) THEN
    DISCH_THEN(X_CHOOSE_THEN
     `e:((num->B->bool)#(num->B->bool)->bool)
        ->((num->A->bool)#(num->A->bool)->bool)` MP_TAC) THEN
    REWRITE_TAC[RING_ISOMORPHISMS_ISOMORPHISM] THEN STRIP_TAC THEN
    EXISTS_TAC
     `e:((num->B->bool)#(num->B->bool)->bool)
        ->((num->A->bool)#(num->A->bool)->bool)` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The statement: GL2 of the fibre ring above a prime is the product of      *)
(* the GL2 of the completions above it, as a group and as a space            *)
(* (instances of GROUP_ISOMORPHISM_GENERAL_LINEAR_PRODUCT_RING and           *)
(* HOMEOMORPHIC_MAP_GENERAL_LINEAR_PRODUCT_RING of FLT/localhaar.ml).        *)
(* ------------------------------------------------------------------------- *)

let COMPLETION_FIBRE_GL_PRODUCT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k})
     ==> group_isomorphism
           ((general_linear_group(completion_fibre (k,l) h v)
             :(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)group),
            product_group (prime_fibre (k,l) h v)
             (\q. (general_linear_group
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers l) q))
                   :(((num->B->bool)#(num->B->bool)->bool)^2^2)group)))
           (\x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2.
                RESTRICTION (prime_fibre (k,l) h v)
                 (\q. (ring_matrix_map (\y. y q) x
                       :((num->B->bool)#(num->B->bool)->bool)^2^2))) /\
         homeomorphic_map
           ((general_linear_topology (completion_fibre (k,l) h v)
              (product_topology (prime_fibre (k,l) h v)
                (\q. adic_completion_field_topology (ring_of_integers l) q))
             :(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)topology),
            product_topology (prime_fibre (k,l) h v)
             (\q. (general_linear_topology
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers l) q))
                    (adic_completion_field_topology (ring_of_integers l) q)
                   :(((num->B->bool)#(num->B->bool)->bool)^2^2)topology)))
           (\x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2.
                RESTRICTION (prime_fibre (k,l) h v)
                 (\q. (ring_matrix_map (\y. y q) x
                       :((num->B->bool)#(num->B->bool)->bool)^2^2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`prime_fibre (k:A ring,l:B ring) h v`;
      `\q:B->bool. fraction_ring
                     (adic_completion_ring (ring_of_integers (l:B ring)) q)`]
     (INST_TYPE [`:2`,`:N`]
       GROUP_ISOMORPHISM_GENERAL_LINEAR_PRODUCT_RING)) THEN
    REWRITE_TAC[];
    MP_TAC(ISPECL
     [`prime_fibre (k:A ring,l:B ring) h v`;
      `\q:B->bool. fraction_ring
                     (adic_completion_ring (ring_of_integers (l:B ring)) q)`;
      `\q:B->bool. adic_completion_field_topology
                     (ring_of_integers (l:B ring)) q`]
     (INST_TYPE [`:2`,`:N`] HOMEOMORPHIC_MAP_GENERAL_LINEAR_PRODUCT_RING)) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `q:B->bool`]
      PRIME_FIBRE_NONZERO) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(l:B ring)`; `q:B->bool`]
      ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS;
                 topological_ring] THEN
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The statement: the semilocal integral points are the tuples of local      *)
(* integral points.                                                          *)
(* ------------------------------------------------------------------------- *)

let SEMILOCAL_INTEGRAL_SET_PRODUCT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k})
     ==> semilocal_integral_set (k,l) h v =
         {x | x IN group_carrier
                    (general_linear_group(completion_fibre (k,l) h v)
                     :(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)
                      group) /\
              !q. q IN prime_fibre (k,l) h v
                  ==> (ring_matrix_map (\y. y q) x
                       :((num->B->bool)#(num->B->bool)->bool)^2^2) IN
                      local_integral_set l q}`,
  REPEAT GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[semilocal_integral_set; semilocal_integers; local_integral_set;
              COMPLETION_FIBRE_PRIME_FIBRE;
              INTEGRAL_UNITS_SET_PRODUCT_RING]);;

(* ------------------------------------------------------------------------- *)
(* semilocal_haar integrates a product of integrable functions of the        *)
(* components as the product of the integrals for local_haar; then the       *)
(* statement, which also assumes that the factors are Borel measurable       *)
(* (that hypothesis is not used).                                            *)
(* ------------------------------------------------------------------------- *)

let SEMILOCAL_HAAR_INTEGRAL_CPRODUCT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool)
    (fq:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     (!q. q IN prime_fibre (k,l) h v
          ==> measure_integrable (local_haar l q) (fq q))
     ==> measure_integrable (semilocal_haar (k,l) h v)
           (\x. cproduct (prime_fibre (k,l) h v)
                  (\q. fq q (ring_matrix_map (\y. y q) x))) /\
         measure_integral (semilocal_haar (k,l) h v)
           (\x. cproduct (prime_fibre (k,l) h v)
                  (\q. fq q (ring_matrix_map (\y. y q) x))) =
         cproduct (prime_fibre (k,l) h v)
           (\q. measure_integral (local_haar l q) (fq q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(v = {ring_0(ring_of_integers (k:A ring))})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    SEMILOCAL_HAAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    SEMILOCAL_INTEGRAL_SET_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN
   `!q. q IN prime_fibre (k:A ring,l:B ring) h v
        ==> topspace(adic_completion_field_topology (ring_of_integers l) q) =
            ring_carrier
             (fraction_ring(adic_completion_ring (ring_of_integers l) q)) /\
            haar_measure
             (general_linear_group
               (fraction_ring(adic_completion_ring (ring_of_integers l) q)))
             (general_linear_topology
               (fraction_ring(adic_completion_ring (ring_of_integers l) q))
               (adic_completion_field_topology (ring_of_integers l) q))
             (local_haar l q) /\
            second_countable
             (general_linear_topology
               (fraction_ring(adic_completion_ring (ring_of_integers l) q))
               (adic_completion_field_topology (ring_of_integers l) q)
              :(((num->B->bool)#(num->B->bool)->bool)^2^2)topology) /\
            local_integral_set l q IN measure_finite (local_haar l q) /\
            measure_value (local_haar l q) (local_integral_set l q) = &1`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `q:B->bool`]
      PRIME_FIBRE_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(q = {ring_0(ring_of_integers (l:B ring))})`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `q:B->bool`] LOCAL_HAAR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers(l:B ring)`; `q:B->bool`]
        ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; topological_ring] THEN
      MESON_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC
        SECOND_COUNTABLE_GENERAL_LINEAR_ADIC_COMPLETION_FIELD_TOPOLOGY THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; COUNTABLE_RING_OF_INTEGERS];
      ASM_REWRITE_TAC[IN];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`prime_fibre (k:A ring,l:B ring) h v`;
    `\q:B->bool. fraction_ring
                   (adic_completion_ring (ring_of_integers (l:B ring)) q)`;
    `\q:B->bool. adic_completion_field_topology
                   (ring_of_integers (l:B ring)) q`;
    `\q:B->bool. local_haar (l:B ring) q`;
    `\q:B->bool. local_integral_set (l:B ring) q`;
    `semilocal_haar (k:A ring,l:B ring) h v`]
   (INST_TYPE [`:2`,`:N`]
     HAAR_MEASURE_GENERAL_LINEAR_PRODUCT_RING_INTEGRAL)) THEN
  REWRITE_TAC[GSYM COMPLETION_FIBRE_PRIME_FIBRE] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_PRIME_FIBRE];
    DISCH_THEN(MP_TAC o SPEC
     `fq:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex`) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The statements on the twist by sg: the component of sigma_tensor at       *)
(* sg(Q) is the transport of the component at Q, and in the coordinates iso  *)
(* of a prime that splits completely it is the identity.                     *)
(* ------------------------------------------------------------------------- *)

let SIGMA_TENSOR_COMPONENT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool) (q:B->bool) x.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     sg IN group_carrier(galois_group(k,l) h) /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     q IN prime_fibre (k,l) h v /\
     x IN ring_carrier(completion_fibre (k,l) h v)
     ==> IMAGE sg q IN prime_fibre (k,l) h v /\
         sigma_tensor (k,l) h v sg x (IMAGE sg q) =
         adic_completion_field_hom (ring_of_integers l,ring_of_integers l) sg
           q (IMAGE sg q) (x q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC GALOIS_PRIME_FIBRE_IMAGE THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  ASM_REWRITE_TAC[sigma_tensor; RESTRICTION] THEN
  MATCH_MP_TAC FINITE_ADELE_GALOIS_COMPONENT THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `q:B->bool`]
    PRIME_FIBRE_NONZERO) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN SIMP_TAC[]);;

let PRIME_FIBRE_SPLIT_SIGMA = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool)
    (iso:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
         ->((num->A->bool)#(num->A->bool)->bool))
    (q:B->bool) x.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
     sg IN group_carrier(galois_group(k,l) h) /\
     subgroup_generated (galois_group(k,l) h) {sg} = galois_group(k,l) h /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     ~(?w. prime_fibre (k,l) h v = {w}) /\
     (!q. q IN prime_fibre (k,l) h v
          ==> ring_isomorphism
               (fraction_ring(adic_completion_ring (ring_of_integers l) q),
                fraction_ring(adic_completion_ring (ring_of_integers k) v))
               (iso q) /\
              (!a. a IN ring_carrier
                         (fraction_ring
                           (adic_completion_ring (ring_of_integers k) v))
                   ==> iso q (adic_completion_field_hom
                               (ring_of_integers k,ring_of_integers l) h v q
                               a) = a)) /\
     q IN prime_fibre (k,l) h v /\
     x IN ring_carrier(completion_fibre (k,l) h v)
     ==> iso (IMAGE sg q) (sigma_tensor (k,l) h v sg x (IMAGE sg q)) =
         iso q (x q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "iso" o check (is_forall o concl)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`; `q:B->bool`;
    `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool`]
   SIGMA_TENSOR_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  SUBGOAL_THEN
   `(x:(B->bool)->(num->B->bool)#(num->B->bool)->bool) q IN
    ring_carrier
     (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) q))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(x:(B->bool)->(num->B->bool)#(num->B->bool)->bool) IN
      ring_carrier(completion_fibre (k:A ring,l:B ring) h v)` THEN
    REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE; PRODUCT_RING;
                IN_CARTESIAN_PRODUCT] THEN
    DISCH_THEN(MP_TAC o SPEC `q:B->bool` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "iso" (MP_TAC o SPEC `q:B->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> ASSUME_TAC th THEN
              ASSUME_TAC(MATCH_MP RING_ISOMORPHISM_IMP_MONOMORPHISM th))
   (LABEL_TAC "isoq")) THEN
  USE_THEN "iso" (MP_TAC o SPEC `IMAGE (sg:B->B) q`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "isosq" o CONJUNCT2) THEN
  ABBREV_TAC
   `a = (iso:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
             ->((num->A->bool)#(num->A->bool)->bool)) q (x q)` THEN
  SUBGOAL_THEN
   `(a:(num->A->bool)#(num->A->bool)->bool) IN
    ring_carrier
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v))`
  ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN
    ASM_MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `q:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(q:B->bool) IN prime_fibre (k:A ring,l:B ring) h v` THEN
    SIMP_TAC[prime_fibre; IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
             CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `adic_completion_field_hom
     (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) (h:A->B) v q
     a =
    (x:(B->bool)->(num->B->bool)#(num->B->bool)->bool) q`
  (SUBST1_TAC o SYM) THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT2 o
                GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      USE_THEN "isoq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`; `q:B->bool`;
    `IMAGE (sg:B->B) q`; `a:(num->A->bool)#(num->A->bool)->bool`]
   ADIC_COMPLETION_FIELD_HOM_GALOIS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(q:B->bool) IN prime_fibre (k:A ring,l:B ring) h v` THEN
    SIMP_TAC[prime_fibre; IN_ELIM_THM];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "isosq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface.                                                    *)
(* ------------------------------------------------------------------------- *)

the_interface := splitfibre_saved_interface;;
type_invention_error := splitfibre_saved_tie;;
