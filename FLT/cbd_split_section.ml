(* ========================================================================= *)
(* Twisted section functions at a prime that splits completely in a cyclic   *)
(* extension of number fields of prime degree: the existence of twisted      *)
(* orbital integrals of spherical functions on GL2 of the fibre ring and the *)
(* additivity of partner pairs (Langlands-Tunnell).                          *)
(*                                                                           *)
(* k a number field, l a cyclic extension of prime degree n + 2 with         *)
(* generator sg of the Galois group, v a nonzero prime of k with more than   *)
(* one prime of l above it, K_v the completion, G = GL2(K_v) with            *)
(* local_haar k v, G1 = GL2 of the fibre ring with semilocal_haar.           *)
(*                                                                           *)
(*   LS_SPLIT_TWISTED_ORBITAL_EXISTS   for a spherical function x on G1, a   *)
(*      regular semisimple c in G and a Haar measure nu1 on the centralizer  *)
(*      of c there are d, y in G1, a Haar measure nu2 on the twisted         *)
(*      centralizer of d and a number z such that all the hypotheses of      *)
(*      clause (1) of are_matching_on hold on the side of x; in the          *)
(*      coordinates of the split prime d = (c,1,..,1), y = 1, nu2 the image  *)
(*      of nu1 under the diagonal map.                                       *)
(*   LS_SPLIT_PARTNER_ADD   the sum of two partner pairs (cbd_local_partner) *)
(*      at such a prime is a partner pair.                                   *)
(*                                                                           *)
(* Method. FLT/cbd_split_tensor.ml gives the coordinates                     *)
(* th of G1 on the power G^(n+2) (LST_SPLIT_DATUM) and the comparison of     *)
(* the two orbital integrals for EVERY twisted section function and EVERY    *)
(* section function (LST_ABSTRACT_CLAUSE1), but no twisted section function. *)
(* This file constructs one (S2C_TWISTED_SECTION_EXISTS): for a compact set  *)
(* c1 of G1,                                                                 *)
(*   W g = w1 (th (y^-1 g) 0)  if g^-1 d sm(g) lies in c1,  0 otherwise,     *)
(* where w1 is a section function at c for the compact set of the products   *)
(* of the coordinates of th c1. It is Borel measurable (a Borel function on  *)
(* a closed set), its support lies in a compact box (the coordinates of g    *)
(* are determined one after the other by those of g^-1 d sm(g)), and its     *)
(* integrals over the twisted centralizer are those of w1 over the           *)
(* centralizer of c by twisted_coupled and the telescoping of the cyclic     *)
(* product. Additivity: one twisted section function and one locally         *)
(* constant section function serve x1, x2, y1, y2 and the fibre integrals,   *)
(* the integrands are continuous with compact support, and the orbital       *)
(* integral over K_v does not depend on the section function                 *)
(* (LST_WEIGHTS_CENTRALIZER).                                                *)
(*                                                                           *)
(* Part 1 holds the general lemmas, Part 2 the abstract statements for a     *)
(* group G1 with coordinates on a power of G (S2C_TWISTED_SECTION_EXISTS,    *)
(* S2C_ABSTRACT_PARTNER_ADD, S2C_ABSTRACT_EXISTS; no number fields), Part    *)
(* 3 the split prime.                                                        *)
(*                                                                           *)
(* The file loads FLT/cbd_split_tensor.ml and                                *)
(* FLT/cbd_split_corollaries.ml. Of the second file four lemmas are          *)
(* used:                                                                     *)
(* S2B_FIBRE_ORBIT_LIST, S2B_HECKE_FUNCTIONS_TEST_FN,                        *)
(* S2B_SEMILOCAL_INTEGRAL_SET_SUBGROUP, S2B_LOCAL_SPHERICAL_TEST_FN. The     *)
(* file sets the numeral priorities after its needs lines and restores the   *)
(* interface at the end; type_invention_error is off for the needs lines and *)
(* on for the text.                                                          *)
(* ========================================================================= *)
(* Pruned for this repository: 17 of the 26 theorems of this file are kept.  *)

let cbd_split_section_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "FLT/localhaar.ml";;
type_invention_error := false;;
needs "FLT/splitfibre.ml";;
type_invention_error := false;;
needs "FLT/archsplitorbit.ml";;
type_invention_error := false;;
needs "FLT/cbd_split_tensor.ml";;
type_invention_error := false;;
needs "FLT/cbd_split_corollaries.ml";;
type_invention_error := true;;

let cbd_split_section_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* Part 1. General lemmas.                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A function defined by cases on a Borel set from two Borel measurable maps *)
(* is Borel measurable.                                                      *)
(* ------------------------------------------------------------------------- *)

let BOREL_MEASURABLE_MAP_CASES = prove
 (`!(top:A topology) (top':B topology) (f:A->B) (f':A->B) (e:A->bool).
     borel_measurable_map (top,top') f /\
     borel_measurable_map (top,top') f' /\
     borel_in top e
     ==> borel_measurable_map (top,top') (\x. if x IN e then f x else f' x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[borel_measurable_map] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `u:B->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{x:A | x IN topspace top /\ (if x IN e then (f:A->B) x else f' x) IN u} =
    ({x | x IN topspace top /\ f x IN u} INTER e) UNION
    ({x | x IN topspace top /\ f' x IN u} DIFF e)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNION; IN_INTER; IN_DIFF] THEN
    X_GEN_TAC `x:A` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC BOREL_IN_UNION THEN CONJ_TAC THENL
   [MATCH_MP_TAC BOREL_IN_INTER; MATCH_MP_TAC BOREL_IN_DIFF] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Telescoping products in a group: the product of the x_i^-1 d_i x_(i+1)    *)
(* over i < m is x_0^-1 (d_0 .. d_(m-1)) x_m, and the cyclic form for        *)
(* n + 2 factors with x_(n+2) = x_0 (the local lemma l600_prod_tele of       *)
(* TWISTED_CONJ_INTEGRAL_EQ_CONJ_FIBRE_INTEGRAL in FLT/twistedorbital.ml,    *)
(* proved again).                                                            *)
(* ------------------------------------------------------------------------- *)

let GROUP_PRODUCT_LIST_OF_SEQ_TELESCOPE = prove
 (`!(G:A group) (x:num->A) (d:num->A) m.
     (!i. i <= m ==> x i IN group_carrier G) /\
     (!i. i < m ==> d i IN group_carrier G)
     ==> ITLIST (group_mul G)
           (list_of_seq
             (\i. group_mul G (group_mul G (group_inv G (x i)) (d i))
                    (x (i + 1))) m)
           (group_id G) =
         group_mul G
           (group_mul G (group_inv G (x 0))
              (ITLIST (group_mul G) (list_of_seq d m) (group_id G)))
           (x m)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[GSYM ADD1] THEN
  INDUCT_TAC THENL
   [STRIP_TAC THEN REWRITE_TAC[list_of_seq; ITLIST] THEN
    SUBGOAL_THEN `(x:num->A) 0 IN group_carrier G` ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_INV; GROUP_MUL_LINV];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(x:num->A) 0 IN group_carrier G /\ x m IN group_carrier G /\
    x (SUC m) IN group_carrier G /\ (d:num->A) m IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `ITLIST (group_mul G) (list_of_seq (d:num->A) m) (group_id G) IN
    group_carrier G`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_PRODUCT_LIST_OF_SEQ_IN_CARRIER THEN
    REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`;
    `\i. group_mul G (group_mul G (group_inv G ((x:num->A) i)) (d i))
           (x (SUC i))`;
    `m:num`] GROUP_PRODUCT_LIST_OF_SEQ_SUC) THEN
  MP_TAC(ISPECL [`G:A group`; `d:num->A`; `m:num`]
    GROUP_PRODUCT_LIST_OF_SEQ_SUC) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REPEAT(MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) THEN
    TRY(MATCH_MP_TAC GROUP_INV) THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(GROUP_RULE
   `group_mul (G:A group)
      (group_mul G (group_mul G (group_inv G a) p) b)
      (group_mul G (group_mul G (group_inv G b) e) c) =
    group_mul G (group_mul G (group_inv G a) (group_mul G p e)) c`) THEN
  ASM_REWRITE_TAC[]);;

let GROUP_PRODUCT_LIST_OF_SEQ_TELESCOPE_CYCLIC = prove
 (`!(G:A group) (x:num->A) (d:num->A) n.
     (!j. j <= SUC n ==> x j IN group_carrier G) /\
     (!j. j <= SUC n ==> d j IN group_carrier G)
     ==> ITLIST (group_mul G)
           (list_of_seq
             (\j. group_mul G (group_mul G (group_inv G (x j)) (d j))
                    (x ((j + 1) MOD (n + 2)))) (n + 2))
           (group_id G) =
         group_mul G
           (group_mul G (group_inv G (x 0))
              (ITLIST (group_mul G) (list_of_seq d (n + 2)) (group_id G)))
           (x 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:A group`; `\i. (x:num->A) (i MOD (n + 2))`; `d:num->A`; `n + 2`]
   GROUP_PRODUCT_LIST_OF_SEQ_TELESCOPE) THEN
  REWRITE_TAC[MOD_0; MOD_REFL] THEN ANTS_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE `m < n + 2 ==> m <= SUC n`) THEN
      REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC;
      ASM_ARITH_TAC];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC LIST_OF_SEQ_EQ_ON THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN BETA_TAC THEN
  ASM_SIMP_TAC[MOD_LT]);;

(* ------------------------------------------------------------------------- *)
(* The pushforward of a Haar measure of a subgroup s along a homomorphism f  *)
(* that is continuous and has a continuous left inverse r is a Haar measure  *)
(* of the image of s (HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM for the           *)
(* restriction). (FLT/cbd_lp_unique.ml has the form for a monomorphism       *)
(* that is an embedding_map under the name                                   *)
(* HAAR_MEASURE_PUSHFORWARD_SUBGROUP_EMBEDDING.)                             *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_PUSHFORWARD_SUBGROUP_RETRACT = prove
 (`!(G:A group) (G':B group) (top:A topology) (top':B topology)
    (f:A->B) (r:B->A) (s:A->bool) (m:A measure_space).
     group_homomorphism (G,G') f /\
     continuous_map (top,top') f /\ continuous_map (top',top) r /\
     (!x. x IN group_carrier G ==> r (f x) = x) /\
     s subgroup_of G /\
     haar_measure (subgroup_generated G s) (subtopology top s) m
     ==> haar_measure (subgroup_generated G' (IMAGE f s))
           (subtopology top' (IMAGE f s))
           (pushforward_measure f (IMAGE f s) m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (f:A->B) s subgroup_of G'` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `G:A group` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `topspace top INTER s = (s:A->bool)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `haar_measure (subgroup_generated G s) (subtopology top s)
        (m:A measure_space)` THEN
    REWRITE_TAC[haar_measure; topological_group; TOPSPACE_SUBTOPOLOGY] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subgroup_generated G (s:A->bool)`;
                 `subgroup_generated G' (IMAGE (f:A->B) s)`;
                 `subtopology top (s:A->bool)`;
                 `subtopology top' (IMAGE (f:A->B) s)`;
                 `f:A->B`; `m:A measure_space`]
    HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[GROUP_ISOMORPHISM] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_INTO_SUBGROUP THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
                   CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBSET_REFL];
      ASM_MESON_TAC[SUBSET]];
    ALL_TAC] THEN
  REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN EXISTS_TAC `r:B->A` THEN
  REWRITE_TAC[homeomorphic_maps; CONTINUOUS_MAP_IN_SUBTOPOLOGY;
              TOPSPACE_SUBTOPOLOGY] THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_FROM_SUBTOPOLOGY] THEN
  ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Regular semisimple elements of GL2 go to regular semisimple elements      *)
(* under the matrix map of a ring homomorphism. (The same statement is       *)
(* CR_ADELIC_GL2_REGULAR_SEMISIMPLE_RING_MATRIX_MAP of                       *)
(* FLT/cbd_real_adelic.ml, which is not in the closure of this file.)        *)
(* ------------------------------------------------------------------------- *)

let S2C_REGULAR_SEMISIMPLE_MAP = prove
 (`!(r:A ring) (r':B ring) (f:A->B) (x:A^2^2).
     ring_homomorphism (r,r') f /\ ring_matrix r x /\
     gl2_regular_semisimple r x
     ==> gl2_regular_semisimple r' (ring_matrix_map f x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[gl2_regular_semisimple] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub r'
      (ring_pow r' (ring_matrix_trace r' (ring_matrix_map (f:A->B)
                                            (x:A^2^2))) 2)
      (ring_mul r' (ring_of_num r' 4)
                   (ring_matrix_det r' (ring_matrix_map f x))) =
    f(ring_sub r (ring_pow r (ring_matrix_trace r x) 2)
                 (ring_mul r (ring_of_num r 4) (ring_matrix_det r x)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_TRACE_MAP; RING_MATRIX_DET_MAP] THEN
    CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(fun th ->
      SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
               MATCH_MP RING_HOMOMORPHISM_POW th;
               MATCH_MP RING_HOMOMORPHISM_MUL th;
               MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th;
               RING_SUB; RING_POW; RING_MUL; RING_OF_NUM; RING_MATRIX_DET;
               ring_matrix_trace; RING_SUM]);
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN ASM_MESON_TAC[]]);;

(* ========================================================================= *)
(* Part 2. Twisted section functions for a group G1 with coordinates th on   *)
(* the power G^(n+2) that turn sm into the cyclic shift (abstract; no        *)
(* number fields).                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The tuples x in G^(n+2) whose twisted conjugate (x_j^-1 delta_j x_(j+1))  *)
(* lies in a compact set sp and whose coordinate 0 lies in a compact set k0  *)
(* all lie in one compact box: x_(i+1) = delta_i^-1 x_i y_i with y_i in the  *)
(* i-th projection of sp, by induction on the coordinate.                    *)
(* ------------------------------------------------------------------------- *)

let S2C_CHAIN_COMPACT = prove
 (`!(G:A group) (top:A topology) n (delta:num->A) (sp:(num->A)->bool)
    (k0:A->bool).
     topological_group G top /\
     (!j. j <= SUC n ==> delta j IN group_carrier G) /\
     compact_in (product_topology (0..SUC n) (\j. top)) sp /\
     compact_in top k0
     ==> ?bx. compact_in (product_topology (0..SUC n) (\j. top)) bx /\
              !x. x IN cartesian_product (0..SUC n) (\j. group_carrier G) /\
                  RESTRICTION (0..SUC n)
                    (\j. group_mul G
                           (group_mul G (group_inv G (x j)) (delta j))
                           (x ((j + 1) MOD (n + 2)))) IN sp /\
                  x 0 IN k0
                  ==> x IN bx`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
  SUBGOAL_THEN
   `!i. i <= SUC n
        ==> ?ki. compact_in top ki /\
                 !x. x IN cartesian_product (0..SUC n)
                            (\j. group_carrier (G:A group)) /\
                     RESTRICTION (0..SUC n)
                       (\j. group_mul G
                              (group_mul G (group_inv G (x j)) (delta j))
                              (x ((j + 1) MOD (n + 2)))) IN sp /\
                     x 0 IN k0
                     ==> x i IN ki`
  MP_TAC THENL
   [INDUCT_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `k0:A->bool` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `ki:A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `i <= SUC n /\ (i + 1) MOD (n + 2) = SUC i`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[GSYM ADD1] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    EXISTS_TAC
     `IMAGE (\z. group_mul G (group_inv G ((delta:num->A) i))
                   (group_mul G (FST z) (SND z)))
            ((ki:A->bool) CROSS IMAGE (\s:num->A. s i) sp)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `prod_topology (top:A topology) top` THEN CONJ_TAC THENL
       [REWRITE_TAC[COMPACT_IN_CROSS] THEN DISJ2_TAC THEN DISJ2_TAC THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
        EXISTS_TAC `product_topology (0..SUC n) (\j:num. (top:A topology))`
        THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`\j:num. (top:A topology)`; `0..SUC n`; `i:num`]
          CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
        ASM_REWRITE_TAC[IN_NUMSEG; LE_0];
        MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN DISJ2_TAC THEN
        MATCH_MP_TAC GROUP_INV THEN FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    X_GEN_TAC `x:num->A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (fun th -> ASSUME_TAC th THEN MP_TAC th)
      STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[cartesian_product; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN
     `(x:num->A) i IN group_carrier G /\ x (SUC i) IN group_carrier G /\
      (delta:num->A) i IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; FST; SND] THEN
    MAP_EVERY EXISTS_TAC
     [`(x:num->A) i`;
      `group_mul G (group_mul G (group_inv G ((x:num->A) i)) (delta i))
         (x (SUC i))`] THEN
    REPEAT CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(GROUP_RULE
       `group_mul (G:A group) (group_inv G e)
          (group_mul G a (group_mul G (group_mul G (group_inv G a) e) b)) =
        b`) THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      EXISTS_TAC
       `RESTRICTION (0..SUC n)
          (\j. group_mul G
                 (group_mul G (group_inv G ((x:num->A) j)) (delta j))
                 (x ((j + 1) MOD (n + 2))))` THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_NUMSEG; LE_0]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `kq:num->A->bool`) THEN
  EXISTS_TAC `cartesian_product (0..SUC n) (kq:num->A->bool)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[COMPACT_IN_CARTESIAN_PRODUCT] THEN DISJ2_TAC THEN
    REWRITE_TAC[IN_NUMSEG; LE_0] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:num->A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `EXTENSIONAL (0..SUC n) (x:num->A)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `(x:num->A) IN
      cartesian_product (0..SUC n) (\j. group_carrier (G:A group))` THEN
    SIMP_TAC[cartesian_product; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[cartesian_product; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The twisted centralizer in coordinates: t d sm(t)^-1 = d iff              *)
(* t_j^-1 d_j t_(j+1) = d_j for all j (indices modulo n + 2). (The local     *)
(* lemma of LST_TORUS_HAAR_GEN in FLT/cbd_split_tensor.ml says this          *)
(* for the image set; here pointwise, by LST_TH_TWIST.)                      *)
(* ------------------------------------------------------------------------- *)

let S2C_TC_COORD = prove
 (`!(G1:B group) (G:A group) n (th:B->num->A) (sm:B->B) (d:B) (x:B).
     group_isomorphism (G1,product_group (0..SUC n) (\j. G)) th /\
     (!x. x IN group_carrier G1
          ==> sm x IN group_carrier G1 /\
              !j. j <= SUC n ==> th (sm x) j = th x ((j + 1) MOD (n + 2))) /\
     d IN group_carrier G1 /\ x IN group_carrier G1
     ==> (group_mul G1 (group_mul G1 x d) (group_inv G1 (sm x)) = d <=>
          !j. j <= SUC n
              ==> group_mul G
                    (group_mul G (group_inv G (th x j)) (th d j))
                    (th x ((j + 1) MOD (n + 2))) = th d j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G1:B group`; `G:A group`; `n:num`; `th:B->num->A`]
    LST_TH_COORD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(sm:B->B) x IN group_carrier G1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `group_mul G1 (group_inv G1 x) (group_mul G1 d ((sm:B->B) x)) = d` THEN
  CONJ_TAC THENL
   [EQ_TAC THENL
     [DISCH_THEN(fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV) [SYM th]) THEN
      MATCH_MP_TAC(GROUP_RULE
       `group_mul (G:B group) (group_inv G a)
          (group_mul G (group_mul G (group_mul G a b) (group_inv G c)) c) =
        b`) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(fun th ->
        GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [SYM th]) THEN
      MATCH_MP_TAC(GROUP_RULE
       `group_mul (G:B group)
          (group_mul G a (group_mul G (group_inv G a) (group_mul G b c)))
          (group_inv G c) =
        b`) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `(th:B->num->A)
      (group_mul G1 (group_inv G1 x) (group_mul G1 d ((sm:B->B) x))) =
    th d` THEN
  CONJ_TAC THENL
   [EQ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G1:B group`; `G:A group`; `n:num`; `th:B->num->A`; `sm:B->B`; `d:B`;
    `x:B`] LST_TH_TWIST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RESTRICTION_UNIQUE; IN_NUMSEG; LE_0] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The diagonal map jm in coordinates, and membership in the centralizer of  *)
(* one element. (The second is IN_GROUP_CENTRALIZER_SING of                  *)
(* FLT/cbd_orb_normclass.ml, not in the closure of this file.)               *)
(* ------------------------------------------------------------------------- *)

let S2C_JM_COORD = prove
 (`!(G1:B group) (G:A group) n (th:B->num->A) (jm:A->B).
     group_isomorphism (G1,product_group (0..SUC n) (\j. G)) th /\
     (!s j. s IN group_carrier G /\ j <= SUC n
            ==> jm s IN group_carrier G1 /\ th (jm s) j = s)
     ==> !s. s IN group_carrier G
             ==> jm s IN group_carrier G1 /\
                 th (jm s) = RESTRICTION (0..SUC n) (\j. s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G1:B group`; `G:A group`; `n:num`; `th:B->num->A`]
    LST_TH_COORD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(jm:A->B) s IN group_carrier G1` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`s:A`; `0`]) THEN
    ASM_SIMP_TAC[LE_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  REWRITE_TAC[RESTRICTION_UNIQUE; IN_NUMSEG; LE_0] THEN
  ASM_SIMP_TAC[]);;

let S2C_IN_CENTRALIZER_SING = prove
 (`!(G:A group) (c:A) (s:A).
     c IN group_carrier G
     ==> (s IN group_centralizer G {c} <=>
          s IN group_carrier G /\ group_mul G s c = group_mul G c s)`,
  REWRITE_TAC[group_centralizer; IN_ELIM_THM; IN_SING] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The coordinate rules of th (LST_TH_COORD) as labelled assumptions:        *)
(* "thext" (the values are extensional tuples in G), "thinv", "thmul" (th of *)
(* inverses and products), "thinj", "thsur" (injective, onto).               *)
(* ------------------------------------------------------------------------- *)

let S2C_TH_COORD_TAC : tactic =
  FIRST_ASSUM(fun th ->
    let cs = CONJUNCTS(MATCH_MP LST_TH_COORD th) in
    LABEL_TAC "thext" (el 0 cs) THEN LABEL_TAC "thinv" (el 1 cs) THEN
    LABEL_TAC "thmul" (el 2 cs) THEN LABEL_TAC "thinj" (el 3 cs) THEN
    LABEL_TAC "thsur" (el 4 cs));;

(* ------------------------------------------------------------------------- *)
(* For d with coordinates (c,1,..,1) the twisted centralizer is the image of *)
(* the centralizer of c under the diagonal map jm: t_j = t_(j+1) for j >= 1  *)
(* and t_(n+1) = t_0, so all coordinates are equal, and t_0^-1 c t_0 = c.    *)
(* ------------------------------------------------------------------------- *)

let S2C_NORM_ONE_CENTRALIZER = prove
 (`!(G1:B group) (G:A group) n (th:B->num->A) (sm:B->B) (jm:A->B)
    (d:B) (c:A).
     group_isomorphism (G1,product_group (0..SUC n) (\j. G)) th /\
     (!x. x IN group_carrier G1
          ==> sm x IN group_carrier G1 /\
              !j. j <= SUC n ==> th (sm x) j = th x ((j + 1) MOD (n + 2))) /\
     (!s j. s IN group_carrier G /\ j <= SUC n
            ==> jm s IN group_carrier G1 /\ th (jm s) j = s) /\
     d IN group_carrier G1 /\ c IN group_carrier G /\
     th d = RESTRICTION (0..SUC n) (\j. if j = 0 then c else group_id G)
     ==> {t | t IN group_carrier G1 /\
              group_mul G1 (group_mul G1 t d) (group_inv G1 (sm t)) = d} =
         IMAGE jm (group_centralizer G {c})`,
  REPEAT STRIP_TAC THEN S2C_TH_COORD_TAC THEN
  MP_TAC(ISPECL [`G1:B group`; `G:A group`; `n:num`; `th:B->num->A`;
                 `jm:A->B`] S2C_JM_COORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "jmc") THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier G1
        ==> (group_mul G1 (group_mul G1 t d) (group_inv G1 ((sm:B->B) t)) =
             d <=>
             !j. j <= SUC n
                 ==> group_mul G
                       (group_mul G (group_inv G ((th:B->num->A) t j))
                          (if j = 0 then c else group_id G))
                       (th t ((j + 1) MOD (n + 2))) =
                     (if j = 0 then c else group_id G))`
  (LABEL_TAC "cc") THENL
   [X_GEN_TAC `t:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`G1:B group`; `G:A group`; `n:num`; `th:B->num->A`; `sm:B->B`;
      `d:B`; `t:B`] S2C_TC_COORD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[RESTRICTION; IN_NUMSEG; LE_0];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN X_GEN_TAC `t:B` THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    USE_THEN "cc" (MP_TAC o SPEC `t:B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "rel") THEN
    SUBGOAL_THEN `!j. j <= SUC n ==> (th:B->num->A) t j IN group_carrier G`
    (LABEL_TAC "mem") THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!j. j <= n ==> (th:B->num->A) t (SUC j) = th t 1`
    (LABEL_TAC "up") THENL
     [INDUCT_TAC THENL
       [REWRITE_TAC[ARITH_RULE `SUC 0 = 1`]; ALL_TAC] THEN
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      SUBGOAL_THEN
       `(th:B->num->A) t (SUC j) IN group_carrier G /\
        th t (SUC(SUC j)) IN group_carrier G`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN USE_THEN "mem" MATCH_MP_TAC THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      USE_THEN "rel" (MP_TAC o SPEC `SUC j`) THEN
      SUBGOAL_THEN
       `SUC j <= SUC n /\ (SUC j + 1) MOD (n + 2) = SUC(SUC j)`
      (fun th -> REWRITE_TAC[th; NOT_SUC]) THENL
       [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[GSYM ADD1] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      GROUP_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(th:B->num->A) t 1 = th t 0` ASSUME_TAC THENL
     [USE_THEN "up" (MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[LE_REFL] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN
       `(th:B->num->A) t (SUC n) IN group_carrier G /\
        th t 0 IN group_carrier G`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN USE_THEN "mem" MATCH_MP_TAC THEN ARITH_TAC;
        ALL_TAC] THEN
      USE_THEN "rel" (MP_TAC o SPEC `SUC n`) THEN
      SUBGOAL_THEN `(SUC n + 1) MOD (n + 2) = 0` SUBST1_TAC THENL
       [SUBGOAL_THEN `SUC n + 1 = n + 2` SUBST1_TAC THENL
         [ARITH_TAC; REWRITE_TAC[MOD_REFL]];
        ALL_TAC] THEN
      REWRITE_TAC[LE_REFL; NOT_SUC] THEN GROUP_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `!j. j <= SUC n ==> (th:B->num->A) t j = th t 0`
    (LABEL_TAC "all") THENL
     [INDUCT_TAC THEN REWRITE_TAC[LE_SUC] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(th:B->num->A) t 0 IN group_carrier G` ASSUME_TAC THENL
     [USE_THEN "mem" MATCH_MP_TAC THEN REWRITE_TAC[LE_0]; ALL_TAC] THEN
    EXISTS_TAC `(th:B->num->A) t 0` THEN CONJ_TAC THENL
     [USE_THEN "thinj" MATCH_MP_TAC THEN
      USE_THEN "jmc" (MP_TAC o SPEC `(th:B->num->A) t 0`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN
      REWRITE_TAC[RESTRICTION_UNIQUE; IN_NUMSEG; LE_0] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
        USE_THEN "all" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ASM_SIMP_TAC[S2C_IN_CENTRALIZER_SING] THEN
      USE_THEN "rel" (MP_TAC o SPEC `0`) THEN
      SUBGOAL_THEN `(0 + 1) MOD (n + 2) = 1` SUBST1_TAC THENL
       [REWRITE_TAC[ADD_CLAUSES] THEN MATCH_MP_TAC MOD_LT THEN ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[LE_0] THEN ASM_REWRITE_TAC[] THEN GROUP_TAC];
    DISCH_THEN(X_CHOOSE_THEN `s:A` (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)) THEN
    ASM_SIMP_TAC[S2C_IN_CENTRALIZER_SING] THEN STRIP_TAC THEN
    USE_THEN "jmc" (MP_TAC o SPEC `s:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "cc" (MP_TAC o SPEC `(jm:A->B) s`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REWRITE_TAC[RESTRICTION; IN_NUMSEG; LE_0; LST_MOD_LE] THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL
     [UNDISCH_TAC `group_mul G (s:A) c = group_mul G c s` THEN GROUP_TAC;
      GROUP_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* For d with coordinates (c,1,..,1): the image under jm of a Haar measure   *)
(* nu1 on the centralizer of c is a Haar measure on the twisted centralizer  *)
(* of d, and it is twisted_coupled to nu1 with the identity as conjugator.   *)
(* jm is a homomorphism, continuous (it is the inverse of th after the       *)
(* diagonal map) with the continuous left inverse t |-> th t 0.              *)
(* ------------------------------------------------------------------------- *)

let S2C_ABSTRACT_NORM_ONE = prove
 (`!(G1:B group) (top1:B topology) (G:A group) (top:A topology) n
    (th:B->num->A) (sm:B->B) (jm:A->B) (d:B) (c:A) (nu1:A measure_space).
     topological_group G top /\ topological_group G1 top1 /\
     group_isomorphism (G1,product_group (0..SUC n) (\j. G)) th /\
     homeomorphic_map (top1,product_topology (0..SUC n) (\j. top)) th /\
     (!x. x IN group_carrier G1
          ==> sm x IN group_carrier G1 /\
              !j. j <= SUC n ==> th (sm x) j = th x ((j + 1) MOD (n + 2))) /\
     (!s j. s IN group_carrier G /\ j <= SUC n
            ==> jm s IN group_carrier G1 /\ th (jm s) j = s) /\
     d IN group_carrier G1 /\ c IN group_carrier G /\
     th d = RESTRICTION (0..SUC n) (\j. if j = 0 then c else group_id G) /\
     haar_measure (subgroup_generated G (group_centralizer G {c}))
       (subtopology top (group_centralizer G {c})) nu1
     ==> haar_measure
           (subgroup_generated G1
             {t | t IN group_carrier G1 /\
                  group_mul G1 (group_mul G1 t d) (group_inv G1 (sm t)) = d})
           (subtopology top1
             {t | t IN group_carrier G1 /\
                  group_mul G1 (group_mul G1 t d) (group_inv G1 (sm t)) = d})
           (pushforward_measure jm
             {t | t IN group_carrier G1 /\
                  group_mul G1 (group_mul G1 t d) (group_inv G1 (sm t)) = d}
             nu1) /\
         twisted_coupled G1 jm (group_id G1) nu1
           (pushforward_measure jm
             {t | t IN group_carrier G1 /\
                  group_mul G1 (group_mul G1 t d) (group_inv G1 (sm t)) = d}
             nu1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G1:B group`; `G:A group`; `n:num`; `th:B->num->A`; `sm:B->B`;
    `jm:A->B`; `d:B`; `c:A`] S2C_NORM_ONE_CENTRALIZER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  S2C_TH_COORD_TAC THEN
  MP_TAC(ISPECL [`G1:B group`; `G:A group`; `n:num`; `th:B->num->A`;
                 `jm:A->B`] S2C_JM_COORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "jmc") THEN
  SUBGOAL_THEN
   `topspace top = group_carrier (G:A group) /\
    topspace top1 = group_carrier (G1:B group)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `topological_group (G:A group) top`;
      UNDISCH_TAC `topological_group (G1:B group) top1`] THEN
    SIMP_TAC[topological_group];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_homomorphism (G,G1) (jm:A->B)` ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
    USE_THEN "thinj" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION; IN_NUMSEG; LE_0] THEN
    SIMP_TAC[RESTRICTION; IN_NUMSEG; LE_0];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `gi:(num->A)->B` o
    GEN_REWRITE_RULE I [HOMEOMORPHIC_MAP_MAPS]) THEN
  FIRST_X_ASSUM(fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [homeomorphic_maps] th) in
    LABEL_TAC "cth" (el 0 cs) THEN LABEL_TAC "cgi" (el 1 cs) THEN
    LABEL_TAC "gith" (el 2 cs) THEN LABEL_TAC "thgi" (el 3 cs)) THEN
  SUBGOAL_THEN `continuous_map (top,top1) (jm:A->B)` ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC `\s:A. (gi:(num->A)->B) (RESTRICTION (0..SUC n) (\j. s))` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `s:A` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      USE_THEN "jmc" (MP_TAC o SPEC `s:A`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
      USE_THEN "gith" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN
       `(\s:A. (gi:(num->A)->B) (RESTRICTION (0..SUC n) (\j. s))) =
        gi o (\s. RESTRICTION (0..SUC n) (\j. s))`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `product_topology (0..SUC n) (\j:num. (top:A topology))`
      THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                  RESTRICTION_IN_EXTENSIONAL] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; CONTINUOUS_MAP_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `continuous_map (top1,top) (\t:B. (th:B->num->A) t 0)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\t:B. (th:B->num->A) t 0) = (\x:num->A. x 0) o th`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `product_topology (0..SUC n) (\j:num. (top:A topology))` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`\j:num. (top:A topology)`; `0..SUC n`; `0`]
      CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
    REWRITE_TAC[IN_NUMSEG; LE_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s:A. s IN group_centralizer G {c} ==> (jm:A->B) s IN group_carrier G1`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:A` THEN DISCH_TAC THEN
    USE_THEN "jmc" (MP_TAC o SPEC `s:A`) THEN ANTS_TAC THENL
     [ASM_SMT_TAC[GROUP_CENTRALIZER_SUBSET_CARRIER; SUBSET];
      SIMP_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_SUBGROUP_RETRACT THEN
    MAP_EVERY EXISTS_TAC
     [`G:A group`; `top:A topology`; `\t:B. (th:B->num->A) t 0`] THEN
    ASM_REWRITE_TAC[SUBGROUP_GROUP_CENTRALIZER] THEN
    X_GEN_TAC `s:A` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`s:A`; `0`]) THEN ASM_SIMP_TAC[LE_0];
    ALL_TAC] THEN
  REWRITE_TAC[twisted_coupled] THEN
  MATCH_MP_TAC PUSHFORWARD_MEASURE_COMPOSE THEN
  SUBGOAL_THEN
   `measure_carrier (nu1:A measure_space) = group_centralizer G {c}`
  SUBST1_TAC THENL
   [MATCH_MP_TAC LST_HAAR_SUB_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`] THEN
    ASM_REWRITE_TAC[SUBGROUP_GROUP_CENTRALIZER];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[FUN_IN_IMAGE; GROUP_INV_ID; GROUP_MUL_LID; GROUP_MUL_RID;
               GROUP_ID; GROUP_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Two steps of the proof of S2C_TWISTED_SECTION_EXISTS below as tactics of  *)
(* their own (in the context of that proof: the variables of its statement,  *)
(* w1, the point gx, the labels "mul0", "jm0", "smmul", "dmem", "w1int", the *)
(* abbreviation k0). Step 1: on the twisted centralizer the integrand        *)
(* t |-> w (t gx) is t |-> w1 (th (y^-1 t y) 0 * h), h = th (y^-1 gx) 0.     *)
(* Step 2: by twisted_coupled its integral over nu2 is the integral over nu1 *)
(* of s |-> w1 (s h), which is 1 because h^-1 c h is the product of the      *)
(* coordinates of th (gx^-1 d sm(gx)) (LST_NORM_COORD and telescoping).      *)
(* ------------------------------------------------------------------------- *)

let S2C_SECTION_STEP1_TAC : tactic =
  W(fun (asl,w) ->
    MP_TAC(ISPECL
     [`nu2:B measure_space`; rand(lhand w);
      `(\a:B. (w1:A->real)
               (group_mul (G:A group) ((th:B->num->A) a 0)
                  (th (group_mul (G1:B group) (group_inv G1 y) gx) 0))) o
       (\t:B. group_mul G1 (group_inv G1 y) (group_mul G1 t y))`]
     MEASURE_REAL_INTEGRAL_EQ_ON)) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `t:B` THEN ASM_REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(sm:B->B) t IN group_carrier (G1:B group) /\
      group_mul G1 t (gx:B) IN group_carrier G1 /\
      group_mul G1 t (y:B) IN group_carrier G1`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `RESTRICTION (0..SUC n)
        (\j. group_mul (G:A group)
               (group_mul G
                  (group_inv G
                     ((th:B->num->A) (group_mul (G1:B group) t gx) j))
                  (th (d:B) j))
               (th (group_mul G1 t gx) ((j + 1) MOD (n + 2)))) IN
      IMAGE th (c1:B->bool)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`G1:B group`; `G:A group`; `n:num`; `th:B->num->A`; `sm:B->B`;
        `d:B`; `group_mul (G1:B group) t (gx:B)`] LST_TH_TWIST) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN
       `group_mul (G1:B group) (group_inv G1 (group_mul G1 t gx))
          (group_mul G1 d ((sm:B->B) (group_mul G1 t gx))) =
        group_mul G1 (group_inv G1 gx) (group_mul G1 d (sm gx))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[] THEN
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV)
         [SYM(ASSUME
           `group_mul (G1:B group) (group_mul G1 t d)
              (group_inv G1 ((sm:B->B) t)) = d`)] THEN
        MATCH_MP_TAC(GROUP_RULE
         `group_mul (G:B group) (group_inv G (group_mul G t gx))
            (group_mul G (group_mul G (group_mul G t d) (group_inv G a))
               (group_mul G a b)) =
          group_mul G (group_inv G gx) (group_mul G d b)`) THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(GROUP_RULE
     `group_mul (G:A group)
        (group_mul G (group_inv G b) (group_mul G a b))
        (group_mul G (group_inv G b) e) =
      group_mul G (group_inv G b) (group_mul G a e)`) THEN
    ASM_SIMP_TAC[LE_0];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)];;

let S2C_SECTION_STEP2_TAC : tactic =
  MP_TAC(ISPECL
   [`\t:B. group_mul (G1:B group) (group_inv G1 y) (group_mul G1 t y)`;
    `group_carrier (G1:B group)`; `nu2:B measure_space`;
    `\a:B. (w1:A->real)
            (group_mul (G:A group) ((th:B->num->A) a 0)
               (th (group_mul (G1:B group) (group_inv G1 y) gx) 0))`]
   MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `t:B` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2)] THEN
  FIRST_ASSUM(SUBST1_TAC o GEN_REWRITE_RULE I [twisted_coupled]) THEN
  MP_TAC(ISPECL
   [`jm:A->B`; `group_carrier (G1:B group)`; `nu1:A measure_space`;
    `\a:B. (w1:A->real)
            (group_mul (G:A group) ((th:B->num->A) a 0)
               (th (group_mul (G1:B group) (group_inv G1 y) gx) 0))`]
   MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `s:A` THEN DISCH_TAC THEN
    USE_THEN "jm0" (MP_TAC o SPEC `s:A`) THEN ASM_SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  MP_TAC(ISPECL
   [`nu1:A measure_space`;
    `(\a:B. (w1:A->real)
             (group_mul (G:A group) ((th:B->num->A) a 0)
                (th (group_mul (G1:B group) (group_inv G1 y) gx) 0))) o
     (jm:A->B)`;
    `\s:A. (w1:A->real)
            (group_mul (G:A group) s
               ((th:B->num->A)
                  (group_mul (G1:B group) (group_inv G1 y) gx) 0))`]
   MEASURE_REAL_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `s:A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    USE_THEN "jm0" (MP_TAC o SPEC `s:A`) THEN ASM_SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  USE_THEN "w1int" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "k0" THEN
  SUBGOAL_THEN
   `group_mul (G:A group)
      (group_inv G
         ((th:B->num->A) (group_mul (G1:B group) (group_inv G1 y) gx) 0))
      (group_mul G c (th (group_mul G1 (group_inv G1 y) gx) 0)) =
    (\x:num->A. ITLIST (group_mul G) (list_of_seq x (n + 2)) (group_id G))
    (th (group_mul G1 (group_inv G1 gx) (group_mul G1 d ((sm:B->B) gx))))`
  SUBST1_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC FUN_IN_IMAGE THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    ASM_REWRITE_TAC[]] THEN
  BETA_TAC THEN
  MP_TAC(ISPECL
   [`G1:B group`; `G:A group`; `n:num`; `th:B->num->A`; `sm:B->B`;
    `d:B`; `gx:B`] LST_TH_TWIST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `list_of_seq
     (RESTRICTION (0..SUC n)
        (\j. group_mul (G:A group)
               (group_mul G (group_inv G ((th:B->num->A) (gx:B) j))
                  (th (d:B) j))
               (th gx ((j + 1) MOD (n + 2))))) (n + 2) =
    list_of_seq
        (\j. group_mul (G:A group)
               (group_mul G (group_inv G ((th:B->num->A) (gx:B) j))
                  (th (d:B) j))
               (th gx ((j + 1) MOD (n + 2)))) (n + 2)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC LIST_OF_SEQ_EQ_ON THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[RESTRICTION; IN_NUMSEG; LE_0] THEN
    ASM_SIMP_TAC[ARITH_RULE `i < n + 2 ==> i <= SUC n`];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `(th:B->num->A) gx`; `(th:B->num->A) d`; `n:num`]
   GROUP_PRODUCT_LIST_OF_SEQ_TELESCOPE_CYCLIC) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`G1:B group`; `G:A group`; `n:num`; `th:B->num->A`; `sm:B->B`;
    `jm:A->B`; `d:B`; `c:A`; `y:B`] LST_NORM_COORD) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "jm0" (MP_TAC o SPEC `c:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV) [th])] THEN
  ASM_SIMP_TAC[GROUP_INV] THEN
  MATCH_MP_TAC(GROUP_RULE
   `group_mul (G:A group)
      (group_inv G (group_mul G (group_inv G b) a))
      (group_mul G (group_mul G (group_mul G (group_inv G b) p) b)
         (group_mul G (group_inv G b) a)) =
    group_mul G (group_mul G (group_inv G a) p) a`) THEN
  ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* THE TWISTED SECTION FUNCTION. Datum (th,sm,jm) as in LST_ABSTRACT_CLAUSE1 *)
(* of FLT/cbd_split_tensor.ml; d in G1, c in G, y in G1 with jm c =          *)
(* y^-1 N(d) y; nu1 a measure on a subset of G, nu2 a measure on the twisted *)
(* centralizer of d, twisted_coupled; for every compact set k0 of G a        *)
(* section function at c for the indicator of k0. Then for a compact set c1  *)
(* of G1 there is ONE function w that is a twisted section function at d of  *)
(* every psi vanishing on G1 off c1:                                         *)
(*   w g = w1 (th (y^-1 g) 0) if g in G1 and g^-1 d sm(g) in c1, else 0,     *)
(* w1 the section function for k0 = the products of the coordinates of the   *)
(* tuples of th c1.                                                          *)
(* ------------------------------------------------------------------------- *)

let S2C_TWISTED_SECTION_EXISTS = prove
 (`!(G1:B group) (top1:B topology) (G:A group) (top:A topology) n
    (th:B->num->A) (sm:B->B) (jm:A->B) (d:B) (c:A) (y:B)
    (nu1:A measure_space) (nu2:B measure_space) (c1:B->bool).
     topological_group G top /\ hausdorff_space top /\
     topological_group G1 top1 /\ hausdorff_space top1 /\
     group_isomorphism (G1,product_group (0..SUC n) (\j. G)) th /\
     homeomorphic_map (top1,product_topology (0..SUC n) (\j. top)) th /\
     (!x. x IN group_carrier G1
          ==> sm x IN group_carrier G1 /\
              !j. j <= SUC n ==> th (sm x) j = th x ((j + 1) MOD (n + 2))) /\
     (!s j. s IN group_carrier G /\ j <= SUC n
            ==> jm s IN group_carrier G1 /\ th (jm s) j = s) /\
     d IN group_carrier G1 /\ c IN group_carrier G /\
     y IN group_carrier G1 /\
     jm c = group_mul G1 (group_inv G1 y)
              (group_mul G1 (sigma_norm_pow G1 sm (n + 2) d) y) /\
     measure_carrier nu1 SUBSET group_carrier G /\
     measure_carrier nu2 =
     {t | t IN group_carrier G1 /\
          group_mul G1 (group_mul G1 t d) (group_inv G1 (sm t)) = d} /\
     twisted_coupled G1 jm y nu1 nu2 /\
     compact_in top1 c1 /\
     (!k0. compact_in top k0
           ==> ?w1. section_fn_on G top c nu1
                      (\x. if x IN k0 then vec 1 else (vec 0:real^1)) w1)
     ==> ?w. !psi:B->real^N.
               (!gx. gx IN group_carrier G1 /\ ~(gx IN c1) ==> psi gx = vec 0)
               ==> twisted_section_fn_on G1 top1 sm d nu2 psi w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN S2C_TH_COORD_TAC THEN
  SUBGOAL_THEN
   `topspace top = group_carrier (G:A group) /\
    topspace top1 = group_carrier (G1:B group)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `topological_group (G:A group) top`;
      UNDISCH_TAC `topological_group (G1:B group) top1`] THEN
    SIMP_TAC[topological_group];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G1:B group`; `G:A group`; `n:num`; `th:B->num->A`;
                 `sm:B->B`] LST_SM_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "smmul" o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
  SUBGOAL_THEN `!j. j <= SUC n ==> (th:B->num->A) d j IN group_carrier G`
  (LABEL_TAC "dmem") THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(th:B->num->A) y 0 IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LE_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(th:B->num->A) (group_inv G1 y) 0 = group_inv G (th y 0)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN REWRITE_TAC[RESTRICTION; IN_NUMSEG; LE_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN group_carrier G1 /\ b IN group_carrier G1
          ==> (th:B->num->A) (group_mul G1 a b) 0 =
              group_mul G (th a 0) (th b 0)`
  (LABEL_TAC "mul0") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[RESTRICTION; IN_NUMSEG; LE_0];
    ALL_TAC] THEN
  REMOVE_THEN "thmul" (K ALL_TAC) THEN REMOVE_THEN "thinv" (K ALL_TAC) THEN
  REMOVE_THEN "thinj" (K ALL_TAC) THEN REMOVE_THEN "thsur" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier G
        ==> (jm:A->B) s IN group_carrier G1 /\ (th:B->num->A) (jm s) 0 = s`
  (LABEL_TAC "jm0") THENL
   [X_GEN_TAC `s:A` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`s:A`; `0`]) THEN ASM_SIMP_TAC[LE_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `compact_in (product_topology (0..SUC n) (\j:num. (top:A topology)))
               (IMAGE (th:B->num->A) c1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top1:B topology` THEN
    ASM_SIMP_TAC[HOMEOMORPHIC_IMP_CONTINUOUS_MAP];
    ALL_TAC] THEN
  ABBREV_TAC
   `k0 = IMAGE (\x:num->A. ITLIST (group_mul G) (list_of_seq x (n + 2))
                             (group_id G))
               (IMAGE (th:B->num->A) c1)` THEN
  SUBGOAL_THEN `compact_in top (k0:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "k0" THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `product_topology (0..SUC n) (\j:num. (top:A topology))` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`;
      `product_topology (0..SUC n) (\j:num. (top:A topology))`;
      `\x:num->A. x`; `n + 2`; `\x:num->A. group_id (G:A group)`]
      SPM_ITLIST_GROUP_MUL_CONTINUOUS) THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; GROUP_ID] THEN
    DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_PRODUCT_PROJECTION THEN
    REWRITE_TAC[IN_NUMSEG] THEN UNDISCH_TAC `i < n + 2` THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k0:A->bool`) THEN
  ASM_REWRITE_TAC[section_fn_on; LST_IND_VEC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w1:A->real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "w1int"))))) THEN
  MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `n:num`; `(th:B->num->A) d`;
    `IMAGE (th:B->num->A) c1`;
    `IMAGE (\b:A. group_mul G ((th:B->num->A) y 0) b)
           (top closure_of {h:A | ~(w1 h = &0)})`] S2C_CHAIN_COMPACT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID];
    DISCH_THEN(X_CHOOSE_THEN `bx:(num->A)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "box")))] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `gi:(num->A)->B` o
    GEN_REWRITE_RULE I [HOMEOMORPHIC_MAP_MAPS]) THEN
  FIRST_X_ASSUM(fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [homeomorphic_maps] th) in
    LABEL_TAC "cth" (el 0 cs) THEN LABEL_TAC "cgi" (el 1 cs) THEN
    LABEL_TAC "gith" (el 2 cs) THEN LABEL_TAC "thgi" (el 3 cs)) THEN
  EXISTS_TAC
   `\gx:B. if gx IN {gx | gx IN group_carrier G1 /\
                       RESTRICTION (0..SUC n)
                         (\j. group_mul G
                                (group_mul G
                                   (group_inv G ((th:B->num->A) gx j))
                                   (th d j))
                                (th gx ((j + 1) MOD (n + 2)))) IN
                       IMAGE th c1}
          then (w1:A->real) (th (group_mul G1 (group_inv G1 y) gx) 0)
          else &0` THEN
  X_GEN_TAC `psi:B->real^N` THEN DISCH_THEN(LABEL_TAC "supp") THEN
  REWRITE_TAC[twisted_section_fn_on] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_LE_REFL];
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_CASES THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\gx:B. (w1:A->real) (th (group_mul G1 (group_inv G1 y) gx) 0)) =
        w1 o (\gx. (th:B->num->A) (group_mul G1 (group_inv G1 y) gx) 0)`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
      EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
      SUBGOAL_THEN
       `(\gx:B. (th:B->num->A) (group_mul G1 (group_inv G1 y) gx) 0) =
        (\x:num->A. x 0) o th o (\gx. group_mul G1 (group_inv G1 y) gx)`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `product_topology (0..SUC n) (\j:num. (top:A topology))`
      THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `top1:B topology` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
        ASM_SIMP_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID; GROUP_INV];
        MP_TAC(ISPECL [`\j:num. (top:A topology)`; `0..SUC n`; `0`]
          CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
        REWRITE_TAC[IN_NUMSEG; LE_0]];
      REWRITE_TAC[BOREL_MEASURABLE_MAP_CONST; TOPSPACE_EUCLIDEANREAL;
                  IN_UNIV];
      MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
      SUBST1_TAC(SYM(ASSUME `topspace top1 = group_carrier (G1:B group)`))
      THEN
      MP_TAC(ISPECL
       [`\gx:B. RESTRICTION (0..SUC n)
                 (\j. group_mul G
                        (group_mul G (group_inv G ((th:B->num->A) gx j))
                           (th d j))
                        (th gx ((j + 1) MOD (n + 2))))`;
        `top1:B topology`;
        `product_topology (0..SUC n) (\j:num. (top:A topology))`;
        `IMAGE (th:B->num->A) c1`] CLOSED_IN_CONTINUOUS_MAP_PREIMAGE) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [SUBGOAL_THEN
         `(\gx:B. RESTRICTION (0..SUC n)
                   (\j. group_mul G
                          (group_mul G (group_inv G ((th:B->num->A) gx j))
                             (th d j))
                          (th gx ((j + 1) MOD (n + 2))))) =
          (\x:num->A. RESTRICTION (0..SUC n)
                   (\j. group_mul G
                          (group_mul G (group_inv G (x j))
                             ((th:B->num->A) d j))
                          (x ((j + 1) MOD (n + 2))))) o th`
        SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `product_topology (0..SUC n) (\j:num. (top:A topology))`
        THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LST_R_CONT THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN
        ASM_REWRITE_TAC[HAUSDORFF_SPACE_PRODUCT_TOPOLOGY]]];
    (* (3) the support lies in the compact set IMAGE gi bx *)
    SUBGOAL_THEN `compact_in top1 (IMAGE (gi:(num->A)->B) bx)` ASSUME_TAC
    THENL
     [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `product_topology (0..SUC n) (\j:num. (top:A topology))`
      THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC CLOSED_COMPACT_IN THEN
    EXISTS_TAC `IMAGE (gi:(num->A)->B) bx` THEN
    ASM_REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN
    MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN
    ASM_SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `gx:B` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN `gx = (gi:(num->A)->B) ((th:B->num->A) gx)` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "gith" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN USE_THEN "box" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[cartesian_product; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `(th:B->num->A) (group_mul G1 (group_inv G1 y) gx) 0` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(GROUP_RULE
       `group_mul (G:A group) b (group_mul G (group_inv G b) a) = a`) THEN
      ASM_SIMP_TAC[LE_0];
      REWRITE_TAC[IN_CLOSURE_OF; IN_ELIM_THM] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; LE_0];
        X_GEN_TAC `t:A->bool` THEN STRIP_TAC THEN
        EXISTS_TAC `(th:B->num->A) (group_mul G1 (group_inv G1 y) gx) 0` THEN
        ASM_REWRITE_TAC[]]];
    (* (4) the integrals over the twisted centralizer *)
    X_GEN_TAC `gx:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(sm:B->B) gx IN group_carrier G1` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G1 (group_inv G1 gx) (group_mul G1 d ((sm:B->B) gx)) IN c1`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      UNDISCH_TAC
       `~((psi:B->real^N)
            (group_mul G1 (group_inv G1 gx) (group_mul G1 d ((sm:B->B) gx))) =
          vec 0)` THEN
      REWRITE_TAC[] THEN USE_THEN "supp" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(th:B->num->A) (group_mul G1 (group_inv G1 y) gx) 0 IN group_carrier G /\
      (th:B->num->A) gx 0 IN group_carrier G /\
      ITLIST (group_mul G) (list_of_seq ((th:B->num->A) d) (n + 2))
             (group_id G) IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; LE_0];
        ASM_SIMP_TAC[LE_0];
        MATCH_MP_TAC GROUP_PRODUCT_LIST_OF_SEQ_IN_CARRIER THEN
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        USE_THEN "dmem" MATCH_MP_TAC THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `RESTRICTION (0..SUC n)
        (\j. group_mul G
               (group_mul G (group_inv G ((th:B->num->A) gx j)) (th d j))
               (th gx ((j + 1) MOD (n + 2)))) IN
      IMAGE th c1`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`G1:B group`; `G:A group`; `n:num`; `th:B->num->A`; `sm:B->B`;
        `d:B`; `gx:B`] LST_TH_TWIST) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    S2C_SECTION_STEP1_TAC THEN S2C_SECTION_STEP2_TAC] THEN
  ALL_TAC);;

(* ------------------------------------------------------------------------- *)
(* EXISTENCE IN THE ABSTRACT. Datum as before, x vanishing on G1 off a       *)
(* compact set, c in G with a Haar measure nu1 on its centralizer and        *)
(* section functions for compact sets. Then there are d in G1 with twisted   *)
(* norm jm c (coordinates (c,1,..,1): LST_NORM_SURJ), a Haar measure nu2 on  *)
(* the twisted centralizer of d coupled to nu1 with the identity as          *)
(* conjugator (S2C_ABSTRACT_NORM_ONE) and a twisted section function of x    *)
(* (S2C_TWISTED_SECTION_EXISTS).                                             *)
(* ------------------------------------------------------------------------- *)

let S2C_ABSTRACT_EXISTS = prove
 (`!(G1:B group) (top1:B topology) (m1:B measure_space)
    (G:A group) (top:A topology) (m0:A measure_space) n
    (th:B->num->A) (sm:B->B) (jm:A->B) (x:B->complex) (c:A)
    (nu1:A measure_space).
     haar_measure G top m0 /\ haar_measure G1 top1 m1 /\
     group_isomorphism (G1,product_group (0..SUC n) (\j. G)) th /\
     homeomorphic_map (top1,product_topology (0..SUC n) (\j. top)) th /\
     (!x. x IN group_carrier G1
          ==> sm x IN group_carrier G1 /\
              !j. j <= SUC n ==> th (sm x) j = th x ((j + 1) MOD (n + 2))) /\
     (!s j. s IN group_carrier G /\ j <= SUC n
            ==> jm s IN group_carrier G1 /\ th (jm s) j = s) /\
     (?c1. compact_in top1 c1 /\
           !gx. gx IN group_carrier G1 /\ ~(gx IN c1) ==> x gx = Cx(&0)) /\
     c IN group_carrier G /\
     haar_measure (subgroup_generated G (group_centralizer G {c}))
       (subtopology top (group_centralizer G {c})) nu1 /\
     (!k0. compact_in top k0
           ==> ?w1. section_fn_on G top c nu1
                      (\x. if x IN k0 then vec 1 else (vec 0:real^1)) w1)
     ==> ?d nu2 w.
           d IN group_carrier G1 /\
           sigma_norm_pow G1 sm (n + 2) d = jm c /\
           haar_measure
             (subgroup_generated G1
               {t | t IN group_carrier G1 /\
                    group_mul G1 (group_mul G1 t d) (group_inv G1 (sm t)) =
                    d})
             (subtopology top1
               {t | t IN group_carrier G1 /\
                    group_mul G1 (group_mul G1 t d) (group_inv G1 (sm t)) =
                    d})
             nu2 /\
           twisted_coupled G1 jm (group_id G1) nu1 nu2 /\
           twisted_section_fn_on G1 top1 sm d nu2 x w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `topological_group (G:A group) top /\ hausdorff_space top /\
    topological_group (G1:B group) top1 /\ hausdorff_space top1`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure (G1:B group) top1 m1` THEN
    UNDISCH_TAC `haar_measure (G:A group) top m0` THEN
    SIMP_TAC[haar_measure];
    ALL_TAC] THEN
  SUBGOAL_THEN `(jm:A->B) c IN group_carrier G1` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`c:A`; `0`]) THEN ASM_SIMP_TAC[LE_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. j <= SUC n ==> (th:B->num->A) ((jm:A->B) c) j = c`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G1:B group`; `G:A group`; `n:num`; `th:B->num->A`; `sm:B->B`;
    `jm:A->B`; `c:A`] LST_NORM_SURJ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`G1:B group`; `top1:B topology`; `G:A group`; `top:A topology`; `n:num`;
    `th:B->num->A`; `sm:B->B`; `jm:A->B`; `d:B`; `c:A`;
    `nu1:A measure_space`] S2C_ABSTRACT_NORM_ONE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `nu2 = pushforward_measure (jm:A->B)
            {t | t IN group_carrier (G1:B group) /\
                 group_mul G1 (group_mul G1 t d)
                   (group_inv G1 ((sm:B->B) t)) = d}
            (nu1:A measure_space)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`G1:B group`; `G:A group`; `n:num`; `th:B->num->A`;
                 `sm:B->B`] LST_SM_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G1:B group`; `sm:B->B`; `d:B`] LST_TC_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`G1:B group`; `top1:B topology`; `G:A group`; `top:A topology`; `n:num`;
    `th:B->num->A`; `sm:B->B`; `jm:A->B`; `d:B`; `c:A`;
    `group_id (G1:B group)`; `nu1:A measure_space`; `nu2:B measure_space`;
    `c1:B->bool`]
   (INST_TYPE [`:2`,`:N`] S2C_TWISTED_SECTION_EXISTS)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GROUP_ID] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_RID; GROUP_MUL_LID; GROUP_ID];
      SUBGOAL_THEN
       `measure_carrier (nu1:A measure_space) = group_centralizer G {c}`
      SUBST1_TAC THENL
       [MATCH_MP_TAC LST_HAAR_SUB_CARRIER THEN
        MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`] THEN
        ASM_REWRITE_TAC[SUBGROUP_GROUP_CENTRALIZER];
        REWRITE_TAC[GROUP_CENTRALIZER_SUBSET_CARRIER]];
      MATCH_MP_TAC LST_HAAR_SUB_CARRIER THEN
      MAP_EVERY EXISTS_TAC [`G1:B group`; `top1:B topology`] THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[COMPLEX_VEC_0] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:B->real` (MP_TAC o SPEC `x:B->complex`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  MAP_EVERY EXISTS_TAC [`d:B`; `nu2:B measure_space`; `w:B->real`] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Part 3. The split prime.                                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Abbreviations for this part (they go at the end of the file): the types   *)
(* of the matrices over the completion K_v and over the fibre ring, and the  *)
(* terms of the two groups, their topologies and Haar measures and of the    *)
(* maps sm and jm; s2c_inst puts them into a term written with the           *)
(* variables gk, tk, m0, gl, tl, m1, sm, jm.                                 *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("s2c_ka",`:((num->A->bool)#(num->A->bool)->bool)^2^2`);;
new_type_abbrev("s2c_lb",
  `:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`);;

let s2c_gk =
 `general_linear_group
    (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v))
  :(s2c_ka)group`;;

let s2c_tk =
 `general_linear_topology
    (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v))
    (adic_completion_field_topology (ring_of_integers k) v)
  :(s2c_ka)topology`;;

let s2c_m0 = `local_haar (k:A ring) v`;;

let s2c_gl =
 `general_linear_group (completion_fibre (k:A ring,l:B ring) h v)
  :(s2c_lb)group`;;

let s2c_tl =
 `general_linear_topology (completion_fibre (k:A ring,l:B ring) h v)
    (product_topology (prime_fibre (k,l) h v)
      (\P. adic_completion_field_topology (ring_of_integers l) P))
  :(s2c_lb)topology`;;

let s2c_m1 = `semilocal_haar (k:A ring,l:B ring) h v`;;

let s2c_sm =
 `ring_matrix_map (sigma_tensor (k:A ring,l:B ring) h v sg)
  :s2c_lb->s2c_lb`;;

let s2c_jm =
 `ring_matrix_map (completion_fibre_hom (k:A ring,l:B ring) h v)
  :s2c_ka->s2c_lb`;;

let s2c_inst =
  vsubst [s2c_gk,`gk:(s2c_ka)group`; s2c_tk,`tk:(s2c_ka)topology`;
          s2c_m0,`m0:(s2c_ka)measure_space`; s2c_gl,`gl:(s2c_lb)group`;
          s2c_tl,`tl:(s2c_lb)topology`; s2c_m1,`m1:(s2c_lb)measure_space`;
          s2c_sm,`sm:s2c_lb->s2c_lb`; s2c_jm,`jm:s2c_ka->s2c_lb`];;

(* ------------------------------------------------------------------------- *)
(* The datum of a split prime from its four hypotheses alone: the degree is  *)
(* n + 2 and there are coordinates th of GL2 of the fibre ring on the power  *)
(* GL2(K_v)^(n+2) as in LST_SPLIT_DATUM of FLT/cbd_split_tensor.ml (the      *)
(* isomorphisms of LS_SPLIT_ISO and an orbit list of the fibre,              *)
(* S2B_FIBRE_ORBIT_LIST of FLT/cbd_split_corollaries.ml, are chosen).        *)
(* ------------------------------------------------------------------------- *)

let S2C_SPLIT_SETUP = prove
 (list_mk_forall
   ([`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`],
    s2c_inst
     `cbd_cyclic_extension (k:A ring,l:B ring) h sg /\
      prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
      ~(?w. prime_fibre (k,l) h v = {w})
      ==> ?n (th:s2c_lb->num->s2c_ka).
            extension_degree (k,l) h = n + 2 /\
            haar_measure gk tk m0 /\ second_countable tk /\
            haar_measure gl tl m1 /\
            group_isomorphism (gl,product_group (0..SUC n) (\j. gk)) th /\
            homeomorphic_map
              (tl,product_topology (0..SUC n) (\j. tk)) th /\
            (!x. x IN group_carrier gl
                 ==> sm x IN group_carrier gl /\
                     !j. j <= SUC n
                         ==> th (sm x) j = th x ((j + 1) MOD (n + 2))) /\
            pushforward_measure th
              (cartesian_product (0..SUC n) (\j. group_carrier gk)) m1 =
            pi_measure (SUC n) m0 /\
            (!s j. s IN group_carrier gk /\ j <= SUC n
                   ==> jm s IN group_carrier gl /\ th (jm s) j = s)`),
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
  THEN
  SUBGOAL_THEN `?n. extension_degree (k:A ring,l:B ring) h = n + 2`
  (X_CHOOSE_TAC `n:num`) THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    MESON_TAC[ARITH_RULE `2 <= d ==> d = (d - 2) + 2`];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`]
   LS_SPLIT_ISO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (X_CHOOSE_TAC
     `iso:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
          ->((num->A->bool)#(num->A->bool)->bool)`))) THEN
  SUBGOAL_THEN `?w0:B->bool. w0 IN prime_fibre (k:A ring,l:B ring) h v`
  (X_CHOOSE_TAC `w0:B->bool`) THENL
   [REWRITE_TAC[MEMBER_NOT_EMPTY] THEN DISCH_TAC THEN
    UNDISCH_TAC `prime_fibre (k:A ring,l:B ring) h v HAS_SIZE n + 2` THEN
    ASM_REWRITE_TAC[HAS_SIZE; CARD_CLAUSES; FINITE_EMPTY] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`; `w0:B->bool`]
   S2B_FIBRE_ORBIT_LIST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ts:(B->bool)list` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `th = \g0:s2c_lb.
           RESTRICTION (0..SUC n)
            (\j. ring_matrix_map
                   (\x. (iso:(B->bool)
                              ->((num->B->bool)#(num->B->bool)->bool)
                              ->((num->A->bool)#(num->A->bool)->bool))
                         (EL j (CONS w0 ts)) (x (EL j (CONS w0 ts)))) g0)`
  THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`;
    `iso:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
         ->((num->A->bool)#(num->A->bool)->bool)`;
    `CONS (w0:B->bool) ts`; `n:num`; `th:s2c_lb->num->s2c_ka`;
    s2c_sm; s2c_jm] LST_SPLIT_DATUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    LST_LOCAL_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `th:s2c_lb->num->s2c_ka`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Section functions at a regular semisimple c of GL2(K_v): for every        *)
(* compact set k0 a locally constant section function of the indicator of    *)
(* k0 (SECTION_FN_ON_EXISTS_LOCALLY_CONSTANT_ADIC_COMPLETION of              *)
(* FLT/twistedorbital.ml; LST_SECTION_EXISTS of FLT/cbd_split_tensor         *)
(* .ml keeps only nonnegativity and integrability of it).                    *)
(* ------------------------------------------------------------------------- *)

let S2C_SECTION_INDICATOR = prove
 (list_mk_forall
   ([`k:A ring`; `v:A->bool`; `c:s2c_ka`; `nu1:(s2c_ka)measure_space`],
    s2c_inst
     `number_field (k:A ring) /\
      prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
      c IN group_carrier gk /\
      gl2_regular_semisimple
        (fraction_ring(adic_completion_ring (ring_of_integers k) v)) c /\
      haar_measure (subgroup_generated gk (group_centralizer gk {c}))
        (subtopology tk (group_centralizer gk {c})) nu1
      ==> !k0. compact_in tk k0
               ==> ?w1. section_fn_on gk tk c nu1
                          (\x. if x IN k0 then vec 1 else (vec 0:real^1))
                          w1 /\
                        (!x. x IN topspace tk
                             ==> ?u. open_in tk u /\ x IN u /\
                                     !z. z IN u ==> w1 z = w1 x)`),
  REPEAT GEN_TAC THEN REWRITE_TAC[gl2_regular_semisimple] THEN STRIP_TAC THEN
  X_GEN_TAC `k0:s2c_ka->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] LOCAL_HAAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(fun th ->
    ASSUME_TAC(el 2 (CONJUNCTS(GEN_REWRITE_RULE I [haar_measure] th)))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `c:s2c_ka`; `nu1:(s2c_ka)measure_space`;
    `\x:s2c_ka. if x IN k0 then vec 1 else (vec 0:real^1)`]
    SECTION_FN_ON_EXISTS_LOCALLY_CONSTANT_ADIC_COMPLETION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LST_IND_VEC; IN_GSPEC] THEN
    ASM_SIMP_TAC[CLOSURE_OF_CLOSED_IN; COMPACT_IN_IMP_CLOSED_IN];
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Spherical functions are continuous with compact support: on GL2 of the    *)
(* fibre ring (S2B_HECKE_FUNCTIONS_TEST_FN for the compact open subgroup     *)
(* semilocal_integral_set) and on GL2(K_v) (S2B_LOCAL_SPHERICAL_TEST_FN);    *)
(* two functions with compact supports have a common one.                    *)
(* ------------------------------------------------------------------------- *)

let S2C_SEMILOCAL_SPHERICAL_CONT = prove
 (list_mk_forall
   ([`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `x:s2c_lb->complex`],
    s2c_inst
     `number_field (k:A ring) /\ number_field (l:B ring) /\
      ring_homomorphism (k,l) h /\
      prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
      x IN cbd_semilocal_spherical (k,l) h v
      ==> continuous_map (tl,euclidean) x /\
          ?c1. compact_in tl c1 /\
               !gx. gx IN group_carrier gl /\ ~(gx IN c1) ==> x gx = Cx(&0)`),
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_semilocal_spherical] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(v = {ring_0 (ring_of_integers (k:A ring))})`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    COMPACT_OPEN_SEMILOCAL_INTEGRAL_SET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    S2B_SEMILOCAL_INTEGRAL_SET_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [topological_group]) THEN
  MP_TAC(ISPECL
   [s2c_gl; s2c_tl; `semilocal_integral_set (k:A ring,l:B ring) h v`;
    `x:s2c_lb->complex`] S2B_HECKE_FUNCTIONS_TEST_FN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_LOCALLY_CONSTANT THEN
    ASM_REWRITE_TAC[TOPSPACE_EUCLIDEAN; IN_UNIV];
    EXISTS_TAC `c:s2c_lb->bool` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A spherical function x on GL2 of the fibre ring has a twisted orbital     *)
(* integral at d = (c,1,..,1) with y = 1 and nu2 the image of nu1, for every *)
(* regular semisimple c of GL2(K_v) and every Haar measure nu1 on its        *)
(* centralizer.                                                              *)
(* ------------------------------------------------------------------------- *)

let LS_SPLIT_TWISTED_ORBITAL_EXISTS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->bool)
   (x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex)
   (c:((num->A->bool)#(num->A->bool)->bool)^2^2)
   (nu1:(((num->A->bool)#(num->A->bool)->bool)^2^2)measure_space).
     cbd_cyclic_extension (k,l) h sg /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     ~(?w. prime_fibre (k,l) h v = {w}) /\
     x IN cbd_semilocal_spherical (k,l) h v /\
     c IN group_carrier
            (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) v))) /\
     gl2_regular_semisimple
       (fraction_ring(adic_completion_ring (ring_of_integers k) v)) c /\
     haar_measure
       (subgroup_generated
          (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
          (group_centralizer
             (general_linear_group
               (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
             {c}))
       (subtopology
          (general_linear_topology
             (fraction_ring(adic_completion_ring (ring_of_integers k) v))
             (adic_completion_field_topology (ring_of_integers k) v))
          (group_centralizer
             (general_linear_group
               (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
             {c}))
       nu1
     ==> ?d y nu2 z.
           d IN group_carrier
                  (general_linear_group(completion_fibre (k,l) h v)) /\
           gl2_regular_semisimple (completion_fibre (k,l) h v)
             (sigma_norm_pow
                (general_linear_group(completion_fibre (k,l) h v))
                (ring_matrix_map (sigma_tensor (k,l) h v sg))
                (extension_degree (k,l) h) d) /\
           y IN group_carrier
                  (general_linear_group(completion_fibre (k,l) h v)) /\
           ring_matrix_map (completion_fibre_hom (k,l) h v) c =
           group_mul (general_linear_group(completion_fibre (k,l) h v))
             (group_inv (general_linear_group(completion_fibre (k,l) h v)) y)
             (group_mul (general_linear_group(completion_fibre (k,l) h v))
                (sigma_norm_pow
                   (general_linear_group(completion_fibre (k,l) h v))
                   (ring_matrix_map (sigma_tensor (k,l) h v sg))
                   (extension_degree (k,l) h) d)
                y) /\
           haar_measure
             (subgroup_generated
                (general_linear_group(completion_fibre (k,l) h v))
                {t | t IN group_carrier
                            (general_linear_group
                              (completion_fibre (k,l) h v)) /\
                     group_mul
                       (general_linear_group(completion_fibre (k,l) h v))
                       (group_mul
                          (general_linear_group(completion_fibre (k,l) h v))
                          t d)
                       (group_inv
                          (general_linear_group(completion_fibre (k,l) h v))
                          (ring_matrix_map (sigma_tensor (k,l) h v sg) t)) =
                     d})
             (subtopology
                (general_linear_topology (completion_fibre (k,l) h v)
                   (product_topology (prime_fibre (k,l) h v)
                      (\P. adic_completion_field_topology
                             (ring_of_integers l) P)))
                {t | t IN group_carrier
                            (general_linear_group
                              (completion_fibre (k,l) h v)) /\
                     group_mul
                       (general_linear_group(completion_fibre (k,l) h v))
                       (group_mul
                          (general_linear_group(completion_fibre (k,l) h v))
                          t d)
                       (group_inv
                          (general_linear_group(completion_fibre (k,l) h v))
                          (ring_matrix_map (sigma_tensor (k,l) h v sg) t)) =
                     d})
             nu2 /\
           twisted_coupled
             (general_linear_group(completion_fibre (k,l) h v))
             (ring_matrix_map (completion_fibre_hom (k,l) h v)) y nu1 nu2 /\
           is_twisted_orbital_integral_on
             (general_linear_group(completion_fibre (k,l) h v))
             (general_linear_topology (completion_fibre (k,l) h v)
                (product_topology (prime_fibre (k,l) h v)
                   (\P. adic_completion_field_topology
                          (ring_of_integers l) P)))
             (ring_matrix_map (sigma_tensor (k,l) h v sg)) d
             (semilocal_haar (k,l) h v) nu2 x z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
  THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->bool`]
   S2C_SPLIT_SETUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num`
   (X_CHOOSE_THEN `th:s2c_lb->num->s2c_ka` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   (s2c_inst
     `gl2_regular_semisimple (completion_fibre (k:A ring,l:B ring) h v)
        ((jm:s2c_ka->s2c_lb) c)`)
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2C_REGULAR_SEMISIMPLE_MAP THEN
    EXISTS_TAC
     `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v)`
    THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
        COMPLETION_FIBRE_HOMOMORPHISMS) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      UNDISCH_TAC(s2c_inst `(c:s2c_ka) IN group_carrier gk`) THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `x:s2c_lb->complex`]
   S2C_SEMILOCAL_SPHERICAL_CONT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `c:s2c_ka`; `nu1:(s2c_ka)measure_space`]
   S2C_SECTION_INDICATOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [s2c_gl; s2c_tl; s2c_m1; s2c_gk; s2c_tk; s2c_m0; `n:num`;
    `th:s2c_lb->num->s2c_ka`; s2c_sm; s2c_jm; `x:s2c_lb->complex`;
    `c:s2c_ka`; `nu1:(s2c_ka)measure_space`] S2C_ABSTRACT_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `k0:s2c_ka->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k0:s2c_ka->bool`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:s2c_lb`
   (X_CHOOSE_THEN `nu2:(s2c_lb)measure_space`
     (X_CHOOSE_THEN `w:s2c_lb->real` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN (s2c_inst `(jm:s2c_ka->s2c_lb) c IN group_carrier gl`)
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`c:s2c_ka`; `0`]) THEN ASM_SIMP_TAC[LE_0];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`d:s2c_lb`; s2c_inst `group_id (gl:(s2c_lb)group)`;
    `nu2:(s2c_lb)measure_space`;
    s2c_inst
     `measure_integral (m1:(s2c_lb)measure_space)
        (\gx. (w:s2c_lb->real) gx %
             (x:s2c_lb->complex)
               (group_mul gl (group_inv gl gx) (group_mul gl d (sm gx))))`]
  THEN
  ASM_REWRITE_TAC[GROUP_ID; is_twisted_orbital_integral_on] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_RID; GROUP_MUL_LID; GROUP_ID];
    EXISTS_TAC `w:s2c_lb->real` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* End: the type abbreviations of Part 3 go; interface and flag restored.    *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "s2c_ka";;
remove_type_abbrev "s2c_lb";;
the_interface := cbd_split_section_saved_interface;;
type_invention_error := cbd_split_section_saved_tie;;
