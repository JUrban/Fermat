(* ========================================================================= *)
(* The adele ring of a number field.                                         *)
(* Section 1 collects general facts: products of topological rings are       *)
(* topological rings (TOPOLOGICAL_RING_PRODUCT_RING,                         *)
(* TOPOLOGICAL_RING_PROD_RING); the product topology is the restricted       *)
(* product topology with respect to the whole spaces                         *)
(* (RESTRICTED_PRODUCT_TOPOLOGY_TOPSPACE), so a countable product of second  *)
(* countable spaces is second countable (SECOND_COUNTABLE_PRODUCT_TOPOLOGY), *)
(* and so is a binary product (SECOND_COUNTABLE_PROD_TOPOLOGY); the complex  *)
(* numbers are a topological ring for the euclidean topology                 *)
(* (TOPOLOGICAL_RING_COMPLEX_RING), which is second countable and locally    *)
(* compact.                                                                  *)
(*                                                                           *)
(* Section 2 gives the infinite adeles of a number field k in Neukirch's     *)
(* form K_R = (prod_g C)^+ (Algebraic Number Theory, ch. I, section 5):      *)
(* infinite_adele_ring k is the ring of the families z of complex numbers    *)
(* indexed by the complex embeddings g of k with z(cnj o g) = cnj(z g), a    *)
(* subring of the product ring (INFINITE_ADELE_RING), and k embeds in it     *)
(* diagonally by infinite_adele_map k                                        *)
(* (RING_MONOMORPHISM_INFINITE_ADELE_MAP). With the subspace topology        *)
(* infinite_adele_topology k of the product topology it is a Hausdorff,      *)
(* locally compact and second countable topological ring, closed in the      *)
(* product, in which the boxes {z | |z g| <= R} are compact                  *)
(* (COMPACT_IN_INFINITE_ADELE_BOX).                                          *)
(*                                                                           *)
(* Section 3 defines the adele ring adele_ring k, the product of the         *)
(* infinite adeles with the finite adeles of the ring of integers, with the  *)
(* product topology adele_topology k and the diagonal map adele_map k. It is *)
(* a Hausdorff, locally compact topological ring in which k embeds           *)
(* (TOPOLOGICAL_RING_ADELE_RING, RING_MONOMORPHISM_ADELE_MAP), and it is     *)
(* second countable (SECOND_COUNTABLE_ADELE_TOPOLOGY). Section 4 shows that  *)
(* k is discrete in the adeles in this form: a compact set of adeles         *)
(* contains only finitely many elements of k (ADELE_MAP_FINITE_IN_COMPACT),  *)
(* using common denominators for compact sets of finite adeles               *)
(* (FINITE_ADELE_COMPACT_DENOMINATOR).                                       *)
(* Section 5 shows that the quotient of the adeles by k is compact           *)
(* (COMPACT_SPACE_ADELE_QUOTIENT): the ring of integers is a lattice in K_R  *)
(* (INFINITE_ADELE_LATTICE), so every adele differs from an element of k by  *)
(* an element of a fixed compact set (ADELE_RING_COMPACT_COVER).             *)
(* ========================================================================= *)
(* Pruned for this repository: 23 of the 27 theorems of this file are kept.  *)

needs "FLT/adeles_topology.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/nf_valuation.ml";;

(* ------------------------------------------------------------------------- *)
(* Products. The product ring of topological rings is a topological ring for *)
(* the product topology, componentwise as for                                *)
(* TOPOLOGICAL_GROUP_PRODUCT_GROUP, and similarly for the product of two     *)
(* (prod_ring with prod_topology, where the paired operations split by FST   *)
(* and SND). The restricted product topology with respect to the whole       *)
(* spaces is the product topology (section 1 of adeles_topology.ml: the two  *)
(* agree on boxes all of whose factors lie in the u i, here the whole        *)
(* product), so countable products of second countable spaces are second     *)
(* countable. A base of a binary product is the products of base elements.   *)
(* The euclidean topology on the complex numbers is the topology of the      *)
(* absolute value norm, so the complex numbers form a topological ring       *)
(* (TOPOLOGICAL_RING_ABSOLUTE_VALUE); it is second countable by the rational *)
(* balls (UNIV_SECOND_COUNTABLE) and locally compact.                        *)
(* ------------------------------------------------------------------------- *)

let TOPOLOGICAL_RING_COMPLEX_RING = prove
 (`topological_ring complex_ring euclidean`,
  MP_TAC(ISPECL [`complex_ring`; `norm:complex->real`]
    TOPOLOGICAL_RING_ABSOLUTE_VALUE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FIELD_COMPLEX_RING; absolute_value; COMPLEX_RING_CLAUSES;
                IN_UNIV; NORM_POS_LE; COMPLEX_NORM_ZERO; COMPLEX_NORM_MUL;
                NORM_TRIANGLE];
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM MTOPOLOGY_EUCLIDEAN_METRIC] THEN AP_TERM_TAC THEN
    REWRITE_TAC[absolute_value_metric; euclidean_metric] THEN
    AP_TERM_TAC THEN REWRITE_TAC[COMPLEX_RING_CLAUSES; PAIR_EQ] THEN
    REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; dist; ring_sub;
                COMPLEX_RING_CLAUSES; complex_sub]]);;

(* ------------------------------------------------------------------------- *)
(* The infinite adeles (Neukirch, ch. I, section 5). For a number field k    *)
(* the complex embeddings g, the ring homomorphisms k -> C, come in          *)
(* conjugate pairs g and cnj o g (restricted to the carrier,                 *)
(* ANT/infinite_places.ml), with the real embeddings as fixed points. The    *)
(* infinite adeles are the families z of complex numbers indexed by the      *)
(* embeddings with z(cnj o g) = cnj(z g), Neukirch's K_R; they are closed    *)
(* under the pointwise operations because cnj is a ring homomorphism, so     *)
(* they are a subring of the product ring (SUBRING_INFINITE_ADELES). Every x *)
(* IN k gives the family of its conjugates g x, a ring homomorphism into the *)
(* infinite adeles, injective since some embedding exists and embeddings are *)
(* injective. The topology is the subspace topology of the product of copies *)
(* of C: the infinite adeles are the set where the continuous maps z |->     *)
(* z(cnj o g) and z |-> cnj(z g) agree, so they are closed                   *)
(* (CLOSED_IN_CONTINUOUS_MAPS_EQ), hence locally compact; the closed boxes   *)
(* of radius R are compact by Tychonoff.                                     *)
(* ------------------------------------------------------------------------- *)

let infinite_adele_ring = new_definition
 `infinite_adele_ring (k:A ring) =
        subring_generated
         (product_ring (complex_embeddings k) (\g. complex_ring))
         {z | z IN cartesian_product (complex_embeddings k) (\g. (:complex)) /\
              !g. g IN complex_embeddings k
                  ==> z (RESTRICTION (ring_carrier k) (cnj o g)) = cnj(z g)}`;;

let SUBRING_INFINITE_ADELES = prove
 (`!k:A ring.
        {z | z IN cartesian_product (complex_embeddings k) (\g. (:complex)) /\
             !g. g IN complex_embeddings k
                 ==> z (RESTRICTION (ring_carrier k) (cnj o g)) = cnj(z g)}
        subring_of product_ring (complex_embeddings k) (\g. complex_ring)`,
  GEN_TAC THEN
  REWRITE_TAC[subring_of; PRODUCT_RING; COMPLEX_RING_CLAUSES] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; RESTRICTION_IN_CARTESIAN_PRODUCT;
              IN_UNIV] THEN
  SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ; CNJ_CX; CNJ_NEG; CNJ_ADD;
           CNJ_MUL]);;

let INFINITE_ADELE_RING = prove
 (`(!k:A ring.
        ring_carrier(infinite_adele_ring k) =
        {z | z IN cartesian_product (complex_embeddings k) (\g. (:complex)) /\
             !g. g IN complex_embeddings k
                 ==> z (RESTRICTION (ring_carrier k) (cnj o g)) = cnj(z g)}) /\
   (!k:A ring.
        ring_0(infinite_adele_ring k) =
        RESTRICTION (complex_embeddings k) (\g. Cx(&0))) /\
   (!k:A ring.
        ring_1(infinite_adele_ring k) =
        RESTRICTION (complex_embeddings k) (\g. Cx(&1))) /\
   (!k:A ring.
        ring_neg(infinite_adele_ring k) =
        \z. RESTRICTION (complex_embeddings k) (\g. --(z g))) /\
   (!k:A ring.
        ring_add(infinite_adele_ring k) =
        \z w. RESTRICTION (complex_embeddings k) (\g. z g + w g)) /\
   (!k:A ring.
        ring_mul(infinite_adele_ring k) =
        \z w. RESTRICTION (complex_embeddings k) (\g. z g * w g))`,
  REWRITE_TAC[infinite_adele_ring] THEN
  SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBRING_INFINITE_ADELES] THEN
  REWRITE_TAC[SUBRING_GENERATED; PRODUCT_RING; COMPLEX_RING_CLAUSES]);;

let INFINITE_ADELE_RING_SUB = prove
 (`!k:A ring.
        ring_sub (infinite_adele_ring k) =
        \z w. RESTRICTION (complex_embeddings k) (\g. z g - w g)`,
  REWRITE_TAC[FUN_EQ_THM; ring_sub; INFINITE_ADELE_RING] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  SIMP_TAC[RESTRICTION; complex_sub]);;

let infinite_adele_map = new_definition
 `infinite_adele_map (k:A ring) x =
        RESTRICTION (complex_embeddings k) (\g. g x)`;;

let RING_HOMOMORPHISM_INFINITE_ADELE_MAP = prove
 (`!k:A ring.
        ring_homomorphism(k,infinite_adele_ring k) (infinite_adele_map k)`,
  GEN_TAC THEN
  REWRITE_TAC[ring_homomorphism; INFINITE_ADELE_RING] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; infinite_adele_map;
              RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
  SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ; o_THM] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  SIMP_TAC[RESTRICTION] THEN
  REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN
  REWRITE_TAC[ring_homomorphism; COMPLEX_RING_CLAUSES] THEN SIMP_TAC[]);;

let RING_MONOMORPHISM_INFINITE_ADELE_MAP = prove
 (`!k:A ring.
        number_field k
        ==> ring_monomorphism(k,infinite_adele_ring k) (infinite_adele_map k)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[RING_MONOMORPHISM_ALT; RING_HOMOMORPHISM_INFINITE_ADELE_MAP] THEN
  X_GEN_TAC `x:A` THEN
  REWRITE_TAC[INFINITE_ADELE_RING; infinite_adele_map;
              RESTRICTION_EXTENSION] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` COMPLEX_EMBEDDINGS_NONEMPTY) THEN
  ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_TAC `g:A->complex`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:A->complex`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `g:A->complex`]
    COMPLEX_EMBEDDINGS_MONOMORPHISM) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `g:A->complex`; `x:A`]
    RING_MONOMORPHISM_EQ_0) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN MESON_TAC[]);;

let infinite_adele_topology = new_definition
 `infinite_adele_topology (k:A ring) =
        subtopology (product_topology (complex_embeddings k) (\g. euclidean))
                    (ring_carrier(infinite_adele_ring k))`;;

let TOPOLOGICAL_RING_INFINITE_ADELE_RING = prove
 (`!k:A ring.
        topological_ring (infinite_adele_ring k) (infinite_adele_topology k)`,
  GEN_TAC THEN REWRITE_TAC[infinite_adele_topology; INFINITE_ADELE_RING] THEN
  REWRITE_TAC[infinite_adele_ring] THEN
  MATCH_MP_TAC TOPOLOGICAL_RING_SUBRING THEN
  REWRITE_TAC[SUBRING_INFINITE_ADELES] THEN
  MATCH_MP_TAC TOPOLOGICAL_RING_PRODUCT_RING THEN
  REWRITE_TAC[TOPOLOGICAL_RING_COMPLEX_RING]);;

let CLOSED_IN_INFINITE_ADELES = prove
 (`!k:A ring.
        closed_in (product_topology (complex_embeddings k) (\g. euclidean))
                  (ring_carrier(infinite_adele_ring k))`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(infinite_adele_ring k) =
    INTERS
     (topspace(product_topology (complex_embeddings k) (\g. euclidean)) INSERT
      {{z | z IN topspace(product_topology (complex_embeddings k)
                           (\g. euclidean)) /\
            (\z. z (RESTRICTION (ring_carrier k) (cnj o g))) z =
            (\z. cnj(z g)) z} | g | (g:A->complex) IN complex_embeddings k})`
  SUBST1_TAC THENL
   [REWRITE_TAC[INFINITE_ADELE_RING; TOPSPACE_PRODUCT_TOPOLOGY; o_DEF;
                TOPSPACE_EUCLIDEAN; INTERS_INSERT; INTERS_GSPEC] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM; IN_INTER] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CLOSED_IN_INTERS THEN
  REWRITE_TAC[NOT_INSERT_EMPTY; FORALL_IN_INSERT; CLOSED_IN_TOPSPACE] THEN
  REWRITE_TAC[FORALL_IN_GSPEC] THEN
  X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\z:(A->complex)->complex.
       z (RESTRICTION (ring_carrier (k:A ring)) (cnj o (g:A->complex)))`;
    `\z:(A->complex)->complex. cnj(z (g:A->complex))`;
    `product_topology (complex_embeddings (k:A ring))
       (\g:A->complex. (euclidean:complex topology))`;
    `euclidean:complex topology`] CLOSED_IN_CONTINUOUS_MAPS_EQ) THEN
  REWRITE_TAC[HAUSDORFF_SPACE_EUCLIDEAN] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`\g:A->complex. (euclidean:complex topology)`;
                   `complex_embeddings(k:A ring)`;
                   `RESTRICTION (ring_carrier (k:A ring))
                      (cnj o (g:A->complex))`]
      CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ];
    SUBGOAL_THEN `(\z:(A->complex)->complex. cnj(z g)) = cnj o (\z. z g)`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `euclidean:complex topology` THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`\g:A->complex. (euclidean:complex topology)`;
                     `complex_embeddings(k:A ring)`; `g:A->complex`]
        CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN; CONTINUOUS_ON_CNJ]]]);;

let HAUSDORFF_SPACE_INFINITE_ADELE_TOPOLOGY = prove
 (`!k:A ring. hausdorff_space (infinite_adele_topology k)`,
  GEN_TAC THEN REWRITE_TAC[infinite_adele_topology] THEN
  MATCH_MP_TAC HAUSDORFF_SPACE_SUBTOPOLOGY THEN
  REWRITE_TAC[HAUSDORFF_SPACE_PRODUCT_TOPOLOGY; HAUSDORFF_SPACE_EUCLIDEAN]);;

let LOCALLY_COMPACT_SPACE_INFINITE_ADELE_TOPOLOGY = prove
 (`!k:A ring.
        number_field k
        ==> locally_compact_space (infinite_adele_topology k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[infinite_adele_topology] THEN
  MATCH_MP_TAC LOCALLY_COMPACT_SPACE_CLOSED_SUBSET THEN
  REWRITE_TAC[CLOSED_IN_INFINITE_ADELES] THEN
  REWRITE_TAC[LOCALLY_COMPACT_SPACE_PRODUCT_TOPOLOGY] THEN DISJ2_TAC THEN
  ASM_SIMP_TAC[LOCALLY_COMPACT_SPACE_EUCLIDEAN; FINITE_RESTRICT;
               FINITE_COMPLEX_EMBEDDINGS]);;

let SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY = prove
 (`!k:A ring.
        number_field k
        ==> second_countable (infinite_adele_topology k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[infinite_adele_topology] THEN
  MATCH_MP_TAC SECOND_COUNTABLE_SUBTOPOLOGY THEN
  MATCH_MP_TAC SECOND_COUNTABLE_PRODUCT_TOPOLOGY THEN
  ASM_SIMP_TAC[SECOND_COUNTABLE_EUCLIDEAN; FINITE_IMP_COUNTABLE;
               FINITE_COMPLEX_EMBEDDINGS]);;

let COMPACT_IN_INFINITE_ADELE_BOX = prove
 (`!k:A ring R.
        compact_in (infinite_adele_topology k)
         {z | z IN ring_carrier(infinite_adele_ring k) /\
              !g. g IN complex_embeddings k ==> norm(z g) <= R}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[infinite_adele_topology] THEN
  REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY] THEN
  CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
  SUBGOAL_THEN
   `{z | z IN ring_carrier(infinite_adele_ring k) /\
         !g. g IN complex_embeddings k ==> norm(z g) <= R} =
    ring_carrier(infinite_adele_ring k) INTER
    cartesian_product (complex_embeddings k)
                      (\g:A->complex. cball(vec 0:complex,R))`
  SUBST1_TAC THENL
   [REWRITE_TAC[INFINITE_ADELE_RING] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_INTER; IN_CARTESIAN_PRODUCT; IN_CBALL_0;
                IN_UNIV] THEN
    MESON_TAC[];
    MATCH_MP_TAC CLOSED_INTER_COMPACT_IN THEN
    REWRITE_TAC[CLOSED_IN_INFINITE_ADELES; COMPACT_IN_CARTESIAN_PRODUCT] THEN
    DISJ2_TAC THEN REWRITE_TAC[COMPACT_IN_EUCLIDEAN; COMPACT_CBALL]]);;

(* An open set of the infinite adeles contains, around each of its points z, *)
(* all w with norm(w g - z g) < e for every embedding g, for some e > 0      *)
(* (INFINITE_ADELE_TOPOLOGY_NEIGHBOURHOOD).                                  *)
let INFINITE_ADELE_TOPOLOGY_NEIGHBOURHOOD = prove
 (`!k:A ring u z.
        number_field k /\ open_in (infinite_adele_topology k) u /\ z IN u
        ==> ?e. &0 < e /\
                !w. w IN ring_carrier(infinite_adele_ring k) /\
                    (!g. g IN complex_embeddings k ==> norm(w g - z g) < e)
                    ==> w IN u`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[infinite_adele_topology; OPEN_IN_SUBTOPOLOGY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `t:((A->complex)->complex)->bool` STRIP_ASSUME_TAC)
   ASSUME_TAC)) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `z:(A->complex)->complex` o
    GEN_REWRITE_RULE I [OPEN_IN_PRODUCT_TOPOLOGY_ALT]) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:(A->complex)->complex->bool`
    STRIP_ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
  SUBGOAL_THEN
   `!g. g IN complex_embeddings k
        ==> ?d. &0 < d /\
                ball((z:(A->complex)->complex) g,d) SUBSET v g`
  MP_TAC THENL
   [X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `open((v:(A->complex)->complex->bool) g) /\
                  (z:(A->complex)->complex) g IN v g`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[OPEN_IN] THEN
      UNDISCH_TAC
       `(z:(A->complex)->complex) IN
        cartesian_product (complex_embeddings k) v` THEN
      REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN ASM_SIMP_TAC[];
      ASM_SMT_TAC[OPEN_CONTAINS_BALL]];
    DISCH_THEN(X_CHOOSE_TAC `d:(A->complex)->real` o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
  SUBGOAL_THEN
   `FINITE(IMAGE (d:(A->complex)->real) (complex_embeddings k)) /\
    ~(IMAGE (d:(A->complex)->real) (complex_embeddings k) = {})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_COMPLEX_EMBEDDINGS; IMAGE_EQ_EMPTY;
                 COMPLEX_EMBEDDINGS_NONEMPTY];
    ALL_TAC] THEN
  EXISTS_TAC `inf(IMAGE (d:(A->complex)->real) (complex_embeddings k))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_INF_FINITE; FORALL_IN_IMAGE]; ALL_TAC] THEN
  X_GEN_TAC `w:(A->complex)->complex` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[IN_INTER] THEN
  UNDISCH_TAC
   `cartesian_product (complex_embeddings k) v SUBSET
    (t:((A->complex)->complex)->bool)` THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN CONJ_TAC THENL
   [UNDISCH_TAC `(w:(A->complex)->complex) IN
                 ring_carrier(infinite_adele_ring k)` THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM; cartesian_product] THEN
    SIMP_TAC[IN];
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:A->complex` o
      check (fun th -> is_forall(concl th) &&
                       can (find_term (fun t -> is_const t &&
                                       fst(dest_const t) = "ball"))
                           (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[SUBSET; IN_BALL; dist] THEN DISCH_THEN MATCH_MP_TAC THEN
    ONCE_REWRITE_TAC[NORM_SUB] THEN
    TRANS_TAC REAL_LTE_TRANS
     `inf(IMAGE (d:(A->complex)->real) (complex_embeddings k))` THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPEC `IMAGE (d:(A->complex)->real) (complex_embeddings k)`
      INF_FINITE) THEN
    ASM_SIMP_TAC[FORALL_IN_IMAGE]]);;

(* ------------------------------------------------------------------------- *)
(* The adele ring. The adeles of k are the pairs of an infinite adele and a  *)
(* finite adele of the ring of integers O_k (finite_adele_ring of            *)
(* FLT/adeles.ml, for the Dedekind domain O_k with field of fractions k      *)
(* along I, RING_OF_INTEGERS_FRACTION_FIELD), with the componentwise ring    *)
(* structure (prod_ring) and the product topology, and k embeds diagonally.  *)
(* The topological properties come from the two factors: Hausdorff, locally  *)
(* compact (the residue fields of O_k are finite,                            *)
(* RING_OF_INTEGERS_FINITE_QUOTIENT) and second countable, O_k being         *)
(* countable as the image of the integer coefficient vectors on an integral  *)
(* basis (COUNTABLE_RING_OF_INTEGERS, with COUNTABLE_RESTRICTED_FUNSPACE).   *)
(* ------------------------------------------------------------------------- *)

let adele_ring = new_definition
 `adele_ring (k:A ring) =
        prod_ring (infinite_adele_ring k)
                  (finite_adele_ring (ring_of_integers k))`;;

let adele_topology = new_definition
 `adele_topology (k:A ring) =
        prod_topology (infinite_adele_topology k)
                      (finite_adele_topology (ring_of_integers k))`;;

let adele_map = new_definition
 `adele_map (k:A ring) x =
        infinite_adele_map k x,finite_adele_map (ring_of_integers k,k) I x`;;

let TOPOLOGICAL_RING_ADELE_RING = prove
 (`!k:A ring.
        number_field k ==> topological_ring (adele_ring k) (adele_topology k)`,
  SIMP_TAC[adele_ring; adele_topology; TOPOLOGICAL_RING_PROD_RING;
           TOPOLOGICAL_RING_INFINITE_ADELE_RING;
           TOPOLOGICAL_RING_FINITE_ADELE_RING; DEDEKIND_RING_OF_INTEGERS]);;

let TOPSPACE_ADELE_TOPOLOGY = prove
 (`!k:A ring.
        number_field k
        ==> topspace(adele_topology k) = ring_carrier(adele_ring k)`,
  SIMP_TAC[REWRITE_RULE[topological_ring] TOPOLOGICAL_RING_ADELE_RING]);;

let RING_MONOMORPHISM_ADELE_MAP = prove
 (`!k:A ring.
        number_field k ==> ring_monomorphism(k,adele_ring k) (adele_map k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `adele_map (k:A ring) =
    \x. infinite_adele_map k x,finite_adele_map (ring_of_integers k,k) I x`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; adele_map]; ALL_TAC] THEN
  REWRITE_TAC[RING_MONOMORPHISM_ALT; adele_ring; RING_HOMOMORPHISM_PAIRED;
              ETA_AX] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_MAP;
               RING_HOMOMORPHISM_FINITE_ADELE_MAP] THEN
  X_GEN_TAC `x:A` THEN REWRITE_TAC[PROD_RING; PAIR_EQ] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_MONOMORPHISM_INFINITE_ADELE_MAP) THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]);;

let HAUSDORFF_SPACE_ADELE_TOPOLOGY = prove
 (`!k:A ring. number_field k ==> hausdorff_space (adele_topology k)`,
  SIMP_TAC[adele_topology; HAUSDORFF_SPACE_PROD_TOPOLOGY;
           HAUSDORFF_SPACE_INFINITE_ADELE_TOPOLOGY;
           HAUSDORFF_SPACE_FINITE_ADELE_TOPOLOGY; DEDEKIND_RING_OF_INTEGERS]);;

let LOCALLY_COMPACT_SPACE_ADELE_TOPOLOGY = prove
 (`!k:A ring. number_field k ==> locally_compact_space (adele_topology k)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[adele_topology; LOCALLY_COMPACT_SPACE_PROD_TOPOLOGY] THEN
  DISJ2_TAC THEN
  ASM_SIMP_TAC[LOCALLY_COMPACT_SPACE_INFINITE_ADELE_TOPOLOGY] THEN
  MATCH_MP_TAC LOCALLY_COMPACT_SPACE_FINITE_ADELE_TOPOLOGY THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]);;

let SECOND_COUNTABLE_ADELE_TOPOLOGY = prove
 (`!k:A ring. number_field k ==> second_countable (adele_topology k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[adele_topology] THEN
  MATCH_MP_TAC SECOND_COUNTABLE_PROD_TOPOLOGY THEN
  ASM_SIMP_TAC[SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY] THEN
  MATCH_MP_TAC SECOND_COUNTABLE_FINITE_ADELE_TOPOLOGY THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; COUNTABLE_RING_OF_INTEGERS]);;

(* ------------------------------------------------------------------------- *)
(* Discreteness. Finitely many finite adeles have a common denominator d IN  *)
(* r, the product of their denominators (FINITE_ADELE_COMMON_DENOMINATOR,    *)
(* from FINITE_ADELE_DENOMINATOR).                                           *)
(* A compact set of finite adeles is covered by finitely many of the open    *)
(* sets a + O-hat with a in it, so it has a common denominator too           *)
(* (FINITE_ADELE_COMPACT_DENOMINATOR). Now let c be compact in the adeles.   *)
(* Its infinite parts are bounded, |z g| <= B, since each z |-> z g is       *)
(* continuous into C, and its finite parts have a common denominator d IN    *)
(* O_k. So for x IN k with adele_map k x IN c, d x lies in O_k               *)
(* (FINITE_ADELE_MAP_INTEGRAL) with all conjugates at most B times the       *)
(* largest |g d|; there are finitely many such d x (Northcott,               *)
(* RING_OF_INTEGERS_BOUNDED_CONJUGATES_FINITE), hence finitely many x.       *)
(* ------------------------------------------------------------------------- *)

let ADELE_MAP_FINITE_IN_COMPACT = prove
 (`!k:A ring c.
        number_field k /\ compact_in (adele_topology k) c
        ==> FINITE {x | x IN ring_carrier k /\ adele_map k x IN c}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?B. !x. x IN ring_carrier k /\ adele_map k x IN c
            ==> !g. g IN complex_embeddings k ==> norm((g:A->complex) x) <= B`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!g. g IN complex_embeddings k
          ==> ?b. !x. x IN ring_carrier k /\ adele_map k x IN c
                      ==> norm((g:A->complex) x) <= b`
    MP_TAC THENL
     [X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`adele_topology (k:A ring)`; `euclidean:complex topology`;
        `\a:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool).
            FST a (g:A->complex)`;
        `c:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->bool`]
       IMAGE_COMPACT_IN) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `(\a:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool).
             FST a (g:A->complex)) = (\z. z g) o FST`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `infinite_adele_topology (k:A ring)` THEN
        REWRITE_TAC[adele_topology; CONTINUOUS_MAP_FST] THEN
        REWRITE_TAC[infinite_adele_topology] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
        MP_TAC(ISPECL [`\g:A->complex. (euclidean:complex topology)`;
                       `complex_embeddings(k:A ring)`; `g:A->complex`]
          CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
        ASM_SIMP_TAC[];
        REWRITE_TAC[COMPACT_IN_EUCLIDEAN] THEN
        DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
        REWRITE_TAC[bounded; FORALL_IN_IMAGE] THEN
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:real` THEN
        DISCH_TAC THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `adele_map (k:A ring) x`) THEN
        ASM_REWRITE_TAC[adele_map; infinite_adele_map; RESTRICTION]];
      GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
      REWRITE_TAC[SKOLEM_THM] THEN
      DISCH_THEN(X_CHOOSE_TAC `b:(A->complex)->real`) THEN
      MP_TAC(ISPECL [`b:(A->complex)->real`; `complex_embeddings(k:A ring)`]
        UPPER_BOUND_FINITE_SET_REAL) THEN
      ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
      MATCH_MP_TAC MONO_EXISTS THEN ASM_MESON_TAC[REAL_LE_TRANS]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                 `IMAGE SND (c:(((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->bool)`]
    FINITE_ADELE_COMPACT_DENOMINATOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `adele_topology (k:A ring)` THEN
    ASM_REWRITE_TAC[adele_topology; CONTINUOUS_MAP_SND];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_IMAGE; I_THM; RING_OF_INTEGERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`\g:A->complex. norm(g (d:A))`;
                 `complex_embeddings(k:A ring)`]
    UPPER_BOUND_FINITE_SET_REAL) THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
  DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (\y. ring_mul k (ring_inv k d) y)
          {y | y IN ring_carrier(ring_of_integers k) /\
               !g. g IN complex_embeddings k
                   ==> norm((g:A->complex) y) <= C * B}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS_BOUNDED_CONJUGATES_FINITE];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  EXISTS_TAC `ring_mul k d x:A` THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
                 NUMBER_FIELD_IMP_FIELD; RING_MUL_LID];
    FIRST_X_ASSUM(MP_TAC o SPEC `adele_map (k:A ring) x` o
      check (free_in `finite_adele_map (ring_of_integers k,k) I (d:A)` o
             concl)) THEN
    ASM_REWRITE_TAC[adele_map] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`]
      RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th)]) THEN
    ASM_SIMP_TAC[FINITE_ADELE_MAP_INTEGRAL; RING_MUL; IN_IMAGE; I_THM] THEN
    SUBGOAL_THEN
   `ring_mul (finite_adele_ring (ring_of_integers k))
     (finite_adele_map (ring_of_integers k,k) I d)
     (finite_adele_map (ring_of_integers k,k) I x) =
    finite_adele_map (ring_of_integers k,k) I (ring_mul k d (x:A))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL];
    ASM_SIMP_TAC[FINITE_ADELE_MAP_INTEGRAL; RING_MUL; IMAGE_I]];
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; `d:A`; `x:A`]
      COMPLEX_EMBEDDINGS_NORM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[NORM_POS_LE]]);;

(* So k is closed and discrete in the adeles (ADELE_MAP_CLOSED_DISCRETE),    *)
(* since the adeles are locally compact and Hausdorff                        *)
(* (FINITE_IN_COMPACT_IMP_CLOSED_DISCRETE).                                  *)
let ADELE_MAP_CLOSED_DISCRETE = prove
 (`!k:A ring.
        number_field k
        ==> closed_in (adele_topology k)
                      (IMAGE (adele_map k) (ring_carrier k)) /\
            subtopology (adele_topology k)
                        (IMAGE (adele_map k) (ring_carrier k)) =
            discrete_topology (IMAGE (adele_map k) (ring_carrier k))`,
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_IN_COMPACT_IMP_CLOSED_DISCRETE THEN
  ASM_SIMP_TAC[HAUSDORFF_SPACE_ADELE_TOPOLOGY;
               LOCALLY_COMPACT_SPACE_ADELE_TOPOLOGY;
               TOPSPACE_ADELE_TOPOLOGY] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_ADELE_MAP) THEN
    SIMP_TAC[ring_monomorphism; ring_homomorphism];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE (adele_map (k:A ring))
                  {x | x IN ring_carrier k /\ adele_map k x IN c}` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; ADELE_MAP_FINITE_IN_COMPACT] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Compactness of A_K / k. Let w be an integral basis of O_k and e_0, ...,   *)
(* e_(n-1) the embeddings. The matrix M = (e_i(w_j)) has det M^2 = d_K,      *)
(* which is nonzero (NUMBER_FIELD_DISCRIMINANT_EMBEDDINGS,                   *)
(* NUMBER_FIELD_DISCRIMINANT_NONZERO), so for z IN K_R the system M t =      *)
(* (z(e_i)) has a solution t, by the adjugate (COMPLEX_MATRIX_SOLVE, from    *)
(* RING_DET_ADJUGATE_ROWS). The solution is real: conjugation of the         *)
(* embeddings permutes the rows of M and the entries z(e_i) by conjugating   *)
(* them, so cnj o t is a solution too, and M is injective                    *)
(* (RING_DET_DEPENDENT_COLUMNS). Then y = sum floor(t_j) w_j IN O_k has      *)
(* |z(e_i) - e_i(y)| <= sum_j |e_i(w_j)| (INFINITE_ADELE_LATTICE, the        *)
(* covering half of Neukirch, ch. I, (5.2): the image of O_k is a complete   *)
(* lattice in K_R). Given an adele (a_inf, a_f), first a_f - x0 is integral  *)
(* for some x0 IN k (FINITE_ADELE_APPROXIMATION), then a_inf - x0 lies       *)
(* within that distance of some y IN O_k, and y is integral at every finite  *)
(* place, so (a_inf, a_f) - (x0 + y) lies in the compact set of the pairs    *)
(* of a z with |z g| <= R for all g and an integral adele                    *)
(* (ADELE_RING_COMPACT_COVER). The quotient topology on the cosets of k in   *)
(* the additive group of the adeles is then the continuous image of this     *)
(* compact set.                                                              *)
(* ------------------------------------------------------------------------- *)

let INFINITE_ADELE_LATTICE = prove
 (`!k:A ring.
        number_field k
        ==> ?R. !z. z IN ring_carrier(infinite_adele_ring k)
                    ==> ?y. y IN ring_carrier(ring_of_integers k) /\
                            !g. g IN complex_embeddings k
                                ==> norm(z g - g y) <= R`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `w:num->A` o MATCH_MP RING_OF_INTEGERS_FREE) THEN
  ABBREV_TAC
   `n = extension_degree (subfield_generated k {},k:A ring) I` THEN
  MP_TAC(ISPEC `k:A ring` COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_SIZE_INDEX) THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->A->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!j. j < n ==> (w:num->A) j IN ring_carrier k` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [free_basis] o
      check (free_in `w:num->A` o concl)) THEN
    MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < n /\ j < n /\ (e:num->A->complex) i = e j ==> i = j`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_det complex_ring {i | i < n}
       (\i j. (e:num->A->complex) i ((w:num->A) j)) = Cx(&0))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `n:num`; `w:num->A`; `e:num->A->complex`]
      NUMBER_FIELD_DISCRIMINANT_EMBEDDINGS) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_DISCRIMINANT_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    UNDISCH_TAC
     `ring_det complex_ring {i | i < n}
       (\i j. (e:num->A->complex) i ((w:num->A) j)) pow 2 =
      Cx(real_of_int(number_field_discriminant (k:A ring)))` THEN
    ASM_REWRITE_TAC[COMPLEX_POW_ZERO; ARITH_EQ; CX_INJ] THEN
    REWRITE_TAC[GSYM REAL_OF_INT_CLAUSES] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(number_field_discriminant (k:A ring) = &0)` THEN
    REWRITE_TAC[int_eq; int_of_num_th] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC
   `sum {i | i < n}
        (\i. sum {j | j < n}
                 (\j. norm((e:num->A->complex) i ((w:num->A) j))))` THEN
  X_GEN_TAC `z:(A->complex)->complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`{i:num | i < n}`;
                 `\i j. (e:num->A->complex) i ((w:num->A) j)`;
                 `\i. (z:(A->complex)->complex) ((e:num->A->complex) i)`]
    COMPLEX_MATRIX_SOLVE) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `t:num->complex`) THEN
  SUBGOAL_THEN
   `!i. ?i'. i < n
             ==> i' < n /\
                 (e:num->A->complex) i' =
                 RESTRICTION (ring_carrier k) (cnj o e i)`
  MP_TAC THENL
   [X_GEN_TAC `i:num` THEN ASM_CASES_TAC `i < (n:num)` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `RESTRICTION (ring_carrier k) (cnj o (e:num->A->complex) i) IN
      complex_embeddings k`
    MP_TAC THENL [ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ]; ALL_TAC] THEN
    ASM_SMT_TAC[];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `p:num->num`)] THEN
  SUBGOAL_THEN
   `!i j. i < n /\ j < n
          ==> (e:num->A->complex) (p i) ((w:num->A) j) = cnj(e i (w j))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION; o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> (z:(A->complex)->complex) ((e:num->A->complex) (p i)) =
            cnj(z (e i))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `(z:(A->complex)->complex) IN
                 ring_carrier(infinite_adele_ring k)` THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> vsum {j | j < n}
             (\j. (e:num->A->complex) i ((w:num->A) j) *
                  cnj((t:num->complex) j)) =
            (z:(A->complex)->complex) (e i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(p:num->num) i` o check
     (free_in `t:num->complex` o concl)) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o AP_TERM `cnj`) THEN
    ASM_SIMP_TAC[CNJ_VSUM; FINITE_NUMSEG_LT; CNJ_MUL; CNJ_CNJ] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC VSUM_EQ THEN
    ASM_SIMP_TAC[IN_ELIM_THM; CNJ_CNJ; RESTRICTION; o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. j < n ==> real((t:num->complex) j)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_CNJ] THEN
    MP_TAC(ISPECL [`complex_ring`; `{i:num | i < n}`;
                   `\i j. (e:num->A->complex) i ((w:num->A) j)`;
                   `\j. cnj((t:num->complex) j) - t j`]
      RING_DET_DEPENDENT_COLUMNS) THEN
    ASM_SIMP_TAC[FIELD_COMPLEX_RING; FIELD_IMP_INTEGRAL_DOMAIN;
                 FINITE_NUMSEG_LT; COMPLEX_RING_CLAUSES; COMPLEX_RING_SUM;
                 IN_UNIV; IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `!i. i < n
          ==> vsum {j | j < n}
               (\j. (e:num->A->complex) i ((w:num->A) j) *
                    (cnj((t:num->complex) j) - t j)) = Cx(&0)`
    (fun th -> REWRITE_TAC[th]) THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_SUB_LDISTRIB] THEN
      ASM_SIMP_TAC[VSUM_SUB; FINITE_NUMSEG_LT; COMPLEX_SUB_REFL];
      REWRITE_TAC[NOT_EXISTS_THM; COMPLEX_SUB_0] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m j. j < n
          ==> ring_mul k (ring_of_int k m) ((w:num->A) j) IN
              ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `ring_of_int (k:A ring) m`;
                   `(w:num->A) j`] RING_MUL) THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[RING_OF_INT_IN_RING_OF_INTEGERS] THEN
    UNDISCH_TAC
     `free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n
                 (w:num->A)` THEN
    REWRITE_TAC[free_basis] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `ring_sum k {j | j < n}
     (\j. ring_mul k
           (ring_of_int k (int_of_real(floor(Re((t:num->complex) j)))))
                     ((w:num->A) j))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `{j:num | j < n}`;
      `\j. ring_mul k
            (ring_of_int k (int_of_real(floor(Re((t:num->complex) j)))))
                      ((w:num->A) j)`] RING_SUM_RING_OF_INTEGERS) THEN
    ASM_SIMP_TAC[IN_ELIM_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[RING_SUM];
    ALL_TAC] THEN
  X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o C MP (ASSUME
   `(g:A->complex) IN complex_embeddings k`) o SPEC `g:A->complex` o
   check (fun th -> is_forall(concl th) &&
                    free_in `complex_embeddings (k:A ring)` (concl th) &&
                    free_in `e:num->A->complex` (concl th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (SUBST_ALL_TAC o SYM))) THEN
  SUBGOAL_THEN `ring_homomorphism(k,complex_ring) ((e:num->A->complex) i)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(e:num->A->complex) i IN complex_embeddings k` THEN
    SIMP_TAC[complex_embeddings; IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_INT o
    check (fun th -> concl th =
     `ring_homomorphism(k,complex_ring) ((e:num->A->complex) i)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[ring_homomorphism; COMPLEX_RING_CLAUSES] o
    check (fun th -> concl th =
     `ring_homomorphism(k,complex_ring) ((e:num->A->complex) i)`)) THEN
  SUBGOAL_THEN
   `(e:num->A->complex) i
     (ring_sum k {j | j < n}
       (\j. ring_mul k
             (ring_of_int k (int_of_real(floor(Re((t:num->complex) j)))))
             ((w:num->A) j))) =
    vsum {j | j < n} (\j. Cx(floor(Re(t j))) * e i (w j))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`\j. ring_mul k
           (ring_of_int k (int_of_real(floor(Re((t:num->complex) j)))))
           ((w:num->A) j)`; `{j:num | j < n}`]
     (MATCH_MP RING_HOMOMORPHISM_SUM (ASSUME
       `ring_homomorphism(k,complex_ring) ((e:num->A->complex) i)`))) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL; RING_OF_INT] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[COMPLEX_RING_SUM; FINITE_NUMSEG_LT; o_DEF] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_OF_INT; COMPLEX_RING_OF_INT] THEN
    SIMP_TAC[REAL_OF_INT_OF_REAL; FLOOR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:(A->complex)->complex) ((e:num->A->complex) i) =
    vsum {j | j < n} (\j. e i ((w:num->A) j) * (t:num->complex) j)`
  SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM VSUM_SUB; FINITE_NUMSEG_LT] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {j | j < n} (\j. norm((e:num->A->complex) i ((w:num->A) j)))` THEN
  CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) VSUM_NORM o lhand o snd) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_TRANS) THEN
    MATCH_MP_TAC SUM_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(e:num->A->complex) i ((w:num->A) j) * (t:num->complex) j -
      Cx(floor(Re(t j))) * e i (w j) =
      Cx(Re(t j) - floor(Re(t j))) * e i (w j)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `(t:num->complex) j = Cx(Re(t j))` MP_TAC THENL
       [ASM_SMT_TAC[REAL]; ALL_TAC] THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV)
        [th]) THEN
      REWRITE_TAC[CX_SUB] THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      MP_TAC(SPEC `Re((t:num->complex) j)` FLOOR) THEN REAL_ARITH_TAC];
    MP_TAC(ISPECL
     [`{i:num}`; `{i:num | i < n}`;
      `\i. sum {j | j < n} (\j. norm((e:num->A->complex) i ((w:num->A) j)))`]
     SUM_SUBSET_SIMPLE) THEN
    ASM_SIMP_TAC[SUM_SING; FINITE_NUMSEG_LT; SING_SUBSET; EMPTY_SUBSET;
                 IN_ELIM_THM;
                 SUM_POS_LE; NORM_POS_LE]]);;

let ADELE_RING_COMPACT_COVER = prove
 (`!k:A ring.
        number_field k
        ==> ?c. compact_in (adele_topology k) c /\
                !a. a IN ring_carrier(adele_ring k)
                    ==> ?x. x IN ring_carrier k /\
                            ring_sub (adele_ring k) a (adele_map k x) IN c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` INFINITE_ADELE_LATTICE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `R:real`) THEN
  EXISTS_TAC
   `{z | z IN ring_carrier(infinite_adele_ring k) /\
         !g. g IN complex_embeddings k
             ==> norm((z:(A->complex)->complex) g) <= R} CROSS
    integral_finite_adeles(ring_of_integers k)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[adele_topology; COMPACT_IN_CROSS] THEN REPEAT DISJ2_TAC THEN
    REWRITE_TAC[COMPACT_IN_INFINITE_ADELE_BOX] THEN
    MATCH_MP_TAC COMPACT_IN_INTEGRAL_FINITE_ADELES THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; IN_CROSS] THEN
  MAP_EVERY X_GEN_TAC
   [`a1:(A->complex)->complex`;
    `a2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                 `a2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
    FINITE_ADELE_APPROXIMATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`]
    RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `ring_sub (infinite_adele_ring k) a1 (infinite_adele_map k (x0:A))` o
   check (free_in `R:real` o concl)) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  EXISTS_TAC `ring_add k x0 y:A` THEN ASM_SIMP_TAC[RING_ADD] THEN
  REWRITE_TAC[ring_sub; adele_map; PROD_RING] THEN
  REWRITE_TAC[GSYM ring_sub] THEN
  REWRITE_TAC[IN_CROSS] THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_ADD];
      ALL_TAC] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:A->complex`) THEN
    ASM_REWRITE_TAC[INFINITE_ADELE_RING_SUB; infinite_adele_map] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    UNDISCH_TAC `(g:A->complex) IN complex_embeddings k` THEN
    REWRITE_TAC[complex_embeddings; IN_ELIM_THM; ring_homomorphism;
                COMPLEX_RING_CLAUSES] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `x:real = y ==> x <= r ==> y <= r`) THEN
    AP_TERM_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(ISPEC `ring_of_integers(k:A ring)` INTEGRAL_FINITE_ADELES_SUBRING) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `finite_adele_map (ring_of_integers k,k) I (y:A) IN
    integral_finite_adeles (ring_of_integers k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_ADELE_MAP_INTEGRAL; IMAGE_I]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (finite_adele_ring (ring_of_integers k)) a2
     (finite_adele_map (ring_of_integers k,k) I (ring_add k x0 y)) =
    ring_sub (finite_adele_ring (ring_of_integers k))
     (ring_sub (finite_adele_ring (ring_of_integers k)) a2
       (finite_adele_map (ring_of_integers k,k) I x0))
     (finite_adele_map (ring_of_integers k,k) I (y:A))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `finite_adele_map (ring_of_integers k,k) I (ring_add k x0 y) =
      ring_add (finite_adele_ring (ring_of_integers k))
       (finite_adele_map (ring_of_integers k,k) I x0)
       (finite_adele_map (ring_of_integers k,k) I (y:A))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_ADD]; ALL_TAC] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_sub (R:C ring) a (ring_add R x y) =
      ring_sub R (ring_sub R a x) y`) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[]]);;
