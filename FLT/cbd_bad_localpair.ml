(* ========================================================================= *)
(* cbd_bad_localpair.ml -- the abstract cyclic pair of local fields and its  *)
(* instance at a non-split place (the matching functions at the non-split    *)
(* bad places of GL2; Langlands-Tunnell; definitions: FLT/cbd_bad_defs.ml).  *)
(*                                                                           *)
(* The eight main theorems.                                                  *)
(*                                                                           *)
(*   LOCAL_FIELD_ABSOLUTE_VALUE_UNIFORMIZER                                  *)
(*       For a local field k (ANT/local_fields.ml) with a nonarchimedean     *)
(*       absolute value f whose unit ball is local_integers k                *)
(*       (local_field_absolute_value k f) and a uniformizer t: 0 < f t < 1,  *)
(*       f x = f t zpow (local_valuation k x) for x <> 0, f x < 1 iff        *)
(*       f x <= f t, and local_maximal_ideal k = {x | f x < 1}.              *)
(*   LOCAL_FIELD_ABSOLUTE_VALUE_TOPOLOGY                                     *)
(*       The metric of f is complete, its closed unit ball is compact, and   *)
(*       its topology makes k a Hausdorff, locally compact, second           *)
(*       countable topological ring.                                         *)
(*   LOCAL_FIELD_GL2_TOPOLOGY                                                *)
(*       GL2(k) is a Hausdorff, locally compact, second countable            *)
(*       topological group; GL2(local_integers k) is a compact open          *)
(*       subgroup; the compact open subgroups are a base of neighbourhoods   *)
(*       of the identity.                                                    *)
(*   LOCAL_CYCLIC_PAIR_FIELDS                                                *)
(*       For local_cyclic_pair (rk,fk) (rl,fl) j s n: both fields have       *)
(*       characteristic 0, j is a monomorphism, s generates the Galois       *)
(*       group, is a ring automorphism of rl of order dividing n, is not     *)
(*       the identity, and its fixed points are the image of j.              *)
(*   LOCAL_CYCLIC_PAIR_ABSOLUTE_VALUES                                       *)
(*       fl o s = fl on rl; fl o j = fk rpow c for some c > 0; s is          *)
(*       continuous, j is an embedding with closed image.                    *)
(*   LOCAL_CYCLIC_PAIR_GL2                                                   *)
(*       The same for the maps of GL2 induced by s and j, and: the twisted   *)
(*       centralizers are closed subgroups.                                  *)
(*   LOCAL_CYCLIC_PAIR_COMPLETION_FIBRE                                      *)
(*       For number fields k, l, a Galois extension h : k -> l of prime      *)
(*       degree, sg <> 1 in its Galois group and a nonzero prime v of k      *)
(*       with exactly one prime w of l above it (ramified or not): the       *)
(*       completion K_v and the fibre ring completion_fibre (k,l) h v, with  *)
(*       completion_fibre_hom and with sigma_tensor (k,l) h v sg made the    *)
(*       identity off the fibre, are a local cyclic pair for suitable        *)
(*       absolute values, whose topologies are the adic topology of K_v and  *)
(*       the product topology of the fibre.                                  *)
(*   ARE_MATCHING_ON_EQ_ON_CARRIER                                           *)
(*       are_matching_on (FLT/archadelic.ml) depends on the map s only       *)
(*       through its values on the carrier of rl.                            *)
(*                                                                           *)
(* Proofs. The powers: DVR_ABSOLUTE_VALUE_UNIFORMIZER_ZPOW                   *)
(* (FLT/localfield_cyclo.ml) at the ring local_integers k. The topology:     *)
(* the function g = c zpow --(local_valuation k) (c = 1 / f t) agrees with   *)
(* f on the carrier, so the two metrics have the same topology, balls and    *)
(* Cauchy sequences (CBDLOC_METRIC_EQ_ON_MSPACE), and for g the theorems of  *)
(* FLT/localfield_topology.ml apply. GL2: FLT/gltopology.ml and              *)
(* FLT/adele_gltopology.ml, with GL_N of a subring                           *)
(* (CBDLOC_GENERAL_LINEAR_GROUP_SUBRING). The pair: Galois theory of a       *)
(* group of prime order (Library/galois.ml); fl o s and fl o j are again     *)
(* absolute values with unit ball the local integers (the integers of rl     *)
(* are the integral closure of those of rk, LOCAL_FIELD_FINITE_EXTENSION),   *)
(* and two such absolute values on one field are powers of each other; an    *)
(* isometric ring homomorphism is an embedding; the image of j is the set    *)
(* of fixed points of s, hence closed. The instance: K_v is a local field    *)
(* (NUMBER_FIELD_ADIC_COMPLETION_LOCAL, LOCAL_FIELD_FRACTION_RING) with the  *)
(* absolute value 2 zpow --valuation of adic_completion_field_topology       *)
(* (DEDEKIND_ADIC_COMPLETION_FIELD_TOPOLOGY); the fibre is the product ring  *)
(* over {w}, isomorphic to L_w by the projection, which carries the          *)
(* absolute value and both topologies; the decomposition group of w is the   *)
(* whole Galois group and is isomorphic to the Galois group of L_w over K_v  *)
(* (NUMBER_FIELD_DECOMPOSITION_LOCAL_GALOIS_GROUP, work/                     *)
(* localfield_galois.ml), so the fibre has [l:k] automorphisms over K_v and  *)
(* is Galois (GALOIS_EXTENSION_EQ_CARD, ISOMORPHIC_GALOIS_GROUPS), also      *)
(* when w is ramified; sigma_tensor is a ring automorphism of the fibre      *)
(* (SIGMA_TENSOR_RING_HOMOMORPHISM, SIGMA_TENSOR_COMPOSE, SIGMA_TENSOR_I of  *)
(* FLT/orbscalar.ml and FLT/twistedsum.ml) that acts at w by the             *)
(* completion of sg (FINITE_ADELE_GALOIS_COMPONENT). The model is the        *)
(* unramified statement EXISTS_EXTENSION_ALGEQUIV_ADICCOMPLETION_OF_ISFIELD_ *)
(* TENSOR of FLT/basechangeinert.ml.                                         *)
(*                                                                           *)
(* The first section has general lemmas: CBDLOC_METRIC_EQ_ON_MSPACE,         *)
(* CBDLOC_HOMEOMORPHIC_MAP_PRODUCT_PROJECTION_SING,                          *)
(* CBDLOC_TOPOLOGY_EQ_HOMEOMORPHIC_MAP, CBDLOC_EMBEDDING_MAP_LEFT_INVERSE;   *)
(* CBDLOC_RPOW_LT2_EQ; CBDLOC_ABSOLUTE_VALUE_METRIC_EQ,                      *)
(* CBDLOC_MTOPOLOGY_ABSOLUTE_VALUE_RPOW,                                     *)
(* CBDLOC_EMBEDDING_MAP_ABSOLUTE_VALUE_ISOMETRY                              *)
(* (CBDLOC_MCBALL_ABSOLUTE_VALUE_METRIC_0 repeats                            *)
(* MCBALL_ABSOLUTE_VALUE_METRIC_0 of ANT/absolute_values.ml, which is not    *)
(* loaded here); CBDLOC_GENERAL_LINEAR_GROUP_SUBRING,                        *)
(* CBDLOC_ITER_RING_MATRIX_MAP, CBDLOC_GENERAL_LINEAR_GROUP_FIXED_SUBFIELD;  *)
(* CBDLOC_EMBEDDING_MAP_GENERAL_LINEAR_MATRIX_MAP, CBDLOC_SIGMA_NORM_POW_EQ, *)
(* CBDLOC_IS_TWISTED_ORBITAL_INTEGRAL_ON_EQ.                                 *)
(* CBDLOC_GALOIS_GROUP_IMAGE_PRIME_FIBRE is a copy of                        *)
(* GALOIS_GROUP_IMAGE_PRIME_FIBRE of FLT/basechangeinert.ml, which is not    *)
(* under the needs lines of this file.                                       *)
(* ========================================================================= *)

let cbd_bad_localpair_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_bad_defs.ml";;
type_invention_error := false;;
needs "ANT/local_extensions.ml";;
type_invention_error := false;;
needs "FLT/twistedsum.ml";;
type_invention_error := true;;

let cbd_bad_localpair_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Metrics that agree on the space.                                          *)
(* ------------------------------------------------------------------------- *)

let CBDLOC_METRIC_EQ_ON_MSPACE = prove
 (`!(m1:A metric) (m2:A metric).
        mspace m1 = mspace m2 /\
        (!x y. x IN mspace m1 /\ y IN mspace m1
               ==> mdist m1 (x,y) = mdist m2 (x,y))
        ==> mtopology m1 = mtopology m2 /\
            (!x r. mball m1 (x,r) = mball m2 (x,r)) /\
            (!x r. mcball m1 (x,r) = mcball m2 (x,r)) /\
            (!s. cauchy_in m1 s <=> cauchy_in m2 s) /\
            (mcomplete m1 <=> mcomplete m2)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!(x:A) r. mball m1 (x,r) = mball m2 (x,r)` ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:A`; `r:real`] THEN
    REWRITE_TAC[EXTENSION; IN_MBALL] THEN X_GEN_TAC `b:A` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(a:A) IN mspace m2` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(b:A) IN mspace m2` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!(x:A) r. mcball m1 (x,r) = mcball m2 (x,r)` ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:A`; `r:real`] THEN
    REWRITE_TAC[EXTENSION; IN_MCBALL] THEN X_GEN_TAC `b:A` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(a:A) IN mspace m2` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(b:A) IN mspace m2` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `mtopology (m1:A metric) = mtopology m2` ASSUME_TAC THENL
   [REWRITE_TAC[TOPOLOGY_EQ; OPEN_IN_MTOPOLOGY] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!s:num->A. cauchy_in m1 s <=> cauchy_in m2 s` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[cauchy_in] THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `!n. (s:num->A) n IN mspace m2` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[mcomplete]);;

(* ------------------------------------------------------------------------- *)
(* The metric of an absolute value depends on its values on the carrier      *)
(* only, as far as the topology, the closed balls and completeness go;       *)
(* the closed balls around 0.                                                *)
(* ------------------------------------------------------------------------- *)

let CBDLOC_ABSOLUTE_VALUE_METRIC_EQ = prove
 (`!(k:A ring) (f:A->real) (g:A->real).
        field k /\ absolute_value k f /\
        (!x. x IN ring_carrier k ==> g x = f x)
        ==> mtopology(absolute_value_metric k g) =
            mtopology(absolute_value_metric k f) /\
            (!x r. mcball (absolute_value_metric k g) (x,r) =
                   mcball (absolute_value_metric k f) (x,r)) /\
            (mcomplete (absolute_value_metric k g) <=>
             mcomplete (absolute_value_metric k f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `absolute_value (k:A ring) (g:A->real)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `g:A->real`; `f:A->real`]
      ABSOLUTE_VALUE_EQ) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`absolute_value_metric (k:A ring) (g:A->real)`;
                 `absolute_value_metric (k:A ring) (f:A->real)`]
        CBDLOC_METRIC_EQ_ON_MSPACE) THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_METRIC_FIELD] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB]; SIMP_TAC[]]);;

let CBDLOC_MCBALL_ABSOLUTE_VALUE_METRIC_0 = prove
 (`!(k:A ring) (f:A->real) r.
        field k /\ absolute_value k f
        ==> mcball (absolute_value_metric k f) (ring_0 k,r) =
            {x | x IN ring_carrier k /\ f x <= r}`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[EXTENSION; IN_MCBALL; IN_ELIM_THM; ABSOLUTE_VALUE_METRIC_FIELD] THEN
  X_GEN_TAC `x:A` THEN REWRITE_TAC[RING_0] THEN
  ASM_CASES_TAC `(x:A) IN ring_carrier k` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `ring_0 k:A`; `x:A`]
    ABSOLUTE_VALUE_SUB) THEN
  ASM_SIMP_TAC[RING_0; RING_SUB_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* Powers of an absolute value give the same topology.                       *)
(* ------------------------------------------------------------------------- *)

let CBDLOC_RPOW_LT2_EQ = prove
 (`!a b c. &0 <= a /\ &0 <= b /\ &0 < c
           ==> (a rpow c < b rpow c <=> a < b)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[REAL_NOT_LT] THEN
    DISCH_TAC THEN MATCH_MP_TAC RPOW_LE2 THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    DISCH_TAC THEN MATCH_MP_TAC RPOW_LT2 THEN ASM_REWRITE_TAC[]]);;

let CBDLOC_MTOPOLOGY_ABSOLUTE_VALUE_RPOW = prove
 (`!(k:A ring) (f:A->real) (g:A->real) c.
        field k /\ absolute_value k f /\ absolute_value k g /\ &0 < c /\
        (!x. x IN ring_carrier k ==> g x = f x rpow c)
        ==> mtopology(absolute_value_metric k g) =
            mtopology(absolute_value_metric k f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[TOPOLOGY_EQ; OPEN_IN_MTOPOLOGY] THEN
  X_GEN_TAC `u:A->bool` THEN ASM_SIMP_TAC[ABSOLUTE_VALUE_METRIC_FIELD] THEN
  ASM_CASES_TAC `(u:A->bool) SUBSET ring_carrier k` THEN ASM_REWRITE_TAC[] THEN
  EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `r rpow (inv c)`; EXISTS_TAC `r rpow c`] THEN
  ASM_SIMP_TAC[RPOW_POS_LT] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
    SUBSET_TRANS)) THEN
  REWRITE_TAC[SUBSET; IN_MBALL] THEN ASM_SIMP_TAC[ABSOLUTE_VALUE_METRIC_FIELD] THEN
  X_GEN_TAC `y:A` THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_SUB] THENL
   [SUBGOAL_THEN `r = (r rpow (inv c)) rpow c` SUBST1_TAC THENL
     [ASM_SIMP_TAC[RPOW_RPOW; REAL_LT_IMP_LE; REAL_MUL_LINV;
                   REAL_LT_IMP_NZ; RPOW_POW; REAL_POW_1];
      ALL_TAC] THEN
    MATCH_MP_TAC RPOW_LT2 THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[ABSOLUTE_VALUE_POS; RING_SUB];
    MP_TAC(SPECL [`(f:A->real)(ring_sub k x y)`; `r:real`; `c:real`]
      CBDLOC_RPOW_LT2_EQ) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[ABSOLUTE_VALUE_POS; RING_SUB]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_binary "real_lt" o concl)) THEN
    ASM_SIMP_TAC[RING_SUB]]);;

(* An isometric ring homomorphism of fields with absolute values is an       *)
(* embedding.                                                                *)

let CBDLOC_EMBEDDING_MAP_ABSOLUTE_VALUE_ISOMETRY = prove
 (`!(k:A ring) (l:B ring) (j:A->B) (f:A->real) (g:B->real).
        field k /\ field l /\ ring_homomorphism (k,l) j /\
        absolute_value k f /\ absolute_value l g /\
        (!x. x IN ring_carrier k ==> g(j x) = f x)
        ==> embedding_map (mtopology(absolute_value_metric k f),
                           mtopology(absolute_value_metric l g)) j`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ISOMETRY_IMP_EMBEDDING_MAP THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_METRIC_FIELD; SUBSET; FORALL_IN_IMAGE] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_SUB th); RING_SUB]));;

(* ------------------------------------------------------------------------- *)
(* The product topology over one index; topologies with a common             *)
(* homeomorphism; embeddings from a continuous left inverse.                 *)
(* ------------------------------------------------------------------------- *)

let CBDLOC_HOMEOMORPHIC_MAP_PRODUCT_PROJECTION_SING = prove
 (`!(tops:K->A topology) k.
        homeomorphic_map (product_topology {k} tops,tops k) (\x. x k)`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC BIJECTIVE_OPEN_IMP_HOMEOMORPHIC_MAP THEN
  SIMP_TAC[CONTINUOUS_MAP_PRODUCT_PROJECTION; IN_SING;
           OPEN_MAP_PRODUCT_PROJECTION] THEN
  REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; IMAGE_PROJECTION_CARTESIAN_PRODUCT;
              CARTESIAN_PRODUCT_EQ_EMPTY; IN_SING; UNWIND_THM2; o_THM] THEN
  CONJ_TAC THENL [MESON_TAC[]; REPEAT GEN_TAC] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP CARTESIAN_PRODUCT_EQ_MEMBERS_EQ) THEN
  SET_TAC[]);;

let CBDLOC_TOPOLOGY_EQ_HOMEOMORPHIC_MAP = prove
 (`!(top1:A topology) (top2:A topology) (top':B topology) f.
        homeomorphic_map (top1,top') f /\ homeomorphic_map (top2,top') f /\
        topspace top1 = topspace top2
        ==> top1 = top2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[TOPOLOGY_EQ] THEN
  X_GEN_TAC `u:A->bool` THEN
  MP_TAC(ISPECL [`f:A->B`; `top1:A topology`; `top':B topology`;
                 `u:A->bool`] HOMEOMORPHIC_MAP_OPENNESS_EQ) THEN
  MP_TAC(ISPECL [`f:A->B`; `top2:A topology`; `top':B topology`;
                 `u:A->bool`] HOMEOMORPHIC_MAP_OPENNESS_EQ) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC TAUT);;

let CBDLOC_EMBEDDING_MAP_LEFT_INVERSE = prove
 (`!(top:A topology) (top':B topology) f g.
        continuous_map (top,top') f /\
        continuous_map (subtopology top' (IMAGE f (topspace top)),top) g /\
        (!x. x IN topspace top ==> g(f x) = x)
        ==> embedding_map (top,top') f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[embedding_map; HOMEOMORPHIC_MAP_MAPS] THEN
  EXISTS_TAC `g:B->A` THEN
  ASM_REWRITE_TAC[homeomorphic_maps; CONTINUOUS_MAP_IN_SUBTOPOLOGY;
                  SUBSET_REFL; TOPSPACE_SUBTOPOLOGY; IN_INTER; IN_IMAGE] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: GL_N of a subring.                                        *)
(* ------------------------------------------------------------------------- *)

let CBDLOC_GENERAL_LINEAR_GROUP_SUBRING = prove
 (`!(r:A ring) s.
        s subring_of r
        ==> group_carrier(general_linear_group(subring_generated r s)
                          :(A^N^N)group)
            subgroup_of general_linear_group r /\
            group_carrier(general_linear_group(subring_generated r s)
                          :(A^N^N)group) =
            {g | g IN group_carrier(general_linear_group r) /\
                 !i j. 1 <= i /\ i <= dimindex(:N) /\
                       1 <= j /\ j <= dimindex(:N)
                       ==> g$i$j IN s /\ (ring_matrix_inv r g)$i$j IN s}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING) THEN
  MP_TAC(ISPECL [`subring_generated (r:A ring) s`; `r:A ring`; `\x:A. x`]
    (INST_TYPE [`:N`,`:N`] GROUP_MONOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
  REWRITE_TAC[RING_MONOMORPHISM_INCLUSION] THEN
  SUBGOAL_THEN `ring_matrix_map (\x:A. x) = (\m:A^N^N. m)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; RING_MATRIX_MAP_ID]; ALL_TAC] THEN
  REWRITE_TAC[group_monomorphism] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM IMAGE_ID] THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC
     `general_linear_group (subring_generated (r:A ring) s):(A^N^N)group` THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `g:A^N^N` THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `g:A^N^N` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o SPEC `g:A^N^N` o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`general_linear_group (subring_generated (r:A ring) s):(A^N^N)group`;
      `g:A^N^N`] GROUP_INV) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(g:A^N^N) IN
      group_carrier(general_linear_group (subring_generated (r:A ring) s))`
    THEN
    ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix r (g:A^N^N) /\ ring_unit r (ring_matrix_det r g)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(g:A^N^N) IN group_carrier(general_linear_group r)` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (subring_generated (r:A ring) s) (g:A^N^N) /\
    ring_matrix (subring_generated (r:A ring) s) (ring_matrix_inv r g:A^N^N)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ring_matrix] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `ring_matrix_det (subring_generated (r:A ring) s) (g:A^N^N) =
    ring_matrix_det r g /\
    ring_matrix_det (subring_generated (r:A ring) s)
      (ring_matrix_inv r g:A^N^N) =
    ring_matrix_det r (ring_matrix_inv r g)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`subring_generated (r:A ring) s`; `r:A ring`;
                     `\x:A. x`; `g:A^N^N`] RING_MATRIX_DET_MAP);
      MP_TAC(ISPECL [`subring_generated (r:A ring) s`; `r:A ring`;
                     `\x:A. x`; `ring_matrix_inv r g:A^N^N`]
        RING_MATRIX_DET_MAP)] THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION; RING_MATRIX_MAP_ID] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated (r:A ring) s`; `g:A^N^N`]
    RING_MATRIX_DET) THEN
  MP_TAC(ISPECL [`subring_generated (r:A ring) s`;
                 `ring_matrix_inv r g:A^N^N`] RING_MATRIX_DET) THEN
  ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; RING_MATRIX_DET_INV]);;

(* Iterates of the entrywise map; the matrices fixed by an endomorphism      *)
(* whose fixed points are the image of a subfield.                           *)

let CBDLOC_ITER_RING_MATRIX_MAP = prove
 (`!(s:A->A) n (g:A^N^M).
        ITER n (ring_matrix_map s) g = ring_matrix_map (ITER n s) g`,
  GEN_TAC THEN INDUCT_TAC THEN GEN_TAC THEN ASM_REWRITE_TAC[ITER] THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; ITER]);;

let CBDLOC_GENERAL_LINEAR_GROUP_FIXED_SUBFIELD = prove
 (`!(k:A ring) (l:B ring) (j:A->B) (s:B->B).
        field k /\ field l /\ ring_monomorphism (k,l) j /\
        ring_homomorphism (l,l) s /\
        (!x. x IN ring_carrier l
             ==> (s x = x <=> ?a. a IN ring_carrier k /\ x = j a))
        ==> !g:B^N^N.
                g IN group_carrier(general_linear_group l)
                ==> (ring_matrix_map s g = g <=>
                     ?c:A^N^N. c IN group_carrier(general_linear_group k) /\
                               g = ring_matrix_map j c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  X_GEN_TAC `g:B^N^N` THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN
     `!i j'. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j' /\ j' <= dimindex(:N)
             ==> ?a. a IN ring_carrier k /\ (g:B^N^N)$i$j' = (j:A->B) a`
    MP_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(g:B^N^N)$i$j'` o
        check (is_forall o concl)) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[ring_matrix]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_X_ASSUM(MP_TAC o AP_TERM `\m:B^N^N. m$i$j'`) THEN
      ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT];
      ALL_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
    REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `a:num->num->A` THEN DISCH_TAC THEN
    EXISTS_TAC `(lambda i j'. (a:num->num->A) i j'):A^N^N` THEN
    SUBGOAL_THEN
     `ring_matrix k ((lambda i j'. (a:num->num->A) i j'):A^N^N) /\
      (g:B^N^N) = ring_matrix_map (j:A->B) (lambda i j'. a i j')`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[ring_matrix; CART_EQ; RING_MATRIX_MAP_COMPONENT;
                   LAMBDA_BETA];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[FIELD_UNIT; RING_MATRIX_DET] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `ring_unit l (ring_matrix_det l (g:B^N^N))` THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC
      (LAND_CONV o RAND_CONV o RAND_CONV) [th]) THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MAP; FIELD_UNIT] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0];
    DISCH_THEN(X_CHOOSE_THEN `c:A^N^N` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(j:A->B) x` o
      check (is_forall o concl)) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* Local fields with an absolute value whose unit ball is the ring of        *)
(* local integers: the powers of the value at a uniformizer, the topology.   *)
(* ------------------------------------------------------------------------- *)

let CBDLOC_TOPSPACE_LOCAL_FIELD_ABSOLUTE_VALUE = prove
 (`!(k:A ring) (f:A->real).
        local_field_absolute_value k f
        ==> topspace(mtopology(absolute_value_metric k f)) = ring_carrier k`,
  REWRITE_TAC[local_field_absolute_value] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TOPSPACE_MTOPOLOGY; ABSOLUTE_VALUE_METRIC_FIELD;
               LOCAL_FIELD_IMP_FIELD; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE]);;

let CBDLOC_LOCAL_FIELD_ABSOLUTE_VALUE_ZPOW = prove
 (`!(k:A ring) (f:A->real) t.
        local_field_absolute_value k f /\ local_uniformizer k t
        ==> &0 < f t /\ f t < &1 /\
            (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
                 ==> f x = f t zpow (local_valuation k x))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[local_field_absolute_value; local_uniformizer] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`local_integers (k:A ring)`; `k:A ring`; `I:A->A`;
                 `f:A->real`; `local_maximal_ideal (k:A ring)`; `t:A`]
        DVR_ABSOLUTE_VALUE_UNIFORMIZER_ZPOW) THEN
  REWRITE_TAC[I_THM; IMAGE_I; GSYM local_valuation] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[LOCAL_FIELD_COMPLETE_DVR; FIELD_OF_FRACTIONS_LOCAL_INTEGERS;
               NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE] THEN
  SIMP_TAC[IN_ELIM_THM]);;

let LOCAL_FIELD_ABSOLUTE_VALUE_UNIFORMIZER = prove
 (`!(k:A ring) (f:A->real) t.
        local_field_absolute_value k f /\ local_uniformizer k t
        ==> &0 < f t /\ f t < &1 /\
            (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
                 ==> f x = f t zpow (local_valuation k x)) /\
            (!x. x IN ring_carrier k ==> (f x < &1 <=> f x <= f t)) /\
            ring_carrier(local_integers k) =
            {x | x IN ring_carrier k /\ f x <= &1} /\
            local_maximal_ideal k = {x | x IN ring_carrier k /\ f x < &1}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    CBDLOC_LOCAL_FIELD_ABSOLUTE_VALUE_ZPOW) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  REWRITE_TAC[local_field_absolute_value] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LOCAL_FIELD_IMP_FIELD) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `(f:A->real) t`; `x:A`; `&0:int`]
          ABSOLUTE_VALUE_DISCRETE_STEP) THEN
    ASM_REWRITE_TAC[REAL_ZPOW_0; INT_ADD_LID; REAL_ZPOW_1] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`]
    NONARCHIMEDEAN_ABSOLUTE_VALUE_VALUATION_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier k /\ (f:A->real) x <= &1} =
    ring_carrier(local_integers (k:A ring))`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LOCAL_INTEGERS_SUBRING_GENERATED] THEN
  ASM_SIMP_TAC[MAXIMAL_IDEAL_LOCAL_INTEGERS] THEN
  DISCH_THEN(ACCEPT_TAC o SYM o CONJUNCT2));;

let LOCAL_FIELD_ABSOLUTE_VALUE_TOPOLOGY = prove
 (`!(k:A ring) (f:A->real).
        local_field_absolute_value k f
        ==> field k /\ local_field k /\ nonarchimedean_absolute_value k f /\
            compact_in (mtopology(absolute_value_metric k f))
                       (mcball (absolute_value_metric k f) (ring_0 k,&1)) /\
            mcomplete (absolute_value_metric k f) /\
            topological_ring k (mtopology(absolute_value_metric k f)) /\
            hausdorff_space (mtopology(absolute_value_metric k f)) /\
            locally_compact_space (mtopology(absolute_value_metric k f)) /\
            second_countable (mtopology(absolute_value_metric k f))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [local_field_absolute_value]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LOCAL_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[HAUSDORFF_SPACE_MTOPOLOGY] THEN
  MATCH_MP_TAC(TAUT
   `(a /\ b) /\ (a ==> c /\ d /\ e) ==> a /\ b /\ c /\ d /\ e`) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN
    ASM_SIMP_TAC[TOPOLOGICAL_RING_ABSOLUTE_VALUE;
                 LOCALLY_COMPACT_SPACE_ABSOLUTE_VALUE_COMPACT_UNIT_BALL;
                 SECOND_COUNTABLE_ABSOLUTE_VALUE_COMPACT_UNIT_BALL]] THEN
  MP_TAC(ISPEC `k:A ring` LOCAL_UNIFORMIZER_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `t:A`) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `t:A`]
    CBDLOC_LOCAL_FIELD_ABSOLUTE_VALUE_ZPOW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `g = \x:A. if x = ring_0 k then &0
              else inv((f:A->real) t) zpow --(local_valuation k x)` THEN
  SUBGOAL_THEN
   `!x:A. g x = if x = ring_0 k then &0
                else inv((f:A->real) t) zpow --(local_valuation k x)`
  ASSUME_TAC THENL [EXPAND_TAC "g" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 < inv((f:A->real) t)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INV_1_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier k ==> (g:A->real) x = f x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THENL [ASM_SMT_TAC[ABSOLUTE_VALUE_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ZPOW_INV; REAL_ZPOW_NEG; REAL_INV_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `g:A->real`]
    CBDLOC_ABSOLUTE_VALUE_METRIC_EQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM)
   (CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[GSYM th]) (SUBST1_TAC o SYM))) THEN
  MP_TAC(ISPECL [`local_integers (k:A ring)`; `k:A ring`; `I:A->A`;
                 `local_maximal_ideal (k:A ring)`; `inv((f:A->real) t)`;
                 `g:A->real`] DVR_ABSOLUTE_VALUE_COMPACT_UNIT_BALL) THEN
  MP_TAC(ISPECL [`local_integers (k:A ring)`; `k:A ring`; `I:A->A`;
                 `local_maximal_ideal (k:A ring)`; `inv((f:A->real) t)`;
                 `g:A->real`] DVR_ABSOLUTE_VALUE_UNIT_BALL) THEN
  MP_TAC(ISPECL [`local_integers (k:A ring)`; `k:A ring`; `I:A->A`;
                 `local_maximal_ideal (k:A ring)`; `inv((f:A->real) t)`;
                 `g:A->real`] DVR_ABSOLUTE_VALUE_MCOMPLETE) THEN
  REWRITE_TAC[GSYM local_valuation; IMAGE_I] THEN
  MP_TAC(ISPEC `k:A ring` LOCAL_FIELD_COMPLETE_DVR) THEN
  MP_TAC(ISPEC `k:A ring` FIELD_OF_FRACTIONS_LOCAL_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN STRIP_TAC THEN DISCH_TAC THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* GL2 of a local field with an absolute value.                              *)
(* ------------------------------------------------------------------------- *)

let LOCAL_FIELD_GL2_TOPOLOGY = prove
 (`!(k:A ring) (f:A->real).
        local_field_absolute_value k f
        ==> topological_group (general_linear_group k:(A^2^2)group)
              (general_linear_topology k
                 (mtopology(absolute_value_metric k f))) /\
            hausdorff_space
              (general_linear_topology k
                 (mtopology(absolute_value_metric k f)):(A^2^2)topology) /\
            locally_compact_space
              (general_linear_topology k
                 (mtopology(absolute_value_metric k f)):(A^2^2)topology) /\
            second_countable
              (general_linear_topology k
                 (mtopology(absolute_value_metric k f)):(A^2^2)topology) /\
            group_carrier(general_linear_group(local_integers k)
                          :(A^2^2)group) subgroup_of
              (general_linear_group k:(A^2^2)group) /\
            open_in (general_linear_topology k
                       (mtopology(absolute_value_metric k f)))
              (group_carrier(general_linear_group(local_integers k)
                             :(A^2^2)group)) /\
            compact_in (general_linear_topology k
                          (mtopology(absolute_value_metric k f)))
              (group_carrier(general_linear_group(local_integers k)
                             :(A^2^2)group)) /\
            (!v. open_in (general_linear_topology k
                            (mtopology(absolute_value_metric k f))) v /\
                 group_id(general_linear_group k:(A^2^2)group) IN v
                 ==> ?u. u subgroup_of (general_linear_group k:(A^2^2)group) /\
                         open_in (general_linear_topology k
                                    (mtopology(absolute_value_metric k f)))
                                 u /\
                         compact_in (general_linear_topology k
                                       (mtopology(absolute_value_metric k f)))
                                    u /\
                         u SUBSET v)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    LOCAL_FIELD_ABSOLUTE_VALUE_TOPOLOGY) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN
   `topspace(mtopology(absolute_value_metric (k:A ring) (f:A->real))) =
    ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TOPSPACE_MTOPOLOGY; ABSOLUTE_VALUE_METRIC_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_carrier(local_integers (k:A ring))`]
   (INST_TYPE [`:2`,`:N`] CBDLOC_GENERAL_LINEAR_GROUP_SUBRING)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[LOCAL_INTEGERS_SUBRING_OF]; ALL_TAC] THEN
  REWRITE_TAC[LOCAL_INTEGERS_SUBRING_GENERATED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN
   `open_in (mtopology(absolute_value_metric (k:A ring) (f:A->real)))
            (ring_carrier(local_integers k)) /\
    compact_in (mtopology(absolute_value_metric (k:A ring) (f:A->real)))
               (ring_carrier(local_integers k))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_carrier(local_integers (k:A ring)) =
      mcball (absolute_value_metric k (f:A->real)) (ring_0 k,&1)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[CBDLOC_MCBALL_ABSOLUTE_VALUE_METRIC_0] THEN
      ASM_SMT_TAC[local_field_absolute_value];
      ASM_SIMP_TAC[OPEN_IN_NONARCHIMEDEAN_MCBALL_FIELD; REAL_LT_01]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN
    ASM_REWRITE_TAC[GSYM topological_ring];
    MATCH_MP_TAC HAUSDORFF_SPACE_GENERAL_LINEAR_TOPOLOGY THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC LOCALLY_COMPACT_SPACE_GENERAL_LINEAR_TOPOLOGY THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC OPEN_IN_GENERAL_LINEAR_ENTRIES_IN THEN
    EXISTS_TAC `\(i:num) (j:num). ring_carrier(local_integers (k:A ring))` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    MP_TAC(ISPECL
     [`k:A ring`; `mtopology(absolute_value_metric (k:A ring) (f:A->real))`;
      `ring_carrier(local_integers (k:A ring))`]
     (INST_TYPE [`:2`,`:N`] COMPACT_IN_GENERAL_LINEAR_ENTRIES_IN)) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `v:A^2^2->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `v:A^2^2->bool`]
      GENERAL_LINEAR_ABSOLUTE_VALUE_BALL_NEIGHBOURHOOD_BASE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[GENERAL_LINEAR_GROUP];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `{g:A^2^2 | g IN group_carrier(general_linear_group (k:A ring)) /\
                 !i j. 1 <= i /\ i <= dimindex(:2) /\
                       1 <= j /\ j <= dimindex(:2)
                       ==> (f:A->real)(ring_sub k (g$i$j)
                              ((ring_matrix_1 k:A^2^2)$i$j)) <= r}` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GENERAL_LINEAR_ABSOLUTE_VALUE_BALL_COMPACT_OPEN_SUBGROUP THEN
    EXISTS_TAC `r:real` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The cyclic pair: the fields; the absolute values (automorphisms preserve  *)
(* them, their restrictions to the small field, exponents).                  *)
(* ------------------------------------------------------------------------- *)

let LOCAL_CYCLIC_PAIR_FIELDS = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (n:num).
     local_cyclic_pair (rk,fk) (rl,fl) j s n
     ==> local_field_absolute_value rk fk /\
         local_field_absolute_value rl fl /\ field rk /\ field rl /\
         ring_char rk = 0 /\ ring_char rl = 0 /\
         ring_monomorphism (rk,rl) j /\
         finite_extension (rk,rl) j /\ galois_extension (rk,rl) j /\
         extension_degree (rk,rl) j = n /\ prime n /\
         s IN group_carrier(galois_group (rk,rl) j) /\
         subgroup_generated (galois_group (rk,rl) j) {s} =
         galois_group (rk,rl) j /\
         ring_automorphism rl s /\
         (!a. a IN ring_carrier rk ==> s(j a) = j a) /\
         (!x. x IN ring_carrier rl ==> ITER n s x = x) /\
         (!x. x IN ring_carrier rl
              ==> (s x = x <=> ?a. a IN ring_carrier rk /\ x = j a)) /\
         ~(!x. x IN ring_carrier rl ==> s x = x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[local_cyclic_pair] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [finite_extension]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_char (rl:B ring) = 0` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CHAR_MONOMORPHIC_IMAGE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(galois_group (rk,rl) (j:A->B))) /\
    CARD(group_carrier(galois_group (rk,rl) (j:A->B))) = n`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN
    ASM_MESON_TAC[GALOIS_EXTENSION_EQ_CARD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subgroup_generated (galois_group (rk,rl) (j:A->B)) {s} =
    galois_group (rk,rl) j`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CYCLIC_PRIME_ORDER_GROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`galois_group (rk,rl) (j:A->B)`; `s:B->B`]
      GROUP_POW_GROUP_ORDER) THEN
    ASM_REWRITE_TAC[GALOIS_GROUP_POW_EQ_ITER;
                    CONJUNCT1(CONJUNCT2 GALOIS_GROUP)] THEN
    DISCH_THEN(MP_TAC o C AP_THM `x:B`) THEN REWRITE_TAC[I_THM];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`j:A->B`; `rk:A ring`; `rl:B ring`]
      FIXED_FIELD_GALOIS_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`j:A->B`; `rk:A ring`; `rl:B ring`; `{s:B->B}`]
      FIXED_FIELD_SUBGROUP_GENERATED) THEN
    ASM_REWRITE_TAC[SING_SUBSET] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[EXTENSION; fixed_field; IN_ELIM_THM; IN_SING;
                FORALL_UNWIND_THM2; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    DISCH_TAC THEN
    UNDISCH_TAC `~(s = group_id(galois_group (rk,rl) (j:A->B)))` THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP); FUN_EQ_THM; I_THM] THEN
    X_GEN_TAC `x:B` THEN ASM_CASES_TAC `(x:B) IN ring_carrier rl` THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[permutes]]);;

(* ------------------------------------------------------------------------- *)
(* Absolute values of a local field: automorphisms, subfields, exponents.    *)
(* ------------------------------------------------------------------------- *)

let CBDLOC_LOCAL_FIELD_ABSOLUTE_VALUE_AUTOMORPHISM = prove
 (`!(k:A ring) (f:A->real) s.
        local_field_absolute_value k f /\ ring_automorphism k s
        ==> !x. x IN ring_carrier k ==> f(s x) = f x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `local_field (k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[local_field_absolute_value]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism (k,k) (s:A->A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  SUBGOAL_THEN `!x. x IN ring_carrier k ==> (s:A->A) x IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier(local_integers k)
         ==> (s:A->A) x IN ring_carrier(local_integers (k:A ring))) /\
    (!x. x IN ring_carrier k /\ (s:A->A) x IN ring_carrier(local_integers k)
         ==> x IN ring_carrier(local_integers k))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `s:A->A`]
      LOCAL_FIELD_ISOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[GSYM ring_automorphism] THEN
    MP_TAC(ISPEC `k:A ring` LOCAL_INTEGERS_SUBRING_OF) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
    UNDISCH_TAC
     `!x y. x IN ring_carrier k /\ y IN ring_carrier k /\ (s:A->A) x = s y
            ==> x = y` THEN
    SET_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [local_field_absolute_value]) THEN
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM] o
    GEN_REWRITE_RULE I [EXTENSION]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN `local_field_absolute_value (k:A ring) ((f:A->real) o (s:A->A))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[local_field_absolute_value] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_MONOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; o_THM] THEN X_GEN_TAC `x:A` THEN
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` LOCAL_UNIFORMIZER_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `t:A`) THEN
  SUBGOAL_THEN `local_uniformizer (k:A ring) ((s:A->A) t)` MP_TAC THENL
   [MATCH_MP_TAC LOCAL_UNIFORMIZER_ISOMORPHIC_IMAGE THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[GSYM ring_automorphism];
    ASM_SIMP_TAC[LOCAL_UNIFORMIZER_VALUATION] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `t:A`]
    CBDLOC_LOCAL_FIELD_ABSOLUTE_VALUE_ZPOW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[local_field_absolute_value; EXTENSION; IN_ELIM_THM];
    DISCH_THEN(LABEL_TAC "a" o CONJUNCT2 o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`k:A ring`; `(f:A->real) o (s:A->A)`; `t:A`]
    CBDLOC_LOCAL_FIELD_ABSOLUTE_VALUE_ZPOW) THEN
  ASM_REWRITE_TAC[o_THM] THEN
  DISCH_THEN(LABEL_TAC "c" o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN `(f:A->real)((s:A->A) t) = f t` ASSUME_TAC THENL
   [USE_THEN "a" (MP_TAC o SPEC `(s:A->A) t`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_ZPOW_1];
    ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  ASM_CASES_TAC `x:A = ring_0 k` THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ZPOW_1]);;

let CBDLOC_LOCAL_FIELD_ABSOLUTE_VALUE_RESTRICT = prove
 (`!(k:A ring) (l:B ring) (j:A->B) (fl:B->real).
        local_field k /\ ring_char k = 0 /\ finite_extension (k,l) j /\
        local_field_absolute_value l fl
        ==> local_field_absolute_value k (fl o j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [finite_extension]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier l
        ==> ((fl:B->real) x <= &1 <=>
             integral_element (local_integers (k:A ring),l) (j:A->B) x)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `j:A->B`]
      LOCAL_FIELD_FINITE_EXTENSION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [local_field_absolute_value]) THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `nonarchimedean_absolute_value (l:B ring) (fl:B->real)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[local_field_absolute_value]; ALL_TAC] THEN
  REWRITE_TAC[local_field_absolute_value] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_MONOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` FIELD_OF_FRACTIONS_LOCAL_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [field_of_fractions]) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `ring_homomorphism (local_integers (k:A ring),l) (j:A->B)`
  ASSUME_TAC THENL
   [REWRITE_TAC[local_integers] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier(local_integers (k:A ring)) ==> a IN ring_carrier k`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`local_integers (k:A ring)`; `k:A ring`; `I:A->A`]
      RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN ring_carrier k ==> (j:A->B) a IN ring_carrier l`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; o_THM] THEN X_GEN_TAC `a:A` THEN
  EQ_TAC THENL
   [DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN
    SUBGOAL_THEN `integral_element (local_integers (k:A ring),k) (I:A->A) a`
    MP_TAC THENL
     [MP_TAC(ISPECL [`local_integers (k:A ring)`; `k:A ring`; `l:B ring`;
                     `I:A->A`; `j:A->B`; `a:A`]
        INTEGRAL_ELEMENT_MONOMORPHIC_PREIMAGE) THEN
      ASM_REWRITE_TAC[I_O_ID] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(j:A->B) a` o
        check (is_forall o concl)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`local_integers (k:A ring)`; `k:A ring`; `I:A->A`]
      INTEGRALLY_CLOSED_FIELD_OF_FRACTIONS) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN
    MP_TAC(ISPEC `k:A ring` LOCAL_FIELD_DEDEKIND) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP DEDEKIND_IMP_INTEGRALLY_CLOSED o
               CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

let CBDLOC_LOCAL_FIELD_ABSOLUTE_VALUES_RPOW = prove
 (`!(k:A ring) (f:A->real) (g:A->real).
        local_field_absolute_value k f /\ local_field_absolute_value k g
        ==> ?c. &0 < c /\ !x. x IN ring_carrier k ==> g x = f x rpow c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `local_field (k:A ring) /\ absolute_value k (f:A->real) /\
                absolute_value k (g:A->real)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[local_field_absolute_value;
                  NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` LOCAL_UNIFORMIZER_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `t:A`) THEN
  MP_TAC(ISPECL [`k:A ring`; `g:A->real`; `t:A`]
    CBDLOC_LOCAL_FIELD_ABSOLUTE_VALUE_ZPOW) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `t:A`]
    CBDLOC_LOCAL_FIELD_ABSOLUTE_VALUE_ZPOW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `log((f:A->real) t) < &0 /\ log((g:A->real) t) < &0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM LOG_1] THEN
    ASM_SIMP_TAC[LOG_MONO_LT; REAL_LT_01];
    ALL_TAC] THEN
  EXISTS_TAC `log((g:A->real) t) / log((f:A->real) t)` THEN
  SUBGOAL_THEN `&0 < log((g:A->real) t) / log((f:A->real) t)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `log((g:A->real) t) / log((f:A->real) t) =
      (--log(g t)) / (--log(f t))`
    SUBST1_TAC THENL
     [REWRITE_TAC[real_div; REAL_INV_NEG; REAL_NEG_MUL2]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(f:A->real) t rpow (log((g:A->real) t) / log(f t)) = g t`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[rpow] THEN
    ASM_SIMP_TAC[REAL_DIV_RMUL; REAL_LT_IMP_NE; EXP_LOG];
    ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  ASM_CASES_TAC `x:A = ring_0 k` THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(f:A->real)(ring_0 k) = &0 /\ (g:A->real)(ring_0 k) = &0`
    (fun th -> REWRITE_TAC[th]) THENL
     [ASM_MESON_TAC[ABSOLUTE_VALUE_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[RPOW_ZERO; REAL_LT_IMP_NZ];
    ASM_SIMP_TAC[REAL_ZPOW_RPOW]]);;

let LOCAL_CYCLIC_PAIR_ABSOLUTE_VALUES = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (n:num).
     local_cyclic_pair (rk,fk) (rl,fl) j s n
     ==> (!x. x IN ring_carrier rl ==> fl(s x) = fl x) /\
         (?c. &0 < c /\ !a. a IN ring_carrier rk ==> fl(j a) = fk a rpow c) /\
         continuous_map (mtopology(absolute_value_metric rl fl),
                         mtopology(absolute_value_metric rl fl)) s /\
         embedding_map (mtopology(absolute_value_metric rk fk),
                        mtopology(absolute_value_metric rl fl)) j /\
         closed_in (mtopology(absolute_value_metric rl fl))
                   (IMAGE j (ring_carrier rk))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LOCAL_CYCLIC_PAIR_FIELDS) THEN
  SUBGOAL_THEN
   `local_field (rk:A ring) /\ absolute_value rk (fk:A->real) /\
    absolute_value (rl:B ring) (fl:B->real)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[local_field_absolute_value;
                  NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `!x. x IN ring_carrier rl ==> (fl:B->real)((s:B->B) x) = fl x`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CBDLOC_LOCAL_FIELD_ABSOLUTE_VALUE_AUTOMORPHISM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `local_field_absolute_value (rk:A ring) ((fl:B->real) o (j:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CBDLOC_LOCAL_FIELD_ABSOLUTE_VALUE_RESTRICT THEN
    EXISTS_TAC `rl:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `(fl:B->real) o (j:A->B)`]
    CBDLOC_LOCAL_FIELD_ABSOLUTE_VALUES_RPOW) THEN
  ASM_REWRITE_TAC[o_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `continuous_map (mtopology(absolute_value_metric (rl:B ring) fl),
                    mtopology(absolute_value_metric rl fl)) (s:B->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EMBEDDING_IMP_CONTINUOUS_MAP THEN
    MATCH_MP_TAC CBDLOC_EMBEDDING_MAP_ABSOLUTE_VALUE_ISOMETRY THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `(fl:B->real) o (j:A->B)`;
                   `c:real`] CBDLOC_MTOPOLOGY_ABSOLUTE_VALUE_RPOW) THEN
    ASM_REWRITE_TAC[o_THM] THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[local_field_absolute_value;
                    NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC CBDLOC_EMBEDDING_MAP_ABSOLUTE_VALUE_ISOMETRY THEN
    ASM_REWRITE_TAC[o_THM] THEN
    ASM_SMT_TAC[local_field_absolute_value;
                  NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE];
    SUBGOAL_THEN
     `IMAGE (j:A->B) (ring_carrier rk) =
      {x | x IN topspace(mtopology(absolute_value_metric (rl:B ring) fl)) /\
           (s:B->B) x = (\x. x) x}`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[TOPSPACE_MTOPOLOGY; ABSOLUTE_VALUE_METRIC_FIELD] THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `x:B` THEN
      ASM_CASES_TAC `(x:B) IN ring_carrier rl` THEN ASM_SIMP_TAC[] THENL
       [MESON_TAC[]; ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
      MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAPS_EQ THEN
      EXISTS_TAC `mtopology(absolute_value_metric (rl:B ring) fl)` THEN
      ASM_REWRITE_TAC[HAUSDORFF_SPACE_MTOPOLOGY; CONTINUOUS_MAP_ID]]]);;

(* ------------------------------------------------------------------------- *)
(* The cyclic pair: GL2 (the embedding of GL_N along an embedding of         *)
(* topological fields; the statements for the maps of GL2).                  *)
(* ------------------------------------------------------------------------- *)

let CBDLOC_EMBEDDING_MAP_GENERAL_LINEAR_MATRIX_MAP = prove
 (`!(r:A ring) (s:B ring) (top1:A topology) (top2:B topology) (h:A->B).
        topspace top1 = ring_carrier r /\ topspace top2 = ring_carrier s /\
        ring_homomorphism(r,s) h /\ embedding_map (top1,top2) h
        ==> embedding_map (general_linear_topology r top1:(A^N^N)topology,
                           general_linear_topology s top2)
                          (ring_matrix_map h)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP EMBEDDING_IMP_CONTINUOUS_MAP) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [embedding_map]) THEN
  REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS; homeomorphic_maps] THEN
  ASM_REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN
  DISCH_THEN(X_CHOOSE_THEN `h':B->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `top1:A topology`;
                 `top2:B topology`; `h:A->B`]
    (INST_TYPE [`:N`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_MATRIX_MAP)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o INST_TYPE [`:N`,`:N`] o
    MATCH_MP GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP) THEN
  SUBGOAL_THEN
   `!x:A^N^N. x IN group_carrier(general_linear_group r)
              ==> ring_matrix_map (h':B->A) (ring_matrix_map (h:A->B) x) = x`
  ASSUME_TAC THENL
   [REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A^N^N` THEN STRIP_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM RING_MATRIX_MAP_ID] THEN
    MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
    EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CBDLOC_EMBEDDING_MAP_LEFT_INVERSE THEN
  EXISTS_TAC `ring_matrix_map (h':B->A):B^N^N->A^N^N` THEN
  ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                IN_INTER; IMP_CONJ_ALT; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!e:B^N^N->B.
        continuous_map (general_linear_topology s top2,top2) e /\
        (!x:A^N^N. x IN group_carrier(general_linear_group r)
                   ==> e(ring_matrix_map (h:A->B) x) IN
                       IMAGE h (ring_carrier r))
        ==> continuous_map
             (subtopology (general_linear_topology s top2)
                (IMAGE (ring_matrix_map (h:A->B))
                       (group_carrier(general_linear_group r:(A^N^N)group))),
              top1)
             (\y. (h':B->A)(e y))`
  ASSUME_TAC THENL
   [X_GEN_TAC `e:B^N^N->B` THEN STRIP_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM o_DEF] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `subtopology top2 (IMAGE (h:A->B) (ring_carrier r))` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_FROM_SUBTOPOLOGY] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                IN_INTER; IMP_CONJ_ALT; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC `\y:B^N^N. (h':B->A)(y$i$j)` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\y:B^N^N. y$i$j`) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY;
                 RING_MATRIX_MAP_COMPONENT] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC `\y:B^N^N. (h':B->A)((ring_matrix_inv s y)$i$j)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                  IN_INTER; IMP_CONJ_ALT; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `x:A^N^N` THEN DISCH_TAC THEN DISCH_TAC THEN
      ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `x:A^N^N`]
        RING_MATRIX_MAP_INV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `x:A^N^N`]
        (INST_TYPE [`:N`,`:N`] RING_MATRIX_INV)) THEN
      REWRITE_TAC[ring_matrix] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\y:B^N^N. (ring_matrix_inv s y)$i$j`) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY] THEN
    X_GEN_TAC `x:A^N^N` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `x:A^N^N`]
      RING_MATRIX_MAP_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT] THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN
    MP_TAC(ISPECL [`r:A ring`; `x:A^N^N`]
      (INST_TYPE [`:N`,`:N`] RING_MATRIX_INV)) THEN
    REWRITE_TAC[ring_matrix] THEN ASM_SIMP_TAC[]]);;

let LOCAL_CYCLIC_PAIR_GL2 = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (n:num).
     local_cyclic_pair (rk,fk) (rl,fl) j s n
     ==> group_homomorphism
           ((general_linear_group rl:(B^2^2)group),
            (general_linear_group rl:(B^2^2)group))
           (ring_matrix_map s:B^2^2->B^2^2) /\
         (!g. g IN group_carrier(general_linear_group rl:(B^2^2)group)
              ==> ITER n (ring_matrix_map s:B^2^2->B^2^2) g = g) /\
         continuous_map
           ((general_linear_topology rl
               (mtopology(absolute_value_metric rl fl)):(B^2^2)topology),
            (general_linear_topology rl
               (mtopology(absolute_value_metric rl fl)):(B^2^2)topology))
           (ring_matrix_map s:B^2^2->B^2^2) /\
         group_monomorphism
           ((general_linear_group rk:(A^2^2)group),
            (general_linear_group rl:(B^2^2)group))
           (ring_matrix_map j:A^2^2->B^2^2) /\
         embedding_map
           ((general_linear_topology rk
               (mtopology(absolute_value_metric rk fk)):(A^2^2)topology),
            (general_linear_topology rl
               (mtopology(absolute_value_metric rl fl)):(B^2^2)topology))
           (ring_matrix_map j:A^2^2->B^2^2) /\
         closed_in
           (general_linear_topology rl
              (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
           (IMAGE (ring_matrix_map j:A^2^2->B^2^2)
                  (group_carrier(general_linear_group rk:(A^2^2)group))) /\
         (!g. g IN group_carrier(general_linear_group rl:(B^2^2)group)
              ==> ((ring_matrix_map s:B^2^2->B^2^2) g = g <=>
                   ?c. c IN group_carrier
                              (general_linear_group rk:(A^2^2)group) /\
                       g = (ring_matrix_map j:A^2^2->B^2^2) c)) /\
         (!d. d IN group_carrier(general_linear_group rl:(B^2^2)group)
              ==> twisted_centralizer (general_linear_group rl:(B^2^2)group)
                    (ring_matrix_map s:B^2^2->B^2^2) (d) subgroup_of
                  (general_linear_group rl:(B^2^2)group) /\
                  closed_in
                    (general_linear_topology rl
                       (mtopology(absolute_value_metric rl fl))
                     :(B^2^2)topology)
                    (twisted_centralizer
                       (general_linear_group rl:(B^2^2)group)
                       (ring_matrix_map s:B^2^2->B^2^2) (d)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LOCAL_CYCLIC_PAIR_FIELDS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    LOCAL_CYCLIC_PAIR_ABSOLUTE_VALUES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `ring_homomorphism (rl,rl) (s:B->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `absolute_value (rk:A ring) (fk:A->real) /\
    absolute_value (rl:B ring) (fl:B->real)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[local_field_absolute_value;
                  NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `topspace(mtopology(absolute_value_metric (rk:A ring) (fk:A->real))) =
    ring_carrier rk /\
    topspace(mtopology(absolute_value_metric (rl:B ring) (fl:B->real))) =
    ring_carrier rl`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TOPSPACE_MTOPOLOGY; ABSOLUTE_VALUE_METRIC_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`] LOCAL_FIELD_GL2_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  SUBGOAL_THEN
   `group_homomorphism
      (general_linear_group rl:(B^2^2)group,general_linear_group rl)
      (ring_matrix_map (s:B->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map
      (general_linear_topology rl
         (mtopology(absolute_value_metric rl fl)):(B^2^2)topology,
       general_linear_topology rl (mtopology(absolute_value_metric rl fl)))
      (ring_matrix_map (s:B->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_GENERAL_LINEAR_MATRIX_MAP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `rl:B ring`; `j:A->B`; `s:B->B`]
   (INST_TYPE [`:2`,`:N`] CBDLOC_GENERAL_LINEAR_GROUP_FIXED_SUBFIELD)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `g:B^2^2` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[CBDLOC_ITER_RING_MATRIX_MAP; CART_EQ;
                 RING_MATRIX_MAP_COMPONENT];
    MATCH_MP_TAC GROUP_MONOMORPHISM_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CBDLOC_EMBEDDING_MAP_GENERAL_LINEAR_MATRIX_MAP THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN
     `IMAGE (ring_matrix_map (j:A->B))
            (group_carrier(general_linear_group rk:(A^2^2)group)) =
      {g:B^2^2 | g IN topspace(general_linear_topology rl
                        (mtopology(absolute_value_metric rl fl))) /\
                 ring_matrix_map (s:B->B) g = (\g. g) g}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM;
                  TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      X_GEN_TAC `g:B^2^2` THEN
      ASM_CASES_TAC
       `(g:B^2^2) IN group_carrier(general_linear_group (rl:B ring))` THEN
      ASM_SIMP_TAC[] THENL [MESON_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`rk:A ring`; `rl:B ring`; `j:A->B`]
       (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
      ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[];
      MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAPS_EQ THEN
      EXISTS_TAC
       `general_linear_topology rl
          (mtopology(absolute_value_metric (rl:B ring) fl)):(B^2^2)topology`
      THEN ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; ETA_AX]];
    X_GEN_TAC `d:B^2^2` THEN DISCH_TAC THEN
    REWRITE_TAC[twisted_centralizer] THEN
    MATCH_MP_TAC TWISTED_CENTRALIZER_SUBGROUP_CLOSED THEN
    ASM_REWRITE_TAC[ETA_AX]]);;

(* ------------------------------------------------------------------------- *)
(* The instance. Transport of an absolute value along a ring isomorphism;    *)
(* the completion K_v with the absolute value 2 zpow --valuation; the fibre  *)
(* over a prime with exactly one prime above it.                             *)
(* ------------------------------------------------------------------------- *)

(* Transport of an absolute value along a ring isomorphism.                  *)

let CBDLOC_LOCAL_FIELD_ABSOLUTE_VALUE_ISOMORPHISM = prove
 (`!(k:A ring) (l:B ring) (p:A->B) (f:B->real).
        ring_isomorphism (k,l) p /\ local_field_absolute_value l f
        ==> local_field_absolute_value k (f o p) /\
            homeomorphic_map
              (mtopology(absolute_value_metric k (f o p)),
               mtopology(absolute_value_metric l f)) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `local_field (l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[local_field_absolute_value]; ALL_TAC] THEN
  SUBGOAL_THEN `local_field (k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ISOMORPHIC_RING_LOCAL_FIELD;
                  RING_ISOMORPHISM_IMP_ISOMORPHIC];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_EPIMORPHISM) THEN
  REWRITE_TAC[ring_epimorphism] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `!x. x IN ring_carrier k ==> (p:A->B) x IN ring_carrier l`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier(local_integers k)
         ==> x IN ring_carrier (k:A ring)) /\
    (!x. x IN ring_carrier(local_integers k)
         ==> (p:A->B) x IN ring_carrier(local_integers (l:B ring))) /\
    (!x. x IN ring_carrier k /\ (p:A->B) x IN ring_carrier(local_integers l)
         ==> x IN ring_carrier(local_integers k))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `p:A->B`]
      LOCAL_FIELD_ISOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `k:A ring` LOCAL_INTEGERS_SUBRING_OF) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
    UNDISCH_TAC
     `!x y. x IN ring_carrier k /\ y IN ring_carrier k /\ (p:A->B) x = p y
            ==> x = y` THEN
    SET_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [local_field_absolute_value]) THEN
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM] o
    GEN_REWRITE_RULE I [EXTENSION]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN
   `nonarchimedean_absolute_value (k:A ring) ((f:B->real) o (p:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_MONOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[local_field_absolute_value] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; o_THM] THEN X_GEN_TAC `x:A` THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `p:A->B`; `(f:B->real) o (p:A->B)`;
                 `f:B->real`]
    CBDLOC_EMBEDDING_MAP_ABSOLUTE_VALUE_ISOMETRY) THEN
  ASM_SIMP_TAC[LOCAL_FIELD_IMP_FIELD; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE;
               o_THM] THEN
  REWRITE_TAC[embedding_map] THEN
  ASM_SIMP_TAC[TOPSPACE_MTOPOLOGY; ABSOLUTE_VALUE_METRIC_FIELD;
               LOCAL_FIELD_IMP_FIELD; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE] THEN
  SUBGOAL_THEN
   `ring_carrier (l:B ring) =
    topspace(mtopology(absolute_value_metric l (f:B->real)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[TOPSPACE_MTOPOLOGY; ABSOLUTE_VALUE_METRIC_FIELD;
                 LOCAL_FIELD_IMP_FIELD];
    REWRITE_TAC[SUBTOPOLOGY_TOPSPACE]]);;

(* A copy of GALOIS_GROUP_IMAGE_PRIME_FIBRE of FLT/basechangeinert.ml        *)
(* (that file is not under the needs lines of this one).                     *)

let CBDLOC_GALOIS_GROUP_IMAGE_PRIME_FIBRE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (sg:B->B) (P:B->bool).
        number_field l /\
        prime_ideal (ring_of_integers k) v /\
        sg IN group_carrier(galois_group(k,l) h) /\
        P IN prime_fibre (k,l) h v
        ==> IMAGE sg P IN prime_fibre (k,l) h v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `sg:B->B`; `P:B->bool`]
      GALOIS_GROUP_RING_OF_INTEGERS_IDEAL) THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN EXISTS_TAC `(h:A->B) a` THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
     [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
      MP_TAC(ISPECL [`ring_of_integers k:A ring`; `v:A->bool`]
        PRIME_IDEAL_IMP_SUBSET) THEN
      UNDISCH_TAC `(a:A) IN v` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `sg IN group_carrier(galois_group(k:A ring,l:B ring) h)`
         THEN
      REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `IMAGE (h:A->B) v SUBSET P` THEN
      UNDISCH_TAC `(a:A) IN v` THEN SET_TAC[]]]);;

(* The completion of a number field at a prime, with the absolute value of   *)
(* adic_completion_field_topology.                                           *)

let CBDLOC_COMPLETION_ABSOLUTE_VALUE = prove
 (`!(k:A ring) (v:A->bool) kv jv mv fv.
        number_field k /\ prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0 k}) /\
        kv = fraction_ring(adic_completion_ring (ring_of_integers k) v) /\
        jv = ring_fractionate (adic_completion_ring (ring_of_integers k) v)
               {a | ring_regular
                     (adic_completion_ring (ring_of_integers k) v) a} /\
        mv = ideal_generated (adic_completion_ring (ring_of_integers k) v)
               (IMAGE (adic_completion_ring_map (ring_of_integers k) v) v) /\
        (!x. fv x = if x = ring_0 kv then &0
                    else &2 zpow --(dedekind_valuation
                           (adic_completion_ring (ring_of_integers k) v,kv)
                           jv mv x))
        ==> local_field_absolute_value kv fv /\ ring_char kv = 0 /\
            mtopology(absolute_value_metric kv fv) =
            adic_completion_field_topology (ring_of_integers k) v`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_forall o concl)) THEN
  DISCH_THEN(fun fvdef ->
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `v:A->bool`;
                   `kv:((num->A->bool)#(num->A->bool)->bool)ring`;
                   `jv:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool`;
                   `mv:(num->A->bool)->bool`; `&2:real`;
                   `fv:((num->A->bool)#(num->A->bool)->bool)->real`]
      DEDEKIND_ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_INTEGERS; fvdef] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(fun th ->
      ASSUME_TAC(CONJUNCT1 th) THEN
      ASSUME_TAC(el 3 (CONJUNCTS th))) THEN
    SUBGOAL_THEN
     `mtopology(absolute_value_metric
        (kv:((num->A->bool)#(num->A->bool)->bool)ring) fv) =
      adic_completion_field_topology (ring_of_integers (k:A ring)) v`
    ASSUME_TAC THENL
     [REWRITE_TAC[adic_completion_field_topology] THEN
      ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; fvdef] THEN ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`adic_completion_ring (ring_of_integers (k:A ring)) v`;
                 `ideal_generated
                   (adic_completion_ring (ring_of_integers (k:A ring)) v)
                   (IMAGE (adic_completion_ring_map (ring_of_integers k) v)
                          v)`]
    LOCAL_FIELD_FRACTION_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LOCAL_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[local_field_absolute_value] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CBDLOC_MCBALL_ABSOLUTE_VALUE_METRIC_0 THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `v:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
    REWRITE_TAC[field_of_fractions] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE o
               CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

(* The fibre over a prime with one prime above it.                           *)

let CBDLOC_COMPLETION_FIBRE_ABSOLUTE_VALUE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (w:B->bool) fw.
        prime_fibre (k,l) h v = {w} /\
        local_field_absolute_value
          (fraction_ring(adic_completion_ring (ring_of_integers l) w)) fw /\
        mtopology(absolute_value_metric
          (fraction_ring(adic_completion_ring (ring_of_integers l) w)) fw) =
        adic_completion_field_topology (ring_of_integers l) w
        ==> local_field_absolute_value (completion_fibre (k,l) h v)
              (\x. fw(x w)) /\
            mtopology(absolute_value_metric (completion_fibre (k,l) h v)
              (\x. fw(x w))) =
            product_topology (prime_fibre (k,l) h v)
              (\P. adic_completion_field_topology (ring_of_integers l) P)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "top"))) THEN
  ASM_REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE] THEN
  MP_TAC(ISPECL
   [`product_ring {w:B->bool}
      (\P. fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
                           P))`;
    `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) w)`;
    `\x:(B->bool)->(num->B->bool)#(num->B->bool)->bool. x (w:B->bool)`;
    `fw:((num->B->bool)#(num->B->bool)->bool)->real`]
   CBDLOC_LOCAL_FIELD_ABSOLUTE_VALUE_ISOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`\P:B->bool. fraction_ring(adic_completion_ring
                                   (ring_of_integers (l:B ring)) P)`;
      `w:B->bool`] RING_ISOMORPHISM_PRODUCT_PROJECTION) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[o_DEF] THEN STRIP_TAC THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`mtopology(absolute_value_metric
       (product_ring {w:B->bool}
         (\P. fraction_ring(adic_completion_ring
                               (ring_of_integers (l:B ring)) P)))
       (\x. (fw:((num->B->bool)#(num->B->bool)->bool)->real) (x w)))`;
    `product_topology {w:B->bool}
       (\P. adic_completion_field_topology (ring_of_integers (l:B ring)) P)`;
    `adic_completion_field_topology (ring_of_integers (l:B ring)) w`;
    `\x:(B->bool)->(num->B->bool)#(num->B->bool)->bool. x (w:B->bool)`]
   CBDLOC_TOPOLOGY_EQ_HOMEOMORPHIC_MAP) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "top" (SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPECL
     [`\P:B->bool. adic_completion_field_topology
                     (ring_of_integers (l:B ring)) P`;
      `w:B->bool`] CBDLOC_HOMEOMORPHIC_MAP_PRODUCT_PROJECTION_SING) THEN
    REWRITE_TAC[];
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP
      CBDLOC_TOPSPACE_LOCAL_FIELD_ABSOLUTE_VALUE o
      check (fun th -> can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "product_ring")) (concl th))) THEN
    REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; PRODUCT_RING; cartesian_product;
                IN_SING; FORALL_UNWIND_THM2; o_THM] THEN
    MP_TAC(ISPECL
     [`fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) w)`;
      `fw:((num->B->bool)#(num->B->bool)->bool)->real`]
     CBDLOC_TOPSPACE_LOCAL_FIELD_ABSOLUTE_VALUE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The instance. The fibre is Galois over K_v of the global degree, also     *)
(* when the prime above is ramified; the theorem.                            *)
(* ------------------------------------------------------------------------- *)

let CBDLOC_COMPLETION_FIBRE_GALOIS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (w:B->bool) (sg:B->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
        sg IN group_carrier(galois_group(k,l) h) /\
        ~(sg = group_id(galois_group(k,l) h)) /\
        prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0(ring_of_integers k)}) /\
        prime_fibre (k,l) h v = {w}
        ==> finite_extension
              (fraction_ring(adic_completion_ring (ring_of_integers k) v),
               completion_fibre (k,l) h v)
              (completion_fibre_hom (k,l) h v) /\
            galois_extension
              (fraction_ring(adic_completion_ring (ring_of_integers k) v),
               completion_fibre (k,l) h v)
              (completion_fibre_hom (k,l) h v) /\
            extension_degree
              (fraction_ring(adic_completion_ring (ring_of_integers k) v),
               completion_fibre (k,l) h v)
              (completion_fibre_hom (k,l) h v) =
            extension_degree(k,l) h /\
            (\x. if x IN ring_carrier(completion_fibre (k,l) h v)
                 then sigma_tensor (k,l) h v sg x else x) IN
            group_carrier(galois_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) v),
               completion_fibre (k,l) h v)
              (completion_fibre_hom (k,l) h v)) /\
            ~((\x. if x IN ring_carrier(completion_fibre (k,l) h v)
                   then sigma_tensor (k,l) h v sg x else x) =
              group_id(galois_group
               (fraction_ring(adic_completion_ring (ring_of_integers k) v),
                completion_fibre (k,l) h v)
               (completion_fibre_hom (k,l) h v)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  (* w is a nonzero prime of the integers of l above v *)
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers l) (w:B->bool) /\ IMAGE (h:A->B) v SUBSET w`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SET_RULE `(w:B->bool) IN {w}`) THEN
    FIRST_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    REWRITE_TAC[prime_fibre; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `~(w = {ring_0 (l:B ring)})` ASSUME_TAC THENL
   [MATCH_MP_TAC NUMBER_FIELD_PRIME_IDEAL_ABOVE_NONZERO THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `v:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* every element of the Galois group fixes w *)
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(k,l) (h:A->B))
        ==> IMAGE f (w:B->bool) = w`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `f:B->B`;
                   `w:B->bool`] CBDLOC_GALOIS_GROUP_IMAGE_PRIME_FIBRE) THEN
    ASM_REWRITE_TAC[IN_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(decomposition_group(k,l) (h:A->B) w) =
    group_carrier(galois_group(k,l) h)`
  ASSUME_TAC THENL
   [REWRITE_TAC[DECOMPOSITION_GROUP; EXTENSION; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `finite_extension(k,l) (h:A->B)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`] EXTENSION_DEGREE_EQ_0)
    THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[field_extension] THEN
      MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
      ASM_MESON_TAC[PRIME_IMP_NZ]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(galois_group(k,l) (h:A->B))) /\
    CARD(group_carrier(galois_group(k,l) h)) = extension_degree(k,l) h`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_GALOIS_GROUP; GSYM GALOIS_EXTENSION_EQ_CARD];
    ALL_TAC] THEN
  (* sigma_tensor sg is a ring automorphism of the fibre *)
  SUBGOAL_THEN
   `ring_automorphism (completion_fibre (k,l) (h:A->B) v)
                      (sigma_tensor (k,l) h v sg)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_automorphism; ring_isomorphism; ring_isomorphisms] THEN
    EXISTS_TAC `sigma_tensor (k,l) (h:A->B) v (inverse(sg:B->B))` THEN
    SUBGOAL_THEN
     `inverse(sg:B->B) IN group_carrier(galois_group(k,l) (h:A->B)) /\
      sg o inverse sg = I /\ inverse sg o sg = I`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[GALOIS_GROUP_INVERSE] THEN
      MATCH_MP_TAC PERMUTES_INVERSES_o THEN
      EXISTS_TAC `ring_carrier (l:B ring)` THEN
      ASM_MESON_TAC[GALOIS_GROUP_PERMUTES];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SIGMA_TENSOR_RING_HOMOMORPHISM; RING_OF_INTEGERS;
                 SIGMA_TENSOR_COMPOSE; SIGMA_TENSOR_I];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_AUTOMORPHISM_RESTRICT) THEN
  (* sigma_tensor at w *)
  SUBGOAL_THEN
   `!x. sigma_tensor (k,l) (h:A->B) v sg x w =
        adic_completion_field_hom (ring_of_integers l,ring_of_integers l)
          sg w w (x w)`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[sigma_tensor; RESTRICTION; IN_SING] THEN
    MATCH_MP_TAC FINITE_ADELE_GALOIS_COMPONENT THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the fields, the homomorphism and the degree of the fibre *)
  SUBGOAL_THEN
   `field(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v))
    /\
    field(fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) w))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    MATCH_MP_TAC FIELD_ADIC_COMPLETION_FRACTION_RING_INTEGERS THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_isomorphism
     (completion_fibre (k,l) (h:A->B) v,
      fraction_ring(adic_completion_ring (ring_of_integers l) w))
     (\x:(B->bool)->(num->B->bool)#(num->B->bool)->bool. x (w:B->bool))`
  ASSUME_TAC THENL
   [REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`\P:B->bool. fraction_ring(adic_completion_ring
                                   (ring_of_integers (l:B ring)) P)`;
      `w:B->bool`] RING_ISOMORPHISM_PRODUCT_PROJECTION) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(completion_fibre (k,l) (h:A->B) v)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_ISOMORPHIC) THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP ISOMORPHIC_RING_FIELDNESS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    COMPLETION_FIBRE_HOMOMORPHISMS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
    EXTENSION_DEGREE_COMPLETION_FIBRE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* the isomorphism of the decomposition group with the local Galois group *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `w:B->bool`]
    NUMBER_FIELD_DECOMPOSITION_LOCAL_GALOIS_GROUP) THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2] THEN
  ASM_REWRITE_TAC[GSYM adic_completion_field_hom] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  (* abbreviations *)
  ABBREV_TAC
   `kv = fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v)`
  THEN
  ABBREV_TAC
   `lw = fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) w)`
  THEN
  ABBREV_TAC
   `hw = adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
           (h:A->B) v w` THEN
  ABBREV_TAC `e = completion_fibre (k,l) (h:A->B) v` THEN
  ABBREV_TAC `cfh = completion_fibre_hom (k,l) (h:A->B) v` THEN
  ABBREV_TAC
   `d = \(f:B->B) x.
          if x IN ring_carrier (lw:((num->B->bool)#(num->B->bool)->bool)ring)
          then adic_completion_field_hom
                 (ring_of_integers l,ring_of_integers l) f w w x
          else x` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_ISOMORPHIC) THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(galois_group (kv,lw)
      (hw:((num->A->bool)#(num->A->bool)->bool)->
          ((num->B->bool)#(num->B->bool)->bool)))) /\
    CARD(group_carrier(galois_group (kv,lw) hw)) =
    extension_degree(k,l) (h:A->B)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_FINITENESS) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP
     (ONCE_REWRITE_RULE[IMP_CONJ] ISOMORPHIC_GROUP_ORDER)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  (* the projection of the fibre to L_w *)
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inj") o BETA_RULE o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_EPIMORPHISM) THEN
  REWRITE_TAC[ring_epimorphism] THEN
  DISCH_THEN(LABEL_TAC "surj" o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier
              (e:((B->bool)->(num->B->bool)#(num->B->bool)->bool)ring)
        ==> x (w:B->bool) IN
            ring_carrier (lw:((num->B->bool)#(num->B->bool)->bool)ring)`
  (LABEL_TAC "pw") THENL
   [MP_TAC(ISPECL
     [`e:((B->bool)->(num->B->bool)#(num->B->bool)->bool)ring`;
      `lw:((num->B->bool)#(num->B->bool)->bool)ring`;
      `\x:(B->bool)->(num->B->bool)#(num->B->bool)->bool. x (w:B->bool)`]
     RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier (kv:((num->A->bool)#(num->A->bool)->bool)ring)
        ==> (cfh:((num->A->bool)#(num->A->bool)->bool)->
                 ((B->bool)->(num->B->bool)#(num->B->bool)->bool)) a IN
            ring_carrier e`
  (LABEL_TAC "cfhe") THENL
   [MP_TAC(ISPECL
     [`kv:((num->A->bool)#(num->A->bool)->bool)ring`;
      `e:((B->bool)->(num->B->bool)#(num->B->bool)->bool)ring`;
      `cfh:((num->A->bool)#(num->A->bool)->bool)->
           ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`]
     RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier
              (e:((B->bool)->(num->B->bool)#(num->B->bool)->bool)ring)
        ==> sigma_tensor (k,l) (h:A->B) v sg x IN ring_carrier e`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`e:((B->bool)->(num->B->bool)#(num->B->bool)->bool)ring`;
      `e:((B->bool)->(num->B->bool)#(num->B->bool)->bool)ring`;
      `sigma_tensor (k,l) (h:A->B) v sg`]
     RING_HOMOMORPHISM_IN_CARRIER) THEN
    SUBGOAL_THEN
     `ring_homomorphism
       (e:((B->bool)->(num->B->bool)#(num->B->bool)->bool)ring,e)
       (sigma_tensor (k,l) (h:A->B) v sg)`
     (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[GSYM ring_automorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier (kv:((num->A->bool)#(num->A->bool)->bool)ring)
        ==> (cfh:((num->A->bool)#(num->A->bool)->bool)->
                 ((B->bool)->(num->B->bool)#(num->B->bool)->bool)) a w =
            (hw:((num->A->bool)#(num->A->bool)->bool)->
                ((num->B->bool)#(num->B->bool)->bool)) a`
  (LABEL_TAC "cfhw") THENL
   [MAP_EVERY EXPAND_TAC ["cfh"; "hw"] THEN
    REWRITE_TAC[completion_fibre_hom; RESTRICTION; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier (kv:((num->A->bool)#(num->A->bool)->bool)ring)
        ==> (hw:((num->A->bool)#(num->A->bool)->bool)->
                ((num->B->bool)#(num->B->bool)->bool)) a IN ring_carrier lw`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:(num->A->bool)#(num->A->bool)->bool` THEN DISCH_TAC THEN
    USE_THEN "cfhw" (fun th ->
      GEN_REWRITE_TAC LAND_CONV [GSYM(MATCH_MP th (ASSUME
       `a IN ring_carrier
              (kv:((num->A->bool)#(num->A->bool)->bool)ring)`))]) THEN
    USE_THEN "pw" MATCH_MP_TAC THEN REWRITE_TAC[ETA_AX] THEN
    USE_THEN "cfhe" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* the extension kv -> e is finite and Galois by counting *)
  SUBGOAL_THEN
   `field_extension (kv,e)
     (cfh:((num->A->bool)#(num->A->bool)->bool)->
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension (kv,e)
     (cfh:((num->A->bool)#(num->A->bool)->bool)->
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`cfh:((num->A->bool)#(num->A->bool)->bool)->
           ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`;
      `kv:((num->A->bool)#(num->A->bool)->bool)ring`;
      `e:((B->bool)->(num->B->bool)#(num->B->bool)->bool)ring`]
     EXTENSION_DEGREE_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (TAUT `(a <=> ~b) ==> ~a ==> b`)) THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC PRIME_IMP_NZ THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_extension (kv,e)
     (cfh:((num->A->bool)#(num->A->bool)->bool)->
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GALOIS_EXTENSION_EQ_CARD] THEN
    MP_TAC(ISPECL
     [`cfh:((num->A->bool)#(num->A->bool)->bool)->
           ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`;
      `hw:((num->A->bool)#(num->A->bool)->bool)->
          ((num->B->bool)#(num->B->bool)->bool)`;
      `\x:(B->bool)->(num->B->bool)#(num->B->bool)->bool. x (w:B->bool)`;
      `kv:((num->A->bool)#(num->A->bool)->bool)ring`;
      `e:((B->bool)->(num->B->bool)#(num->B->bool)->bool)ring`;
      `lw:((num->B->bool)#(num->B->bool)->bool)ring`]
     ISOMORPHIC_GALOIS_GROUPS) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
     (ONCE_REWRITE_RULE[IMP_CONJ] ISOMORPHIC_GROUP_ORDER)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* d sg is in the local Galois group: it fixes the image of hw *)
  SUBGOAL_THEN
   `!a. a IN ring_carrier (kv:((num->A->bool)#(num->A->bool)->bool)ring)
        ==> adic_completion_field_hom (ring_of_integers l,ring_of_integers l)
              (sg:B->B) w w
              ((hw:((num->A->bool)#(num->A->bool)->bool)->
                   ((num->B->bool)#(num->B->bool)->bool)) a) = hw a`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:(num->A->bool)#(num->A->bool)->bool` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `group_homomorphism
       (decomposition_group (k,l) (h:A->B) w,
        galois_group (kv,lw)
         (hw:((num->A->bool)#(num->A->bool)->bool)->
             ((num->B->bool)#(num->B->bool)->bool)))
       (d:(B->B)->((num->B->bool)#(num->B->bool)->bool)->
          ((num->B->bool)#(num->B->bool)->bool))` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `sg:B->B` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[IN_GALOIS_GROUP] THEN
    DISCH_THEN(MP_TAC o SPEC `a:(num->A->bool)#(num->A->bool)->bool` o
      CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "d" THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[IN_GALOIS_GROUP] THEN
    X_GEN_TAC `a:(num->A->bool)#(num->A->bool)->bool` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN USE_THEN "inj" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the automorphism is not the identity *)
  REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP)] THEN
  DISCH_THEN(LABEL_TAC "sI") THEN
  UNDISCH_TAC `~(sg = group_id(galois_group(k,l) (h:A->B)))` THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP)] THEN
  UNDISCH_TAC
   `group_monomorphism
     (decomposition_group (k,l) (h:A->B) w,
      galois_group (kv,lw)
       (hw:((num->A->bool)#(num->A->bool)->bool)->
           ((num->B->bool)#(num->B->bool)->bool)))
     (d:(B->B)->((num->B->bool)#(num->B->bool)->bool)->
        ((num->B->bool)#(num->B->bool)->bool))` THEN
  REWRITE_TAC[group_monomorphism] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  ASM_REWRITE_TAC[GALOIS_GROUP_I] THEN
  SUBGOAL_THEN
   `(d:(B->B)->((num->B->bool)#(num->B->bool)->bool)->
       ((num->B->bool)#(num->B->bool)->bool)) I = I`
  SUBST1_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism
       (decomposition_group (k,l) (h:A->B) w,
        galois_group (kv,lw)
         (hw:((num->A->bool)#(num->A->bool)->bool)->
             ((num->B->bool)#(num->B->bool)->bool)))
       (d:(B->B)->((num->B->bool)#(num->B->bool)->bool)->
          ((num->B->bool)#(num->B->bool)->bool))` THEN
    REWRITE_TAC[group_homomorphism; DECOMPOSITION_GROUP;
                CONJUNCT1(CONJUNCT2 GALOIS_GROUP)] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  EXPAND_TAC "d" THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  REWRITE_TAC[I_THM] THEN
  X_GEN_TAC `y:(num->B->bool)#(num->B->bool)->bool` THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  UNDISCH_TAC
   `(y:(num->B->bool)#(num->B->bool)->bool) IN ring_carrier lw` THEN
  USE_THEN "surj" (fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool`
   (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  USE_THEN "sI" (MP_TAC o C AP_THM
   `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool`) THEN
  ASM_REWRITE_TAC[I_THM] THEN
  DISCH_THEN(MP_TAC o C AP_THM `w:B->bool`) THEN ASM_REWRITE_TAC[]);;

let LOCAL_CYCLIC_PAIR_COMPLETION_FIBRE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) (w:B->bool) (sg:B->B).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\ prime(extension_degree(k,l) h) /\
     sg IN group_carrier(galois_group(k,l) h) /\
     ~(sg = group_id(galois_group(k,l) h)) /\
     prime_ideal (ring_of_integers k) v /\
     ~(v = {ring_0(ring_of_integers k)}) /\
     prime_fibre (k,l) h v = {w}
     ==> ?fk fl.
           local_cyclic_pair
             (fraction_ring(adic_completion_ring (ring_of_integers k) v),fk)
             (completion_fibre (k,l) h v,fl)
             (completion_fibre_hom (k,l) h v)
             (\x. if x IN ring_carrier(completion_fibre (k,l) h v)
                  then sigma_tensor (k,l) h v sg x else x)
             (extension_degree(k,l) h) /\
           mtopology(absolute_value_metric
                      (fraction_ring(adic_completion_ring
                                       (ring_of_integers k) v)) fk) =
           adic_completion_field_topology (ring_of_integers k) v /\
           mtopology(absolute_value_metric (completion_fibre (k,l) h v) fl) =
           product_topology (prime_fibre (k,l) h v)
             (\P. adic_completion_field_topology (ring_of_integers l) P)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDLOC_COMPLETION_FIBRE_GALOIS) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[RING_OF_INTEGERS] o
    check (is_conj o concl)) THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers l) (w:B->bool) /\ IMAGE (h:A->B) v SUBSET w`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SET_RULE `(w:B->bool) IN {w}`) THEN
    FIRST_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    REWRITE_TAC[prime_fibre; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(w = {ring_0 (l:B ring)})` ASSUME_TAC THENL
   [MATCH_MP_TAC NUMBER_FIELD_PRIME_IDEAL_ABOVE_NONZERO THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `v:A->bool`] THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`;
    `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v)`;
    `ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) v)
       {a | ring_regular (adic_completion_ring (ring_of_integers k) v) a}`;
    `ideal_generated (adic_completion_ring (ring_of_integers (k:A ring)) v)
       (IMAGE (adic_completion_ring_map (ring_of_integers k) v) v)`;
    `\x. if x = ring_0(fraction_ring
                  (adic_completion_ring (ring_of_integers (k:A ring)) v))
         then &0
         else &2 zpow --(dedekind_valuation
               (adic_completion_ring (ring_of_integers k) v,
                fraction_ring
                 (adic_completion_ring (ring_of_integers k) v))
               (ring_fractionate
                 (adic_completion_ring (ring_of_integers k) v)
                 {a | ring_regular
                       (adic_completion_ring (ring_of_integers k) v) a})
               (ideal_generated
                 (adic_completion_ring (ring_of_integers k) v)
                 (IMAGE (adic_completion_ring_map (ring_of_integers k) v)
                        v)) x)`]
   CBDLOC_COMPLETION_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `fk = \x. if x = ring_0(fraction_ring
                      (adic_completion_ring (ring_of_integers (k:A ring)) v))
             then &0
             else &2 zpow --(dedekind_valuation
                   (adic_completion_ring (ring_of_integers k) v,
                    fraction_ring
                     (adic_completion_ring (ring_of_integers k) v))
                   (ring_fractionate
                     (adic_completion_ring (ring_of_integers k) v)
                     {a | ring_regular
                           (adic_completion_ring (ring_of_integers k) v) a})
                   (ideal_generated
                     (adic_completion_ring (ring_of_integers k) v)
                     (IMAGE (adic_completion_ring_map (ring_of_integers k) v)
                            v)) x)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`l:B ring`; `w:B->bool`;
    `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) w)`;
    `ring_fractionate (adic_completion_ring (ring_of_integers (l:B ring)) w)
       {a | ring_regular (adic_completion_ring (ring_of_integers l) w) a}`;
    `ideal_generated (adic_completion_ring (ring_of_integers (l:B ring)) w)
       (IMAGE (adic_completion_ring_map (ring_of_integers l) w) w)`;
    `\x. if x = ring_0(fraction_ring
                  (adic_completion_ring (ring_of_integers (l:B ring)) w))
         then &0
         else &2 zpow --(dedekind_valuation
               (adic_completion_ring (ring_of_integers l) w,
                fraction_ring
                 (adic_completion_ring (ring_of_integers l) w))
               (ring_fractionate
                 (adic_completion_ring (ring_of_integers l) w)
                 {a | ring_regular
                       (adic_completion_ring (ring_of_integers l) w) a})
               (ideal_generated
                 (adic_completion_ring (ring_of_integers l) w)
                 (IMAGE (adic_completion_ring_map (ring_of_integers l) w)
                        w)) x)`]
   CBDLOC_COMPLETION_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `fw = \x. if x = ring_0(fraction_ring
                      (adic_completion_ring (ring_of_integers (l:B ring)) w))
             then &0
             else &2 zpow --(dedekind_valuation
                   (adic_completion_ring (ring_of_integers l) w,
                    fraction_ring
                     (adic_completion_ring (ring_of_integers l) w))
                   (ring_fractionate
                     (adic_completion_ring (ring_of_integers l) w)
                     {a | ring_regular
                           (adic_completion_ring (ring_of_integers l) w) a})
                   (ideal_generated
                     (adic_completion_ring (ring_of_integers l) w)
                     (IMAGE (adic_completion_ring_map (ring_of_integers l) w)
                            w)) x)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `w:B->bool`;
    `fw:((num->B->bool)#(num->B->bool)->bool)->real`]
   CBDLOC_COMPLETION_FIBRE_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`fk:((num->A->bool)#(num->A->bool)->bool)->real`;
    `\x:(B->bool)->(num->B->bool)#(num->B->bool)->bool.
        (fw:((num->B->bool)#(num->B->bool)->bool)->real) (x (w:B->bool))`]
  THEN
  ASM_REWRITE_TAC[local_cyclic_pair]);;

(* ------------------------------------------------------------------------- *)
(* are_matching_on depends on the map s only through its values on the       *)
(* carrier of the large ring.                                                *)
(* ------------------------------------------------------------------------- *)

let CBDLOC_SIGMA_NORM_POW_EQ = prove
 (`!(G:A group) (s:A->A) (s':A->A) n x.
        (!y. y IN group_carrier G ==> s y IN group_carrier G) /\
        (!y. y IN group_carrier G ==> s' y = s y) /\
        x IN group_carrier G
        ==> sigma_norm_pow G s' n x = sigma_norm_pow G s n x`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[sigma_norm_pow] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN ASM_REWRITE_TAC[]);;

let CBDLOC_IS_TWISTED_ORBITAL_INTEGRAL_ON_EQ = prove
 (`!(G:A group) top (s:A->A) (s':A->A) d mu nu (psi:A->real^N) v.
        (!x. x IN group_carrier G ==> s' x = s x) /\
        measure_carrier mu = group_carrier G
        ==> (is_twisted_orbital_integral_on G top s' d mu nu psi v <=>
             is_twisted_orbital_integral_on G top s d mu nu psi v)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[is_twisted_orbital_integral_on; twisted_section_fn_on] THEN
  AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `w:A->real` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT
   `(a <=> a') /\ (b <=> b')
    ==> ((p /\ q /\ r /\ a) /\ b <=> (p /\ q /\ r /\ a') /\ b')`) THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `x:A` THEN REWRITE_TAC[] THEN
    ASM_CASES_TAC `(x:A) IN group_carrier G` THEN ASM_SIMP_TAC[];
    AP_TERM_TAC THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!m (f:A->real^N) g.
        (!x. x IN measure_carrier m ==> f x = g x)
        ==> measure_integral m f = measure_integral m g`) THEN
    ASM_SIMP_TAC[]]);;

let ARE_MATCHING_ON_EQ_ON_CARRIER = prove
 (`!(rk:A ring) topk (rl:B ring) topl (j:A->B) (s:B->B) (s':B->B) (n:num)
    (mul:(B^2^2)measure_space) (muk:(A^2^2)measure_space)
    (ph:B^2^2->complex) (f:A^2^2->complex).
     ring_homomorphism (rl,rl) s /\
     (!x. x IN ring_carrier rl ==> s' x = s x) /\
     haar_measure (general_linear_group rl)
                  (general_linear_topology rl topl) mul
     ==> (are_matching_on rk topk rl topl j s' n mul muk ph f <=>
          are_matching_on rk topk rl topl j s n mul muk ph f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g:B^2^2. g IN group_carrier(general_linear_group rl)
              ==> ring_matrix_map (s':B->B) g = ring_matrix_map (s:B->B) g`
  ASSUME_TAC THENL
   [REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MATRIX_MAP_EQ THEN EXISTS_TAC `rl:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:B^2^2. g IN group_carrier(general_linear_group rl)
              ==> ring_matrix_map (s:B->B) g IN
                  group_carrier(general_linear_group rl)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rl:B ring`; `rl:B ring`; `s:B->B`]
     (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_carrier (mul:(B^2^2)measure_space) =
    group_carrier(general_linear_group (rl:B ring))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[haar_measure; left_invariant_measure]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!d:B^2^2. d IN group_carrier(general_linear_group rl)
              ==> sigma_norm_pow (general_linear_group rl)
                    (ring_matrix_map (s':B->B)) n d =
                  sigma_norm_pow (general_linear_group rl)
                    (ring_matrix_map (s:B->B)) n d`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDLOC_SIGMA_NORM_POW_EQ THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d:B^2^2.
      {t | t IN group_carrier(general_linear_group rl) /\
           group_mul (general_linear_group rl)
             (group_mul (general_linear_group rl) t d)
             (group_inv (general_linear_group rl)
                (ring_matrix_map (s':B->B) t)) = d} =
      {t | t IN group_carrier(general_linear_group rl) /\
           group_mul (general_linear_group rl)
             (group_mul (general_linear_group rl) t d)
             (group_inv (general_linear_group rl)
                (ring_matrix_map (s:B->B) t)) = d}`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `t:B^2^2` THEN
    ASM_CASES_TAC
     `(t:B^2^2) IN group_carrier(general_linear_group (rl:B ring))` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!top (d:B^2^2) nu (psi:B^2^2->complex) v.
      is_twisted_orbital_integral_on (general_linear_group rl) top
        (ring_matrix_map (s':B->B)) d mul nu psi v <=>
      is_twisted_orbital_integral_on (general_linear_group rl) top
        (ring_matrix_map (s:B->B)) d mul nu psi v`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    MATCH_MP_TAC CBDLOC_IS_TWISTED_ORBITAL_INTEGRAL_ON_EQ THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[are_matching_on] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IMP_CONJ; NOT_EXISTS_THM; TAUT `~(a /\ b) <=> a ==> ~b`] THEN
  ASM_SIMP_TAC[]);;

the_interface := cbd_bad_localpair_saved_interface;;
type_invention_error := cbd_bad_localpair_saved_tie;;
