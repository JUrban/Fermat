(* ========================================================================= *)
(* The lattice tree of a ring R in a field K and the Bruhat-Tits tree: full  *)
(* lattices in K^2 as R-modules, their homothety classes (the vertices), the *)
(* actions of GL2(K) and PGL2(K) on the vertices and on the tree, and base   *)
(* change of lattices and vertices along an integral homomorphism.           *)
(*                                                                           *)
(* Representation: a pair of rings (R,K) with a map h:B->A (R:B ring, K:A    *)
(* ring), as in algebra_module (k,l) h. K^2 is A^2 with ring_vector_group,   *)
(* ring_matrix_vector_mul, ring_matrix_scalar, general_linear_group and      *)
(* projective_general_linear_group (Library/matrix_groups.ml), whose         *)
(* elements are the cosets of the scalar matrices. A lattice is a set        *)
(* L:A^2->bool with submodule R (lattice_module (R,K) h) L. A vertex is a    *)
(* homothety class of full lattices, a set of lattices, and the chosen       *)
(* lattice of a vertex x is @L. L IN x. The theorems here assume only that h *)
(* is a ring homomorphism; none needs K to be a field.                       *)
(*                                                                           *)
(* Constants: lattice_module (K^2 as an R-module), standard_lattice,         *)
(* full_lattice, lattice_vertex, lattice_vertices, standard_lattice_vertex,  *)
(* lattice_vertex_action, pgl_vertex_action, lattice_integral_hom,           *)
(* lattice_base_change, vertex_base_change, adjacent_lattice and             *)
(* bruhat_tits_edges.                                                        *)
(*                                                                           *)
(* Main results: the standard lattice is full and spanned by the standard    *)
(* basis (FULL_LATTICE_STANDARD_LATTICE, STANDARD_LATTICE_EQ_SPAN);          *)
(* GL2(K) maps full lattices to full lattices (FULL_LATTICE_IMAGE); two full *)
(* lattices give the same vertex iff they are homothetic                     *)
(* (LATTICE_VERTEX_EQ); GL2(K) and PGL2(K) act on the vertices               *)
(* (GROUP_ACTION_LATTICE_VERTEX_ACTION, GROUP_ACTION_PGL_VERTEX_ACTION) and  *)
(* on the Bruhat-Tits tree as graph actions (GRAPH_ACTION_BRUHAT_TITS_EDGES, *)
(* GRAPH_ACTION_BRUHAT_TITS_EDGES_PGL); base change maps full lattices to    *)
(* full lattices and vertices to vertices, compatibly with the actions       *)
(* (FULL_LATTICE_BASE_CHANGE, VERTEX_BASE_CHANGE_VERTEX,                     *)
(* VERTEX_BASE_CHANGE_ACTION).                                               *)
(*                                                                           *)
(* Uses: Library/modules.ml and Library/matrix_groups.ml, and                *)
(* FLT/graphs.ml (simple_graph, relation_graph, graph_action).               *)
(* FLT/graphs.ml needs Library/rstc.ml, which does not load with             *)
(* type_invention_error on: load it first when the flag is set.              *)
(*                                                                           *)
(* RING_VECTOR_MAP_MATRIX_VECTOR_MUL is RING_MATRIX_VECTOR_MUL_MAP with the  *)
(* sides exchanged.                                                          *)
(* ========================================================================= *)
(* Pruned for this repository: 40 of the 45 theorems of this file are kept.  *)

needs "Library/modules.ml";;
needs "Library/matrix_groups.ml";;
needs "FLT/graphs.ml";;

(* ------------------------------------------------------------------------- *)
(* Generic lemmas on vectors, matrices, spans and relation graphs.           *)
(* ------------------------------------------------------------------------- *)

(* Scalar matrices commute with matrices on sets of vectors.                 *)
let IMAGE_RING_MATRIX_VECTOR_MUL_SCALAR_COMM = prove
 (`!(K:A ring) (g:A^N^N) c L.
        ring_matrix K g /\ c IN ring_carrier K /\
        L SUBSET group_carrier(ring_vector_group K)
        ==> IMAGE (ring_matrix_vector_mul K g)
                  (IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K c))
                         L) =
            IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K c))
                  (IMAGE (ring_matrix_vector_mul K g) L)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[IMAGE_RING_MATRIX_VECTOR_MUL_MUL; RING_MATRIX_SCALAR] THEN
  ASM_SIMP_TAC[RING_MATRIX_SCALAR_CENTRAL]);;

let IMAGE_RING_MATRIX_VECTOR_MUL_SCALAR_SCALAR = prove
 (`!(K:A ring) c d (L:A^N->bool).
        c IN ring_carrier K /\ d IN ring_carrier K /\
        L SUBSET group_carrier(ring_vector_group K)
        ==> IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K d))
                  (IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K c))
                         L) =
            IMAGE (ring_matrix_vector_mul K
                    (ring_matrix_scalar K (ring_mul K d c))) L`,
  SIMP_TAC[IMAGE_RING_MATRIX_VECTOR_MUL_MUL; RING_MATRIX_SCALAR;
           RING_MATRIX_SCALAR_MUL]);;

(* A ring homomorphism applied to the coordinates commutes with matrices     *)
(* (RING_MATRIX_VECTOR_MUL_MAP with the sides exchanged).                    *)
let RING_VECTOR_MAP_MATRIX_VECTOR_MUL = prove
 (`!r r' (f:A->B) (m:A^N^M) (v:A^N).
        ring_homomorphism(r,r') f /\ ring_matrix r m /\ ring_vector r v
        ==> (lambda i. f((ring_matrix_vector_mul r m v)$i)):B^M =
            ring_matrix_vector_mul r' (ring_matrix_map f m)
              ((lambda i. f(v$i)):B^N)`,
  REWRITE_TAC[ring_matrix; ring_vector] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MATRIX_VECTOR_MUL_COMPONENT] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
   (MATCH_MP RING_HOMOMORPHISM_SUM th) o lhand o snd)) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; RING_MUL] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
  ASM_SIMP_TAC[IN_NUMSEG; o_THM; RING_MATRIX_MAP_COMPONENT; LAMBDA_BETA] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_MUL]);;

(* An injective map of V into itself that preserves the relation maps the    *)
(* edges of relation_graph V r to edges.                                     *)
let RELATION_GRAPH_IMAGE = prove
 (`!V (r:A->A->bool) f e.
        (!x. x IN V ==> f x IN V) /\
        (!x y. x IN V /\ y IN V /\ f x = f y ==> x = y) /\
        (!x y. x IN V /\ y IN V /\ r x y ==> r (f x) (f y)) /\
        e IN relation_graph V r
        ==> IMAGE f e IN relation_graph V r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[relation_graph; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A`
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)))))) THEN
  REWRITE_TAC[IMAGE_CLAUSES] THEN
  MAP_EVERY EXISTS_TAC [`(f:A->A) x`; `(f:A->A) y`] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The constants.                                                            *)
(* ------------------------------------------------------------------------- *)

(* K^2 as an R-module through h. *)
let lattice_module = new_definition
 `lattice_module (R:B ring,K:A ring) (h:B->A) =
        (ring_vector_group K:(A^2)group),
        (\c (v:A^2). (lambda i. ring_mul K (h c) (v$i)):A^2)`;;

(* The vectors with coordinates in the image of R.                          *)
let standard_lattice = new_definition
 `standard_lattice (R:B ring,K:A ring) (h:B->A) =
        {v:A^2 | !i. 1 <= i /\ i <= dimindex(:2)
                     ==> v$i IN IMAGE h (ring_carrier R)}`;;

(* An R-submodule of K^2, finitely generated, whose K-span is K^2. *)
let full_lattice = new_definition
 `full_lattice (R:B ring,K:A ring) (h:B->A) (L:A^2->bool) <=>
        submodule R (lattice_module (R,K) h) L /\
        finitely_generated_module R
          (submodule_generated R (lattice_module (R,K) h) L) /\
        module_span K (ring_vector_module K) L =
        group_carrier(ring_vector_group K:(A^2)group)`;;

(* The homothety class of L, the full lattices c L with c a unit of K.      *)
let lattice_vertex = new_definition
 `lattice_vertex (R:B ring,K:A ring) (h:B->A) (L:A^2->bool) =
        {L' | full_lattice (R,K) h L' /\
              ?c. ring_unit K c /\
                  L' = IMAGE (ring_matrix_vector_mul K
                               (ring_matrix_scalar K c:A^2^2)) L}`;;

(* The set of vertices.                                                     *)
let lattice_vertices = new_definition
 `lattice_vertices (R:B ring,K:A ring) (h:B->A) =
        {lattice_vertex (R,K) h L |L| full_lattice (R,K) h L}`;;

let standard_lattice_vertex = new_definition
 `standard_lattice_vertex (R:B ring,K:A ring) (h:B->A) =
        lattice_vertex (R,K) h (standard_lattice (R,K) h)`;;

(* g in GL2(K) acting on vertices, lattice by lattice (the image under v |-> *)
(* g v). *)
let lattice_vertex_action = new_definition
 `lattice_vertex_action (K:A ring) (g:A^2^2) (x:(A^2->bool)->bool) =
        IMAGE (IMAGE (ring_matrix_vector_mul K g)) x`;;

(* A map f of the fields and a map g of the rings, commuting with the        *)
(* algebra maps h' and h.                                                    *)
let lattice_integral_hom = new_definition
 `lattice_integral_hom ((R':D ring,K':C ring),(h':D->C))
                       ((R:B ring,K:A ring),(h:B->A)) (f:C->A,g:D->B) <=>
        ring_homomorphism (K',K) f /\ ring_homomorphism (R',R) g /\
        !r. r IN ring_carrier R' ==> f(h' r) = h(g r)`;;

(* The R-span of the image of L' under f coordinatewise.                    *)
let lattice_base_change = new_definition
 `lattice_base_change (R:B ring,K:A ring) (h:B->A) (f:C->A) (L':C^2->bool) =
        module_span R (lattice_module (R,K) h)
          (IMAGE (\v:C^2. (lambda i. f(v$i)):A^2) L')`;;

(* The vertex of the base change of a lattice of the vertex x (any lattice   *)
(* of x gives the same vertex).                                              *)
let vertex_base_change = new_definition
 `vertex_base_change (R:B ring,K:A ring) (h:B->A) (f:C->A)
                     (x:(C^2->bool)->bool) =
        lattice_vertex (R,K) h (lattice_base_change (R,K) h f (@L. L IN x))`;;

(* pi L < L' < L for an irreducible pi of R.                                *)
let adjacent_lattice = new_definition
 `adjacent_lattice (R:B ring,K:A ring) (h:B->A) (L:A^2->bool) L' <=>
        ?w. ring_irreducible R w /\
            IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K (h w):A^2^2))
                  L PSUBSET L' /\
            L' PSUBSET L`;;

(* The edges of the Bruhat-Tits tree on lattice_vertices (R,K) h, between   *)
(* the classes of adjacent lattices.                                        *)
let bruhat_tits_edges = new_definition
 `bruhat_tits_edges (R:B ring,K:A ring) (h:B->A) =
        relation_graph (lattice_vertices (R,K) h)
          (\x y. ?L L'. full_lattice (R,K) h L /\ full_lattice (R,K) h L' /\
                        x = lattice_vertex (R,K) h L /\
                        y = lattice_vertex (R,K) h L' /\
                        adjacent_lattice (R,K) h L L')`;;

(* ------------------------------------------------------------------------- *)
(* K^2 as an R-module and the standard lattice.                              *)
(* ------------------------------------------------------------------------- *)

(* lattice_module is ring_vector_module with the scalars restricted along    *)
(* h.                                                                        *)
let LATTICE_MODULE_RESTRICT = prove
 (`!(R:B ring) (K:A ring) (h:B->A).
        lattice_module (R,K) h =
        (FST(ring_vector_module K:(A^2)group#(A->A^2->A^2)),
         \c. SND(ring_vector_module K:(A^2)group#(A->A^2->A^2)) (h c))`,
  REWRITE_TAC[lattice_module; ring_vector_module; FST; SND]);;

let LATTICE_MODULE_FST_SND = prove
 (`!(R:B ring) (K:A ring) (h:B->A).
        FST(lattice_module (R,K) h) = ring_vector_group K /\
        SND(lattice_module (R,K) h) =
        (\c (v:A^2). (lambda i. ring_mul K (h c) (v$i)):A^2)`,
  REWRITE_TAC[lattice_module; FST; SND]);;

(* K^2 is an R-module through h.                                             *)
let MODULE_LATTICE_MODULE = prove
 (`!(R:B ring) (K:A ring) (h:B->A).
        ring_homomorphism(R,K) h ==> module R (lattice_module (R,K) h)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[LATTICE_MODULE_RESTRICT] THEN
  MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `K:A ring` THEN
  ASM_REWRITE_TAC[PAIR; MODULE_RING_VECTOR_MODULE]);;

(* A matrix acts R-linearly.                                                 *)
let MODULE_HOMOMORPHISM_LATTICE_MODULE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (g:A^2^2).
        ring_homomorphism(R,K) h /\ ring_matrix K g
        ==> module_homomorphism R
             (lattice_module (R,K) h,lattice_module (R,K) h)
             (ring_matrix_vector_mul K g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LATTICE_MODULE_RESTRICT] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_RESTRICT_SCALARS THEN
  EXISTS_TAC `K:A ring` THEN
  ASM_SIMP_TAC[PAIR; ETA_AX; MODULE_HOMOMORPHISM_RING_MATRIX_VECTOR_MUL]);;

let STANDARD_LATTICE_SUBSET = prove
 (`!(R:B ring) (K:A ring) (h:B->A).
        ring_homomorphism(R,K) h
        ==> standard_lattice (R,K) h SUBSET
            group_carrier(ring_vector_group K:(A^2)group)`,
  REWRITE_TAC[standard_lattice; RING_VECTOR_GROUP; SUBSET; IN_ELIM_THM;
              ring_vector; IN_IMAGE] THEN
  MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

(* The standard lattice is an R-submodule of K^2.                            *)
let SUBMODULE_STANDARD_LATTICE = prove
 (`!(R:B ring) (K:A ring) (h:B->A).
        ring_homomorphism(R,K) h
        ==> submodule R (lattice_module (R,K) h) (standard_lattice (R,K) h)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[lattice_module; submodule; subgroup_of; RING_VECTOR_GROUP] THEN
  ASM_SIMP_TAC[REWRITE_RULE[RING_VECTOR_GROUP] STANDARD_LATTICE_SUBSET] THEN
  REWRITE_TAC[standard_lattice; IN_ELIM_THM] THEN
  SIMP_TAC[LAMBDA_BETA; IN_IMAGE] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `ring_0 R:B` THEN
    ASM_REWRITE_TAC[RING_0];
    X_GEN_TAC `v:A^2` THEN DISCH_TAC THEN X_GEN_TAC `i:num` THEN
    STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_neg R x:B` THEN ASM_SIMP_TAC[RING_NEG];
    MAP_EVERY X_GEN_TAC [`v:A^2`; `w:A^2`] THEN STRIP_TAC THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_add R x y:B` THEN ASM_SIMP_TAC[RING_ADD];
    MAP_EVERY X_GEN_TAC [`c:B`; `v:A^2`] THEN STRIP_TAC THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_mul R c x:B` THEN ASM_SIMP_TAC[RING_MUL]]);;

let RING_VECTOR_BASIS_IN_STANDARD_LATTICE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) j.
        ring_homomorphism(R,K) h
        ==> (ring_vector_basis K j:A^2) IN standard_lattice (R,K) h`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[standard_lattice; IN_ELIM_THM; ring_vector_basis; LAMBDA_BETA] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN COND_CASES_TAC THENL
   [EXISTS_TAC `ring_1 R:B`; EXISTS_TAC `ring_0 R:B`] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; RING_0; RING_1]);;

let STANDARD_LATTICE_EQ_SPAN = prove
 (`!(R:B ring) (K:A ring) (h:B->A).
        ring_homomorphism(R,K) h
        ==> standard_lattice (R,K) h =
            module_span R (lattice_module (R,K) h)
              (IMAGE (ring_vector_basis K) (1..dimindex(:2)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_LATTICE_MODULE) THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC;
    TRANS_TAC SUBSET_TRANS
     `module_span R (lattice_module (R,K) h)
                  (standard_lattice (R,K) (h:B->A))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_SPAN_MONO THEN
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE;
                   RING_VECTOR_BASIS_IN_STANDARD_LATTICE];
      MATCH_MP_TAC(SET_RULE `(s:A^2->bool) = t ==> s SUBSET t`) THEN
      ASM_SIMP_TAC[MODULE_SPAN_EQ_SELF; SUBMODULE_STANDARD_LATTICE]]] THEN
  MP_TAC(ISPECL [`R:B ring`; `lattice_module (R,K) (h:B->A)`;
                 `IMAGE (ring_vector_basis K) (1..dimindex(:2)):A^2->bool`]
         SUBMODULE_MODULE_SPAN) THEN
  ASM_REWRITE_TAC[SUBMODULE_GEN; subgroup_of; LATTICE_MODULE_FST_SND] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. 1 <= j /\ j <= dimindex(:2)
        ==> (ring_vector_basis K j:A^2) IN
            module_span R (lattice_module (R,K) (h:B->A))
              (IMAGE (ring_vector_basis K) (1..dimindex(:2)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[lattice_module] THEN
    MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RING_VECTOR_GROUP; IN_ELIM_THM;
                RING_VECTOR_RING_VECTOR_BASIS] THEN
    REWRITE_TAC[IN_IMAGE; IN_NUMSEG] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `v:A^2` THEN
  REWRITE_TAC[standard_lattice; IN_ELIM_THM; DIMINDEX_2; IN_IMAGE] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `1`) THEN FIRST_X_ASSUM(MP_TAC o SPEC `2`) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[DIMINDEX_2]) THEN
  SUBGOAL_THEN
   `v = group_mul (ring_vector_group K)
          ((lambda i. ring_mul K ((h:B->A) a)
                        ((ring_vector_basis K 1:A^2)$i)):A^2)
          ((lambda i. ring_mul K (h b)
                        ((ring_vector_basis K 2:A^2)$i)):A^2)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `(h:B->A) a IN ring_carrier K /\ h b IN ring_carrier K`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    REWRITE_TAC[RING_VECTOR_GROUP] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2;
             ring_vector_basis] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_ADD_RZERO;
                 RING_ADD_LZERO; RING_0];
    FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN CONV_TAC NUM_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* Full lattices.                                                            *)
(* ------------------------------------------------------------------------- *)

let FULL_LATTICE_IMP_SUBSET = prove
 (`!(R:B ring) (K:A ring) (h:B->A) L.
        full_lattice (R,K) h L
        ==> L SUBSET group_carrier(ring_vector_group K:(A^2)group)`,
  REWRITE_TAC[full_lattice; lattice_module] THEN
  MESON_TAC[SUBMODULE_IMP_SUBSET]);;

(* Full lattices: a finite subset spans L.                                   *)
let FULL_LATTICE_ALT = prove
 (`!(R:B ring) (K:A ring) (h:B->A) L.
        ring_homomorphism(R,K) h
        ==> (full_lattice (R,K) h L <=>
             submodule R (lattice_module (R,K) h) L /\
             (?b. FINITE b /\ b SUBSET L /\
                  module_span R (lattice_module (R,K) h) b = L) /\
             module_span K (ring_vector_module K) L =
             group_carrier(ring_vector_group K:(A^2)group))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[full_lattice] THEN
  MATCH_MP_TAC(TAUT
   `(p ==> (q <=> q')) ==> (p /\ q /\ r <=> p /\ q' /\ r)`) THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_LATTICE_MODULE) THEN
  ASM_SIMP_TAC[SUBMODULE_GENERATED_OF_SUBMODULE] THEN
  MP_TAC(ISPECL [`R:B ring`; `FST(lattice_module (R,K) (h:B->A))`;
                 `SND(lattice_module (R,K) (h:B->A))`; `L:A^2->bool`]
         FINITELY_GENERATED_MODULE_SUBGROUP_GENERATED) THEN
  ASM_REWRITE_TAC[PAIR]);;

let FULL_LATTICE_IMAGE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (g:A^2^2) L.
        ring_homomorphism(R,K) h /\
        g IN group_carrier(general_linear_group K) /\
        full_lattice (R,K) h L
        ==> full_lattice (R,K) h (IMAGE (ring_matrix_vector_mul K g) L)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(fun th -> ASSUME_TAC(MATCH_MP FULL_LATTICE_IMP_SUBSET th) THEN
                       MP_TAC th) THEN
  ASM_SIMP_TAC[FULL_LATTICE_ALT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `b:A^2->bool` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  SUBGOAL_THEN `ring_matrix K (g:A^2^2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_LATTICE_MODULE) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `g:A^2^2`]
         MODULE_HOMOMORPHISM_LATTICE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `lattice_module (R,K) (h:B->A)` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `IMAGE (ring_matrix_vector_mul K (g:A^2^2)) b` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_SUBSET] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
      [GSYM th]) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC MODULE_SPAN_HOMOMORPHIC_IMAGE_GEN THEN
    ASM_REWRITE_TAC[LATTICE_MODULE_FST_SND] THEN ASM SET_TAC[];
    TRANS_TAC EQ_TRANS
     `IMAGE (ring_matrix_vector_mul K (g:A^2^2))
            (module_span K (ring_vector_module K) L)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC MODULE_SPAN_HOMOMORPHIC_IMAGE_GEN THEN
      ASM_SIMP_TAC[MODULE_RING_VECTOR_MODULE;
                   MODULE_HOMOMORPHISM_RING_MATRIX_VECTOR_MUL] THEN
      ASM_REWRITE_TAC[ring_vector_module];
      ASM_SIMP_TAC[IMAGE_RING_MATRIX_VECTOR_MUL_GENERAL_LINEAR_GROUP]]]);;

let FULL_LATTICE_STANDARD_LATTICE = prove
 (`!(R:B ring) (K:A ring) (h:B->A).
        ring_homomorphism(R,K) h
        ==> full_lattice (R,K) h (standard_lattice (R,K) h)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[FULL_LATTICE_ALT] THEN
  ASM_SIMP_TAC[SUBMODULE_STANDARD_LATTICE] THEN CONJ_TAC THENL
   [EXISTS_TAC `IMAGE (ring_vector_basis K) (1..dimindex(:2)):A^2->bool` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG; SUBSET; FORALL_IN_IMAGE;
                 RING_VECTOR_BASIS_IN_STANDARD_LATTICE] THEN
    ASM_SIMP_TAC[GSYM STANDARD_LATTICE_EQ_SPAN];
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MP_TAC(INST_TYPE [`:2`,`:N`]
        (ISPEC `K:A ring` MODULE_RING_VECTOR_MODULE)) THEN
      REWRITE_TAC[ring_vector_module] THEN SIMP_TAC[MODULE_SPAN_SUBSET];
      MP_TAC(INST_TYPE [`:2`,`:N`]
        (ISPEC `K:A ring` MODULE_SPAN_RING_VECTOR_BASIS)) THEN
      REWRITE_TAC[RING_VECTOR_MODULE_FST_SND] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC MODULE_SPAN_MONO THEN
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE;
                   RING_VECTOR_BASIS_IN_STANDARD_LATTICE]]]);;

(* ------------------------------------------------------------------------- *)
(* Vertices: homothety classes of full lattices.                             *)
(* ------------------------------------------------------------------------- *)

(* The lattices of the vertex of L are the full lattices homothetic to L.    *)
let IN_LATTICE_VERTEX = prove
 (`!(R:B ring) (K:A ring) (h:B->A) L L'.
        L' IN lattice_vertex (R,K) h L <=>
        full_lattice (R,K) h L' /\
        ?c. ring_unit K c /\
            L' = IMAGE (ring_matrix_vector_mul K
                         (ring_matrix_scalar K c:A^2^2)) L`,
  REWRITE_TAC[lattice_vertex; IN_ELIM_THM]);;

let LATTICE_VERTEX_REFL = prove
 (`!(R:B ring) (K:A ring) (h:B->A) L.
        full_lattice (R,K) h L ==> L IN lattice_vertex (R,K) h L`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[IN_LATTICE_VERTEX] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FULL_LATTICE_IMP_SUBSET) THEN
  EXISTS_TAC `ring_1 K:A` THEN
  ASM_SIMP_TAC[RING_UNIT_1; RING_MATRIX_SCALAR_1;
               IMAGE_RING_MATRIX_VECTOR_MUL_1]);;

let LATTICE_VERTEX_SUBSET = prove
 (`!(R:B ring) (K:A ring) (h:B->A) L.
        lattice_vertex (R,K) h L SUBSET {L' | full_lattice (R,K) h L'}`,
  SIMP_TAC[SUBSET; IN_LATTICE_VERTEX; IN_ELIM_THM]);;

let LATTICE_VERTEX_EQ = prove
 (`!(R:B ring) (K:A ring) (h:B->A) L L'.
        full_lattice (R,K) h L /\ full_lattice (R,K) h L'
        ==> (lattice_vertex (R,K) h L = lattice_vertex (R,K) h L' <=>
             ?c. ring_unit K c /\
                 L' = IMAGE (ring_matrix_vector_mul K
                              (ring_matrix_scalar K c:A^2^2)) L)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `L':A^2->bool`]
      LATTICE_VERTEX_REFL) THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    SIMP_TAC[IN_LATTICE_VERTEX];
    DISCH_THEN(X_CHOOSE_THEN `c:A`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FULL_LATTICE_IMP_SUBSET o
    check (fun th -> rand(concl th) = `L:A^2->bool`)) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_LATTICE_VERTEX] THEN
  X_GEN_TAC `M:A^2->bool` THEN AP_TERM_TAC THEN EQ_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THENL
   [EXISTS_TAC `ring_mul K d (ring_inv K c):A` THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV; RING_MUL; RING_INV;
                 IMAGE_RING_MATRIX_VECTOR_MUL_SCALAR_SCALAR] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_MUL_LINV; RING_MUL_RID];
    EXISTS_TAC `ring_mul K d c:A` THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; IMAGE_RING_MATRIX_VECTOR_MUL_SCALAR_SCALAR]]);;

let IN_LATTICE_VERTICES = prove
 (`!(R:B ring) (K:A ring) (h:B->A) x.
        x IN lattice_vertices (R,K) h <=>
        ?L. full_lattice (R,K) h L /\ x = lattice_vertex (R,K) h L`,
  REWRITE_TAC[lattice_vertices; IN_ELIM_THM] THEN MESON_TAC[]);;

let LATTICE_VERTEX_IN_LATTICE_VERTICES = prove
 (`!(R:B ring) (K:A ring) (h:B->A) L.
        full_lattice (R,K) h L
        ==> lattice_vertex (R,K) h L IN lattice_vertices (R,K) h`,
  REWRITE_TAC[IN_LATTICE_VERTICES] THEN MESON_TAC[]);;

(* A vertex is the vertex of each of its lattices.                           *)
let LATTICE_VERTEX_OF_MEMBER = prove
 (`!(R:B ring) (K:A ring) (h:B->A) x L.
        x IN lattice_vertices (R,K) h /\ L IN x
        ==> full_lattice (R,K) h L /\ x = lattice_vertex (R,K) h L`,
  REWRITE_TAC[IN_LATTICE_VERTICES] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `L0:A^2->bool` STRIP_ASSUME_TAC) MP_TAC) THEN
  ASM_REWRITE_TAC[IN_LATTICE_VERTEX] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `L0:A^2->bool`;
                 `L:A^2->bool`] LATTICE_VERTEX_EQ) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* The chosen lattice of a vertex.                                           *)
let LATTICE_VERTICES_REPRESENTATIVE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) x.
        x IN lattice_vertices (R,K) h
        ==> (@L. L IN x) IN x /\ full_lattice (R,K) h (@L. L IN x) /\
            x = lattice_vertex (R,K) h (@L. L IN x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [CONV_TAC SELECT_CONV THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_LATTICE_VERTICES]) THEN
    MESON_TAC[LATTICE_VERTEX_REFL];
    ASM_MESON_TAC[LATTICE_VERTEX_OF_MEMBER]]);;

let LATTICE_VERTICES_SUBSET = prove
 (`!(R:B ring) (K:A ring) (h:B->A) x.
        x IN lattice_vertices (R,K) h
        ==> x SUBSET {L | full_lattice (R,K) h L}`,
  REWRITE_TAC[IN_LATTICE_VERTICES] THEN
  MESON_TAC[LATTICE_VERTEX_SUBSET]);;

let STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES = prove
 (`!(R:B ring) (K:A ring) (h:B->A).
        ring_homomorphism(R,K) h
        ==> standard_lattice_vertex (R,K) h IN lattice_vertices (R,K) h`,
  SIMP_TAC[standard_lattice_vertex; LATTICE_VERTEX_IN_LATTICE_VERTICES;
           FULL_LATTICE_STANDARD_LATTICE]);;

(* ------------------------------------------------------------------------- *)
(* The actions of GL2(K) and PGL2(K) on the vertices.                        *)
(* ------------------------------------------------------------------------- *)

let LATTICE_VERTEX_ACTION_VERTEX = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (g:A^2^2) L.
        ring_homomorphism(R,K) h /\
        g IN group_carrier(general_linear_group K) /\
        full_lattice (R,K) h L
        ==> lattice_vertex_action K g (lattice_vertex (R,K) h L) =
            lattice_vertex (R,K) h (IMAGE (ring_matrix_vector_mul K g) L)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix K (g:A^2^2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FULL_LATTICE_IMP_SUBSET) THEN
  REWRITE_TAC[lattice_vertex_action] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC `M:A^2->bool` THEN REWRITE_TAC[IN_IMAGE; IN_LATTICE_VERTEX] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `N:A^2->bool` (CONJUNCTS_THEN2 SUBST1_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `c:A`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))))) THEN
    ASM_SIMP_TAC[FULL_LATTICE_IMAGE] THEN EXISTS_TAC `c:A` THEN
    ASM_SIMP_TAC[IMAGE_RING_MATRIX_VECTOR_MUL_SCALAR_COMM;
                 RING_UNIT_IN_CARRIER];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `c:A`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
    EXISTS_TAC
     `IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K c:A^2^2)) L` THEN
    ASM_SIMP_TAC[IMAGE_RING_MATRIX_VECTOR_MUL_SCALAR_COMM;
                 RING_UNIT_IN_CARRIER] THEN
    CONJ_TAC THENL [MATCH_MP_TAC FULL_LATTICE_IMAGE; EXISTS_TAC `c:A`] THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP]]);;

(* GL2(K) acts on the vertices.                                              *)
let GROUP_ACTION_LATTICE_VERTEX_ACTION = prove
 (`!(R:B ring) (K:A ring) (h:B->A).
        ring_homomorphism(R,K) h
        ==> group_action (general_linear_group K:(A^2^2)group)
                         (lattice_vertices (R,K) h) (lattice_vertex_action K)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `lattice_vertex_action (K:A ring) =
    IMAGE o (IMAGE o ring_matrix_vector_mul K:A^2^2->A^2->A^2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; lattice_vertex_action]; ALL_TAC] THEN
  MATCH_MP_TAC GROUP_ACTION_IMAGE THEN
  EXISTS_TAC `{L:A^2->bool | full_lattice (R,K) (h:B->A) L}` THEN
  REWRITE_TAC[LATTICE_VERTICES_SUBSET] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_ACTION_IMAGE THEN
    EXISTS_TAC `{v:A^2 | ring_vector K v}` THEN
    REWRITE_TAC[GROUP_ACTION_GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [MESON_TAC[REWRITE_RULE[RING_VECTOR_GROUP] FULL_LATTICE_IMP_SUBSET];
      ASM_SIMP_TAC[FULL_LATTICE_IMAGE]];
    REWRITE_TAC[o_THM; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    X_GEN_TAC `g:A^2^2` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_LATTICE_VERTICES; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `x:(A^2->bool)->bool` THEN X_GEN_TAC `L:A^2->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    EXISTS_TAC `IMAGE (ring_matrix_vector_mul K (g:A^2^2)) L` THEN
    ASM_SIMP_TAC[FULL_LATTICE_IMAGE; GSYM lattice_vertex_action;
                 LATTICE_VERTEX_ACTION_VERTEX]]);;

let LATTICE_VERTEX_ACTION_IN_LATTICE_VERTICES = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (g:A^2^2) x.
        ring_homomorphism(R,K) h /\
        g IN group_carrier(general_linear_group K) /\
        x IN lattice_vertices (R,K) h
        ==> lattice_vertex_action K g x IN lattice_vertices (R,K) h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
    GROUP_ACTION_LATTICE_VERTEX_ACTION) THEN
  ASM_REWRITE_TAC[group_action] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]);;

(* Scalar matrices of units act trivially on the vertices.                   *)
let LATTICE_VERTEX_ACTION_SCALAR = prove
 (`!(R:B ring) (K:A ring) (h:B->A) c x.
        ring_homomorphism(R,K) h /\ ring_unit K c /\
        x IN lattice_vertices (R,K) h
        ==> lattice_vertex_action K (ring_matrix_scalar K c:A^2^2) x = x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_LATTICE_VERTICES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `L:A^2->bool` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  ASM_SIMP_TAC[LATTICE_VERTEX_ACTION_VERTEX;
               RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP] THEN
  CONV_TAC SYM_CONV THEN
  W(MP_TAC o PART_MATCH (lhand o rand) LATTICE_VERTEX_EQ o snd) THEN
  ASM_SIMP_TAC[FULL_LATTICE_IMAGE; RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP] THEN
  DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Bruhat-Tits tree.                                                     *)
(* ------------------------------------------------------------------------- *)

(* GL2(K) preserves adjacency of lattices.                                   *)
let ADJACENT_LATTICE_IMAGE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (g:A^2^2) L L'.
        ring_homomorphism(R,K) h /\
        g IN group_carrier(general_linear_group K) /\
        L SUBSET group_carrier(ring_vector_group K) /\
        L' SUBSET group_carrier(ring_vector_group K) /\
        adjacent_lattice (R,K) h L L'
        ==> adjacent_lattice (R,K) h (IMAGE (ring_matrix_vector_mul K g) L)
                                     (IMAGE (ring_matrix_vector_mul K g) L')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[adjacent_lattice] THEN STRIP_TAC THEN
  EXISTS_TAC `w:B` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_matrix K (g:A^2^2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:B->A) w IN ring_carrier K` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; ring_irreducible];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM IMAGE_RING_MATRIX_VECTOR_MUL_SCALAR_COMM] THEN
  MP_TAC(ISPECL [`K:A ring`; `g:A^2^2`] RING_MATRIX_VECTOR_MUL_LCANCEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_VECTOR_GROUP]) THEN
  CONJ_TAC THEN MATCH_MP_TAC(SET_RULE
   `(!x y. x IN t /\ y IN t ==> ((f:A^2->A^2) x = f y <=> x = y)) /\
    s PSUBSET t ==> IMAGE f s PSUBSET IMAGE f t`) THEN
  ASM_REWRITE_TAC[] THEN ASM SET_TAC[]);;

(* The Bruhat-Tits tree is a simple graph on the vertices.                   *)
let SIMPLE_GRAPH_BRUHAT_TITS_EDGES = prove
 (`!(R:B ring) (K:A ring) (h:B->A).
        simple_graph (lattice_vertices (R,K) h) (bruhat_tits_edges (R,K) h)`,
  REWRITE_TAC[bruhat_tits_edges; SIMPLE_GRAPH_RELATION_GRAPH]);;

(* GL2(K) acts on the Bruhat-Tits tree.                                      *)
let GRAPH_ACTION_BRUHAT_TITS_EDGES = prove
 (`!(R:B ring) (K:A ring) (h:B->A).
        ring_homomorphism(R,K) h
        ==> graph_action (general_linear_group K:(A^2^2)group)
              (lattice_vertices (R,K) h) (bruhat_tits_edges (R,K) h)
              (lattice_vertex_action K)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[graph_action] THEN
  ASM_SIMP_TAC[GROUP_ACTION_LATTICE_VERTEX_ACTION] THEN
  MAP_EVERY X_GEN_TAC [`g:A^2^2`; `e:((A^2->bool)->bool)->bool`] THEN
  STRIP_TAC THEN REWRITE_TAC[bruhat_tits_edges] THEN
  MATCH_MP_TAC RELATION_GRAPH_IMAGE THEN
  ASM_REWRITE_TAC[GSYM bruhat_tits_edges] THEN
  ASM_SIMP_TAC[LATTICE_VERTEX_ACTION_IN_LATTICE_VERTICES] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
      GROUP_ACTION_LATTICE_VERTEX_ACTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC GROUP_ACTION_INJECTIVE THEN
    MAP_EVERY EXISTS_TAC [`general_linear_group K:(A^2^2)group`;
                          `lattice_vertices (R,K) (h:B->A)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:(A^2->bool)->bool`; `y:(A^2->bool)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `L:A^2->bool` (X_CHOOSE_THEN `L':A^2->bool`
     STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC [`IMAGE (ring_matrix_vector_mul K (g:A^2^2)) L`;
                        `IMAGE (ring_matrix_vector_mul K (g:A^2^2)) L'`] THEN
  ASM_SIMP_TAC[FULL_LATTICE_IMAGE; LATTICE_VERTEX_ACTION_VERTEX] THEN
  MATCH_MP_TAC ADJACENT_LATTICE_IMAGE THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
    FULL_LATTICE_IMP_SUBSET) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Base change along an integral homomorphism.                               *)
(* ------------------------------------------------------------------------- *)

(* f applied to the coordinates: additive, semilinear over the ring map and  *)
(* over the field map.                                                       *)
let LATTICE_INTEGRAL_HOM_VECTOR_MAP = prove
 (`!(R':D ring) (K':C ring) (h':D->C) (R:B ring) (K:A ring) (h:B->A) f g.
        lattice_integral_hom ((R',K'),h') ((R,K),h) (f,g) /\
        ring_homomorphism(R',K') h'
        ==> group_homomorphism (ring_vector_group K':(C^2)group,
                                ring_vector_group K)
                               (\v:C^2. (lambda i. f(v$i)):A^2) /\
            (!c (v:C^2). c IN ring_carrier R' /\
                   v IN group_carrier(ring_vector_group K')
                   ==> (lambda i. f((SND(lattice_module (R',K') h') c v)$i)) =
                       SND(lattice_module (R,K) h) (g c)
                          ((lambda i. f(v$i)):A^2)) /\
            (!c (v:C^2). c IN ring_carrier K' /\
                   v IN group_carrier(ring_vector_group K')
                   ==> (lambda i. f((SND(ring_vector_module K') c v)$i)) =
                       SND(ring_vector_module K) (f c)
                          ((lambda i. f(v$i)):A^2)) /\
            (!v:C^2. v IN group_carrier(ring_vector_group K')
                     ==> (lambda i. f(v$i)):A^2 IN
                         group_carrier(ring_vector_group K))`,
  REWRITE_TAC[lattice_integral_hom] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> rand(concl th) = `h':D->C`)) THEN
  REWRITE_TAC[RING_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  REWRITE_TAC[LATTICE_MODULE_FST_SND; RING_VECTOR_MODULE_FST_SND] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; RING_VECTOR_GROUP; SUBSET;
              FORALL_IN_IMAGE; IN_ELIM_THM; ring_vector] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  ASM_SIMP_TAC[RING_MUL; RING_ADD; RING_NEG]);;

let LATTICE_BASE_CHANGE_SPAN = prove
 (`!(R':D ring) (K':C ring) (h':D->C) (R:B ring) (K:A ring) (h:B->A) f g s.
        lattice_integral_hom ((R',K'),h') ((R,K),h) (f,g) /\
        ring_homomorphism(R',K') h' /\ ring_homomorphism(R,K) h /\
        s SUBSET group_carrier(ring_vector_group K')
        ==> lattice_base_change (R,K) h f
              (module_span R' (lattice_module (R',K') h') s) =
            module_span R (lattice_module (R,K) h)
              (IMAGE (\v:C^2. (lambda i. f(v$i)):A^2) s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[lattice_base_change] THEN
  MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `R:B ring`; `K:A ring`;
                 `h:B->A`; `f:C->A`; `g:D->B`]
    LATTICE_INTEGRAL_HOM_VECTOR_MAP) THEN
  ASM_REWRITE_TAC[LATTICE_MODULE_FST_SND; RING_VECTOR_MODULE_FST_SND] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lattice_integral_hom]) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] MODULE_LATTICE_MODULE) THEN
  MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`]
    MODULE_LATTICE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (rand o rand) MODULE_SPAN_SPAN o rand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MODULE_SPAN_MONO THEN
    MATCH_MP_TAC MODULE_SPAN_SEMILINEAR_IMAGE_SUBSET THEN
    EXISTS_TAC `g:D->B` THEN ASM_REWRITE_TAC[LATTICE_MODULE_FST_SND];
    MATCH_MP_TAC MODULE_SPAN_MONO THEN MATCH_MP_TAC IMAGE_SUBSET THEN
    ONCE_REWRITE_TAC[LATTICE_MODULE_RESTRICT] THEN
    ASM_REWRITE_TAC[RING_VECTOR_MODULE_FST_SND] THEN
    MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN ASM_REWRITE_TAC[]]);;

let FULL_LATTICE_BASE_CHANGE = prove
 (`!(R':D ring) (K':C ring) (h':D->C) (R:B ring) (K:A ring) (h:B->A) f g L'.
        lattice_integral_hom ((R',K'),h') ((R,K),h) (f,g) /\
        ring_homomorphism(R',K') h' /\ ring_homomorphism(R,K) h /\
        full_lattice (R',K') h' L'
        ==> full_lattice (R,K) h (lattice_base_change (R,K) h f L')`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(fun th -> ASSUME_TAC(MATCH_MP FULL_LATTICE_IMP_SUBSET th) THEN
                       MP_TAC th) THEN
  ASM_SIMP_TAC[FULL_LATTICE_ALT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `b:C^2->bool` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `R:B ring`; `K:A ring`;
                 `h:B->A`; `f:C->A`; `g:D->B`]
    LATTICE_INTEGRAL_HOM_VECTOR_MAP) THEN
  ASM_REWRITE_TAC[LATTICE_MODULE_FST_SND; RING_VECTOR_MODULE_FST_SND] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lattice_integral_hom]) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] MODULE_LATTICE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `IMAGE (\v:C^2. (lambda i. f(v$i)):A^2) L' SUBSET
    lattice_base_change (R:B ring,K) (h:B->A) f L'`
  ASSUME_TAC THENL
   [REWRITE_TAC[lattice_base_change] THEN
    ONCE_REWRITE_TAC[LATTICE_MODULE_RESTRICT] THEN
    REWRITE_TAC[RING_VECTOR_MODULE_FST_SND] THEN
    MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[lattice_base_change] THEN ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN];
    EXISTS_TAC `IMAGE (\v:C^2. (lambda i. f(v$i)):A^2) b` THEN
    SUBGOAL_THEN
     `lattice_base_change (R:B ring,K) (h:B->A) f L' =
      module_span R (lattice_module (R,K) h)
        (IMAGE (\v:C^2. (lambda i. f(v$i)):A^2) b)`
    ASSUME_TAC THENL
     [FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
        [GSYM th]) o check (fun th -> is_eq(concl th) &&
                                      rand(concl th) = `L':C^2->bool`)) THEN
      MATCH_MP_TAC LATTICE_BASE_CHANGE_SPAN THEN
      EXISTS_TAC `g:D->B` THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
      ONCE_REWRITE_TAC[LATTICE_MODULE_RESTRICT] THEN
      REWRITE_TAC[RING_VECTOR_MODULE_FST_SND] THEN
      MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MP_TAC(INST_TYPE [`:2`,`:N`]
      (ISPEC `K:A ring` MODULE_RING_VECTOR_MODULE)) THEN
    REWRITE_TAC[ring_vector_module] THEN SIMP_TAC[MODULE_SPAN_SUBSET];
    ALL_TAC] THEN
  MP_TAC(INST_TYPE [`:2`,`:N`]
   (ISPEC `K:A ring` MODULE_SPAN_RING_VECTOR_BASIS)) THEN
  REWRITE_TAC[RING_VECTOR_MODULE_FST_SND] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  W(MP_TAC o PART_MATCH (rand o rand) MODULE_SPAN_SPAN o rand o snd) THEN
  REWRITE_TAC[MODULE_RING_VECTOR_MODULE] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC MODULE_SPAN_MONO THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_NUMSEG] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_vector_basis K j:A^2 =
    (\v:C^2. (lambda i. f(v$i)):A^2) (ring_vector_basis K' j)`
  SUBST1_TAC THENL
   [SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_vector_basis] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  MATCH_MP_TAC(SET_RULE
   `!(f:C^2->A^2) s t u x.
        x IN s /\ IMAGE f s SUBSET t /\ t SUBSET u ==> f x IN u`) THEN
  EXISTS_TAC `module_span K' (ring_vector_module K') (L':C^2->bool)` THEN
  EXISTS_TAC `module_span K (ring_vector_module K)
               (IMAGE (\v:C^2. (lambda i. f(v$i)):A^2) L')` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[RING_VECTOR_GROUP; IN_ELIM_THM;
                    RING_VECTOR_RING_VECTOR_BASIS];
    MATCH_MP_TAC MODULE_SPAN_SEMILINEAR_IMAGE_SUBSET THEN
    EXISTS_TAC `f:C->A` THEN
    ASM_REWRITE_TAC[MODULE_RING_VECTOR_MODULE; RING_VECTOR_MODULE_FST_SND];
    MATCH_MP_TAC MODULE_SPAN_MONO THEN ASM_REWRITE_TAC[]]);;

let LATTICE_BASE_CHANGE_IMAGE = prove
 (`!(R':D ring) (K':C ring) (h':D->C) (R:B ring) (K:A ring) (h:B->A) f g
    (g':C^2^2) L'.
        lattice_integral_hom ((R',K'),h') ((R,K),h) (f,g) /\
        ring_homomorphism(R,K) h /\ ring_matrix K' g' /\
        L' SUBSET group_carrier(ring_vector_group K')
        ==> lattice_base_change (R,K) h f
              (IMAGE (ring_matrix_vector_mul K' g') L') =
            IMAGE (ring_matrix_vector_mul K (ring_matrix_map f g'))
                  (lattice_base_change (R,K) h f L')`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lattice_integral_hom]) THEN
  SUBGOAL_THEN `ring_matrix K (ring_matrix_map (f:C->A) (g':C^2^2))`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_MATRIX_MAP]; ALL_TAC] THEN
  REWRITE_TAC[lattice_base_change] THEN
  SUBGOAL_THEN
   `IMAGE (\v:C^2. (lambda i. f(v$i)):A^2)
          (IMAGE (ring_matrix_vector_mul K' g') L') =
    IMAGE (ring_matrix_vector_mul K (ring_matrix_map f g'))
          (IMAGE (\v:C^2. (lambda i. f(v$i)):A^2) L')`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_o] THEN MATCH_MP_TAC IMAGE_EQ THEN
    REWRITE_TAC[o_THM] THEN BETA_TAC THEN X_GEN_TAC `v:C^2` THEN
    DISCH_TAC THEN MATCH_MP_TAC RING_VECTOR_MAP_MATRIX_VECTOR_MUL THEN
    ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; RING_VECTOR_GROUP; IN_ELIM_THM]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MODULE_SPAN_HOMOMORPHIC_IMAGE_GEN THEN
  ASM_SIMP_TAC[MODULE_LATTICE_MODULE; MODULE_HOMOMORPHISM_LATTICE_MODULE] THEN
  REWRITE_TAC[LATTICE_MODULE_FST_SND; SUBSET; FORALL_IN_IMAGE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; RING_VECTOR_GROUP; IN_ELIM_THM]) THEN
  REWRITE_TAC[RING_VECTOR_GROUP; IN_ELIM_THM; ring_vector] THEN
  SIMP_TAC[LAMBDA_BETA] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_vector]) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

let VERTEX_BASE_CHANGE_VERTEX = prove
 (`!(R':D ring) (K':C ring) (h':D->C) (R:B ring) (K:A ring) (h:B->A) f g L'.
        lattice_integral_hom ((R',K'),h') ((R,K),h) (f,g) /\
        ring_homomorphism(R',K') h' /\ ring_homomorphism(R,K) h /\
        full_lattice (R',K') h' L'
        ==> vertex_base_change (R,K) h f (lattice_vertex (R',K') h' L') =
            lattice_vertex (R,K) h (lattice_base_change (R,K) h f L')`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[vertex_base_change] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lattice_integral_hom]) THEN
  ABBREV_TAC `L0 = @L. L IN lattice_vertex (R',K') (h':D->C) L'` THEN
  SUBGOAL_THEN `(L0:C^2->bool) IN lattice_vertex (R',K') (h':D->C) L'`
  MP_TAC THENL
   [EXPAND_TAC "L0" THEN CONV_TAC SELECT_CONV THEN
    ASM_SMT_TAC[LATTICE_VERTEX_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[IN_LATTICE_VERTEX] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `c:C`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FULL_LATTICE_IMP_SUBSET o
    check (fun th -> rand(concl th) = `L':C^2->bool`)) THEN
  MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `R:B ring`; `K:A ring`;
                 `h:B->A`; `f:C->A`; `g:D->B`;
                 `ring_matrix_scalar K' c:C^2^2`; `L':C^2->bool`]
    LATTICE_BASE_CHANGE_IMAGE) THEN
  ASM_SIMP_TAC[RING_MATRIX_SCALAR] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[MATCH_MP RING_MATRIX_MAP_SCALAR
   (ASSUME `ring_homomorphism (K',K) (f:C->A)`)] THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
                 `lattice_base_change (R,K) (h:B->A) (f:C->A) L'`;
                 `IMAGE (ring_matrix_vector_mul K
                          (ring_matrix_scalar K ((f:C->A) c):A^2^2))
                        (lattice_base_change (R,K) (h:B->A) f L')`]
    LATTICE_VERTEX_EQ) THEN
  SUBGOAL_THEN
   `full_lattice (R,K) (h:B->A) (lattice_base_change (R,K) h (f:C->A) L')`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FULL_LATTICE_BASE_CHANGE THEN
    MAP_EVERY EXISTS_TAC [`R':D ring`; `K':C ring`; `h':D->C`; `g:D->B`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit K ((f:C->A) c)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
  ASM_SIMP_TAC[FULL_LATTICE_IMAGE; RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP] THEN
  DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `(f:C->A) c` THEN ASM_REWRITE_TAC[]);;

(* Base change maps vertices to vertices.                                    *)
let VERTEX_BASE_CHANGE_IN_LATTICE_VERTICES = prove
 (`!(R':D ring) (K':C ring) (h':D->C) (R:B ring) (K:A ring) (h:B->A) f g x.
        lattice_integral_hom ((R',K'),h') ((R,K),h) (f,g) /\
        ring_homomorphism(R',K') h' /\ ring_homomorphism(R,K) h /\
        x IN lattice_vertices (R',K') h'
        ==> vertex_base_change (R,K) h f x IN lattice_vertices (R,K) h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_LATTICE_VERTICES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `L':C^2->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))) THEN
  EXISTS_TAC `lattice_base_change (R,K) (h:B->A) (f:C->A) L'` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FULL_LATTICE_BASE_CHANGE THEN
    MAP_EVERY EXISTS_TAC [`R':D ring`; `K':C ring`; `h':D->C`; `g:D->B`];
    MATCH_MP_TAC VERTEX_BASE_CHANGE_VERTEX THEN EXISTS_TAC `g:D->B`] THEN
  ASM_REWRITE_TAC[]);;

let VERTEX_BASE_CHANGE_ACTION = prove
 (`!(R':D ring) (K':C ring) (h':D->C) (R:B ring) (K:A ring) (h:B->A) f g
    (g':C^2^2) x.
        lattice_integral_hom ((R',K'),h') ((R,K),h) (f,g) /\
        ring_homomorphism(R',K') h' /\ ring_homomorphism(R,K) h /\
        g' IN group_carrier(general_linear_group K') /\
        x IN lattice_vertices (R',K') h'
        ==> vertex_base_change (R,K) h f (lattice_vertex_action K' g' x) =
            lattice_vertex_action K (ring_matrix_map f g')
              (vertex_base_change (R,K) h f x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_LATTICE_VERTICES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `L':C^2->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lattice_integral_hom]) THEN
  SUBGOAL_THEN `ring_matrix K' (g':C^2^2)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (f:C->A) (g':C^2^2) IN
    group_carrier(general_linear_group K)`
  ASSUME_TAC THENL
   [MP_TAC(INST_TYPE [`:2`,`:N`] (ISPECL [`K':C ring`; `K:A ring`; `f:C->A`]
      GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `full_lattice (R,K) (h:B->A) (lattice_base_change (R,K) h (f:C->A) L')`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FULL_LATTICE_BASE_CHANGE THEN
    MAP_EVERY EXISTS_TAC [`R':D ring`; `K':C ring`; `h':D->C`; `g:D->B`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `g':C^2^2`;
                 `L':C^2->bool`] LATTICE_VERTEX_ACTION_VERTEX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `R:B ring`; `K:A ring`;
                 `h:B->A`; `f:C->A`; `g:D->B`]
    VERTEX_BASE_CHANGE_VERTEX) THEN
  ASM_SIMP_TAC[FULL_LATTICE_IMAGE] THEN DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
                 `ring_matrix_map (f:C->A) (g':C^2^2)`;
                 `lattice_base_change (R,K) (h:B->A) (f:C->A) L'`]
    LATTICE_VERTEX_ACTION_VERTEX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN MATCH_MP_TAC LATTICE_BASE_CHANGE_IMAGE THEN
  MAP_EVERY EXISTS_TAC [`R':D ring`; `h':D->C`; `g:D->B`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `L':C^2->bool`]
    FULL_LATTICE_IMP_SUBSET) THEN
  ASM_REWRITE_TAC[]);;
