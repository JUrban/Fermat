(* ========================================================================= *)
(* Simple graphs on a vertex set, with no finiteness: walks, paths,          *)
(* reachability and distance; trees, whose paths are determined by their     *)
(* ends and which are 2-colourable; group actions on graphs, the induced     *)
(* action on darts and its orbits; and the graph combinatorics of Mumford    *)
(* curves (vertex types, dart indices, the cycles of walks and paths,        *)
(* Schottky and tree-lattice actions). The base layer for the Bruhat-Tits    *)
(* tree, coset graphs, the combinatorics of Mumford curves.                  *)
(*                                                                           *)
(* Representation (that of upstream Autoformalization/planar_graph.ml): a    *)
(* vertex set V:A->bool and an edge set E:(A->bool)->bool of 2-element       *)
(* subsets of V (simple_graph V E), adjacency {u,v} IN E, darts (u,v):A#A    *)
(* with {u,v} IN E (graph_darts E), and a walk of length n as p:num->A with  *)
(* {p i,p(i + 1)} IN E for i < n (graph_walk E p n). The vertex orbits and   *)
(* the dart orbits are group_orbits G V a and group_orbits G (graph_darts E) *)
(* (dart_action a), whose elements are orbits as sets, and a representative  *)
(* of an orbit q is @d. d IN q.                                              *)
(*                                                                           *)
(* Constants. Twelve definitions are copied from                             *)
(* Autoformalization/planar_graph.ml (finite_simple_graph, dart_edge,        *)
(* graph_darts, graph_neighbors, cyclic_indices, cyclic_edges,               *)
(* simple_graph_cycle, graph_reachable, connected_graph, graph_component,    *)
(* graph_degree, reverse_dart), with seventeen of its basic theorems, each   *)
(* with its upstream line: HOL Light accepts a matching redefinition (Benign *)
(* redefinition), so this file and planar_graph.ml load in either order and  *)
(* share the constants. The new constants: simple_graph, relation_graph,     *)
(* graph_walk, simple_graph_path, graph_distance, graph_tree,                *)
(* graph_colorable, graph_homomorphism, graph_isomorphism, group_orbits,     *)
(* graph_action, dart_action, graph_vertex_type, type_preserving,            *)
(* dart_index, walk_cycle, path_cycle, schottky_action, tree_lattice_action, *)
(* acts_through and stab_width.                                              *)
(*                                                                           *)
(* Main results: every walk contains a path with the same ends               *)
(* (GRAPH_WALK_IMP_PATH); the distance is attained by a path and satisfies   *)
(* the triangle inequality (GRAPH_DISTANCE_PATH, GRAPH_DISTANCE_TRIANGLE);   *)
(* in a graph with no cycle a path is determined by its ends                 *)
(* (SIMPLE_GRAPH_PATH_UNIQUE); in a tree the ends of an edge are at          *)
(* distances differing by 1 from any vertex, so trees are 2-colourable and   *)
(* adjacent vertices have different types (GRAPH_TREE_DISTANCE_EDGE,         *)
(* GRAPH_TREE_COLORABLE_2, GRAPH_TREE_VERTEX_TYPE_EDGE); an action on a      *)
(* graph acts on its darts, preserves distances and acts by automorphisms    *)
(* (GRAPH_ACTION_DARTS, GRAPH_ACTION_DISTANCE, GRAPH_ACTION_ISOMORPHISM);    *)
(* the type-preserving elements form a subgroup (TYPE_PRESERVING_SUBGROUP);  *)
(* walk_cycle is additive under concatenation, changes sign under reversal   *)
(* and is invariant under the action, and in a graph with no cycle           *)
(* path_cycle is walk_cycle of any path (WALK_CYCLE_APPEND,                  *)
(* WALK_CYCLE_REVERSE, WALK_CYCLE_ACTION, PATH_CYCLE_WALK_CYCLE); a Schottky *)
(* action is a tree-lattice action with stabilizer widths 1                  *)
(* (SCHOTTKY_IMP_TREE_LATTICE_ACTION, STAB_WIDTH_SCHOTTKY).                  *)
(*                                                                           *)
(* Route for path uniqueness: by induction on the length; if the last steps  *)
(* differ, the last vertex of one path that lies on the other closes a cycle *)
(* with the other path (SIMPLE_GRAPH_CYCLE_FROM_PATHS).                      *)
(*                                                                           *)
(* Uses: Library/rstc.ml (RTC; it must be loaded before type_invention_error *)
(* is set, as it does not load with it on), Library/grouptheory.ml           *)
(* (group_action, group_orbit, group_stabilizer) and Library/isum.ml (isum   *)
(* lemmas).                                                                  *)
(*                                                                           *)
(* Use: the Bruhat-Tits tree (a graph_tree, hence colourable with 2 colours) *)
(* with its action of PGL2, the coset graphs and the Mumford quotients.      *)
(* ========================================================================= *)
(* Pruned for this repository: 45 of the 90 theorems of this file are kept.  *)

needs "Library/rstc.ml";;
needs "Library/grouptheory.ml";;
needs "Library/isum.ml";;

(* ------------------------------------------------------------------------- *)
(* Definitions copied from Autoformalization/planar_graph.ml.                *)
(* ------------------------------------------------------------------------- *)

(* dart_edge of planar_graph.ml.                                             *)
let dart_edge = new_definition
 `dart_edge (d:A#A) = {FST d,SND d}`;;

(* graph_darts of planar_graph.ml.                                           *)
let graph_darts = new_definition
 `graph_darts (E:(A->bool)->bool) = {d | dart_edge d IN E}`;;

(* graph_neighbors of planar_graph.ml.                                       *)
let graph_neighbors = new_definition
 `graph_neighbors (E:(A->bool)->bool) u = {v | {u,v} IN E}`;;

(* cyclic_indices of planar_graph.ml.                                        *)
let cyclic_indices = new_definition
 `cyclic_indices n = {i:num | i < n}`;;

(* cyclic_edges of planar_graph.ml.                                          *)
let cyclic_edges = new_definition
 `cyclic_edges (q:num->A) n =
        IMAGE (\i. {q i,q ((i + 1) MOD n)}) (cyclic_indices n)`;;

(* simple_graph_cycle of planar_graph.ml.                                    *)
let simple_graph_cycle = new_definition
 `simple_graph_cycle (E:(A->bool)->bool) (q:num->A) n <=>
        3 <= n /\
        INJ q (cyclic_indices n) (:A) /\
        cyclic_edges q n SUBSET E`;;

(* graph_reachable of planar_graph.ml.                                       *)
let graph_reachable = new_definition
 `graph_reachable (E:(A->bool)->bool) u v <=>
        RTC (\x y. {x,y} IN E) u v`;;

(* connected_graph of planar_graph.ml.                                       *)
let connected_graph = new_definition
 `connected_graph (V:A->bool) (E:(A->bool)->bool) <=>
        !u v. u IN V /\ v IN V ==> graph_reachable E u v`;;

(* ------------------------------------------------------------------------- *)
(* Theorems copied from Autoformalization/planar_graph.ml.                   *)
(* ------------------------------------------------------------------------- *)

(* DART_EDGE_PAIR of planar_graph.ml.                                        *)
let DART_EDGE_PAIR = prove
 (`!u v:A. dart_edge(u,v) = {u,v}`,
  REWRITE_TAC[dart_edge; FST; SND]);;

(* IN_GRAPH_DARTS of planar_graph.ml.                                        *)
let IN_GRAPH_DARTS = prove
 (`!E u v.
        (u:A,v) IN graph_darts E <=> {u,v} IN E`,
  REWRITE_TAC[graph_darts; IN_ELIM_THM; DART_EDGE_PAIR]);;

(* IN_GRAPH_NEIGHBORS of planar_graph.ml.                                    *)
let IN_GRAPH_NEIGHBORS = prove
 (`!E u v:A.
        v IN graph_neighbors E u <=> {u,v} IN E`,
  REWRITE_TAC[graph_neighbors; IN_ELIM_THM]);;

(* GRAPH_REACHABLE_REFL of planar_graph.ml.                                  *)
let GRAPH_REACHABLE_REFL = prove
 (`!E u:A. graph_reachable E u u`,
  REWRITE_TAC[graph_reachable; RTC_REFL]);;

(* GRAPH_EDGE_IMP_REACHABLE of planar_graph.ml.                              *)
let GRAPH_EDGE_IMP_REACHABLE = prove
 (`!E u v:A. {u,v} IN E ==> graph_reachable E u v`,
  REWRITE_TAC[graph_reachable] THEN MESON_TAC[RTC_INC]);;

(* GRAPH_REACHABLE_TRANS of planar_graph.ml.                                 *)
let GRAPH_REACHABLE_TRANS = prove
 (`!E u v w:A.
        graph_reachable E u v /\ graph_reachable E v w
        ==> graph_reachable E u w`,
  REWRITE_TAC[graph_reachable] THEN MESON_TAC[RTC_TRANS]);;

(* GRAPH_REACHABLE_SYM of planar_graph.ml.                                   *)
let GRAPH_REACHABLE_SYM = prove
 (`!E u v:A. graph_reachable E u v ==> graph_reachable E v u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[graph_reachable] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC
   (SPECL [`u:A`; `v:A`]
    (MATCH_MP (REWRITE_RULE[]
      (ISPEC `\x y:A. {x,y} IN E` RTC_SYM))
     (prove
       (`!x y:A. {x,y} IN E ==> {y,x} IN E`,
        MESON_TAC[SET_RULE `{x:A,y} = {y,x}`])))) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* New constants.                                                            *)
(* ------------------------------------------------------------------------- *)

(* simple_graph V E: edges are 2-element subsets of V.                       *)
(* No finiteness: finite_simple_graph V E <=> FINITE V /\ FINITE E /\        *)
(* simple_graph V E (a bridge theorem in our file).                          *)
let simple_graph = new_definition
 `simple_graph (V:A->bool) (E:(A->bool)->bool) <=>
        !e. e IN E ==> e SUBSET V /\ e HAS_SIZE 2`;;

(* For a relation r on V: x and y are adjacent iff x <> y and r x y or       *)
(* r y x.                                                                    *)
let relation_graph = new_definition
 `relation_graph (V:A->bool) (r:A->A->bool) =
        {{x,y} | x IN V /\ y IN V /\ ~(x = y) /\ (r x y \/ r y x)}`;;

(* A walk from p 0 to p n of length n; its darts are the (p i,p(i +          *)
(* 1)), i < n.                                                               *)
let graph_walk = new_definition
 `graph_walk (E:(A->bool)->bool) (p:num->A) n <=>
        !i. i < n ==> {p i,p(i + 1)} IN E`;;

(* A walk with no repeated vertex.                                           *)
let simple_graph_path = new_definition
 `simple_graph_path (E:(A->bool)->bool) (p:num->A) n <=>
        graph_walk E p n /\
        !i j. i <= n /\ j <= n /\ p i = p j ==> i = j`;;

(* The least length of a walk from u to v, and 0 if there is none.           *)
let graph_distance = new_definition
 `graph_distance (E:(A->bool)->bool) u v =
        if graph_reachable E u v
        then minimal n. ?p. graph_walk E p n /\ p 0 = u /\ p n = v
        else 0`;;

(* A tree: connected, with a vertex, and with no cycle.                      *)
let graph_tree = new_definition
 `graph_tree (V:A->bool) (E:(A->bool)->bool) <=>
        simple_graph V E /\ ~(V = {}) /\ connected_graph V E /\
        !q n. ~simple_graph_cycle E q n`;;

(* G acts by graph automorphisms: an action on V (group_action of            *)
(* Library/grouptheory.ml) that maps edges to edges.                         *)
let graph_action = new_definition
 `graph_action G (V:X->bool) (E:(X->bool)->bool) (a:A->X->X) <=>
        group_action G V a /\
        !g e. g IN group_carrier G /\ e IN E ==> IMAGE (a g) e IN E`;;

(* ------------------------------------------------------------------------- *)
(* Simple graphs, with no finiteness.                                        *)
(* ------------------------------------------------------------------------- *)

let SIMPLE_GRAPH_EDGE = prove
 (`!V E u v:A.
        simple_graph V E /\ {u,v} IN E ==> u IN V /\ v IN V /\ ~(u = v)`,
  REWRITE_TAC[simple_graph] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `{u:A,v}`) ASSUME_TAC) THEN
  ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `{v:A,v} HAS_SIZE 2` THEN
  REWRITE_TAC[INSERT_INSERT; HAS_SIZE; FINITE_SING; CARD_SING; ARITH_EQ]);;

let IN_RELATION_GRAPH = prove
 (`!V r u v:A.
        {u,v} IN relation_graph V r <=>
        u IN V /\ v IN V /\ ~(u = v) /\ (r u v \/ r v u)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[relation_graph; IN_ELIM_THM] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A`
      (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC))) THEN
    REWRITE_TAC[SET_RULE
     `{u:A,v} = {x,y} <=> u = x /\ v = y \/ u = y /\ v = x`] THEN
    STRIP_TAC THEN ASM_SMT_TAC[];
    STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`u:A`; `v:A`] THEN
    ASM_REWRITE_TAC[]]);;

let SIMPLE_GRAPH_RELATION_GRAPH = prove
 (`!V r:A->A->bool. simple_graph V (relation_graph V r)`,
  REWRITE_TAC[simple_graph; relation_graph; FORALL_IN_GSPEC] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[INSERT_SUBSET; EMPTY_SUBSET; HAS_SIZE; FINITE_INSERT;
               FINITE_EMPTY; CARD_CLAUSES; IN_INSERT; NOT_IN_EMPTY] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Walks.                                                                    *)
(* ------------------------------------------------------------------------- *)

let GRAPH_WALK_0 = prove
 (`!E p:num->A. graph_walk E p 0`,
  REWRITE_TAC[graph_walk; LT]);;

let GRAPH_WALK_SUC = prove
 (`!E p:num->A n.
        graph_walk E p (SUC n) <=> graph_walk E p n /\ {p n,p(n + 1)} IN E`,
  REWRITE_TAC[graph_walk; LT] THEN MESON_TAC[]);;

let GRAPH_WALK_1 = prove
 (`!E p:num->A. graph_walk E p 1 <=> {p 0,p 1} IN E`,
  REWRITE_TAC[num_CONV `1`; GRAPH_WALK_SUC; GRAPH_WALK_0] THEN
  REWRITE_TAC[ADD_CLAUSES]);;

let GRAPH_WALK_MONO = prove
 (`!E p:num->A m n. graph_walk E p n /\ m <= n ==> graph_walk E p m`,
  REWRITE_TAC[graph_walk] THEN MESON_TAC[LTE_TRANS]);;

let GRAPH_WALK_SHIFT = prove
 (`!E p:num->A m n.
        graph_walk E p (m + n) ==> graph_walk E (\i. p(m + i)) n`,
  REWRITE_TAC[graph_walk] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m + i:num`) THEN
  ASM_REWRITE_TAC[LT_ADD_LCANCEL; ADD_ASSOC]);;

let GRAPH_WALK_REVERSE = prove
 (`!E p:num->A n. graph_walk E p n ==> graph_walk E (\i. p(n - i)) n`,
  REWRITE_TAC[graph_walk] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n - (i + 1)`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(n:num) - (i + 1) + 1 = n - i` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ONCE_REWRITE_TAC[SET_RULE `{x:A,y} = {y,x}`] THEN ACCEPT_TAC th));;

let GRAPH_WALK_APPEND = prove
 (`!E p q:num->A m n.
        graph_walk E p m /\ graph_walk E q n /\ p m = q 0
        ==> graph_walk E (\i. if i <= m then p i else q(i - m)) (m + n)`,
  REWRITE_TAC[graph_walk] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `(i:num) + 1 <= m` THENL
   [ASM_SIMP_TAC[ARITH_RULE `(i:num) + 1 <= m ==> i <= m`] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o SPEC `i:num` o check
     (fun th -> is_forall(concl th) &&
                free_in `p:num->A` (concl th))) THEN
    UNDISCH_TAC `(i:num) + 1 <= m` THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `i:num = m` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_REWRITE_TAC[LE_REFL; ARITH_RULE `((m:num) + 1) - m = 1`] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `0` o check
     (fun th -> is_forall(concl th) &&
                free_in `q:num->A` (concl th))) THEN
    REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `(m:num) < m + n` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((i:num) <= m)` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`~((i:num) + 1 <= m)`; `~(i:num = m)`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i - m:num` o check
   (fun th -> is_forall(concl th) &&
              free_in `q:num->A` (concl th))) THEN
  ANTS_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`(i:num) < m + n`; `~((i:num) <= m)`] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(i:num) - m + 1 = (i + 1) - m` SUBST1_TAC THENL
   [UNDISCH_TAC `~((i:num) <= m)` THEN ARITH_TAC; REWRITE_TAC[]]);;

let GRAPH_WALK_REACHABLE = prove
 (`!E p:num->A n. graph_walk E p n ==> graph_reachable E (p 0) (p n)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[GRAPH_REACHABLE_REFL; GRAPH_WALK_SUC] THEN
  STRIP_TAC THEN MATCH_MP_TAC GRAPH_REACHABLE_TRANS THEN
  EXISTS_TAC `(p:num->A) n` THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[ADD1] THEN MATCH_MP_TAC GRAPH_EDGE_IMP_REACHABLE THEN
  ASM_REWRITE_TAC[]);;

(* Reachability (the reflexive transitive closure of adjacency) is the       *)
(* existence of a walk.                                                      *)
let GRAPH_REACHABLE_WALK = prove
 (`!E u v:A.
        graph_reachable E u v <=>
        ?p n. graph_walk E p n /\ p 0 = u /\ p n = v`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [ALL_TAC; MESON_TAC[GRAPH_WALK_REACHABLE]] THEN
  REWRITE_TAC[graph_reachable] THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t)) [`v:A`; `u:A`] THEN
  MATCH_MP_TAC RTC_INDUCT THEN REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`\i:num. if i = 0 then x else (y:A)`; `1`] THEN
    ASM_REWRITE_TAC[GRAPH_WALK_1; ARITH_EQ];
    X_GEN_TAC `x:A` THEN
    MAP_EVERY EXISTS_TAC [`\i:num. (x:A)`; `0`] THEN
    REWRITE_TAC[GRAPH_WALK_0];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`; `z:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `p:num->A` (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC))
     (X_CHOOSE_THEN `q:num->A` (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC
     [`\i. if i <= m then (p:num->A) i else q(i - m)`; `m + n:num`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GRAPH_WALK_APPEND THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[LE_0] THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `n:num = 0` THEN
    ASM_REWRITE_TAC[ADD_CLAUSES; LE_REFL] THENL
     [ASM_MESON_TAC[];
      ASM_REWRITE_TAC[ARITH_RULE `(m:num) + n <= m <=> n = 0`; ADD_SUB2]]]);;

(* ------------------------------------------------------------------------- *)
(* Paths.                                                                    *)
(* ------------------------------------------------------------------------- *)

let SIMPLE_GRAPH_PATH_IMP_WALK = prove
 (`!E p:num->A n. simple_graph_path E p n ==> graph_walk E p n`,
  SIMP_TAC[simple_graph_path]);;

(* Every walk contains a path with the same ends, of no greater length, on   *)
(* vertices of the walk: cut out the loop between two visits of a vertex     *)
(* and induct on the length.                                                 *)
let GRAPH_WALK_IMP_PATH = prove
 (`!E p:num->A n.
        graph_walk E p n
        ==> ?q m. simple_graph_path E q m /\ q 0 = p 0 /\ q m = p n /\
                  m <= n /\ !i. i <= m ==> ?j. j <= n /\ q i = p j`,
  GEN_TAC THEN ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  X_GEN_TAC `p:num->A` THEN DISCH_TAC THEN
  ASM_CASES_TAC `!i j. i <= n /\ j <= n /\ (p:num->A) i = p j ==> i = j` THENL
   [MAP_EVERY EXISTS_TAC [`p:num->A`; `n:num`] THEN
    ASM_REWRITE_TAC[simple_graph_path; LE_REFL] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `i0:num` MP_TAC) THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `j0:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?i j. i < j /\ j <= n /\ (p:num->A) i = p j`
  STRIP_ASSUME_TAC THENL
   [DISJ_CASES_TAC(ARITH_RULE `(i0:num) < j0 \/ j0 < i0 \/ i0 = j0`) THENL
     [MAP_EVERY EXISTS_TAC [`i0:num`; `j0:num`] THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(DISJ_CASES_THEN ASSUME_TAC) THENL
       [MAP_EVERY EXISTS_TAC [`j0:num`; `i0:num`] THEN ASM_REWRITE_TAC[];
        ASM_MESON_TAC[]]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n - (j - i):num`) THEN
  ANTS_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`(i:num) < j`; `(j:num) <= n`] THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
   `\k. if k <= i then (p:num->A) k else p(k + (j - i))`) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `graph_walk E (p:num->A) n` THEN REWRITE_TAC[graph_walk] THEN
    DISCH_TAC THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(k:num) + 1 <= i` THENL
     [ASM_SIMP_TAC[ARITH_RULE `(k:num) + 1 <= i ==> k <= i`] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY UNDISCH_TAC [`(k:num) + 1 <= i`; `(j:num) <= n`;
                             `(i:num) < j`] THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `k:num = i` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[LE_REFL] THEN
      SUBGOAL_THEN `((i:num) + 1) + (j - i) = j + 1` SUBST1_TAC THENL
       [UNDISCH_TAC `(i:num) < j` THEN ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY UNDISCH_TAC [`(i:num) < n - (j - i)`; `(j:num) <= n`;
                             `(i:num) < j`] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~((k:num) <= i)` (fun th -> REWRITE_TAC[th]) THENL
     [MAP_EVERY UNDISCH_TAC [`~((k:num) + 1 <= i)`; `~(k:num = i)`] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `((k:num) + 1) + (j - i) = (k + (j - i)) + 1` SUBST1_TAC THENL
     [ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY UNDISCH_TAC [`(k:num) < n - (j - i)`; `(j:num) <= n`;
                           `(i:num) < j`] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[LE_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num->A` (X_CHOOSE_THEN `m:num`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`q:num->A`; `m:num`] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `n - (j - i) = (i:num)` SUBST1_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`n - (j - i) <= (i:num)`; `(j:num) <= n`;
                               `(i:num) < j`] THEN ARITH_TAC;
        SUBGOAL_THEN `j:num = n` (fun th -> ASM_SMT_TAC[th]) THEN
        MAP_EVERY UNDISCH_TAC [`n - (j - i) <= (i:num)`; `(j:num) <= n`;
                               `(i:num) < j`] THEN ARITH_TAC];
      AP_TERM_TAC THEN
      MAP_EVERY UNDISCH_TAC [`(j:num) <= n`; `(i:num) < j`] THEN ARITH_TAC];
    MAP_EVERY UNDISCH_TAC [`(m:num) <= n - (j - i)`] THEN ARITH_TAC;
    X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:num` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `(q:num->A) t`)) THEN
    COND_CASES_TAC THENL
     [EXISTS_TAC `s:num` THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC [`(s:num) <= i`; `(j:num) <= n`;
                             `(i:num) < j`] THEN ARITH_TAC;
      EXISTS_TAC `s + (j - i):num` THEN REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC [`(s:num) <= n - (j - i)`; `(j:num) <= n`;
                             `(i:num) < j`] THEN ARITH_TAC]]);;

let SIMPLE_GRAPH_PATH_INJ = prove
 (`!E p:num->A n i j.
        simple_graph_path E p n /\ i <= n /\ j <= n
        ==> (p i = p j <=> i = j)`,
  REWRITE_TAC[simple_graph_path] THEN MESON_TAC[]);;

let SIMPLE_GRAPH_PATH_PREFIX = prove
 (`!E p:num->A m n.
        simple_graph_path E p n /\ m <= n ==> simple_graph_path E p m`,
  REWRITE_TAC[simple_graph_path] THEN MESON_TAC[GRAPH_WALK_MONO; LE_TRANS]);;

(* A path extended by an edge to a vertex not on it is a path.               *)
let SIMPLE_GRAPH_PATH_EXTEND = prove
 (`!E p:num->A n v.
        simple_graph_path E p n /\ {p n,v} IN E /\
        (!i. i <= n ==> ~(p i = v))
        ==> simple_graph_path E (\i. if i <= n then p i else v) (n + 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[simple_graph_path; graph_walk] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `i:num = n` THENL
     [ASM_REWRITE_TAC[LE_REFL; ARITH_RULE `~((n:num) + 1 <= n)`];
      SUBGOAL_THEN `(i:num) <= n /\ i + 1 <= n /\ i < n` STRIP_ASSUME_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`(i:num) < n + 1`; `~(i:num = n)`] THEN
        ARITH_TAC;
        ASM_SIMP_TAC[]]];
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
    ASM_CASES_TAC `(i:num) <= n` THEN ASM_CASES_TAC `(j:num) <= n` THEN
    ASM_REWRITE_TAC[] THENL
     [ASM_MESON_TAC[];
      ASM_MESON_TAC[];
      ASM_MESON_TAC[];
      MAP_EVERY UNDISCH_TAC [`~((i:num) <= n)`; `~((j:num) <= n)`] THEN
      ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Distance.                                                                 *)
(* ------------------------------------------------------------------------- *)

(* The distance between reachable vertices is the least length of a walk     *)
(* between them.                                                             *)
let GRAPH_DISTANCE = prove
 (`!E u v:A.
        graph_reachable E u v
        ==> (?p. graph_walk E p (graph_distance E u v) /\ p 0 = u /\
                 p(graph_distance E u v) = v) /\
            (!p n. graph_walk E p n /\ p 0 = u /\ p n = v
                   ==> graph_distance E u v <= n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GRAPH_REACHABLE_WALK]) THEN
  GEN_REWRITE_TAC LAND_CONV [SWAP_EXISTS_THM] THEN
  GEN_REWRITE_TAC LAND_CONV [MINIMAL] THEN
  ASM_REWRITE_TAC[graph_distance; BETA_THM] THEN
  REWRITE_TAC[GSYM NOT_LT] THEN SMT_TAC[]);;

let GRAPH_DISTANCE_WALK = prove
 (`!E u v:A.
        graph_reachable E u v
        ==> ?p. graph_walk E p (graph_distance E u v) /\ p 0 = u /\
                p(graph_distance E u v) = v`,
  MESON_TAC[GRAPH_DISTANCE]);;

let GRAPH_DISTANCE_LE = prove
 (`!E p:num->A n. graph_walk E p n ==> graph_distance E (p 0) (p n) <= n`,
  MESON_TAC[GRAPH_DISTANCE; GRAPH_WALK_REACHABLE]);;

let GRAPH_DISTANCE_REFL = prove
 (`!E u:A. graph_distance E u u = 0`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`E:(A->bool)->bool`; `\i:num. (u:A)`; `0`]
    GRAPH_DISTANCE_LE) THEN
  REWRITE_TAC[GRAPH_WALK_0] THEN ARITH_TAC);;

let GRAPH_DISTANCE_UNREACHABLE = prove
 (`!E u v:A. ~graph_reachable E u v ==> graph_distance E u v = 0`,
  SIMP_TAC[graph_distance]);;

let GRAPH_DISTANCE_SYM = prove
 (`!E u v:A. graph_distance E u v = graph_distance E v u`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `graph_reachable E (u:A) v` THENL
   [ALL_TAC;
    ASM_MESON_TAC[GRAPH_DISTANCE_UNREACHABLE; GRAPH_REACHABLE_SYM]] THEN
  REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`E:(A->bool)->bool`; `v:A`; `u:A`] GRAPH_DISTANCE_WALK);
    MP_TAC(ISPECL [`E:(A->bool)->bool`; `u:A`; `v:A`] GRAPH_DISTANCE_WALK)] THEN
  ASM_SIMP_TAC[GRAPH_REACHABLE_SYM] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num->A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GRAPH_WALK_REVERSE) THEN
  DISCH_THEN(MP_TAC o MATCH_MP GRAPH_DISTANCE_LE) THEN
  ASM_REWRITE_TAC[SUB_0; SUB_REFL]);;

let GRAPH_DISTANCE_TRIANGLE = prove
 (`!E u v w:A.
        graph_reachable E u v /\ graph_reachable E v w
        ==> graph_distance E u w <=
            graph_distance E u v + graph_distance E v w`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `p:num->A` STRIP_ASSUME_TAC o MATCH_MP GRAPH_DISTANCE_WALK)
   (X_CHOOSE_THEN `q:num->A` STRIP_ASSUME_TAC o
    MATCH_MP GRAPH_DISTANCE_WALK)) THEN
  ABBREV_TAC `m = graph_distance E (u:A) v` THEN
  ABBREV_TAC `n = graph_distance E (v:A) w` THEN
  MP_TAC(ISPECL [`E:(A->bool)->bool`; `p:num->A`; `q:num->A`;
                 `m:num`; `n:num`] GRAPH_WALK_APPEND) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `r = \i. if i <= m then (p:num->A) i else q(i - m)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(r:num->A) 0 = u /\ r(m + n) = w` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN REWRITE_TAC[LE_0] THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `n:num = 0` THENL
     [UNDISCH_TAC `(q:num->A) n = w` THEN UNDISCH_TAC `(q:num->A) 0 = v` THEN
      UNDISCH_TAC `(p:num->A) m = v` THEN
      ASM_REWRITE_TAC[ADD_CLAUSES; LE_REFL] THEN MESON_TAC[];
      ASM_REWRITE_TAC[ARITH_RULE `(m:num) + n <= m <=> n = 0`; ADD_SUB2]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP GRAPH_DISTANCE_LE) THEN
  ASM_REWRITE_TAC[]);;

let GRAPH_DISTANCE_EQ_0 = prove
 (`!E u v:A.
        graph_reachable E u v ==> (graph_distance E u v = 0 <=> u = v)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[GRAPH_DISTANCE_REFL] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `p:num->A` MP_TAC o
    MATCH_MP GRAPH_DISTANCE_WALK) THEN
  MESON_TAC[]);;

let GRAPH_DISTANCE_PATH = prove
 (`!E u v:A.
        graph_reachable E u v
        ==> ?p. simple_graph_path E p (graph_distance E u v) /\ p 0 = u /\
                p(graph_distance E u v) = v`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `p:num->A` STRIP_ASSUME_TAC o
    MATCH_MP GRAPH_DISTANCE_WALK) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GRAPH_WALK_IMP_PATH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num->A` (X_CHOOSE_THEN `m:num`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `q:num->A` THEN
  SUBGOAL_THEN `m = graph_distance E (u:A) v` (SUBST_ALL_TAC o SYM) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM LE_ANTISYM] THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GRAPH_DISTANCE_LE o
    MATCH_MP SIMPLE_GRAPH_PATH_IMP_WALK) THEN
  ASM_REWRITE_TAC[]);;

let GRAPH_DISTANCE_EDGE = prove
 (`!E u v w:A.
        graph_reachable E u v /\ {v,w} IN E
        ==> graph_distance E u w <= graph_distance E u v + 1`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC LE_TRANS `graph_distance E (u:A) v + graph_distance E v w` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GRAPH_DISTANCE_TRIANGLE THEN
    ASM_SIMP_TAC[GRAPH_EDGE_IMP_REACHABLE];
    REWRITE_TAC[LE_ADD_LCANCEL] THEN
    MP_TAC(ISPECL [`E:(A->bool)->bool`; `\i:num. if i = 0 then v else (w:A)`;
                   `1`] GRAPH_DISTANCE_LE) THEN
    ASM_REWRITE_TAC[GRAPH_WALK_1; ARITH_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* Cycles and trees.                                                         *)
(* ------------------------------------------------------------------------- *)

(* The vertices of q after j are not those of p after i, when p meets q for  *)
(* the last time at p i = q j (a lemma for the next theorem).                *)
let CYCLE_FROM_PATHS_INJ = prove
 (`!p q:num->A m n i j.
        (!x y. x <= n /\ y <= n /\ q x = q y ==> x = y) /\
        p m = q n /\ i < m /\ j < n /\
        (!s t. i < s /\ s < m /\ t <= n ==> ~(p s = q t))
        ==> !s t. s < n - j /\ n - j <= t /\ t < (n - j) + (m - i)
                  ==> ~(q(j + s) = p(m - (t - (n - j))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `m - (t - (n - j)) = (m:num)` THENL
   [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`j + s:num`; `n:num`] (ASSUME
      `!x y. x <= n /\ y <= n /\ (q:num->A) x = q y ==> x = y`)) THEN
    REWRITE_TAC[LE_REFL; ASSUME `(q:num->A)(j + s) = q n`] THEN
    MAP_EVERY UNDISCH_TAC [`(s:num) < n - j`; `(j:num) < n`] THEN
    ARITH_TAC;
    MP_TAC(SPECL [`m - (t - (n - j)):num`; `j + s:num`] (ASSUME
      `!s t. i < s /\ s < m /\ t <= n
             ==> ~((p:num->A) s = (q:num->A) t)`)) THEN
    ANTS_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`~(m - (t - (n - j)) = (m:num))`; `(s:num) < n - j`;
        `(n:num) - j <= t`; `(t:num) < (n - j) + (m - i)`; `(i:num) < m`;
        `(j:num) < n`] THEN ARITH_TAC;
      MESON_TAC[]]]);;

(* Two paths p (length m) and q (length n) with the same end, where p i = q  *)
(* j and p does not meet q after i, close up to a cycle: q from j to n, then *)
(* p back from m to i + 1.                                                   *)
let SIMPLE_GRAPH_CYCLE_FROM_PATHS = prove
 (`!E p q:num->A m n i j.
        simple_graph_path E p m /\ simple_graph_path E q n /\
        p m = q n /\ i < m /\ j < n /\ p i = q j /\
        (!s t. i < s /\ s < m /\ t <= n ==> ~(p s = q t)) /\
        3 <= (n - j) + (m - i)
        ==> simple_graph_cycle E
              (\s. if s < n - j then q(j + s) else p(m - (s - (n - j))))
              ((n - j) + (m - i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num->A`; `q:num->A`; `m:num`; `n:num`; `i:num`; `j:num`]
    CYCLE_FROM_PATHS_INJ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `simple_graph_path E (q:num->A) n` THEN
    REWRITE_TAC[simple_graph_path] THEN MESON_TAC[];
    DISCH_TAC] THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[simple_graph_path; graph_walk] o
    check (fun th -> can (term_match [] `simple_graph_path E (p:num->A) n`)
                         (concl th)))) THEN
  REWRITE_TAC[simple_graph_cycle; cyclic_edges; cyclic_indices; INJ; IN_UNIV;
              IN_ELIM_THM; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `a = n - (j:num)` THEN ABBREV_TAC `b = m - (i:num)` THEN
  SUBGOAL_THEN `1 <= a /\ 1 <= b /\ j + a = n /\ i + b = (m:num)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
    MAP_EVERY UNDISCH_TAC [`(i:num) < m`; `(j:num) < n`] THEN ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN
    ASM_CASES_TAC `(x:num) < a` THEN ASM_CASES_TAC `(y:num) < a` THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [MP_TAC(SPECL [`j + x:num`; `j + y:num`] (ASSUME
       `!i j. i <= n /\ j <= n /\ (q:num->A) i = q j ==> i = j`)) THEN
      REWRITE_TAC[ASSUME `(q:num->A)(j + x) = q(j + y)`; EQ_ADD_LCANCEL] THEN
      MAP_EVERY UNDISCH_TAC
       [`(x:num) < a`; `(y:num) < a`; `j + a = (n:num)`] THEN
      ARITH_TAC;
      MP_TAC(SPECL [`x:num`; `y:num`] (ASSUME
       `!s t. s < a /\ a <= t /\ t < a + b
              ==> ~((q:num->A)(j + s) = (p:num->A)(m - (t - a)))`)) THEN
      ANTS_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`(x:num) < a`; `~((y:num) < a)`;
                               `(y:num) < a + b`] THEN ARITH_TAC;
        ASM_REWRITE_TAC[]];
      MP_TAC(SPECL [`y:num`; `x:num`] (ASSUME
       `!s t. s < a /\ a <= t /\ t < a + b
              ==> ~((q:num->A)(j + s) = (p:num->A)(m - (t - a)))`)) THEN
      ANTS_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`(y:num) < a`; `~((x:num) < a)`;
                               `(x:num) < a + b`] THEN ARITH_TAC;
        ASM_REWRITE_TAC[]];
      MP_TAC(SPECL [`m - (x - a):num`; `m - (y - a):num`] (ASSUME
       `!i j. i <= m /\ j <= m /\ (p:num->A) i = p j ==> i = j`)) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[ARITH_RULE `(m:num) - x <= m`];
        MAP_EVERY UNDISCH_TAC [`~((x:num) < a)`; `~((y:num) < a)`;
          `(x:num) < a + b`; `(y:num) < a + b`; `i + b = (m:num)`] THEN
        ARITH_TAC]];
    ALL_TAC] THEN
  X_GEN_TAC `x:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(x:num) + 1 = a + b` THENL
   [SUBGOAL_THEN
     `(x + 1) MOD (a + b) = 0 /\ ~((x:num) < a) /\ m - (x - a) = i + 1 /\
      0 < a`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[MOD_REFL] THEN REPEAT CONJ_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`(x:num) + 1 = a + b`; `1 <= (b:num)`] THEN
        ARITH_TAC;
        MAP_EVERY UNDISCH_TAC [`(x:num) + 1 = a + b`; `1 <= (b:num)`;
                               `i + b = (m:num)`] THEN ARITH_TAC;
        UNDISCH_TAC `1 <= (a:num)` THEN ARITH_TAC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[ADD_CLAUSES] THEN
    MP_TAC(SPEC `i:num` (ASSUME
      `!i. i < m ==> {(p:num->A) i, p (i + 1)} IN E`)) THEN
    REWRITE_TAC[ASSUME `(i:num) < m`;
                ASSUME `(p:num->A) i = (q:num->A) j`] THEN
    SIMP_TAC[INSERT_COMM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x + 1) MOD (a + b) = x + 1` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN
    MAP_EVERY UNDISCH_TAC [`(x:num) < a + b`; `~((x:num) + 1 = a + b)`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `(x:num) + 1 < a` THENL
   [ASM_SIMP_TAC[ARITH_RULE `(x:num) + 1 < a ==> x < a`] THEN
    MP_TAC(SPEC `j + x:num` (ASSUME
      `!i. i < n ==> {(q:num->A) i, q (i + 1)} IN E`)) THEN
    REWRITE_TAC[GSYM ADD_ASSOC] THEN DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY UNDISCH_TAC [`(x:num) + 1 < a`; `j + a = (n:num)`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `(x:num) < a` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `(x + 1) - a = 0 /\ (j + x) + 1 = (n:num) /\ j + x < n`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`~((x:num) + 1 < a)`; `(x:num) < a`;
                             `j + a = (n:num)`] THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[SUB_0] THEN
    MP_TAC(SPEC `j + x:num` (ASSUME
        `!i. i < n ==> {(q:num->A) i, q (i + 1)} IN E`)) THEN
    REWRITE_TAC[ASSUME `j + x < (n:num)`; ASSUME `(j + x) + 1 = (n:num)`];
    SUBGOAL_THEN
     `m - ((x + 1) - a) < (m:num) /\ (m - ((x + 1) - a)) + 1 = m - (x - a)`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`~((x:num) < a)`; `(x:num) < a + b`;
                             `~((x:num) + 1 = a + b)`; `i + b = (m:num)`] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPEC `m - ((x + 1) - a):num` (ASSUME
      `!i. i < m ==> {(p:num->A) i, p (i + 1)} IN E`)) THEN
    REWRITE_TAC[ASSUME `m - ((x + 1) - a) < (m:num)`;
                ASSUME `(m - ((x + 1) - a)) + 1 = m - (x - a)`] THEN
    SIMP_TAC[INSERT_COMM]]);;

(* In a graph with no cycle a path is determined by its ends.                *)
let SIMPLE_GRAPH_PATH_UNIQUE = prove
 (`!E p q:num->A m n.
        (!c k. ~simple_graph_cycle E c k) /\
        simple_graph_path E p m /\ simple_graph_path E q n /\
        p 0 = q 0 /\ p m = q n
        ==> m = n /\ !i. i <= m ==> p i = q i`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  INDUCT_TAC THEN X_GEN_TAC `n:num` THEN STRIP_TAC THENL
   [SUBGOAL_THEN `n:num = 0` SUBST_ALL_TAC THENL
     [MP_TAC(ISPECL [`E:(A->bool)->bool`; `q:num->A`; `n:num`; `0`; `n:num`]
        SIMPLE_GRAPH_PATH_INJ) THEN
      ASM_REWRITE_TAC[LE_0; LE_REFL] THEN
      UNDISCH_TAC `(p:num->A) 0 = (q:num->A) 0` THEN
      UNDISCH_TAC `(p:num->A) 0 = (q:num->A) n` THEN
      MESON_TAC[];
      REWRITE_TAC[LE] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `n':num` SUBST_ALL_TAC)
   (SPEC `n:num` num_CASES) THENL
   [MP_TAC(ISPECL [`E:(A->bool)->bool`; `p:num->A`; `SUC m`; `0`; `SUC m`]
      SIMPLE_GRAPH_PATH_INJ) THEN
    ASM_REWRITE_TAC[LE_0; LE_REFL; ARITH_RULE `~(0 = SUC m)`] THEN
    UNDISCH_TAC `(p:num->A) 0 = (q:num->A) 0` THEN
    UNDISCH_TAC `(p:num->A) (SUC m) = (q:num->A) 0` THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `(p:num->A) m = (q:num->A) n'` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `n':num`) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
      MATCH_MP_TAC SIMPLE_GRAPH_PATH_PREFIX THENL
       [EXISTS_TAC `SUC m`; EXISTS_TAC `SUC n'`] THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      DISCH_THEN(CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) ASSUME_TAC) THEN
      REWRITE_TAC[LE] THEN GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(fst(EQ_IMP_RULE(BETA_RULE(ISPEC
   `\i. i < SUC m /\ ?j. j <= SUC n' /\ (p:num->A) i = (q:num->A) j`
   num_MAX)))) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [EXISTS_TAC `0` THEN REWRITE_TAC[LT_0] THEN EXISTS_TAC `0` THEN
      ASM_REWRITE_TAC[LE_0];
      EXISTS_TAC `SUC m` THEN SIMP_TAC[LT_IMP_LE]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `i0:num` (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `j0:num` STRIP_ASSUME_TAC))
   ASSUME_TAC)) THEN
  SUBGOAL_THEN `j0 < SUC n'` ASSUME_TAC THENL
   [REWRITE_TAC[LT_LE] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`E:(A->bool)->bool`; `p:num->A`; `SUC m`; `i0:num`;
                   `SUC m`] SIMPLE_GRAPH_PATH_INJ) THEN
    ASM_SIMP_TAC[LE_REFL; LT_IMP_LE; LT_REFL] THEN
    UNDISCH_TAC `(p:num->A) i0 = (q:num->A) j0` THEN
    UNDISCH_TAC `(p:num->A) (SUC m) = (q:num->A) (SUC n')` THEN
    UNDISCH_TAC `j0 = SUC n'` THEN
    UNDISCH_TAC `i0 < SUC m` THEN
    MESON_TAC[LT_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s t. i0 < s /\ s < SUC m /\ t <= SUC n' ==> ~((p:num->A) s = q t)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `s:num` (ASSUME
     `!x. x < SUC m /\ (?j. j <= SUC n' /\ (p:num->A) x = (q:num->A) j)
          ==> x <= i0`)) THEN
    REWRITE_TAC[ASSUME `s < SUC m`;
                ASSUME `(p:num->A) s = (q:num->A) t`] THEN
    REWRITE_TAC[NOT_IMP; NOT_LE] THEN CONJ_TAC THENL
     [EXISTS_TAC `t:num` THEN ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `3 <= (SUC n' - j0) + (SUC m - i0)` ASSUME_TAC THENL
   [ASM_CASES_TAC `i0:num = m` THENL
     [SUBGOAL_THEN `~(j0:num = n')` MP_TAC THENL
       [DISCH_TAC THEN UNDISCH_TAC `~((p:num->A) m = (q:num->A) n')` THEN
        REWRITE_TAC[] THEN
        UNDISCH_TAC `(p:num->A) i0 = (q:num->A) j0` THEN
        ASM_REWRITE_TAC[];
        MAP_EVERY UNDISCH_TAC [`j0 < SUC n'`; `i0:num = m`] THEN ARITH_TAC];
      MAP_EVERY UNDISCH_TAC
       [`j0 < SUC n'`; `i0 < SUC m`; `~(i0:num = m)`] THEN
      ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`E:(A->bool)->bool`; `p:num->A`; `q:num->A`; `SUC m`;
                 `SUC n'`; `i0:num`; `j0:num`]
    SIMPLE_GRAPH_CYCLE_FROM_PATHS) THEN
  ASM_REWRITE_TAC[]);;

let GRAPH_TREE_PATH_UNIQUE = prove
 (`!V E p q:num->A m n.
        graph_tree V E /\
        simple_graph_path E p m /\ simple_graph_path E q n /\
        p 0 = q 0 /\ p m = q n
        ==> m = n /\ !i. i <= m ==> p i = q i`,
  REWRITE_TAC[graph_tree] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`E:(A->bool)->bool`; `p:num->A`; `q:num->A`;
                 `m:num`; `n:num`] SIMPLE_GRAPH_PATH_UNIQUE) THEN
  ASM_REWRITE_TAC[]);;

(* In a tree the two ends of an edge are at distances from any vertex that   *)
(* differ by exactly 1: for equal distances, a geodesic to one end and the   *)
(* edge would give a second path to the other end.                           *)
let GRAPH_TREE_DISTANCE_EDGE = prove
 (`!V E w u v:A.
        graph_tree V E /\ w IN V /\ {u,v} IN E
        ==> graph_distance E w v = graph_distance E w u + 1 \/
            graph_distance E w u = graph_distance E w v + 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [graph_tree]) THEN
  MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `u:A`; `v:A`]
    SIMPLE_GRAPH_EDGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `graph_reachable E (w:A) u /\ graph_reachable E w v`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[connected_graph]; ALL_TAC] THEN
  SUBGOAL_THEN `{v:A,u} IN E` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[SET_RULE `{x:A,y} = {y,x}`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`E:(A->bool)->bool`; `w:A`; `u:A`; `v:A`]
    GRAPH_DISTANCE_EDGE) THEN
  MP_TAC(ISPECL [`E:(A->bool)->bool`; `w:A`; `v:A`; `u:A`]
    GRAPH_DISTANCE_EDGE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(graph_distance E (w:A) u = graph_distance E w v)`
   (fun th -> MP_TAC th THEN ARITH_TAC) THEN
  ABBREV_TAC `d = graph_distance E (w:A) u` THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL [`E:(A->bool)->bool`; `w:A`; `u:A`] GRAPH_DISTANCE_PATH) THEN
  MP_TAC(ISPECL [`E:(A->bool)->bool`; `w:A`; `v:A`] GRAPH_DISTANCE_PATH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num->A` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!i. i <= d ==> ~((p:num->A) i = v)` ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`E:(A->bool)->bool`; `p:num->A`; `i:num`]
      GRAPH_DISTANCE_LE) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC GRAPH_WALK_MONO THEN EXISTS_TAC `d:num` THEN
      ASM_MESON_TAC[SIMPLE_GRAPH_PATH_IMP_WALK];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `i:num = d` SUBST_ALL_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`(i:num) <= d`; `d <= (i:num)`] THEN ARITH_TAC;
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`E:(A->bool)->bool`; `p:num->A`; `d:num`; `v:A`]
    SIMPLE_GRAPH_PATH_EXTEND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`;
                 `\i. if i <= d then (p:num->A) i else v`; `q:num->A`;
                 `d + 1`; `d:num`] GRAPH_TREE_PATH_UNIQUE) THEN
  ASM_REWRITE_TAC[LE_0; ARITH_RULE `~((d:num) + 1 <= d)`] THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Homomorphisms and group actions.                                          *)
(* ------------------------------------------------------------------------- *)

let GRAPH_ACTION_EDGE = prove
 (`!G V E (a:A->X->X) g u v.
        graph_action G V E a /\ g IN group_carrier G /\ {u,v} IN E
        ==> {a g u,a g v} IN E`,
  REWRITE_TAC[graph_action] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`g:A`; `{u:X,v}`]) THEN
  ASM_REWRITE_TAC[IMAGE_CLAUSES]);;

let GRAPH_ACTION_WALK = prove
 (`!G V E (a:A->X->X) g p n.
        graph_action G V E a /\ g IN group_carrier G /\ graph_walk E p n
        ==> graph_walk E (a g o p) n`,
  REWRITE_TAC[graph_walk; o_THM] THEN MESON_TAC[GRAPH_ACTION_EDGE]);;

let GRAPH_ACTION_REACHABLE = prove
 (`!G V E (a:A->X->X) g u v.
        graph_action G V E a /\ g IN group_carrier G /\ graph_reachable E u v
        ==> graph_reachable E (a g u) (a g v)`,
  REWRITE_TAC[GRAPH_REACHABLE_WALK] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`(a:A->X->X) g o (p:num->X)`; `n:num`] THEN
  ASM_REWRITE_TAC[o_THM] THEN ASM_MESON_TAC[GRAPH_ACTION_WALK]);;

let GRAPH_ACTION_REACHABLE_EQ = prove
 (`!G V E (a:A->X->X) g u v.
        graph_action G V E a /\ g IN group_carrier G /\ u IN V /\ v IN V
        ==> (graph_reachable E (a g u) (a g v) <=> graph_reachable E u v)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `V:X->bool`; `E:(X->bool)->bool`;
                   `a:A->X->X`; `group_inv G (g:A)`; `(a:A->X->X) g u`;
                   `(a:A->X->X) g v`] GRAPH_ACTION_REACHABLE) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [graph_action]) THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GROUP_INV;
      MATCH_MP (REWRITE_RULE[IMP_CONJ] GROUP_ACTION_LINV) th]);
    ASM_MESON_TAC[GRAPH_ACTION_REACHABLE]]);;

let GRAPH_ACTION_DISTANCE_LE = prove
 (`!G V E (a:A->X->X) g u v.
        graph_action G V E a /\ g IN group_carrier G /\ u IN V /\ v IN V
        ==> graph_distance E (a g u) (a g v) <= graph_distance E u v`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `graph_reachable E (u:X) v` THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`G:A group`; `V:X->bool`; `E:(X->bool)->bool`;
                   `a:A->X->X`; `g:A`; `u:X`; `v:X`]
      GRAPH_ACTION_REACHABLE_EQ) THEN
    ASM_SIMP_TAC[GRAPH_DISTANCE_UNREACHABLE; LE_REFL]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `p:num->X` STRIP_ASSUME_TAC o
    MATCH_MP GRAPH_DISTANCE_WALK) THEN
  MP_TAC(ISPECL [`E:(X->bool)->bool`; `(a:A->X->X) g o (p:num->X)`;
                 `graph_distance E (u:X) v`] GRAPH_DISTANCE_LE) THEN
  ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_MESON_TAC[GRAPH_ACTION_WALK]);;

(* Actions preserve distances.                                               *)
let GRAPH_ACTION_DISTANCE = prove
 (`!G V E (a:A->X->X) g u v.
        graph_action G V E a /\ g IN group_carrier G /\ u IN V /\ v IN V
        ==> graph_distance E (a g u) (a g v) = graph_distance E u v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `V:X->bool`; `E:(X->bool)->bool`;
                   `a:A->X->X`; `g:A`; `u:X`; `v:X`]
      GRAPH_ACTION_DISTANCE_LE) THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [graph_action]) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_action]) THEN
    MP_TAC(ISPECL [`G:A group`; `V:X->bool`; `E:(X->bool)->bool`;
                   `a:A->X->X`; `group_inv G (g:A)`; `(a:A->X->X) g u`;
                   `(a:A->X->X) g v`] GRAPH_ACTION_DISTANCE_LE) THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GROUP_INV;
      MATCH_MP (REWRITE_RULE[IMP_CONJ] GROUP_ACTION_LINV) th])]);;
