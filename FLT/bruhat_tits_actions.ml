(* ========================================================================= *)
(* Groups acting on the Bruhat-Tits tree: orbits for a finite residue field, *)
(* fixed vertices or swapped edges, and the parities and sizes of orbital    *)
(* balls, for the action of GL2(K) and for the action twisted by an integral *)
(* automorphism. The theorems BRUHAT_TITS_FINITE_EDGE_ORBITS,                *)
(* LATTICE_VERTEX_ACTION_FIXED_OR_SWAP,                                      *)
(* LATTICE_VERTEX_TWISTED_ACTION_FIXED_OR_SWAP,                              *)
(* LATTICE_VERTEX_ORBITAL_PARITY, LATTICE_VERTEX_TWISTED_ORBITAL_PARITY,     *)
(* LATTICE_VERTEX_ORBITAL_SWAP_CARD, LATTICE_VERTEX_TWISTED_ORBITAL_SWAP and *)
(* LATTICE_VERTEX_TWISTED_ORBITAL_SWAP_CARD.                                 *)
(*                                                                           *)
(* Representation: as in FLT/bruhat_tits_local.ml; graph actions and         *)
(* orbits as in FLT/graphs.ml (the vertex orbits are group_orbits G V        *)
(* a, the edge orbits are group_orbits G (graph_darts E) (dart_action a)). A *)
(* finite residue field is an irreducible p of R with R/(p) finite. An       *)
(* integral automorphism is a pair (f,g) with lattice_integral_aut ((R,K),h) *)
(* (f,g); the m-th iterate of f is ITER m f; even k is (&2:int) divides k,   *)
(* and n + 1 - k over the integers is (&n + &1) - k.                         *)
(*                                                                           *)
(* Method (no new constants). An isometry of a tree with a periodic vertex   *)
(* maps the centres of the finite orbit (the vertices of least radius,       *)
(* pairwise within 1) to themselves, so it fixes a centre or swaps two       *)
(* adjacent ones (GRAPH_TREE_ISOMETRY_FIXED_OR_SWAP). The Galois action of   *)
(* an integral automorphism preserves adjacency and has an inverse, so it    *)
(* and the twisted actions are isometries; they fix the standard vertex,     *)
(* hence displacements have the parity of the valuation of det d. An         *)
(* isometry swapping the ends of an edge moves x by 2 m + 1, m the distance  *)
(* from x to the nearer end (GRAPH_TREE_SWAP_DISPLACEMENT, via               *)
(* GRAPH_TREE_CROSS_DISTANCE); the vertices moved by 2 r + 1 form two        *)
(* branches of k^r vertices.                                                 *)
(*                                                                           *)
(* Uses: FLT/graphs.ml and FLT/bruhat_tits_local.ml (and through             *)
(* them FLT/bruhat_tits_neighbours.ml).                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 23 of the 27 theorems of this file are kept.  *)

needs "FLT/graphs.ml";;
needs "FLT/bruhat_tits_local.ml";;

(* ------------------------------------------------------------------------- *)
(* Group actions: representatives of orbits, iterates, exponents.            *)
(* ------------------------------------------------------------------------- *)

(* Iterating the action of g is acting by a power of g.                      *)
let GROUP_ACTION_ITER = prove
 (`!G s (a:A->X->X) g x n.
        group_action G s a /\ g IN group_carrier G /\ x IN s
        ==> ITER n (a g) x = a (group_pow G g n) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ITER; group_pow] THENL
   [ASM_SMT_TAC[group_action];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_ACTION_MUL THEN
    EXISTS_TAC `s:X->bool` THEN ASM_SIMP_TAC[GROUP_POW]]);;

(* ------------------------------------------------------------------------- *)
(* Graphs: orbits of darts, maps preserving edges, and trees.                *)
(* ------------------------------------------------------------------------- *)

(* A map preserving edges does not increase distances.                       *)
let GRAPH_EDGE_MAP_DISTANCE_LE = prove
 (`!E (f:A->A) u v.
        (!x y. {x,y} IN E ==> {f x,f y} IN E) /\ graph_reachable E u v
        ==> graph_distance E (f u) (f v) <= graph_distance E u v`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `p:num->A` STRIP_ASSUME_TAC o
    MATCH_MP GRAPH_DISTANCE_WALK) THEN
  MP_TAC(ISPECL [`E:(A->bool)->bool`; `(f:A->A) o (p:num->A)`;
                 `graph_distance E (u:A) v`] GRAPH_DISTANCE_LE) THEN
  ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC `graph_walk E (p:num->A) (graph_distance E u v)` THEN
  REWRITE_TAC[graph_walk; o_THM] THEN ASM_MESON_TAC[]);;

(* Along a path in a tree, once a step moves away from v every later step    *)
(* does.                                                                     *)
let GRAPH_TREE_PATH_AWAY = prove
 (`!V E (p:num->A) k v.
        graph_tree V E /\ simple_graph_path E p k /\ v IN V /\ 1 <= k /\
        graph_distance E v (p 1) = graph_distance E v (p 0) + 1
        ==> !l. l <= k
                ==> graph_distance E v (p l) = graph_distance E v (p 0) + l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [graph_tree]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [simple_graph_path]) THEN
  SUBGOAL_THEN
   `!i. i < k ==> {(p:num->A) i,p(i + 1)} IN E /\ {p(i + 1),p i} IN E`
  (LABEL_TAC "edge") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `{(p:num->A) i,p(i + 1)} IN E` ASSUME_TAC THENL
     [ASM_MESON_TAC[graph_walk]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[SET_RULE `{a:A,b} = {b,a}`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j + 1 <= k
        ==> graph_distance E v ((p:num->A) j) = graph_distance E v (p 0) + j /\
            graph_distance E v (p(j + 1)) = graph_distance E v (p 0) + j + 1`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL [ASM_REWRITE_TAC[ADD_CLAUSES]; ALL_TAC] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    REWRITE_TAC[ADD1] THEN CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `(j + 1) + 1 = j + 2`] THEN
    USE_THEN "edge" (MP_TAC o SPEC `j + 1`) THEN
    USE_THEN "edge" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[ARITH_RULE
      `(j + 1) + 1 = j + 2`] THEN STRIP_TAC] THEN
    MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `v:A`;
                   `(p:num->A)(j + 1)`; `(p:num->A)(j + 2)`]
      GRAPH_TREE_DISTANCE_EDGE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `F ==> p`) THEN
    SUBGOAL_THEN `(p:num->A)(j + 2) = p j` MP_TAC THENL
     [MATCH_MP_TAC GRAPH_TREE_CLOSER_NEIGHBOUR_UNIQUE THEN
      MAP_EVERY EXISTS_TAC [`V:A->bool`; `E:(A->bool)->bool`; `v:A`;
                            `(p:num->A)(j + 1)`] THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      DISCH_TAC] THEN
    SUBGOAL_THEN `j + 2 = j` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ARITH_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `l:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `l = 0` THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l - 1` o check (is_forall o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[SUB_ADD; ARITH_RULE `~(l = 0) ==> 1 <= l`] THEN
  ASM_ARITH_TAC);;

(* On a path of length at least 2 in a tree, the second vertex is nearer any *)
(* vertex v than one of the ends.                                            *)
let GRAPH_TREE_PATH_SECOND_CLOSER = prove
 (`!V E (p:num->A) k v.
        graph_tree V E /\ simple_graph_path E p k /\ v IN V /\ 2 <= k
        ==> graph_distance E v (p 1) < graph_distance E v (p 0) \/
            graph_distance E v (p 1) < graph_distance E v (p k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{(p:num->A) 0,p 1} IN E` ASSUME_TAC THENL
   [UNDISCH_TAC `simple_graph_path E (p:num->A) k` THEN
    REWRITE_TAC[simple_graph_path; graph_walk] THEN
    DISCH_THEN(MP_TAC o SPEC `0` o CONJUNCT1) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[ADD_CLAUSES]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `v:A`;
                 `(p:num->A) 0`; `(p:num->A) 1`] GRAPH_TREE_DISTANCE_EDGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL [ALL_TAC; ASM_ARITH_TAC] THEN
  MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `p:num->A`; `k:num`;
                 `v:A`] GRAPH_TREE_PATH_AWAY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `k:num`) THEN REWRITE_TAC[LE_REFL] THEN
  ASM_ARITH_TAC);;

(* A finite nonempty set of vertices of a tree has a least radius r, and any *)
(* two centres of radius r are within 1 of each other.                       *)
let GRAPH_TREE_CENTRE = prove
 (`!V E (S:A->bool).
        graph_tree V E /\ FINITE S /\ ~(S = {}) /\ S SUBSET V
        ==> ?r. (?c. c IN V /\ !s. s IN S ==> graph_distance E c s <= r) /\
                !c c'. c IN V /\ c' IN V /\
                       (!s. s IN S ==> graph_distance E c s <= r) /\
                       (!s. s IN S ==> graph_distance E c' s <= r)
                       ==> graph_distance E c c' <= 1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [graph_tree]) THEN
  UNDISCH_TAC `~(S:A->bool = {})` THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_TAC `s0:A`) THEN
  SUBGOAL_THEN `(s0:A) IN V` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPEC
   `\r. ?c:A. c IN V /\ !s. s IN S ==> graph_distance E c s <= r` num_WOP) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [MP_TAC(ISPEC `IMAGE (graph_distance E (s0:A)) S` num_FINITE) THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_TAC `a:num`) THEN
    MAP_EVERY EXISTS_TAC [`a:num`; `s0:A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "min"))) THEN
  EXISTS_TAC `r:num` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`c:A`; `c':A`] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`E:(A->bool)->bool`; `c:A`; `c':A`] GRAPH_DISTANCE_PATH) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[connected_graph]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(q:num->A) 1 IN V` ASSUME_TAC THENL
   [UNDISCH_TAC
     `simple_graph_path E (q:num->A) (graph_distance E (c:A) c')` THEN
    REWRITE_TAC[simple_graph_path; graph_walk] THEN
    DISCH_THEN(MP_TAC o SPEC `0` o CONJUNCT1) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[ADD_CLAUSES]] THEN
    ASM_MESON_TAC[SIMPLE_GRAPH_EDGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s:A. s IN S ==> graph_distance E ((q:num->A) 1) s < r`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `q:num->A`;
                   `graph_distance E (c:A) c'`; `s:A`]
      GRAPH_TREE_PATH_SECOND_CLOSER) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM SET_TAC[]; ASM_ARITH_TAC];
      ASM_REWRITE_TAC[]] THEN
    MAP_EVERY (fun t -> FIRST_X_ASSUM(MP_TAC o SPEC `s:A` o check (fun th ->
        concl th = t)))
     [`!s:A. s IN S ==> graph_distance E c s <= r`;
      `!s:A. s IN S ==> graph_distance E c' s <= r`] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GRAPH_DISTANCE_SYM] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `1 <= r` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `s0:A`) THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "min" (MP_TAC o SPEC `r - 1`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]] THEN
  EXISTS_TAC `(q:num->A) 1` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `s:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:A`) THEN ASM_REWRITE_TAC[] THEN
  ARITH_TAC);;

(* An isometry of a tree with a periodic vertex fixes a vertex or swaps the  *)
(* two ends of an edge.                                                      *)
let GRAPH_TREE_ISOMETRY_FIXED_OR_SWAP = prove
 (`!V E (f:A->A) x n.
        graph_tree V E /\ (!u. u IN V ==> f u IN V) /\
        (!u v. u IN V /\ v IN V
               ==> graph_distance E (f u) (f v) = graph_distance E u v) /\
        x IN V /\ 1 <= n /\ ITER n f x = x
        ==> (?v. v IN V /\ f v = v) \/
            (?v w. {v,w} IN E /\ f v = w /\ f w = v)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [graph_tree]) THEN
  SUBGOAL_THEN `!i. ITER i (f:A->A) x IN V` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[ITER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(IMAGE (\i. ITER i (f:A->A) x) {i | i < n}) /\
    ~(IMAGE (\i. ITER i (f:A->A) x) {i | i < n} = {}) /\
    IMAGE (\i. ITER i (f:A->A) x) {i | i < n} SUBSET V /\
    !s. s IN IMAGE (\i. ITER i (f:A->A) x) {i | i < n}
        ==> ?s'. s' IN IMAGE (\i. ITER i (f:A->A) x) {i | i < n} /\
                 f s' = s`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; IMAGE_EQ_EMPTY] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; EXISTS_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      EXISTS_TAC `0` THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `i = 0` THENL
     [EXISTS_TAC `n - 1` THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[ITER] THEN
      MP_TAC(ISPECL [`f:A->A`; `n - 1`] (CONJUNCT2 ITER)) THEN
      SUBGOAL_THEN `SUC(n - 1) = n` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
      MESON_TAC[];
      EXISTS_TAC `i - 1` THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`f:A->A`; `i - 1`] (CONJUNCT2 ITER)) THEN
      SUBGOAL_THEN `SUC(i - 1) = i` SUBST1_TAC THENL
       [ASM_ARITH_TAC; MESON_TAC[]]];
    ALL_TAC] THEN
  ABBREV_TAC `S = IMAGE (\i. ITER i (f:A->A) x) {i | i < n}` THEN
  MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `S:A->bool`]
    GRAPH_TREE_CENTRE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) (LABEL_TAC "near"))) THEN
  (* f maps centres to centres *)
  SUBGOAL_THEN
   `!v:A. v IN V /\ (!s. s IN S ==> graph_distance E v s <= r)
          ==> f v IN V /\ (!s. s IN S ==> graph_distance E (f v) s <= r)`
  (LABEL_TAC "cen") THENL
   [X_GEN_TAC `v:A` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `s:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `s:A` o check (fun th ->
      can (term_match [] `!s:A. s IN S ==> ?s'. s' IN S /\ f s' = s`)
          (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s':A` (CONJUNCTS_THEN2 ASSUME_TAC
      (SUBST1_TAC o SYM))) THEN
    SUBGOAL_THEN `(s':A) IN V` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* centres at distance <= 1 and distinct are adjacent *)
  SUBGOAL_THEN
   `!u v:A. u IN V /\ (!s. s IN S ==> graph_distance E u s <= r) /\
            v IN V /\ (!s. s IN S ==> graph_distance E v s <= r) /\
            ~(u = v)
            ==> {u,v} IN E /\ graph_distance E u v = 1`
  (LABEL_TAC "adj") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `graph_distance E (u:A) v = 1` ASSUME_TAC THENL
     [REMOVE_THEN "near" (MP_TAC o SPECL [`u:A`; `v:A`]) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`E:(A->bool)->bool`; `u:A`; `v:A`]
        GRAPH_DISTANCE_EQ_0) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[connected_graph]; ASM_REWRITE_TAC[]] THEN
      ARITH_TAC;
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GRAPH_DISTANCE_EQ_1 THEN
      ASM_SMT_TAC[connected_graph]];
    ALL_TAC] THEN
  USE_THEN "cen" (MP_TAC o SPEC `c:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "cen" (MP_TAC o SPEC `(f:A->A) c`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_CASES_TAC `(f:A->A) c = c` THENL
   [DISJ1_TAC THEN EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `(f:A->A)(f c) = f c` THENL
   [DISJ1_TAC THEN EXISTS_TAC `(f:A->A) c` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `(f:A->A)(f c) = c` THENL
   [DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`c:A`; `(f:A->A) c`] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "adj" (MP_TAC o SPECL
     [`c:A`; `(f:A->A) c`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  (* otherwise c, f c, f(f c) would form a triangle *)
  MATCH_MP_TAC(TAUT `F ==> p`) THEN
  SUBGOAL_THEN
   `~(c:A = f c) /\ ~(c = f(f c)) /\ ~((f:A->A) c = f(f c))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  USE_THEN "adj" (MP_TAC o SPECL [`c:A`; `(f:A->A) c`]) THEN
  USE_THEN "adj" (MP_TAC o SPECL [`c:A`; `(f:A->A)(f c)`]) THEN
  USE_THEN "adj" (MP_TAC o SPECL [`(f:A->A) c`; `(f:A->A)(f c)`]) THEN
  REPEAT(ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
  MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `c:A`; `(f:A->A) c`;
                 `(f:A->A)(f c)`] GRAPH_TREE_DISTANCE_EDGE) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

(* For x on the x0 side of the edge {x0,x1} and y on the x1 side, the path   *)
(* through the edge is a geodesic.                                           *)
let GRAPH_TREE_CROSS_DISTANCE = prove
 (`!V E x0 x1 x y:A.
        graph_tree V E /\ {x0,x1} IN E /\ x IN V /\ y IN V /\
        graph_distance E x x1 = graph_distance E x x0 + 1 /\
        graph_distance E x0 y = graph_distance E x1 y + 1
        ==> graph_distance E x y =
            graph_distance E x x0 + 1 + graph_distance E x1 y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [graph_tree]) THEN
  MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `x0:A`; `x1:A`]
    SIMPLE_GRAPH_EDGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `{x1:A,x0} IN E` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[SET_RULE `{a:A,b} = {b,a}`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `graph_distance E (x1:A) y = 0` THENL
   [MP_TAC(ISPECL [`E:(A->bool)->bool`; `x1:A`; `y:A`] GRAPH_DISTANCE_EQ_0) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[connected_graph]; ASM_REWRITE_TAC[]] THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[ADD_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`E:(A->bool)->bool`; `x1:A`; `y:A`] GRAPH_DISTANCE_PATH) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[connected_graph]; ALL_TAC] THEN
  ABBREV_TAC `b = graph_distance E (x1:A) y` THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `{x1:A,q 1} IN E` ASSUME_TAC THENL
   [UNDISCH_TAC `simple_graph_path E (q:num->A) b` THEN
    REWRITE_TAC[simple_graph_path; graph_walk] THEN
    DISCH_THEN(MP_TAC o SPEC `0` o CONJUNCT1) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[ADD_CLAUSES]];
    ALL_TAC] THEN
  (* the first step of the geodesic from x1 to y is not x0 *)
  SUBGOAL_THEN `~((q:num->A) 1 = x0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`E:(A->bool)->bool`; `\i. (q:num->A)(1 + i)`; `b - 1`]
      GRAPH_DISTANCE_LE) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC GRAPH_WALK_SHIFT THEN
      SUBGOAL_THEN `1 + (b - 1) = b` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ASM_MESON_TAC[SIMPLE_GRAPH_PATH_IMP_WALK]];
      ALL_TAC] THEN
    REWRITE_TAC[ADD_CLAUSES] THEN
    SUBGOAL_THEN `1 + (b - 1) = b` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  (* so it moves away from x *)
  SUBGOAL_THEN `graph_distance E x ((q:num->A) 1) = graph_distance E x x1 + 1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `x:A`; `x1:A`;
                   `(q:num->A) 1`] GRAPH_TREE_DISTANCE_EDGE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `F ==> p`) THEN
    UNDISCH_TAC `~((q:num->A) 1 = x0)` THEN REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC GRAPH_TREE_CLOSER_NEIGHBOUR_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`V:A->bool`; `E:(A->bool)->bool`; `x:A`; `x1:A`] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `q:num->A`; `b:num`;
                 `x:A`] GRAPH_TREE_PATH_AWAY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `b:num`) THEN ASM_REWRITE_TAC[LE_REFL] THEN
  ARITH_TAC);;

(* An isometry of a tree swapping the ends of an edge moves each vertex x by *)
(* 2 m + 1, m the distance from x to the nearer end.                         *)
let GRAPH_TREE_SWAP_DISPLACEMENT = prove
 (`!V E (f:A->A) x0 x1 x.
        graph_tree V E /\ (!u. u IN V ==> f u IN V) /\
        (!u v. u IN V /\ v IN V
               ==> graph_distance E (f u) (f v) = graph_distance E u v) /\
        {x0,x1} IN E /\ f x0 = x1 /\ f x1 = x0 /\ x IN V
        ==> graph_distance E x (f x) =
            2 * MIN (graph_distance E x0 x) (graph_distance E x1 x) + 1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [graph_tree]) THEN
  MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `x0:A`; `x1:A`]
    SIMPLE_GRAPH_EDGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `{x1:A,x0} IN E` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[SET_RULE `{a:A,b} = {b,a}`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `graph_distance E ((f:A->A) x) x1 = graph_distance E x0 x /\
    graph_distance E (f x) x0 = graph_distance E x1 x`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
        [SYM(check (fun th -> concl th = `(f:A->A) x0 = x1`) th)]);
      FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
        [SYM(check (fun th -> concl th = `(f:A->A) x1 = x0`) th)])] THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[GRAPH_DISTANCE_SYM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `x:A`; `x0:A`; `x1:A`]
    GRAPH_TREE_DISTANCE_EDGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `x0:A`; `x1:A`;
                   `x:A`; `(f:A->A) x`] GRAPH_TREE_CROSS_DISTANCE);
    MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `x1:A`; `x0:A`;
                   `x:A`; `(f:A->A) x`] GRAPH_TREE_CROSS_DISTANCE)] THEN
  ASM_SIMP_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GRAPH_DISTANCE_SYM]) THEN
  REWRITE_TAC[GRAPH_DISTANCE_SYM] THEN ASM_ARITH_TAC);;

(* In a tree whose vertices have k + 1 neighbours, such an isometry moves    *)
(* exactly 2 k^r vertices by 2 r + 1.                                        *)
let GRAPH_TREE_SWAP_SPHERE_HAS_SIZE = prove
 (`!V E (f:A->A) x0 x1 k r.
        graph_tree V E /\ (!u. u IN V ==> f u IN V) /\
        (!u v. u IN V /\ v IN V
               ==> graph_distance E (f u) (f v) = graph_distance E u v) /\
        {x0,x1} IN E /\ f x0 = x1 /\ f x1 = x0 /\
        (!x. x IN V ==> graph_neighbors E x HAS_SIZE (k + 1))
        ==> {x | x IN V /\ graph_distance E x (f x) = 2 * r + 1} HAS_SIZE
            (2 * k EXP r)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{x1:A,x0} IN E` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[SET_RULE `{a:A,b} = {b,a}`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN V /\ graph_distance E x ((f:A->A) x) = 2 * r + 1} =
    {x | x IN V /\ graph_distance E x0 x = r /\
         graph_distance E x1 x = r + 1} UNION
    {x | x IN V /\ graph_distance E x1 x = r /\
         graph_distance E x0 x = r + 1}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNION] THEN
    X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN V` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `f:A->A`; `x0:A`;
                   `x1:A`; `x:A`] GRAPH_TREE_SWAP_DISPLACEMENT) THEN
    MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `x:A`; `x0:A`; `x1:A`]
      GRAPH_TREE_DISTANCE_EDGE) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GRAPH_DISTANCE_SYM] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `2 * n = n + n`] THEN
  MATCH_MP_TAC HAS_SIZE_UNION THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GRAPH_TREE_BRANCH_HAS_SIZE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC GRAPH_TREE_BRANCH_HAS_SIZE THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_ELIM_THM;
                NOT_IN_EMPTY] THEN
    GEN_TAC THEN
    MATCH_MP_TAC(TAUT `~(q /\ t) ==> ~((p /\ q /\ r) /\ (p /\ s /\ t))`) THEN
    ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The Galois and twisted actions are isometries of the tree.                *)
(* ------------------------------------------------------------------------- *)

(* The Galois action of an integral automorphism preserves edges.            *)
let LATTICE_VERTEX_GAL_ACTION_EDGE = prove
 (`!(R:B ring) (K:A ring) h f g x y.
        DVR R /\ field_of_fractions (R,K) h /\
        lattice_integral_aut ((R,K),h) (f,g) /\
        {x,y} IN bruhat_tits_edges (R,K) h
        ==> {lattice_vertex_gal_action f x, lattice_vertex_gal_action f y} IN
            bruhat_tits_edges (R,K) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lattice_integral_aut]) THEN
  SUBGOAL_THEN
   `ring_homomorphism(K,K) (f:A->A) /\
    !a b. a IN ring_carrier K /\ b IN ring_carrier K /\ f a = f b ==> a = b`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inj")) THENL
   [UNDISCH_TAC `ring_automorphism K (f:A->A)` THEN
    REWRITE_TAC[ring_automorphism; RING_ISOMORPHISM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v w:A^2. v IN group_carrier(ring_vector_group K) /\
              w IN group_carrier(ring_vector_group K) /\
              (lambda i. (f:A->A)(v$i)):A^2 = (lambda i. f(w$i))
              ==> v = w`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_VECTOR_GROUP; IN_ELIM_THM; ring_vector] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN
    DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "inj" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!L L'. full_lattice (R,K) h L /\ full_lattice (R,K) h L' /\
           adjacent_lattice (R,K) h L L'
           ==> {lattice_vertex_gal_action (f:A->A) (lattice_vertex (R,K) h L),
                lattice_vertex_gal_action f (lattice_vertex (R,K) h L')} IN
               bruhat_tits_edges (R,K) (h:B->A)`
  (LABEL_TAC "main") THENL
   [REPEAT STRIP_TAC THEN
    MAP_EVERY (fun t ->
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `f:A->A`; `g:B->B`; t]
        LATTICE_VERTEX_GAL_ACTION_VERTEX))
     [`L:A^2->bool`; `L':A^2->bool`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    MATCH_MP_TAC BRUHAT_TITS_ADJACENT_LATTICE_EDGE THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FULL_LATTICE_GAL THEN EXISTS_TAC `g:B->B` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC FULL_LATTICE_GAL THEN EXISTS_TAC `g:B->B` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `adjacent_lattice (R,K) (h:B->A) L L'` THEN
    REWRITE_TAC[adjacent_lattice] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(g:B->B) w` THEN
    SUBGOAL_THEN `(w:B) IN ring_carrier R` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_IRREDUCIBLE_IN_CARRIER]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`R:B ring`; `R:B ring`; `g:B->B`; `w:B`]
        RING_IRREDUCIBLE_ISOMORPHIC_IMAGE_EQ) THEN
      ASM_REWRITE_TAC[GSYM ring_automorphism];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `L SUBSET group_carrier(ring_vector_group K:(A^2)group) /\
      L' SUBSET group_carrier(ring_vector_group K:(A^2)group)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[FULL_LATTICE_IMP_SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`K:A ring`; `f:A->A`; `(h:B->A) w`; `L:A^2->bool`]
      IMAGE_RING_VECTOR_MAP_SCALAR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM)] THEN
    CONJ_TAC THEN MATCH_MP_TAC(SET_RULE
     `!u s t (f:A^2->A^2).
        (!x y. x IN u /\ y IN u /\ f x = f y ==> x = y) /\
        s PSUBSET t /\ t SUBSET u
        ==> IMAGE f s PSUBSET IMAGE f t`) THEN
    EXISTS_TAC `group_carrier(ring_vector_group K:(A^2)group)` THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[bruhat_tits_edges; IN_RELATION_GRAPH] o
    check (fun th -> concl th =
      `{x:(A^2->bool)->bool,y} IN bruhat_tits_edges (R,K) (h:B->A)`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC))) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `L:A^2->bool` (X_CHOOSE_THEN `L':A^2->bool`
    STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THENL
   [USE_THEN "main" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ONCE_REWRITE_TAC[SET_RULE `{a:A,b} = {b,a}`] THEN
    USE_THEN "main" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* The Galois action of an inverse automorphism undoes it on vertices.       *)
let LATTICE_VERTEX_GAL_ACTION_INVERSE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) f g f' g' x.
        ring_homomorphism(R,K) h /\
        lattice_integral_aut ((R,K),h) (f,g) /\
        lattice_integral_aut ((R,K),h) (f',g') /\
        (!a. a IN ring_carrier K ==> f'(f a) = a) /\
        x IN lattice_vertices (R,K) h
        ==> lattice_vertex_gal_action f' (lattice_vertex_gal_action f x) = x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  REWRITE_TAC[IN_LATTICE_VERTICES] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:A^2->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN
   `full_lattice (R,K) (h:B->A)
      (IMAGE (\v:A^2. (lambda i. (f:A->A)(v$i)):A^2) L)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FULL_LATTICE_GAL THEN EXISTS_TAC `g:B->B` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `f:A->A`; `g:B->B`;
                 `L:A^2->bool`] LATTICE_VERTEX_GAL_ACTION_VERTEX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `f':A->A`; `g':B->B`;
                 `IMAGE (\v:A^2. (lambda i. (f:A->A)(v$i)):A^2) L`]
    LATTICE_VERTEX_GAL_ACTION_VERTEX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN
  MATCH_MP_TAC(SET_RULE
   `(!x:A^2. x IN s ==> f x = x) ==> IMAGE f s = s`) THEN
  X_GEN_TAC `v:A^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= dimindex(:2) ==> (v:A^2)$i IN ring_carrier K`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP FULL_LATTICE_IMP_SUBSET o check (fun th ->
      concl th = `full_lattice (R,K) (h:B->A) L`)) THEN
    REWRITE_TAC[SUBSET; RING_VECTOR_GROUP; IN_ELIM_THM; ring_vector] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN ASM_SIMP_TAC[]);;

(* The Galois action is an isometry of the tree.                             *)
let LATTICE_VERTEX_GAL_ACTION_DISTANCE = prove
 (`!(R:B ring) (K:A ring) h f g x y.
        DVR R /\ field_of_fractions (R,K) h /\
        lattice_integral_aut ((R,K),h) (f,g) /\
        x IN lattice_vertices (R,K) h /\ y IN lattice_vertices (R,K) h
        ==> graph_distance (bruhat_tits_edges (R,K) h)
              (lattice_vertex_gal_action f x)
              (lattice_vertex_gal_action f y) =
            graph_distance (bruhat_tits_edges (R,K) h) x y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `f:A->A`; `g:B->B`]
    LATTICE_INTEGRAL_AUT_INVERSE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f':A->A` (X_CHOOSE_THEN `g':B->B`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `lattice_vertex_gal_action f x IN lattice_vertices (R,K) (h:B->A) /\
    lattice_vertex_gal_action f y IN lattice_vertices (R,K) h`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    MATCH_MP_TAC LATTICE_VERTEX_GAL_ACTION_IN_LATTICE_VERTICES THEN
    EXISTS_TAC `g:B->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GRAPH_EDGE_MAP_DISTANCE_LE THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC LATTICE_VERTEX_GAL_ACTION_EDGE THEN
      EXISTS_TAC `g:B->B` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC BRUHAT_TITS_REACHABLE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`bruhat_tits_edges (R,K) (h:B->A)`;
                 `lattice_vertex_gal_action (f':A->A)`;
                 `lattice_vertex_gal_action (f:A->A) x`;
                 `lattice_vertex_gal_action (f:A->A) y`]
    GRAPH_EDGE_MAP_DISTANCE_LE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC LATTICE_VERTEX_GAL_ACTION_EDGE THEN
      EXISTS_TAC `g':B->B` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC BRUHAT_TITS_REACHABLE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `f:A->A`; `g:B->B`;
                 `f':A->A`; `g':B->B`] LATTICE_VERTEX_GAL_ACTION_INVERSE) THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `x:(A^2->bool)->bool` th) THEN
                       MP_TAC(SPEC `y:(A^2->bool)->bool` th)) THEN
  ASM_SIMP_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN REWRITE_TAC[]);;

(* The twisted action is an isometry of the tree.                            *)
let LATTICE_VERTEX_TWISTED_ACTION_DISTANCE = prove
 (`!(R:B ring) (K:A ring) h f g d x y.
        DVR R /\ field_of_fractions (R,K) h /\
        lattice_integral_aut ((R,K),h) (f,g) /\
        d IN group_carrier(general_linear_group K) /\
        x IN lattice_vertices (R,K) h /\ y IN lattice_vertices (R,K) h
        ==> graph_distance (bruhat_tits_edges (R,K) h)
              (lattice_vertex_twisted_action K d f x)
              (lattice_vertex_twisted_action K d f y) =
            graph_distance (bruhat_tits_edges (R,K) h) x y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  REWRITE_TAC[lattice_vertex_twisted_action] THEN
  TRANS_TAC EQ_TRANS
   `graph_distance (bruhat_tits_edges (R,K) (h:B->A))
      (lattice_vertex_gal_action f x) (lattice_vertex_gal_action f y)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GRAPH_ACTION_DISTANCE THEN
    MAP_EVERY EXISTS_TAC [`general_linear_group K:(A^2^2)group`;
                          `lattice_vertices (R,K) (h:B->A)`] THEN
    ASM_SIMP_TAC[GRAPH_ACTION_BRUHAT_TITS_EDGES] THEN CONJ_TAC THEN
    MATCH_MP_TAC LATTICE_VERTEX_GAL_ACTION_IN_LATTICE_VERTICES THEN
    EXISTS_TAC `g:B->B` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC LATTICE_VERTEX_GAL_ACTION_DISTANCE THEN
    EXISTS_TAC `g:B->B` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Fixed vertices or swapped edges.                                          *)
(* ------------------------------------------------------------------------- *)

let LATTICE_VERTEX_ACTION_FIXED_OR_SWAP = prove
 (`!(R:B ring) (K:A ring) h p g m.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        g IN group_carrier(general_linear_group K) /\ 1 <= m /\
        ((?x. x IN lattice_vertices (R,K) h /\
              ITER m (lattice_vertex_action K g) x = x) \/
         (?x0 x1. x0 IN lattice_vertices (R,K) h /\
                  x1 IN lattice_vertices (R,K) h /\
                  lattice_vertex_within (R,K) h (h p) 1 x0 x1 /\
                  ~(x0 = x1) /\
                  ITER m (lattice_vertex_action K g) x0 = x1 /\
                  ITER m (lattice_vertex_action K g) x1 = x0))
        ==> ~(fixed_vertex_set (R,K) h g = {}) \/
            (?x0 x1. x0 IN lattice_vertices (R,K) h /\
                     x1 IN lattice_vertices (R,K) h /\
                     lattice_vertex_within (R,K) h (h p) 1 x0 x1 /\
                     ~(x0 = x1) /\
                     lattice_vertex_action K g x0 = x1 /\
                     lattice_vertex_action K g x1 = x0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "per")))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] BRUHAT_TITS_TREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
    GRAPH_ACTION_BRUHAT_TITS_EDGES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* a vertex with a period *)
  SUBGOAL_THEN
   `?x n. x IN lattice_vertices (R,K) (h:B->A) /\ 1 <= n /\
          ITER n (lattice_vertex_action K (g:A^2^2)) x = x`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "per" (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
     [MAP_EVERY EXISTS_TAC [`x:(A^2->bool)->bool`; `m:num`] THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY EXISTS_TAC [`x0:(A^2->bool)->bool`; `m + m:num`] THEN
      ASM_REWRITE_TAC[GSYM ITER_ADD] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`lattice_vertices (R,K) (h:B->A)`;
                 `bruhat_tits_edges (R,K) (h:B->A)`;
                 `lattice_vertex_action K (g:A^2^2)`;
                 `x:(A^2->bool)->bool`; `n:num`]
    GRAPH_TREE_ISOMETRY_FIXED_OR_SWAP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LATTICE_VERTEX_ACTION_IN_LATTICE_VERTICES] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC GRAPH_ACTION_DISTANCE THEN
    MAP_EVERY EXISTS_TAC [`general_linear_group K:(A^2^2)group`;
                          `lattice_vertices (R,K) (h:B->A)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THENL
   [DISJ1_TAC THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `v:(A^2->bool)->bool` THEN
    ASM_REWRITE_TAC[fixed_vertex_set; IN_ELIM_THM];
    DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC [`v:(A^2->bool)->bool`; `w:(A^2->bool)->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`lattice_vertices (R,K) (h:B->A)`;
                   `bruhat_tits_edges (R,K) (h:B->A)`;
                   `v:(A^2->bool)->bool`; `w:(A^2->bool)->bool`]
      SIMPLE_GRAPH_EDGE) THEN
    ASM_REWRITE_TAC[SIMPLE_GRAPH_BRUHAT_TITS_EDGES] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[LATTICE_VERTEX_WITHIN_EQ_DISTANCE] THEN
    MP_TAC(ISPECL [`lattice_vertices (R,K) (h:B->A)`;
                   `bruhat_tits_edges (R,K) (h:B->A)`;
                   `v:(A^2->bool)->bool`; `w:(A^2->bool)->bool`]
      SIMPLE_GRAPH_EDGE_DISTANCE) THEN
    ASM_SIMP_TAC[SIMPLE_GRAPH_BRUHAT_TITS_EDGES; LE_REFL]]);;

let LATTICE_VERTEX_TWISTED_ACTION_FIXED_OR_SWAP = prove
 (`!(R:B ring) (K:A ring) h p f g d m.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        lattice_integral_aut ((R,K),h) (f,g) /\
        d IN group_carrier(general_linear_group K) /\ 1 <= m /\
        ((?x. x IN lattice_vertices (R,K) h /\
              ITER m (lattice_vertex_twisted_action K d f) x = x) \/
         (?x0 x1. x0 IN lattice_vertices (R,K) h /\
                  x1 IN lattice_vertices (R,K) h /\
                  lattice_vertex_within (R,K) h (h p) 1 x0 x1 /\
                  ~(x0 = x1) /\
                  ITER m (lattice_vertex_twisted_action K d f) x0 = x1 /\
                  ITER m (lattice_vertex_twisted_action K d f) x1 = x0))
        ==> ~(twisted_fixed_vertex_set (R,K) h d f = {}) \/
            (?x0 x1. x0 IN lattice_vertices (R,K) h /\
                     x1 IN lattice_vertices (R,K) h /\
                     lattice_vertex_within (R,K) h (h p) 1 x0 x1 /\
                     ~(x0 = x1) /\
                     lattice_vertex_twisted_action K d f x0 = x1 /\
                     lattice_vertex_twisted_action K d f x1 = x0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "per"))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] BRUHAT_TITS_TREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
    GRAPH_ACTION_BRUHAT_TITS_EDGES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?x n. x IN lattice_vertices (R,K) (h:B->A) /\ 1 <= n /\
          ITER n (lattice_vertex_twisted_action K (d:A^2^2) f) x = x`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "per" (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
     [MAP_EVERY EXISTS_TAC [`x:(A^2->bool)->bool`; `m:num`] THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY EXISTS_TAC [`x0:(A^2->bool)->bool`; `m + m:num`] THEN
      ASM_REWRITE_TAC[GSYM ITER_ADD] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`lattice_vertices (R,K) (h:B->A)`;
                 `bruhat_tits_edges (R,K) (h:B->A)`;
                 `lattice_vertex_twisted_action K (d:A^2^2) f`;
                 `x:(A^2->bool)->bool`; `n:num`]
    GRAPH_TREE_ISOMETRY_FIXED_OR_SWAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC LATTICE_VERTEX_TWISTED_ACTION_IN_LATTICE_VERTICES THEN
      EXISTS_TAC `g:B->B` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC LATTICE_VERTEX_TWISTED_ACTION_DISTANCE THEN
    EXISTS_TAC `g:B->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THENL
   [DISJ1_TAC THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `v:(A^2->bool)->bool` THEN
    ASM_REWRITE_TAC[IN_TWISTED_FIXED_VERTEX_SET];
    DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC [`v:(A^2->bool)->bool`; `w:(A^2->bool)->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`lattice_vertices (R,K) (h:B->A)`;
                   `bruhat_tits_edges (R,K) (h:B->A)`;
                   `v:(A^2->bool)->bool`; `w:(A^2->bool)->bool`]
      SIMPLE_GRAPH_EDGE) THEN
    ASM_REWRITE_TAC[SIMPLE_GRAPH_BRUHAT_TITS_EDGES] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[LATTICE_VERTEX_WITHIN_EQ_DISTANCE] THEN
    MP_TAC(ISPECL [`lattice_vertices (R,K) (h:B->A)`;
                   `bruhat_tits_edges (R,K) (h:B->A)`;
                   `v:(A^2->bool)->bool`; `w:(A^2->bool)->bool`]
      SIMPLE_GRAPH_EDGE_DISTANCE) THEN
    ASM_SIMP_TAC[SIMPLE_GRAPH_BRUHAT_TITS_EDGES; LE_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* Parities of displacements.                                                *)
(* ------------------------------------------------------------------------- *)

(* The distance from any vertex x to g x has the parity of the valuation of  *)
(* det g.                                                                    *)
let BRUHAT_TITS_DISTANCE_ACTION_EVEN = prove
 (`!(R:B ring) (K:A ring) h p g u k x.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        g IN group_carrier(general_linear_group K) /\ ring_unit R u /\
        ring_matrix_det K g =
        ring_mul K (h u) (group_zpow (unit_group K) (h p) k) /\
        x IN lattice_vertices (R,K) h
        ==> (EVEN(graph_distance (bruhat_tits_edges (R,K) h) x
                    (lattice_vertex_action K g x)) <=>
             (&2:int) divides k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `x:(A^2->bool)->bool`]
    EXISTS_LATTICE_VERTEX_ACTION_STANDARD_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
    (SUBST_ALL_TAC o SYM))) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
    GRAPH_ACTION_BRUHAT_TITS_EDGES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [graph_action]) THEN
  SUBGOAL_THEN
   `standard_lattice_vertex (R,K) (h:B->A) IN lattice_vertices (R,K) h`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul K ((h:B->A) u) (group_zpow (unit_group K) (h p) k) IN
    ring_carrier K`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(check (fun th ->
      concl th = `ring_matrix_det K (g:A^2^2) =
                  ring_mul K ((h:B->A) u) (group_zpow (unit_group K) (h p) k)`)
      th)]) THEN
    REWRITE_TAC[RING_MATRIX_DET];
    ALL_TAC] THEN
  (* the conjugate of g by the inverse b of a *)
  SUBGOAL_THEN
   `group_inv (general_linear_group K) (a:A^2^2) IN
    group_carrier(general_linear_group K) /\
    ring_matrix_mul K (group_inv (general_linear_group K) a) a =
    ring_matrix_1 K`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV] THEN
    MP_TAC(MP (ISPECL [`general_linear_group K:(A^2^2)group`; `a:A^2^2`]
      GROUP_MUL_LINV) (ASSUME
       `(a:A^2^2) IN group_carrier(general_linear_group K)`)) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  ABBREV_TAC `b = group_inv (general_linear_group K) (a:A^2^2)` THEN
  SUBGOAL_THEN
   `ring_matrix_mul K (ring_matrix_mul K (b:A^2^2) g) a IN
    group_carrier(general_linear_group K) /\
    ring_matrix_det K (ring_matrix_mul K (ring_matrix_mul K b g) a) =
    ring_matrix_det K (g:A^2^2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MUL_GENERAL_LINEAR_GROUP] THEN
    SUBGOAL_THEN
     `ring_matrix K (a:A^2^2) /\ ring_matrix K (b:A^2^2) /\
      ring_matrix K (g:A^2^2)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MUL; RING_MATRIX_MUL] THEN
    FIRST_ASSUM(MP_TAC o AP_TERM `ring_matrix_det (K:A ring):A^2^2->A` o
      check (fun th -> concl th =
        `ring_matrix_mul K (b:A^2^2) a = ring_matrix_1 K`)) THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MUL; RING_MATRIX_DET_1] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul r (db:A) da = ring_1 r
      ==> ring_mul r (ring_mul r db dg) da = dg`) THEN
    ASM_REWRITE_TAC[RING_MATRIX_DET];
    ALL_TAC] THEN
  (* moving x = a L0 back to the standard vertex *)
  SUBGOAL_THEN
   `graph_distance (bruhat_tits_edges (R,K) h)
      (lattice_vertex_action K (a:A^2^2) (standard_lattice_vertex (R,K) h))
      (lattice_vertex_action K (g:A^2^2)
        (lattice_vertex_action K a (standard_lattice_vertex (R,K) h))) =
    graph_distance (bruhat_tits_edges (R,K) (h:B->A))
      (standard_lattice_vertex (R,K) h)
      (lattice_vertex_action K
        (ring_matrix_mul K (ring_matrix_mul K (b:A^2^2) g) a)
        (standard_lattice_vertex (R,K) h))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`general_linear_group K:(A^2^2)group`;
                   `lattice_vertices (R,K) (h:B->A)`;
                   `bruhat_tits_edges (R,K) (h:B->A)`;
                   `lattice_vertex_action (K:A ring)`; `b:A^2^2`;
                   `lattice_vertex_action K (a:A^2^2)
                      (standard_lattice_vertex (R,K) (h:B->A))`;
                   `lattice_vertex_action K (g:A^2^2)
                      (lattice_vertex_action K (a:A^2^2)
                        (standard_lattice_vertex (R,K) (h:B->A)))`]
      GRAPH_ACTION_DISTANCE) THEN
    ASM_SIMP_TAC[LATTICE_VERTEX_ACTION_IN_LATTICE_VERTICES] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN BINOP_TAC THENL
     [EXPAND_TAC "b" THEN MATCH_MP_TAC GROUP_ACTION_LINV THEN
      EXISTS_TAC `lattice_vertices (R,K) (h:B->A)` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
                     `ring_matrix_mul K (b:A^2^2) (g:A^2^2)`; `a:A^2^2`;
                     `standard_lattice_vertex (R,K) (h:B->A)`]
        LATTICE_VERTEX_ACTION_MUL) THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `b:A^2^2`;
                     `g:A^2^2`;
                     `lattice_vertex_action K (a:A^2^2)
                        (standard_lattice_vertex (R,K) (h:B->A))`]
        LATTICE_VERTEX_ACTION_MUL) THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_GENERAL_LINEAR_GROUP;
                   LATTICE_VERTEX_ACTION_IN_LATTICE_VERTICES]];
    ALL_TAC] THEN
  MATCH_MP_TAC BRUHAT_TITS_DISTANCE_STANDARD_ACTION_EVEN THEN
  MAP_EVERY EXISTS_TAC [`p:B`; `u:B`] THEN ASM_REWRITE_TAC[]);;

let LATTICE_VERTEX_ORBITAL_PARITY = prove
 (`!(R:B ring) (K:A ring) h p g k u.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        g IN group_carrier(general_linear_group K) /\ ring_unit R u /\
        ring_matrix_det K g =
        ring_mul K (h u) (group_zpow (unit_group K) (h p) k)
        ==> (!x. x IN fixed_vertex_set (R,K) h g ==> (&2:int) divides k) /\
            (!n x. x IN orbital_ball (R,K) h (h p) (n + 1) g DIFF
                        orbital_ball (R,K) h (h p) n g
                   ==> (&2:int) divides ((&n + &1) - k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:(A^2->bool)->bool` THEN
    REWRITE_TAC[IN_FIXED_VERTEX_SET] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `g:A^2^2`;
                   `u:B`; `k:int`; `x:(A^2->bool)->bool`]
      BRUHAT_TITS_DISTANCE_ACTION_EVEN) THEN
    ASM_REWRITE_TAC[GRAPH_DISTANCE_REFL; EVEN];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `x:(A^2->bool)->bool`] THEN
  REWRITE_TAC[IN_DIFF; IN_ORBITAL_BALL] THEN
  REWRITE_TAC[TAUT `(p /\ q) /\ ~(p /\ r) <=> p /\ q /\ ~r`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `g:A^2^2`;
                 `u:B`; `k:int`; `x:(A^2->bool)->bool`]
    BRUHAT_TITS_DISTANCE_ACTION_EVEN) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `graph_distance (bruhat_tits_edges (R,K) (h:B->A)) x
      (lattice_vertex_action K (g:A^2^2) x) = n + 1`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`lattice_vertex_within (R,K) (h:B->A) (h p) (n + 1) x
        (lattice_vertex_action K (g:A^2^2) x)`;
      `~lattice_vertex_within (R,K) (h:B->A) (h p) n x
         (lattice_vertex_action K (g:A^2^2) x)`] THEN
    ASM_SIMP_TAC[LATTICE_VERTEX_WITHIN_EQ_DISTANCE;
                 LATTICE_VERTEX_ACTION_IN_LATTICE_VERTICES] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[EVEN_INT_DIVIDES_2; INT_2_DIVIDES_SUB; GSYM INT_OF_NUM_ADD] THEN
  MESON_TAC[]);;

(* The Galois action moves every vertex an even distance.                    *)
let BRUHAT_TITS_GAL_DISTANCE_EVEN = prove
 (`!(R:B ring) (K:A ring) h f g x.
        DVR R /\ field_of_fractions (R,K) h /\
        lattice_integral_aut ((R,K),h) (f,g) /\
        x IN lattice_vertices (R,K) h
        ==> EVEN(graph_distance (bruhat_tits_edges (R,K) h) x
                   (lattice_vertex_gal_action f x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN
   `standard_lattice_vertex (R,K) (h:B->A) IN lattice_vertices (R,K) h /\
    lattice_vertex_gal_action f x IN lattice_vertices (R,K) h`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES] THEN
    MATCH_MP_TAC LATTICE_VERTEX_GAL_ACTION_IN_LATTICE_VERTICES THEN
    EXISTS_TAC `g:B->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`lattice_vertices (R,K) (h:B->A)`;
                 `bruhat_tits_edges (R,K) (h:B->A)`;
                 `x:(A^2->bool)->bool`;
                 `standard_lattice_vertex (R,K) (h:B->A)`;
                 `lattice_vertex_gal_action (f:A->A) x`]
    GRAPH_TREE_DISTANCE_EVEN) THEN
  ASM_SIMP_TAC[BRUHAT_TITS_TREE] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `graph_distance (bruhat_tits_edges (R,K) (h:B->A))
      (standard_lattice_vertex (R,K) h) (lattice_vertex_gal_action f x) =
    graph_distance (bruhat_tits_edges (R,K) h)
      (standard_lattice_vertex (R,K) h) x`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `f:A->A`; `g:B->B`]
      LATTICE_VERTEX_GAL_ACTION_STANDARD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [SYM th]) THEN
    MATCH_MP_TAC LATTICE_VERTEX_GAL_ACTION_DISTANCE THEN
    EXISTS_TAC `g:B->B` THEN ASM_REWRITE_TAC[];
    MESON_TAC[GRAPH_DISTANCE_SYM]]);;

(* The twisted action of d moves every vertex a distance of the parity of    *)
(* the valuation of det d.                                                   *)
let BRUHAT_TITS_TWISTED_DISTANCE_EVEN = prove
 (`!(R:B ring) (K:A ring) h p f g d u k x.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        lattice_integral_aut ((R,K),h) (f,g) /\
        d IN group_carrier(general_linear_group K) /\ ring_unit R u /\
        ring_matrix_det K d =
        ring_mul K (h u) (group_zpow (unit_group K) (h p) k) /\
        x IN lattice_vertices (R,K) h
        ==> (EVEN(graph_distance (bruhat_tits_edges (R,K) h) x
                    (lattice_vertex_twisted_action K d f x)) <=>
             (&2:int) divides k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN
   `lattice_vertex_gal_action f x IN lattice_vertices (R,K) (h:B->A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LATTICE_VERTEX_GAL_ACTION_IN_LATTICE_VERTICES THEN
    EXISTS_TAC `g:B->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[lattice_vertex_twisted_action] THEN
  MP_TAC(ISPECL [`lattice_vertices (R,K) (h:B->A)`;
                 `bruhat_tits_edges (R,K) (h:B->A)`;
                 `x:(A^2->bool)->bool`;
                 `lattice_vertex_gal_action (f:A->A) x`;
                 `lattice_vertex_action K (d:A^2^2)
                    (lattice_vertex_gal_action (f:A->A) x)`]
    GRAPH_TREE_DISTANCE_EVEN) THEN
  ASM_SIMP_TAC[BRUHAT_TITS_TREE; LATTICE_VERTEX_ACTION_IN_LATTICE_VERTICES] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `f:A->A`; `g:B->B`;
                 `x:(A^2->bool)->bool`] BRUHAT_TITS_GAL_DISTANCE_EVEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC BRUHAT_TITS_DISTANCE_ACTION_EVEN THEN
  MAP_EVERY EXISTS_TAC [`p:B`; `u:B`] THEN ASM_REWRITE_TAC[]);;

let LATTICE_VERTEX_TWISTED_ORBITAL_PARITY = prove
 (`!(R:B ring) (K:A ring) h p f g d k u.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        lattice_integral_aut ((R,K),h) (f,g) /\
        d IN group_carrier(general_linear_group K) /\ ring_unit R u /\
        ring_matrix_det K d =
        ring_mul K (h u) (group_zpow (unit_group K) (h p) k)
        ==> (!x. x IN twisted_fixed_vertex_set (R,K) h d f
                 ==> (&2:int) divides k) /\
            (!n x. x IN twisted_orbital_ball (R,K) h (h p) (n + 1) d f DIFF
                        twisted_orbital_ball (R,K) h (h p) n d f
                   ==> (&2:int) divides ((&n + &1) - k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:(A^2->bool)->bool` THEN
    REWRITE_TAC[IN_TWISTED_FIXED_VERTEX_SET] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `f:A->A`;
                   `g:B->B`; `d:A^2^2`; `u:B`; `k:int`;
                   `x:(A^2->bool)->bool`]
      BRUHAT_TITS_TWISTED_DISTANCE_EVEN) THEN
    ASM_REWRITE_TAC[GRAPH_DISTANCE_REFL; EVEN];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `x:(A^2->bool)->bool`] THEN
  REWRITE_TAC[IN_DIFF; IN_TWISTED_ORBITAL_BALL] THEN
  REWRITE_TAC[TAUT `(p /\ q) /\ ~(p /\ r) <=> p /\ q /\ ~r`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `f:A->A`;
                 `g:B->B`; `d:A^2^2`; `u:B`; `k:int`; `x:(A^2->bool)->bool`]
    BRUHAT_TITS_TWISTED_DISTANCE_EVEN) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `lattice_vertex_twisted_action K (d:A^2^2) f x IN
    lattice_vertices (R,K) (h:B->A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LATTICE_VERTEX_TWISTED_ACTION_IN_LATTICE_VERTICES THEN
    EXISTS_TAC `g:B->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `graph_distance (bruhat_tits_edges (R,K) (h:B->A)) x
      (lattice_vertex_twisted_action K (d:A^2^2) f x) = n + 1`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`lattice_vertex_within (R,K) (h:B->A) (h p) (n + 1) x
        (lattice_vertex_twisted_action K (d:A^2^2) f x)`;
      `~lattice_vertex_within (R,K) (h:B->A) (h p) n x
         (lattice_vertex_twisted_action K (d:A^2^2) f x)`] THEN
    ASM_SIMP_TAC[LATTICE_VERTEX_WITHIN_EQ_DISTANCE] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[EVEN_INT_DIVIDES_2; INT_2_DIVIDES_SUB; GSYM INT_OF_NUM_ADD] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Orbital balls of an element swapping the ends of an edge.                 *)
(* ------------------------------------------------------------------------- *)

(* The orbital facts for any isometry f of the tree swapping the ends of an  *)
(* edge: no fixed vertex, odd displacements, and 2 q^r vertices moved by 2 r *)
(* + 1.                                                                      *)
let BRUHAT_TITS_SWAP_ORBITAL = prove
 (`!(R:B ring) (K:A ring) h p
    (f:((A^2->bool)->bool)->(A^2->bool)->bool) x0 x1.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        (!u. u IN lattice_vertices (R,K) h
             ==> f u IN lattice_vertices (R,K) h) /\
        (!u v. u IN lattice_vertices (R,K) h /\
               v IN lattice_vertices (R,K) h
               ==> graph_distance (bruhat_tits_edges (R,K) h) (f u) (f v) =
                   graph_distance (bruhat_tits_edges (R,K) h) u v) /\
        x0 IN lattice_vertices (R,K) h /\ x1 IN lattice_vertices (R,K) h /\
        lattice_vertex_within (R,K) h (h p) 1 x0 x1 /\ ~(x0 = x1) /\
        f x0 = x1 /\ f x1 = x0
        ==> (!x. x IN lattice_vertices (R,K) h ==> ~(f x = x)) /\
            (!n x. x IN lattice_vertices (R,K) h
                   ==> (lattice_vertex_within (R,K) h (h p) (2 * n + 2) x
                          (f x) <=>
                        lattice_vertex_within (R,K) h (h p) (2 * n + 1) x
                          (f x))) /\
            (!n x. x IN lattice_vertices (R,K) h
                   ==> (lattice_vertex_within (R,K) h (h p) (2 * n + 1) x
                          (f x) <=>
                        lattice_vertex_within (R,K) h (h p) n x0 x \/
                        lattice_vertex_within (R,K) h (h p) n x1 x)) /\
            (FINITE(ring_carrier(quotient_ring R (ideal_generated R {p})))
             ==> !r. {x | x IN lattice_vertices (R,K) h /\
                          lattice_vertex_within (R,K) h (h p) (2 * r + 1) x
                            (f x) /\
                          ~lattice_vertex_within (R,K) h (h p) (2 * r) x
                             (f x)} HAS_SIZE
                     (2 * CARD(ring_carrier
                            (quotient_ring R (ideal_generated R {p}))) EXP r))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    LATTICE_VERTEX_WITHIN_EQ_DISTANCE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "wd") THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] BRUHAT_TITS_TREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [graph_tree]) THEN
  (* the edge *)
  SUBGOAL_THEN
   `{x0:(A^2->bool)->bool,x1} IN bruhat_tits_edges (R,K) (h:B->A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BRUHAT_TITS_DISTANCE_1_EDGE THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `lattice_vertex_within (R,K) (h:B->A) (h p) 1 x0 x1` THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`bruhat_tits_edges (R,K) (h:B->A)`;
                   `x0:(A^2->bool)->bool`; `x1:(A^2->bool)->bool`]
      GRAPH_DISTANCE_EQ_0) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC BRUHAT_TITS_REACHABLE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN lattice_vertices (R,K) h
        ==> graph_distance (bruhat_tits_edges (R,K) (h:B->A)) x (f x) =
            2 * MIN (graph_distance (bruhat_tits_edges (R,K) h) x0 x)
                    (graph_distance (bruhat_tits_edges (R,K) h) x1 x) + 1`
  (LABEL_TAC "disp") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GRAPH_TREE_SWAP_DISPLACEMENT THEN
    EXISTS_TAC `lattice_vertices (R,K) (h:B->A)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:(A^2->bool)->bool` THEN DISCH_TAC THEN DISCH_TAC THEN
    USE_THEN "disp" (fun th -> MP_TAC(MP (SPEC `x:(A^2->bool)->bool` th)
      (ASSUME `(x:(A^2->bool)->bool) IN lattice_vertices (R,K) (h:B->A)`))) THEN
    ASM_REWRITE_TAC[GRAPH_DISTANCE_REFL] THEN ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`n:num`; `x:(A^2->bool)->bool`] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN
    USE_THEN "disp" (fun th -> MP_TAC(MP (SPEC `x:(A^2->bool)->bool` th)
      (ASSUME `(x:(A^2->bool)->bool) IN lattice_vertices (R,K) (h:B->A)`))) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ARITH_RULE `!c n:num. c <= n \/ n + 1 <= c`) THEN
    DISCH_THEN(MP_TAC o SPECL
     [`MIN (graph_distance (bruhat_tits_edges (R,K) (h:B->A)) x0 x)
           (graph_distance (bruhat_tits_edges (R,K) h) x1 x)`; `n:num`]) THEN
    ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`n:num`; `x:(A^2->bool)->bool`] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN
    USE_THEN "disp" (fun th -> MP_TAC(MP (SPEC `x:(A^2->bool)->bool` th)
      (ASSUME `(x:(A^2->bool)->bool) IN lattice_vertices (R,K) (h:B->A)`))) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    DISCH_TAC THEN X_GEN_TAC `r:num` THEN
    SUBGOAL_THEN
     `{x | x IN lattice_vertices (R,K) h /\
           lattice_vertex_within (R,K) (h:B->A) (h p) (2 * r + 1) x (f x) /\
           ~lattice_vertex_within (R,K) h (h p) (2 * r) x (f x)} =
      {x | x IN lattice_vertices (R,K) h /\
           graph_distance (bruhat_tits_edges (R,K) h) x (f x) = 2 * r + 1}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      X_GEN_TAC `x:(A^2->bool)->bool` THEN
      ASM_CASES_TAC
       `(x:(A^2->bool)->bool) IN lattice_vertices (R,K) (h:B->A)` THEN
      ASM_SIMP_TAC[] THEN ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC GRAPH_TREE_SWAP_SPHERE_HAS_SIZE THEN
    MAP_EVERY EXISTS_TAC [`x0:(A^2->bool)->bool`; `x1:(A^2->bool)->bool`] THEN
    ASM_SIMP_TAC[BRUHAT_TITS_NEIGHBOURS_HAS_SIZE]]);;

let LATTICE_VERTEX_TWISTED_ORBITAL_SWAP = prove
 (`!(R:B ring) (K:A ring) h p f g d x0 x1 m.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        lattice_integral_aut ((R,K),h) (f,g) /\
        d IN group_carrier(general_linear_group K) /\
        x0 IN lattice_vertices (R,K) h /\ x1 IN lattice_vertices (R,K) h /\
        lattice_vertex_within (R,K) h (h p) 1 x0 x1 /\ ~(x0 = x1) /\
        lattice_vertex_twisted_action K d f x0 = x1 /\
        lattice_vertex_twisted_action K d f x1 = x0
        ==> twisted_fixed_vertex_set (R,K) h d f = {} /\
            twisted_orbital_ball (R,K) h (h p) (2 * m + 2) d f =
            twisted_orbital_ball (R,K) h (h p) (2 * m + 1) d f /\
            twisted_orbital_ball (R,K) h (h p) (2 * m + 1) d f =
            {x | x IN lattice_vertices (R,K) h /\
                 (lattice_vertex_within (R,K) h (h p) m x0 x \/
                  lattice_vertex_within (R,K) h (h p) m x1 x)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
                 `lattice_vertex_twisted_action K (d:A^2^2) f`;
                 `x0:(A^2->bool)->bool`; `x1:(A^2->bool)->bool`]
    BRUHAT_TITS_SWAP_ORBITAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC LATTICE_VERTEX_TWISTED_ACTION_IN_LATTICE_VERTICES;
      MATCH_MP_TAC LATTICE_VERTEX_TWISTED_ACTION_DISTANCE] THEN
    EXISTS_TAC `g:B->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nofix") (CONJUNCTS_THEN2
    (LABEL_TAC "odd") (CONJUNCTS_THEN2 (LABEL_TAC "eq") (K ALL_TAC)))) THEN
  REPEAT CONJ_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_TWISTED_FIXED_VERTEX_SET; NOT_IN_EMPTY] THEN
    X_GEN_TAC `x:(A^2->bool)->bool` THEN
    USE_THEN "nofix" (MP_TAC o SPEC `x:(A^2->bool)->bool`) THEN
    CONV_TAC TAUT;
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_TWISTED_ORBITAL_BALL] THEN
    X_GEN_TAC `x:(A^2->bool)->bool` THEN
    USE_THEN "odd" (MP_TAC o SPECL [`m:num`; `x:(A^2->bool)->bool`]) THEN
    CONV_TAC TAUT;
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_TWISTED_ORBITAL_BALL; IN_ELIM_THM] THEN
    X_GEN_TAC `x:(A^2->bool)->bool` THEN
    USE_THEN "eq" (MP_TAC o SPECL [`m:num`; `x:(A^2->bool)->bool`]) THEN
    CONV_TAC TAUT]);;

let LATTICE_VERTEX_TWISTED_ORBITAL_SWAP_CARD = prove
 (`!(R:B ring) (K:A ring) h p f g d x0 x1.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
        lattice_integral_aut ((R,K),h) (f,g) /\
        d IN group_carrier(general_linear_group K) /\
        x0 IN lattice_vertices (R,K) h /\ x1 IN lattice_vertices (R,K) h /\
        lattice_vertex_within (R,K) h (h p) 1 x0 x1 /\ ~(x0 = x1) /\
        lattice_vertex_twisted_action K d f x0 = x1 /\
        lattice_vertex_twisted_action K d f x1 = x0
        ==> twisted_fixed_vertex_set (R,K) h d f = {} /\
            (!r. twisted_orbital_ball (R,K) h (h p) (2 * r + 2) d f DIFF
                 twisted_orbital_ball (R,K) h (h p) (2 * r + 1) d f = {}) /\
            (!r. FINITE(twisted_orbital_ball (R,K) h (h p) (2 * r + 1) d f DIFF
                        twisted_orbital_ball (R,K) h (h p) (2 * r) d f) /\
                 CARD(twisted_orbital_ball (R,K) h (h p) (2 * r + 1) d f DIFF
                      twisted_orbital_ball (R,K) h (h p) (2 * r) d f) =
                 2 * CARD(ring_carrier
                       (quotient_ring R (ideal_generated R {p}))) EXP r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
                 `lattice_vertex_twisted_action K (d:A^2^2) f`;
                 `x0:(A^2->bool)->bool`; `x1:(A^2->bool)->bool`]
    BRUHAT_TITS_SWAP_ORBITAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC LATTICE_VERTEX_TWISTED_ACTION_IN_LATTICE_VERTICES;
      MATCH_MP_TAC LATTICE_VERTEX_TWISTED_ACTION_DISTANCE] THEN
    EXISTS_TAC `g:B->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nofix") (CONJUNCTS_THEN2
    (LABEL_TAC "odd") (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "card")))) THEN
  REPEAT CONJ_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_TWISTED_FIXED_VERTEX_SET; NOT_IN_EMPTY] THEN
    X_GEN_TAC `x:(A^2->bool)->bool` THEN
    USE_THEN "nofix" (MP_TAC o SPEC `x:(A^2->bool)->bool`) THEN
    CONV_TAC TAUT;
    X_GEN_TAC `r:num` THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_DIFF; IN_TWISTED_ORBITAL_BALL; NOT_IN_EMPTY] THEN
    X_GEN_TAC `x:(A^2->bool)->bool` THEN
    USE_THEN "odd" (MP_TAC o SPECL [`r:num`; `x:(A^2->bool)->bool`]) THEN
    CONV_TAC TAUT;
    GEN_TAC THEN REWRITE_TAC[GSYM HAS_SIZE] THEN
    SUBGOAL_THEN
     `twisted_orbital_ball (R,K) h (h p) (2 * r + 1) (d:A^2^2) f DIFF
      twisted_orbital_ball (R,K) h (h p) (2 * r) d f =
      {x | x IN lattice_vertices (R,K) (h:B->A) /\
           lattice_vertex_within (R,K) h (h p) (2 * r + 1) x
             (lattice_vertex_twisted_action K d f x) /\
           ~lattice_vertex_within (R,K) h (h p) (2 * r) x
              (lattice_vertex_twisted_action K d f x)}`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[IN_DIFF; IN_TWISTED_ORBITAL_BALL;
                  IN_ELIM_THM] THEN
      GEN_TAC THEN CONV_TAC TAUT;
      USE_THEN "card" (fun th -> REWRITE_TAC[th])]]);;
