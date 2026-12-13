(* ========================================================================= *)
(* Fixed vertices of tree isometries and the orbital balls around them, for  *)
(* the action of GL2(K) on the Bruhat-Tits tree and for the action twisted   *)
(* by an integral automorphism. The theorems                                 *)
(* LATTICE_VERTEX_TWISTED_ORBITAL_FIXED,                                     *)
(* LATTICE_VERTEX_TWISTED_FIXED_SPHERE_CARD,                                 *)
(* LATTICE_VERTEX_TWISTED_ORBITAL_FIXED_CARD and                             *)
(* LATTICE_VERTEX_ORBITAL_FIXED_CARD.                                        *)
(*                                                                           *)
(* Representation: as in FLT/bruhat_tits_actions.ml. The size of a           *)
(* finite set is CARD; the orbital counts are unit_orbital_count and         *)
(* twisted_unit_orbital_count of FLT/lattice_orbital.ml; a set of            *)
(* vertices with a property P is {x | x IN lattice_vertices (R,K) h /\ P x}. *)
(*                                                                           *)
(* Method (no new constants). An isometry f of a tree with a fixed vertex    *)
(* moves x by twice its distance to a nearest fixed vertex c: the first step *)
(* from c towards x is not fixed, so f maps it to another neighbour of c,    *)
(* further from x (GRAPH_TREE_ISOMETRY_FIXED_DISPLACEMENT). The fixed set is *)
(* convex: f fixes the unique path between two fixed vertices                *)
(* (GRAPH_TREE_ISOMETRY_FIXED_PATH). A finite nonempty convex set S in a     *)
(* tree whose vertices have k + 1 neighbours has 2 (|S| - 1) ordered pairs   *)
(* of adjacent points (each point but a root is adjacent to its step towards *)
(* the root), hence |S| (k - 1) + 2 boundary edges {c,y} (c in S, y not in   *)
(* S); S lies on the near side of each, so the vertices at distance r + 1    *)
(* from S are the disjoint branches of k^r vertices beyond them              *)
(* (GRAPH_TREE_CONVEX_SPHERE_HAS_SIZE).                                      *)
(*                                                                           *)
(* Uses: FLT/bruhat_tits_actions.ml.                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 16 theorems of this file are kept.  *)

needs "FLT/bruhat_tits_actions.ml";;

(* ------------------------------------------------------------------------- *)
(* Trees: geodesics, and isometries with a fixed vertex.                     *)
(* ------------------------------------------------------------------------- *)

(* On a geodesic p from u (length d >= 1), the second vertex is at distance *)
(* d - 1 from the end.                                                      *)
let GRAPH_DISTANCE_PATH_SECOND = prove
 (`!E (p:num->A) d.
        simple_graph_path E p d /\ graph_distance E (p 0) (p d) = d /\
        1 <= d
        ==> graph_distance E (p 1) (p d) + 1 = d`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`E:(A->bool)->bool`; `\i. (p:num->A)(1 + i)`; `d - 1`]
    GRAPH_DISTANCE_LE) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC GRAPH_WALK_SHIFT THEN
    SUBGOAL_THEN `1 + (d - 1) = d` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ASM_MESON_TAC[SIMPLE_GRAPH_PATH_IMP_WALK]];
    ALL_TAC] THEN
  REWRITE_TAC[ADD_CLAUSES] THEN
  SUBGOAL_THEN `1 + (d - 1) = d` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `graph_reachable E ((p:num->A) 0) (p 1) /\
                graph_reachable E (p 1) (p d)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC GRAPH_WALK_REACHABLE THEN
      MATCH_MP_TAC GRAPH_WALK_MONO THEN EXISTS_TAC `d:num` THEN
      ASM_SIMP_TAC[SIMPLE_GRAPH_PATH_IMP_WALK];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`E:(A->bool)->bool`; `\i. (p:num->A)(1 + i)`; `d - 1`]
      GRAPH_WALK_REACHABLE) THEN
    REWRITE_TAC[ADD_CLAUSES] THEN
    SUBGOAL_THEN `1 + (d - 1) = d` SUBST1_TAC THENL
     [ASM_ARITH_TAC; DISCH_THEN MATCH_MP_TAC] THEN
    MATCH_MP_TAC GRAPH_WALK_SHIFT THEN
    SUBGOAL_THEN `1 + (d - 1) = d` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ASM_MESON_TAC[SIMPLE_GRAPH_PATH_IMP_WALK]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`E:(A->bool)->bool`; `(p:num->A) 0`; `(p:num->A) 1`;
                 `(p:num->A) d`] GRAPH_DISTANCE_TRIANGLE) THEN
  MP_TAC(ISPECL [`E:(A->bool)->bool`; `p:num->A`; `1`] GRAPH_DISTANCE_LE) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC GRAPH_WALK_MONO THEN EXISTS_TAC `d:num` THEN
    ASM_SIMP_TAC[SIMPLE_GRAPH_PATH_IMP_WALK];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* An isometry of a tree moves x by twice its distance to a nearest fixed   *)
(* vertex c.                                                                *)
let GRAPH_TREE_ISOMETRY_FIXED_DISPLACEMENT = prove
 (`!V E (f:A->A) x c.
        graph_tree V E /\ (!u. u IN V ==> f u IN V) /\
        (!u v. u IN V /\ v IN V
               ==> graph_distance E (f u) (f v) = graph_distance E u v) /\
        c IN V /\ f c = c /\ x IN V /\
        (!c'. c' IN V /\ f c' = c'
              ==> graph_distance E x c <= graph_distance E x c')
        ==> graph_distance E x (f x) = 2 * graph_distance E x c`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "iso") (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "near"))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [graph_tree]) THEN
  SUBGOAL_THEN `!u v:A. u IN V /\ v IN V ==> graph_reachable E u v`
  ASSUME_TAC THENL [ASM_MESON_TAC[connected_graph]; ALL_TAC] THEN
  ABBREV_TAC `d = graph_distance E (x:A) c` THEN
  ASM_CASES_TAC `d = 0` THENL
   [MP_TAC(ISPECL [`E:(A->bool)->bool`; `x:A`; `c:A`] GRAPH_DISTANCE_EQ_0) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    ASM_REWRITE_TAC[GRAPH_DISTANCE_REFL; MULT_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `graph_distance E (c:A) x = d` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GRAPH_DISTANCE_SYM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* a geodesic p from c to x and its first step y *)
  MP_TAC(ISPECL [`E:(A->bool)->bool`; `c:A`; `x:A`] GRAPH_DISTANCE_PATH) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`E:(A->bool)->bool`; `p:num->A`; `d:num`]
    GRAPH_DISTANCE_PATH_SECOND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `{c:A,p 1} IN E` ASSUME_TAC THENL
   [UNDISCH_TAC `simple_graph_path E (p:num->A) d` THEN
    REWRITE_TAC[simple_graph_path; graph_walk] THEN
    DISCH_THEN(MP_TAC o SPEC `0` o CONJUNCT1) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[ADD_CLAUSES]];
    ALL_TAC] THEN
  ABBREV_TAC `y = (p:num->A) 1` THEN
  SUBGOAL_THEN `(y:A) IN V` ASSUME_TAC THENL
   [ASM_MESON_TAC[SIMPLE_GRAPH_EDGE]; ALL_TAC] THEN
  SUBGOAL_THEN `graph_distance E (x:A) y + 1 = d` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GRAPH_DISTANCE_SYM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* y is not fixed, as c is a nearest fixed vertex *)
  SUBGOAL_THEN `~((f:A->A) y = y)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    USE_THEN "near" (fun th -> MP_TAC(MP (SPEC `y:A` th)
      (CONJ (ASSUME `(y:A) IN V`) (ASSUME `(f:A->A) y = y`)))) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  (* f y is a neighbour of c, further from x than c *)
  SUBGOAL_THEN `(f:A->A) y IN V /\ graph_distance E c (f y) = 1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN
    USE_THEN "iso" (fun th -> MP_TAC(MP (SPECL [`c:A`; `y:A`] th)
      (CONJ (ASSUME `(c:A) IN V`) (ASSUME `(y:A) IN V`)))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC SIMPLE_GRAPH_EDGE_DISTANCE THEN
    EXISTS_TAC `V:A->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `{c:A,(f:A->A) y} IN E` ASSUME_TAC THENL
   [MATCH_MP_TAC GRAPH_DISTANCE_EQ_1 THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `graph_distance E (x:A) ((f:A->A) y) = d + 1` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `x:A`; `c:A`;
                   `(f:A->A) y`] GRAPH_TREE_DISTANCE_EDGE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `F ==> p`) THEN
    UNDISCH_TAC `~((f:A->A) y = y)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC GRAPH_TREE_CLOSER_NEIGHBOUR_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`V:A->bool`; `E:(A->bool)->bool`; `x:A`; `c:A`] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  (* a geodesic q from c to f x starts with f y *)
  SUBGOAL_THEN `graph_distance E c ((f:A->A) x) = d` ASSUME_TAC THENL
   [USE_THEN "iso" (fun th -> MP_TAC(MP (SPECL [`c:A`; `x:A`] th)
      (CONJ (ASSUME `(c:A) IN V`) (ASSUME `(x:A) IN V`)))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->A) x IN V` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`E:(A->bool)->bool`; `c:A`; `(f:A->A) x`]
    GRAPH_DISTANCE_PATH) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`E:(A->bool)->bool`; `q:num->A`; `d:num`]
    GRAPH_DISTANCE_PATH_SECOND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `{c:A,q 1} IN E` ASSUME_TAC THENL
   [UNDISCH_TAC `simple_graph_path E (q:num->A) d` THEN
    REWRITE_TAC[simple_graph_path; graph_walk] THEN
    DISCH_THEN(MP_TAC o SPEC `0` o CONJUNCT1) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[ADD_CLAUSES]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `graph_distance E ((f:A->A) x) (q 1) + 1 = d /\
    graph_distance E ((f:A->A) x) c = d /\
    graph_distance E ((f:A->A) x) (f y) + 1 = d`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ONCE_REWRITE_TAC[GRAPH_DISTANCE_SYM] THEN ASM_REWRITE_TAC[];
      ONCE_REWRITE_TAC[GRAPH_DISTANCE_SYM] THEN ASM_REWRITE_TAC[];
      USE_THEN "iso" (fun th -> MP_TAC(MP (SPECL [`x:A`; `y:A`] th)
        (CONJ (ASSUME `(x:A) IN V`) (ASSUME `(y:A) IN V`)))) THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(q:num->A) 1 = (f:A->A) y` ASSUME_TAC THENL
   [MATCH_MP_TAC GRAPH_TREE_CLOSER_NEIGHBOUR_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`V:A->bool`; `E:(A->bool)->bool`; `(f:A->A) x`;
                          `c:A`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `q:num->A`; `d:num`;
                 `x:A`] GRAPH_TREE_PATH_AWAY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `d:num`) THEN ASM_REWRITE_TAC[LE_REFL] THEN
  ARITH_TAC);;

(* For an isometry of a tree with a fixed vertex, displacements are even,   *)
(* and x moves by at most 2 m iff x is within m of a fixed vertex.          *)
let GRAPH_TREE_ISOMETRY_FIXED_BALL = prove
 (`!V E (f:A->A) m x.
        graph_tree V E /\ (!u. u IN V ==> f u IN V) /\
        (!u v. u IN V /\ v IN V
               ==> graph_distance E (f u) (f v) = graph_distance E u v) /\
        (?c. c IN V /\ f c = c) /\ x IN V
        ==> (graph_distance E x (f x) <= 2 * m + 1 <=>
             graph_distance E x (f x) <= 2 * m) /\
            (graph_distance E x (f x) <= 2 * m <=>
             ?c. c IN V /\ f c = c /\ graph_distance E x c <= m)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) ASSUME_TAC)))) THEN
  MP_TAC(ISPEC `\n. ?c':A. c' IN V /\ f c' = c' /\
                           graph_distance E x c' = n` num_WOP) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`graph_distance E (x:A) c`; `c:A`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `c0:A` STRIP_ASSUME_TAC) (LABEL_TAC "min"))) THEN
  MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `f:A->A`; `x:A`; `c0:A`]
    GRAPH_TREE_ISOMETRY_FIXED_DISPLACEMENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `c':A` THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    USE_THEN "min" (MP_TAC o SPEC `graph_distance E (x:A) c'`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]] THEN
    EXISTS_TAC `c':A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
   [MP_TAC(ARITH_RULE `!a m:num. a <= m \/ m + 1 <= a`) THEN
    DISCH_THEN(MP_TAC o SPECL [`n:num`; `m:num`]) THEN ARITH_TAC;
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `c0:A` THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `c':A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `n <= graph_distance E (x:A) c'` MP_TAC THENL
     [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
      USE_THEN "min" (MP_TAC o SPEC `graph_distance E (x:A) c'`) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]] THEN
      EXISTS_TAC `c':A` THEN ASM_REWRITE_TAC[];
      ASM_ARITH_TAC]]);;

(* The vertices of a walk starting in V are in V.                           *)
let GRAPH_WALK_IN_VERTICES = prove
 (`!V E (p:num->A) n.
        simple_graph V E /\ graph_walk E p n /\ p 0 IN V
        ==> !i. i <= n ==> p i IN V`,
  REWRITE_TAC[graph_walk] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `i = 0` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i - 1`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[SUB_ADD; ARITH_RULE `~(i = 0) ==> 1 <= i`] THEN
  ASM_MESON_TAC[SIMPLE_GRAPH_EDGE]);;

(* An isometry of a tree fixing the ends of a path fixes the whole path.    *)
let GRAPH_TREE_ISOMETRY_FIXED_PATH = prove
 (`!V E (f:A->A) p n.
        graph_tree V E /\ (!u. u IN V ==> f u IN V) /\
        (!u v. u IN V /\ v IN V
               ==> graph_distance E (f u) (f v) = graph_distance E u v) /\
        simple_graph_path E p n /\ p 0 IN V /\
        f(p 0) = p 0 /\ f(p n) = p n
        ==> !i. i <= n ==> f(p i) = p i`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "iso") (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      ASSUME_TAC)))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [graph_tree]) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [simple_graph_path]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inj")) THEN
  SUBGOAL_THEN `!i. i <= n ==> (p:num->A) i IN V` (LABEL_TAC "inV") THENL
   [MATCH_MP_TAC GRAPH_WALK_IN_VERTICES THEN
    EXISTS_TAC `E:(A->bool)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `(f:A->A) o (p:num->A)`;
                 `p:num->A`; `n:num`; `n:num`] GRAPH_TREE_PATH_UNIQUE) THEN
  ASM_REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
   [REWRITE_TAC[simple_graph_path; graph_walk; o_THM] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `{(p:num->A) i,p(i + 1)} IN E /\ p i IN V /\
                    p(i + 1) IN V`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL [ASM_MESON_TAC[graph_walk]; ALL_TAC] THEN
        CONJ_TAC THEN USE_THEN "inV" MATCH_MP_TAC THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC GRAPH_DISTANCE_EQ_1 THEN
      CONJ_TAC THENL [ASM_SMT_TAC[connected_graph]; ALL_TAC] THEN
      USE_THEN "iso" (fun th -> REWRITE_TAC[MP (SPECL
        [`(p:num->A) i`; `(p:num->A)(i + 1)`] th) (CONJ
          (ASSUME `(p:num->A) i IN V`) (ASSUME `(p:num->A)(i + 1) IN V`))]) THEN
      MATCH_MP_TAC SIMPLE_GRAPH_EDGE_DISTANCE THEN
      EXISTS_TAC `V:A->bool` THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
      USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(p:num->A) i IN V /\ p j IN V` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN USE_THEN "inV" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`E:(A->bool)->bool`; `(p:num->A) i`; `(p:num->A) j`]
        GRAPH_DISTANCE_EQ_0) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[connected_graph]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "iso" (fun th -> REWRITE_TAC[GSYM(MP (SPECL
        [`(p:num->A) i`; `(p:num->A) j`] th) (CONJ
          (ASSUME `(p:num->A) i IN V`) (ASSUME `(p:num->A) j IN V`)))]) THEN
      ASM_REWRITE_TAC[GRAPH_DISTANCE_REFL]];
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Trees: convex sets, their boundary edges and the spheres around them.     *)
(* ------------------------------------------------------------------------- *)

(* The fixed set of an isometry of a tree contains the paths between its    *)
(* points.                                                                  *)
let GRAPH_TREE_ISOMETRY_FIXED_CONVEX = prove
 (`!V E (f:A->A).
        graph_tree V E /\ (!u. u IN V ==> f u IN V) /\
        (!u v. u IN V /\ v IN V
               ==> graph_distance E (f u) (f v) = graph_distance E u v)
        ==> !p n. simple_graph_path E p n /\
                  p 0 IN {x | x IN V /\ f x = x} /\
                  p n IN {x | x IN V /\ f x = x}
                  ==> !i. i <= n ==> p i IN {x | x IN V /\ f x = x}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`p:num->A`; `n:num`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [graph_tree]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [simple_graph_path]) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `p:num->A`; `n:num`]
      GRAPH_WALK_IN_VERTICES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `f:A->A`; `p:num->A`;
                   `n:num`] GRAPH_TREE_ISOMETRY_FIXED_PATH) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* In a convex set S, the first step from u towards v stays in S.           *)
let GRAPH_TREE_CONVEX_STEP = prove
 (`!V E (S:A->bool) u v.
        graph_tree V E /\ S SUBSET V /\
        (!q n. simple_graph_path E q n /\ q 0 IN S /\ q n IN S
               ==> !i. i <= n ==> q i IN S) /\
        u IN S /\ v IN S /\ ~(u = v)
        ==> ?y. y IN S /\ {u,y} IN E /\
                graph_distance E v y + 1 = graph_distance E v u`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "cvx") STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [graph_tree]) THEN
  SUBGOAL_THEN `(u:A) IN V /\ v IN V` STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(S:A->bool) SUBSET V`; `(u:A) IN S`; `(v:A) IN S`] THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `graph_reachable E (u:A) v` ASSUME_TAC THENL
   [UNDISCH_TAC `connected_graph V (E:(A->bool)->bool)` THEN
    REWRITE_TAC[connected_graph] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`E:(A->bool)->bool`; `u:A`; `v:A`] GRAPH_DISTANCE_PATH) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `d = graph_distance E (u:A) v` THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`E:(A->bool)->bool`; `u:A`; `v:A`] GRAPH_DISTANCE_EQ_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(q:num->A) 1 IN S` ASSUME_TAC THENL
   [USE_THEN "cvx" (MP_TAC o SPECL [`q:num->A`; `d:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN MATCH_MP_TAC] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `{u:A,q 1} IN E` ASSUME_TAC THENL
   [UNDISCH_TAC `simple_graph_path E (q:num->A) d` THEN
    REWRITE_TAC[simple_graph_path; graph_walk] THEN
    DISCH_THEN(MP_TAC o SPEC `0` o CONJUNCT1) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[ADD_CLAUSES]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`E:(A->bool)->bool`; `q:num->A`; `d:num`]
    GRAPH_DISTANCE_PATH_SECOND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  EXISTS_TAC `(q:num->A) 1` THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[GRAPH_DISTANCE_SYM] THEN ASM_REWRITE_TAC[]);;

(* A convex set lies on the near side of each edge {c,y} leaving it.        *)
let GRAPH_TREE_CONVEX_BOUNDARY = prove
 (`!V E (S:A->bool) c y c'.
        graph_tree V E /\ S SUBSET V /\
        (!q n. simple_graph_path E q n /\ q 0 IN S /\ q n IN S
               ==> !i. i <= n ==> q i IN S) /\
        c IN S /\ {c,y} IN E /\ ~(y IN S) /\ c' IN S
        ==> graph_distance E c' y = graph_distance E c' c + 1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "cvx") STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `(c':A) IN V` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`(S:A->bool) SUBSET V`; `(c':A) IN S`] THEN
    SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `c':A`; `c:A`; `y:A`]
    GRAPH_TREE_DISTANCE_EDGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC ASSUME_TAC) THEN
  ASM_CASES_TAC `c:A = c'` THENL
   [UNDISCH_TAC `graph_distance E (c':A) c = graph_distance E c' y + 1` THEN
    ASM_REWRITE_TAC[GRAPH_DISTANCE_REFL] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `S:A->bool`; `c:A`;
                 `c':A`] GRAPH_TREE_CONVEX_STEP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(y:A) = z` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC GRAPH_TREE_CLOSER_NEIGHBOUR_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`V:A->bool`; `E:(A->bool)->bool`; `c':A`; `c:A`] THEN
    ASM_REWRITE_TAC[];
    UNDISCH_TAC `~((z:A) IN S)` THEN ASM_REWRITE_TAC[]]);;

(* Distances from S to the vertices beyond a boundary edge {c,y}.           *)
let GRAPH_TREE_CONVEX_BEYOND = prove
 (`!V E (S:A->bool) c y c' x.
        graph_tree V E /\ S SUBSET V /\
        (!q n. simple_graph_path E q n /\ q 0 IN S /\ q n IN S
               ==> !i. i <= n ==> q i IN S) /\
        c IN S /\ {c,y} IN E /\ ~(y IN S) /\ c' IN S /\ x IN V /\
        graph_distance E c x = graph_distance E y x + 1
        ==> graph_distance E c' x =
            graph_distance E c' c + 1 + graph_distance E y x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC GRAPH_TREE_CROSS_DISTANCE THEN EXISTS_TAC `V:A->bool` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`(S:A->bool) SUBSET V`; `(c':A) IN S`] THEN
    SET_TAC[];
    MATCH_MP_TAC GRAPH_TREE_CONVEX_BOUNDARY THEN
    MAP_EVERY EXISTS_TAC [`V:A->bool`; `S:A->bool`] THEN ASM_REWRITE_TAC[]]);;

(* In a finite nonempty convex set S, there are 2 (|S| - 1) ordered pairs   *)
(* of adjacent points: each point but a root c0 is adjacent to its step     *)
(* towards c0.                                                              *)
let GRAPH_TREE_CONVEX_INNER_HAS_SIZE = prove
 (`!V E (S:A->bool).
        graph_tree V E /\ S SUBSET V /\
        (!q n. simple_graph_path E q n /\ q 0 IN S /\ q n IN S
               ==> !i. i <= n ==> q i IN S) /\
        FINITE S /\ ~(S = {})
        ==> {(c,y) | c IN S /\ y IN graph_neighbors E c /\ y IN S} HAS_SIZE
            (2 * (CARD S - 1))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "cvx") STRIP_ASSUME_TAC))) THEN
  UNDISCH_TAC `~(S:A->bool = {})` THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_TAC `c0:A`) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [graph_tree]) THEN
  SUBGOAL_THEN `(c0:A) IN V` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`(S:A->bool) SUBSET V`; `(c0:A) IN S`] THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:A. c IN S /\ ~(c = c0)
          ==> ?y. y IN S /\ {c,y} IN E /\
                  graph_distance E c0 y + 1 = graph_distance E c0 c`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GRAPH_TREE_CONVEX_STEP THEN
    EXISTS_TAC `V:A->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `par:A->A` (LABEL_TAC "par")) THEN
  SUBGOAL_THEN
   `{(c,y) | c IN S /\ y IN graph_neighbors E c /\ y IN S} =
    IMAGE (\c:A. c,par c) (S DELETE c0) UNION
    IMAGE (\c:A. par c,c) (S DELETE c0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_UNION;
                IN_IMAGE; IN_DELETE; PAIR_EQ; IN_GRAPH_NEIGHBORS] THEN
    MAP_EVERY X_GEN_TAC [`c:A`; `y:A`] THEN EQ_TAC THENL
     [STRIP_TAC THEN
      SUBGOAL_THEN `{y:A,c} IN E` ASSUME_TAC THENL
       [ONCE_REWRITE_TAC[SET_RULE `{a:A,b} = {b,a}`] THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `c0:A`; `c:A`; `y:A`]
        GRAPH_TREE_DISTANCE_EDGE) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
       [SUBGOAL_THEN `~(y:A = c0)` ASSUME_TAC THENL
         [DISCH_TAC THEN
          UNDISCH_TAC
           `graph_distance E (c0:A) y = graph_distance E c0 c + 1` THEN
          ASM_REWRITE_TAC[GRAPH_DISTANCE_REFL] THEN ARITH_TAC;
          ALL_TAC] THEN
        USE_THEN "par" (MP_TAC o SPEC `y:A`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        DISJ2_TAC THEN EXISTS_TAC `y:A` THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC GRAPH_TREE_CLOSER_NEIGHBOUR_UNIQUE THEN
        MAP_EVERY EXISTS_TAC
         [`V:A->bool`; `E:(A->bool)->bool`; `c0:A`; `y:A`] THEN
        ASM_REWRITE_TAC[];
        SUBGOAL_THEN `~(c:A = c0)` ASSUME_TAC THENL
         [DISCH_TAC THEN
          UNDISCH_TAC
           `graph_distance E (c0:A) c = graph_distance E c0 y + 1` THEN
          ASM_REWRITE_TAC[GRAPH_DISTANCE_REFL] THEN ARITH_TAC;
          ALL_TAC] THEN
        USE_THEN "par" (MP_TAC o SPEC `c:A`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        DISJ1_TAC THEN EXISTS_TAC `c:A` THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC GRAPH_TREE_CLOSER_NEIGHBOUR_UNIQUE THEN
        MAP_EVERY EXISTS_TAC
         [`V:A->bool`; `E:(A->bool)->bool`; `c0:A`; `c:A`] THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC)) THEN
      (USE_THEN "par" (MP_TAC o SPEC `x:A`) THEN
       ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN
       ONCE_REWRITE_TAC[SET_RULE `{a:A,b} = {b,a}`] THEN ASM_REWRITE_TAC[])];
    ALL_TAC] THEN
  SUBGOAL_THEN `(S:A->bool) DELETE c0 HAS_SIZE (CARD S - 1)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[HAS_SIZE; FINITE_DELETE; CARD_DELETE]; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `2 * n = n + n`] THEN
  MATCH_MP_TAC HAS_SIZE_UNION THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN ASM_REWRITE_TAC[PAIR_EQ] THEN
    MESON_TAC[];
    MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN ASM_REWRITE_TAC[PAIR_EQ] THEN
    MESON_TAC[];
    REWRITE_TAC[SET_RULE
     `DISJOINT (IMAGE (f:A->B) s) (IMAGE (g:A->B) s) <=>
      !x y. x IN s /\ y IN s ==> ~(f x = g y)`] THEN
    REWRITE_TAC[IN_DELETE; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
    USE_THEN "par" (MP_TAC o SPEC `a:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "par" (MP_TAC o SPEC `b:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN STRIP_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`graph_distance E (c0:A) (par a) + 1 = graph_distance E c0 a`;
      `graph_distance E (c0:A) (par b) + 1 = graph_distance E c0 b`] THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

(* A finite nonempty convex set S in a tree whose vertices have k + 1       *)
(* neighbours has |S| (k - 1) + 2 boundary edges (c in S, y not in S).      *)
let GRAPH_TREE_CONVEX_BOUNDARY_HAS_SIZE = prove
 (`!V E (S:A->bool) k.
        graph_tree V E /\
        (!x. x IN V ==> graph_neighbors E x HAS_SIZE (k + 1)) /\ 1 <= k /\
        S SUBSET V /\
        (!q n. simple_graph_path E q n /\ q 0 IN S /\ q n IN S
               ==> !i. i <= n ==> q i IN S) /\
        FINITE S /\ ~(S = {})
        ==> {(c,y) | c IN S /\ y IN graph_neighbors E c /\ ~(y IN S)}
            HAS_SIZE (CARD S * (k - 1) + 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `S:A->bool`]
    GRAPH_TREE_CONVEX_INNER_HAS_SIZE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`S:A->bool`; `CARD(S:A->bool)`;
                 `graph_neighbors (E:(A->bool)->bool)`; `k + 1`]
    HAS_SIZE_PRODUCT_DEPENDENT) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_REWRITE_TAC[HAS_SIZE];
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY UNDISCH_TAC [`(S:A->bool) SUBSET V`; `(x:A) IN S`] THEN
      SET_TAC[]];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `{(c,y) | c IN S /\ y IN graph_neighbors E c /\ ~(y IN S)} =
    {(x,y) | x IN S /\ y IN graph_neighbors E x} DIFF
    {(c,y) | c IN S /\ y IN graph_neighbors E c /\ y IN (S:A->bool)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_DIFF] THEN
    REPEAT GEN_TAC THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(S:A->bool) * (k - 1) + 2 = CARD S * (k + 1) - 2 * (CARD S - 1)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `a:num = b + c ==> b = a - c`) THEN
    SUBGOAL_THEN `~(CARD(S:A->bool) = 0)` MP_TAC THENL
     [ASM_SIMP_TAC[CARD_EQ_0]; ALL_TAC] THEN
    UNDISCH_TAC `1 <= k` THEN SPEC_TAC(`CARD(S:A->bool)`,`n:num`) THEN
    REWRITE_TAC[ARITH_RULE `~(n = 0) <=> 1 <= n`; LE_EXISTS] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ADD_SUB2] THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_SIZE_DIFF THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN MESON_TAC[]);;

(* The vertices at distance r + 1 from a finite nonempty convex set S in a  *)
(* tree whose vertices have k + 1 neighbours: (|S| (k - 1) + 2) k^r, the    *)
(* branches of k^r beyond the boundary edges.                               *)
let GRAPH_TREE_CONVEX_SPHERE_HAS_SIZE = prove
 (`!V E (S:A->bool) k r.
        graph_tree V E /\
        (!x. x IN V ==> graph_neighbors E x HAS_SIZE (k + 1)) /\ 1 <= k /\
        S SUBSET V /\
        (!q n. simple_graph_path E q n /\ q 0 IN S /\ q n IN S
               ==> !i. i <= n ==> q i IN S) /\
        FINITE S /\ ~(S = {})
        ==> {x | x IN V /\ (?c. c IN S /\ graph_distance E c x <= r + 1) /\
                 ~(?c. c IN S /\ graph_distance E c x <= r)} HAS_SIZE
            ((CARD S * (k - 1) + 2) * k EXP r)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "cvx") STRIP_ASSUME_TAC))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [graph_tree]) THEN
  SUBGOAL_THEN `!u v:A. u IN V /\ v IN V ==> graph_reachable E u v`
  ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o GEN_REWRITE_RULE I [connected_graph]);
    ALL_TAC] THEN
  ABBREV_TAC
   `B = {(c,y) | c IN S /\ y IN graph_neighbors E c /\
                 ~(y IN (S:A->bool))}` THEN
  ABBREV_TAC
   `t = \e:A#A. {x | x IN V /\ graph_distance E (SND e) x = r /\
                     graph_distance E (FST e) x = r + 1}` THEN
  SUBGOAL_THEN
   `{x | x IN V /\ (?c. c IN (S:A->bool) /\ graph_distance E c x <= r + 1) /\
         ~(?c. c IN S /\ graph_distance E c x <= r)} =
    UNIONS {(t:A#A->A->bool) e | e IN B}`
  SUBST1_TAC THENL
   [EXPAND_TAC "B" THEN EXPAND_TAC "t" THEN REWRITE_TAC[UNIONS_GSPEC] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:A` THEN
    REWRITE_TAC[EXISTS_PAIR_THM; IN_ELIM_PAIR_THM] THEN
    REWRITE_TAC[IN_ELIM_THM; FST; SND; IN_GRAPH_NEIGHBORS] THEN
    EQ_TAC THENL
     [REWRITE_TAC[NOT_EXISTS_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
        (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) (LABEL_TAC "far"))) THEN
      SUBGOAL_THEN `graph_distance E (c:A) x = r + 1` ASSUME_TAC THENL
       [USE_THEN "far" (MP_TAC o SPEC `c:A`) THEN
        REWRITE_TAC[DE_MORGAN_THM] THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `(c:A) IN V` ASSUME_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`(S:A->bool) SUBSET V`; `(c:A) IN S`] THEN
        SET_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`E:(A->bool)->bool`; `c:A`; `x:A`]
        GRAPH_DISTANCE_PATH) THEN
      ASM_SIMP_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `q:num->A` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`E:(A->bool)->bool`; `q:num->A`; `r + 1`]
        GRAPH_DISTANCE_PATH_SECOND) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[EQ_ADD_RCANCEL] THEN DISCH_TAC THEN
      SUBGOAL_THEN `{c:A,q 1} IN E` ASSUME_TAC THENL
       [UNDISCH_TAC `simple_graph_path E (q:num->A) (r + 1)` THEN
        REWRITE_TAC[simple_graph_path; graph_walk] THEN
        DISCH_THEN(MP_TAC o SPEC `0` o CONJUNCT1) THEN
        ASM_REWRITE_TAC[ADD_CLAUSES; ARITH_RULE `0 < r + 1`];
        ALL_TAC] THEN
      SUBGOAL_THEN `~((q:num->A) 1 IN S)` ASSUME_TAC THENL
       [DISCH_TAC THEN USE_THEN "far" (MP_TAC o SPEC `(q:num->A) 1`) THEN
        REWRITE_TAC[ASSUME `(q:num->A) 1 IN S`; LE_REFL;
                    ASSUME `graph_distance E ((q:num->A) 1) x = r`];
        ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`c:A`; `(q:num->A) 1`] THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `y:A`
        STRIP_ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[LE_REFL];
        REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `c':A` THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `S:A->bool`; `c:A`;
                       `y:A`; `c':A`; `x:A`] GRAPH_TREE_CONVEX_BEYOND) THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `graph_distance E (c':A) x <= r` THEN ARITH_TAC]];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_SIZE_UNIONS THEN REPEAT CONJ_TAC THENL
   [EXPAND_TAC "B" THEN MATCH_MP_TAC GRAPH_TREE_CONVEX_BOUNDARY_HAS_SIZE THEN
    EXISTS_TAC `V:A->bool` THEN ASM_REWRITE_TAC[];
    EXPAND_TAC "B" THEN EXPAND_TAC "t" THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
    MAP_EVERY X_GEN_TAC [`c:A`; `y:A`] THEN
    REWRITE_TAC[IN_GRAPH_NEIGHBORS; FST; SND] THEN STRIP_TAC THEN
    MATCH_MP_TAC GRAPH_TREE_BRANCH_HAS_SIZE THEN ASM_REWRITE_TAC[];
    EXPAND_TAC "B" THEN EXPAND_TAC "t" THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; PAIR_EQ; FST; SND;
                IN_GRAPH_NEIGHBORS] THEN
    MAP_EVERY X_GEN_TAC [`c:A`; `y:A`; `c':A`; `y':A`] THEN STRIP_TAC THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `S:A->bool`; `c:A`;
                   `y:A`; `c':A`; `x:A`] GRAPH_TREE_CONVEX_BEYOND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `c':A = c` SUBST_ALL_TAC THENL
     [MP_TAC(ISPECL [`E:(A->bool)->bool`; `c':A`; `c:A`]
        GRAPH_DISTANCE_EQ_0) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN
        MAP_EVERY UNDISCH_TAC
         [`(S:A->bool) SUBSET V`; `(c:A) IN S`; `(c':A) IN S`] THEN
        SET_TAC[];
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        UNDISCH_TAC `r + 1 = graph_distance E (c':A) c + 1 + r` THEN
        ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `y':A = y` ASSUME_TAC THENL
     [MATCH_MP_TAC GRAPH_TREE_CLOSER_NEIGHBOUR_UNIQUE THEN
      MAP_EVERY EXISTS_TAC [`V:A->bool`; `E:(A->bool)->bool`; `x:A`; `c:A`] THEN
      ASM_REWRITE_TAC[] THEN
      ONCE_REWRITE_TAC[GRAPH_DISTANCE_SYM] THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `~(c:A = c /\ (y:A) = y')` THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Orbital balls of an element with a fixed vertex.                          *)
(* ------------------------------------------------------------------------- *)

(* If the twisted action of d after (f,g) fixes a vertex, the twisted       *)
(* orbital balls of radii 2 m + 1 and 2 m agree and are the set of vertices *)
(* within m of a fixed vertex.                                              *)
let LATTICE_VERTEX_TWISTED_ORBITAL_FIXED = prove
 (`!(R:B ring) (K:A ring) h p f g d m.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        lattice_integral_aut ((R,K),h) (f,g) /\
        d IN group_carrier(general_linear_group K) /\
        ~(twisted_fixed_vertex_set (R,K) h d f = {})
        ==> twisted_orbital_ball (R,K) h (h p) (2 * m + 1) d f =
            twisted_orbital_ball (R,K) h (h p) (2 * m) d f /\
            twisted_orbital_ball (R,K) h (h p) (2 * m) d f =
            {x | x IN lattice_vertices (R,K) h /\
                 ?c. c IN twisted_fixed_vertex_set (R,K) h d f /\
                     lattice_vertex_within (R,K) h (h p) m c x}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    LATTICE_VERTEX_WITHIN_EQ_DISTANCE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "wd") THEN
  SUBGOAL_THEN
   `graph_tree (lattice_vertices (R,K) h) (bruhat_tits_edges (R,K) h) /\
    (!x. x IN lattice_vertices (R,K) h
         ==> lattice_vertex_twisted_action K (d:A^2^2) f x IN
             lattice_vertices (R,K) (h:B->A)) /\
    (!u v. u IN lattice_vertices (R,K) h /\ v IN lattice_vertices (R,K) h
           ==> graph_distance (bruhat_tits_edges (R,K) h)
                 (lattice_vertex_twisted_action K d f u)
                 (lattice_vertex_twisted_action K d f v) =
               graph_distance (bruhat_tits_edges (R,K) h) u v) /\
    (?c. c IN lattice_vertices (R,K) h /\
         lattice_vertex_twisted_action K d f c = c)`
  (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
   [ASM_SIMP_TAC[BRUHAT_TITS_TREE] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC LATTICE_VERTEX_TWISTED_ACTION_IN_LATTICE_VERTICES THEN
      EXISTS_TAC `g:B->B` THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC LATTICE_VERTEX_TWISTED_ACTION_DISTANCE THEN
      EXISTS_TAC `g:B->B` THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC
       `~(twisted_fixed_vertex_set (R,K) (h:B->A) (d:A^2^2) f = {})` THEN
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_TWISTED_FIXED_VERTEX_SET]];
    ALL_TAC] THEN
  CONJ_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_TWISTED_ORBITAL_BALL; IN_ELIM_THM] THEN
  X_GEN_TAC `x:(A^2->bool)->bool` THEN
  ASM_CASES_TAC `(x:(A^2->bool)->bool) IN lattice_vertices (R,K) (h:B->A)` THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`lattice_vertices (R,K) (h:B->A)`;
                 `bruhat_tits_edges (R,K) (h:B->A)`;
                 `lattice_vertex_twisted_action K (d:A^2^2) f`; `m:num`;
                 `x:(A^2->bool)->bool`]
    GRAPH_TREE_ISOMETRY_FIXED_BALL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th]) ASSUME_TAC) THEN
  ASM_REWRITE_TAC[IN_TWISTED_FIXED_VERTEX_SET; GSYM CONJ_ASSOC] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  ASM_CASES_TAC `(c:(A^2->bool)->bool) IN lattice_vertices (R,K) (h:B->A)` THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[GRAPH_DISTANCE_SYM]);;

(* For a finite nonempty twisted fixed set F, (|F| (q - 1) + 2) q^r         *)
(* vertices are within r + 1 of F but not within r.                         *)
let LATTICE_VERTEX_TWISTED_FIXED_SPHERE_CARD = prove
 (`!(R:B ring) (K:A ring) h p f g d r.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
        lattice_integral_aut ((R,K),h) (f,g) /\
        d IN group_carrier(general_linear_group K) /\
        FINITE(twisted_fixed_vertex_set (R,K) h d f) /\
        ~(twisted_fixed_vertex_set (R,K) h d f = {})
        ==> FINITE({x | x IN lattice_vertices (R,K) h /\
                        ?c. c IN twisted_fixed_vertex_set (R,K) h d f /\
                            lattice_vertex_within (R,K) h (h p) (r + 1) c x}
                   DIFF
                   {x | x IN lattice_vertices (R,K) h /\
                        ?c. c IN twisted_fixed_vertex_set (R,K) h d f /\
                            lattice_vertex_within (R,K) h (h p) r c x}) /\
            CARD({x | x IN lattice_vertices (R,K) h /\
                      ?c. c IN twisted_fixed_vertex_set (R,K) h d f /\
                          lattice_vertex_within (R,K) h (h p) (r + 1) c x}
                 DIFF
                 {x | x IN lattice_vertices (R,K) h /\
                      ?c. c IN twisted_fixed_vertex_set (R,K) h d f /\
                          lattice_vertex_within (R,K) h (h p) r c x}) =
            (CARD(twisted_fixed_vertex_set (R,K) h d f) *
             (CARD(ring_carrier(quotient_ring R (ideal_generated R {p}))) -
              1) + 2) *
            CARD(ring_carrier(quotient_ring R (ideal_generated R {p}))) EXP r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  REWRITE_TAC[GSYM HAS_SIZE] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    LATTICE_VERTEX_WITHIN_EQ_DISTANCE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "wd") THEN
  SUBGOAL_THEN
   `twisted_fixed_vertex_set (R,K) h (d:A^2^2) f SUBSET
    lattice_vertices (R,K) (h:B->A)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_TWISTED_FIXED_VERTEX_SET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN lattice_vertices (R,K) h /\
         ?c. c IN twisted_fixed_vertex_set (R,K) h d f /\
             lattice_vertex_within (R,K) (h:B->A) (h p) (r + 1) c x}
    DIFF
    {x | x IN lattice_vertices (R,K) h /\
         ?c. c IN twisted_fixed_vertex_set (R,K) h (d:A^2^2) f /\
             lattice_vertex_within (R,K) h (h p) r c x} =
    {x | x IN lattice_vertices (R,K) h /\
         (?c. c IN twisted_fixed_vertex_set (R,K) h d f /\
              graph_distance (bruhat_tits_edges (R,K) h) c x <= r + 1) /\
         ~(?c. c IN twisted_fixed_vertex_set (R,K) h d f /\
               graph_distance (bruhat_tits_edges (R,K) h) c x <= r)}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    X_GEN_TAC `x:(A^2->bool)->bool` THEN
    REWRITE_TAC[IN_DIFF; IN_ELIM_THM] THEN
    ASM_CASES_TAC
     `(x:(A^2->bool)->bool) IN lattice_vertices (R,K) (h:B->A)` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!n. (?c. c IN twisted_fixed_vertex_set (R,K) h (d:A^2^2) f /\
               lattice_vertex_within (R,K) (h:B->A) (h p) n c x) <=>
          (?c. c IN twisted_fixed_vertex_set (R,K) h d f /\
               graph_distance (bruhat_tits_edges (R,K) h) c x <= n)`
    (LABEL_TAC "ex") THENL
     [GEN_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
      ASM_CASES_TAC `(c:(A^2->bool)->bool) IN
                     twisted_fixed_vertex_set (R,K) (h:B->A) (d:A^2^2) f` THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "wd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(c:(A^2->bool)->bool) IN
                   twisted_fixed_vertex_set (R,K) (h:B->A) (d:A^2^2) f` THEN
      SIMP_TAC[IN_TWISTED_FIXED_VERTEX_SET];
      USE_THEN "ex" (fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  MATCH_MP_TAC GRAPH_TREE_CONVEX_SPHERE_HAS_SIZE THEN
  ASM_SIMP_TAC[BRUHAT_TITS_TREE; BRUHAT_TITS_NEIGHBOURS_HAS_SIZE] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN
    ASM_SIMP_TAC[CARD_EQ_0] THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    MESON_TAC[RING_0];
    REWRITE_TAC[twisted_fixed_vertex_set] THEN
    MATCH_MP_TAC GRAPH_TREE_ISOMETRY_FIXED_CONVEX THEN
    ASM_SIMP_TAC[BRUHAT_TITS_TREE] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC LATTICE_VERTEX_TWISTED_ACTION_IN_LATTICE_VERTICES;
      MATCH_MP_TAC LATTICE_VERTEX_TWISTED_ACTION_DISTANCE] THEN
    EXISTS_TAC `g:B->B` THEN ASM_REWRITE_TAC[]]);;

(* For a finite nonempty twisted fixed set, the twisted orbital balls of    *)
(* radii 2 r + 1 and 2 r agree, and                                         *)
(* (c (q - 1) + 2) q^r vertices, c the twisted unit orbital count, lie in   *)
(* that of radius 2 r + 2 but not 2 r + 1.                                  *)
let LATTICE_VERTEX_TWISTED_ORBITAL_FIXED_CARD = prove
 (`!(R:B ring) (K:A ring) h p f g d.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
        lattice_integral_aut ((R,K),h) (f,g) /\
        d IN group_carrier(general_linear_group K) /\
        FINITE(twisted_fixed_vertex_set (R,K) h d f) /\
        ~(twisted_fixed_vertex_set (R,K) h d f = {})
        ==> (!r. twisted_orbital_ball (R,K) h (h p) (2 * r + 1) d f DIFF
                 twisted_orbital_ball (R,K) h (h p) (2 * r) d f = {}) /\
            (!r. FINITE(twisted_orbital_ball (R,K) h (h p) (2 * r + 2) d f DIFF
                        twisted_orbital_ball (R,K) h (h p) (2 * r + 1) d f) /\
                 CARD(twisted_orbital_ball (R,K) h (h p) (2 * r + 2) d f DIFF
                      twisted_orbital_ball (R,K) h (h p) (2 * r + 1) d f) =
                 (twisted_unit_orbital_count (R,K) h d f *
                  (CARD(ring_carrier
                     (quotient_ring R (ideal_generated R {p}))) - 1) + 2) *
                 CARD(ring_carrier
                   (quotient_ring R (ideal_generated R {p}))) EXP r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `f:A->A`; `g:B->B`;
                 `d:A^2^2`] LATTICE_VERTEX_TWISTED_ORBITAL_FIXED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ball") THEN
  CONJ_TAC THEN X_GEN_TAC `r:num` THENL
   [USE_THEN "ball" (fun th -> REWRITE_TAC[CONJUNCT1(SPEC `r:num` th)]) THEN
    REWRITE_TAC[DIFF_EQ_EMPTY];
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `2 * r + 2 = 2 * (r + 1)`] THEN
  USE_THEN "ball" (fun th -> REWRITE_TAC[CONJUNCT2(SPEC `r + 1` th);
    CONJUNCT1(SPEC `r:num` th); CONJUNCT2(SPEC `r:num` th)]) THEN
  ASM_REWRITE_TAC[twisted_unit_orbital_count] THEN
  MATCH_MP_TAC LATTICE_VERTEX_TWISTED_FIXED_SPHERE_CARD THEN
  EXISTS_TAC `g:B->B` THEN ASM_REWRITE_TAC[]);;
