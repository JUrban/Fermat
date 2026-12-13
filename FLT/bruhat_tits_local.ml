(* ========================================================================= *)
(* The local structure of the Bruhat-Tits tree: PGL2(K) acts faithfully,     *)
(* nested lattices, the neighbour of a vertex towards another, and for a     *)
(* finite residue field the numbers of neighbours and the sizes of balls.    *)
(* The theorems BRUHAT_TITS_PGL_FAITHFUL, FULL_LATTICE_NESTED_SUBMODULES_EQ, *)
(* LATTICE_VERTEX_WITHIN_TOWARDS, BRUHAT_TITS_BALL_FINITE,                   *)
(* LATTICE_VERTEX_WITHIN_FINITE_CARD and                                     *)
(* LATTICE_VERTEX_WITHIN_EDGE_FINITE_CARD.                                   *)
(* GENERAL_LINEAR_GROUP_DET_VALUATION is in the section on valuations.       *)
(*                                                                           *)
(* Representation: as in FLT/bruhat_tits_distance.ml and                     *)
(* FLT/bruhat_tits_neighbours.ml. Faithfulness is stated in the form:        *)
(* elements of the carrier of projective_general_linear_group K with the     *)
(* same action on the vertices are equal. A finite residue field is          *)
(* FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) and its     *)
(* size is CARD of that carrier; a set of vertices with a property P is {w | *)
(* w IN lattice_vertices (R,K) h /\ P w}, finiteness is FINITE, the size of  *)
(* a finite set is CARD, and a sum over r < d is nsum {r | r < d}. The       *)
(* submodules R1, R2 are R-submodules of lattice_module (R,K) h, and p . v   *)
(* is ring_matrix_vector_mul K (ring_matrix_scalar K (h p)) v.               *)
(*                                                                           *)
(* Method (no new constants). A matrix fixing every vertex is scalar         *)
(* (LATTICE_VERTEX_ACTION_FIX_ALL_SCALAR): conjugating it by diag(1,p^N),    *)
(* diag(p^N,1) and [[p^N,1],[0,1]] gives matrices of the same determinant    *)
(* fixing the standard vertex, with entries c p^-N, b p^-N and (a - d) p^-N, *)
(* and such entries have valuations bounded below                            *)
(* (LATTICE_VERTEX_ACTION_STANDARD_FIXED). Two nested submodules strictly    *)
(* between p M and M that differed would give three pairwise adjacent        *)
(* vertices, a triangle in the tree. In a tree a vertex has at most one      *)
(* neighbour nearer a given vertex (GRAPH_TREE_CLOSER_NEIGHBOUR_UNIQUE). The *)
(* neighbours of the standard vertex are n L0 and the s t n L0, one for each *)
(* class of t modulo p (BRUHAT_TITS_ADJACENT_STANDARD_VERTEX of              *)
(* FLT/bruhat_tits_neighbours.ml), so every vertex has q + 1 neighbours      *)
(* (BRUHAT_TITS_NEIGHBOURS_HAS_SIZE); in a tree all of whose vertices have k *)
(* + 1 neighbours, spheres have (k + 1) k^r elements and branches k^r        *)
(* (GRAPH_TREE_SPHERE_HAS_SIZE, GRAPH_TREE_BRANCH_HAS_SIZE).                 *)
(*                                                                           *)
(* Uses: FLT/bruhat_tits_neighbours.ml (and through it                       *)
(* FLT/bruhat_tits_distance.ml).                                             *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 29 theorems of this file are kept.  *)

needs "FLT/bruhat_tits_neighbours.ml";;

(* ------------------------------------------------------------------------- *)
(* Valuations and residue classes.                                           *)
(* ------------------------------------------------------------------------- *)

(* Every nonzero element of K is a unit of R times an integer power of p.    *)
let DVR_UNIT_ZPOW_EXISTS = prove
 (`!(R:B ring) (K:A ring) h p x.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        x IN ring_carrier K /\ ~(x = ring_0 K)
        ==> ?u k. ring_unit R u /\
                  x = ring_mul K (h u) (group_zpow (unit_group K) (h p) k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    DVR_UNIFORMIZER_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (LABEL_TAC "int") (LABEL_TAC "unit"))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  ABBREV_TAC
   `k = dedekind_valuation (R,K) (h:B->A) (ideal_generated R {p}) x` THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `k:int`]
    DVR_ZPOW_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `q = group_zpow (unit_group K) ((h:B->A) p) k` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_div K x (q:A) IN ring_carrier K` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_div K x (q:A) IN IMAGE (h:B->A) {u | ring_unit R u}`
  MP_TAC THENL
   [USE_THEN "unit" (fun th -> REWRITE_TAC[MP
      (SPEC `ring_div K x (q:A)` th)
      (ASSUME `ring_div K x (q:A) IN ring_carrier K`)]) THEN
    ASM_SIMP_TAC[FIELD_DIV_EQ_0; DEDEKIND_VALUATION_DIV] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`u:B`; `k:int`] THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL [`K:A ring`; `x:A`; `q:A`] (prove
   (`!f a b:A. field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
               ~(b = ring_0 f) ==> a = ring_mul f (ring_div f a b) b`,
    FIELD_TAC))) THEN
  ASM_REWRITE_TAC[]);;

(* A nonzero element of K has an integral inverse or is p times an integral  *)
(* element.                                                                  *)
let DVR_FIELD_DICHOTOMY = prove
 (`!(R:B ring) (K:A ring) h p c.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        c IN ring_carrier K /\ ~(c = ring_0 K)
        ==> ring_inv K c IN IMAGE h (ring_carrier R) \/
            ?b. b IN IMAGE h (ring_carrier R) /\ c = ring_mul K (h p) b`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    DVR_INTEGRAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "dich"))))))) THEN
  ASM_CASES_TAC `(c:A) IN IMAGE (h:B->A) (ring_carrier R)` THENL
   [USE_THEN "dich" (fun th -> MP_TAC(MP (SPEC `c:A` th)
      (ASSUME `(c:A) IN IMAGE (h:B->A) (ring_carrier R)`))) THEN
    DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THENL
     [DISJ1_TAC THEN
      MP_TAC(ISPECL [`K:A ring`; `c:A`; `b:A`] RING_RINV_UNIQUE) THEN
      ASM_SIMP_TAC[];
      DISJ2_TAC THEN EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[]];
    DISJ1_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    DVR_UNIFORMIZER_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
                   `ideal_generated R {p:B}`; `c:A`]
      DEDEKIND_VALUATION_INV) THEN
    ASM_REWRITE_TAC[th]) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `c:A`]
    DVR_IN_IMAGE_VALUATION) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `ring_inv K c:A`]
    DVR_IN_IMAGE_VALUATION) THEN
  ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN INT_ARITH_TAC);;

(* The valuation of the determinant is a group homomorphism from             *)
(* general_linear_group K to the integers, with value n exactly on the       *)
(* matrices of determinant (h u) * p^n for a unit u of R.                    *)
let GENERAL_LINEAR_GROUP_DET_VALUATION = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p
        ==> ?vdet:(A^N^N)->int.
              group_homomorphism
                (general_linear_group K:(A^N^N)group,integer_group) vdet /\
              !g n. g IN group_carrier(general_linear_group K)
                    ==> (vdet g = n <=>
                         ?u. ring_unit R u /\
                             ring_matrix_det K g =
                             ring_mul K (h u)
                               (group_zpow (unit_group K) (h p) n))`,
  let gldetv_vunit = prove
   (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (u:B) (n:int).
          DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
          ring_unit R u
          ==> dedekind_valuation (R,K) h (ideal_generated R {p})
                (ring_mul K (h u) (group_zpow (unit_group K) (h p) n)) = n`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
    SUBGOAL_THEN `(h:B->A) u IN ring_carrier K` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `n:int`]
      DVR_ZPOW_UNIFORMIZER) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
      DVR_UNIFORMIZER_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(h:B->A) u`) THEN
    ASM_REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    MATCH_MP_TAC(TAUT `a /\ (b ==> c) ==> ((a <=> b) ==> c)`) THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[DEDEKIND_VALUATION_MUL] THEN INT_ARITH_TAC) in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    DVR_UNIFORMIZER_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g:A^N^N. g IN group_carrier(general_linear_group K)
              ==> ring_matrix K g /\ ring_matrix_det K g IN ring_carrier K /\
                  ~(ring_matrix_det K g = ring_0 K)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    ASM_SMT_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  EXISTS_TAC `\g:A^N^N. dedekind_valuation (R,K) h (ideal_generated R {p:B})
                          (ring_matrix_det K g)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; INTEGER_GROUP; SUBSET_UNIV] THEN
    MAP_EVERY X_GEN_TAC [`x:A^N^N`; `y:A^N^N`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `x:A^N^N` th) THEN
                            MP_TAC(SPEC `y:A^N^N` th)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_DET_MUL] THEN
    ASM_SIMP_TAC[DEDEKIND_VALUATION_MUL];
    MAP_EVERY X_GEN_TAC [`g:A^N^N`; `n:int`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:A^N^N`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EQ_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
                     `ring_matrix_det K (g:A^N^N)`] DVR_UNIT_ZPOW_EXISTS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `k:int`
        STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `u:B` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `k:int = n` (fun th -> REWRITE_TAC[th]) THEN
      UNDISCH_TAC `dedekind_valuation (R,K) (h:B->A) (ideal_generated R {p:B})
                     (ring_matrix_det K (g:A^N^N)) = n` THEN
      ASM_SIMP_TAC[gldetv_vunit];
      DISCH_THEN(X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[gldetv_vunit]]]);;

(* The cosets of an ideal j, as a set of the size of R/j.                    *)
let RING_COSETS_HAS_SIZE = prove
 (`!(R:B ring) j.
        ring_ideal R j /\ FINITE(ring_carrier(quotient_ring R j))
        ==> IMAGE (ring_coset R j) (ring_carrier R) HAS_SIZE
            CARD(ring_carrier(quotient_ring R j))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `j:B->bool`] (CONJUNCT1 QUOTIENT_RING)) THEN
  ASM_REWRITE_TAC[SIMPLE_IMAGE; ETA_AX] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                       REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[HAS_SIZE]);;

(* ------------------------------------------------------------------------- *)
(* Matrices fixing the standard vertex; PGL2(K) acts faithfully.             *)
(* ------------------------------------------------------------------------- *)

(* The distance from the standard vertex to its image under m, from the      *)
(* normal form of m.                                                         *)
let BRUHAT_TITS_DISTANCE_STANDARD_ACTION_NORMAL = prove
 (`!(R:B ring) (K:A ring) h p m u k e.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        m IN group_carrier(general_linear_group K) /\ ring_unit R u /\
        ring_matrix_det K m =
        ring_mul K (h u) (group_zpow (unit_group K) (h p) k) /\
        (!i j. 1 <= i /\ i <= dimindex(:2) /\
               1 <= j /\ j <= dimindex(:2)
               ==> ring_mul K (group_zpow (unit_group K) (h p) (--e))
                              (m$i$j) IN IMAGE h (ring_carrier R)) /\
        (?i j w. 1 <= i /\ i <= dimindex(:2) /\
                 1 <= j /\ j <= dimindex(:2) /\ ring_unit R w /\
                 ring_mul K (group_zpow (unit_group K) (h p) (--e))
                            (m$i$j) = h w)
        ==> &(graph_distance (bruhat_tits_edges (R,K) h)
                (standard_lattice_vertex (R,K) h)
                (lattice_vertex_action K m
                   (standard_lattice_vertex (R,K) h))) =
            k - &2 * e`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "nf")
      (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num`
        (X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC)))))))))) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `--e:int`]
    DVR_ZPOW_UNIFORMIZER) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `k:int`]
    DVR_ZPOW_UNIFORMIZER) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    DVR_UNIFORMIZER_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (LABEL_TAC "int") (LABEL_TAC "unit"))))))) THEN
  ABBREV_TAC `ip = ideal_generated R {p:B}` THEN
  ABBREV_TAC `v = dedekind_valuation (R,K) (h:B->A) ip` THEN
  ABBREV_TAC `q = group_zpow (unit_group K) ((h:B->A) p) k` THEN
  ABBREV_TAC `z = group_zpow (unit_group K) ((h:B->A) p) (--e)` THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
  RING_HOMOMORPHISM_CLAUSES_TAC THEN
  SUBGOAL_THEN `integral_domain(K:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier K /\ ~(x = ring_0 K) /\
          y IN ring_carrier K /\ ~(y = ring_0 K)
          ==> ring_mul K x y IN ring_carrier K /\
              ~(ring_mul K x y = ring_0 K) /\
              (v:A->int)(ring_mul K x y) = v x + v y`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0] THEN
    EXPAND_TAC "v" THEN MATCH_MP_TAC DEDEKIND_VALUATION_MUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:B->A) u IN ring_carrier K /\ ~(h u = ring_0 K) /\
    (v:A->int)(h u) = &0`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(h:B->A) u IN ring_carrier K` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    USE_THEN "unit" (fun th -> MP_TAC(MP (SPEC `(h:B->A) u` th)
      (ASSUME `(h:B->A) u IN ring_carrier K`))) THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[IN_ELIM_THM];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  (* the integral matrix m' = z m *)
  SUBGOAL_THEN
   `(ring_matrix_scalar K z:A^2^2) IN
    group_carrier(general_linear_group K) /\
    ring_matrix K (m:A^2^2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP; FIELD_UNIT;
                 RING_MATRIX_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul K (ring_matrix_scalar K z) (m:A^2^2) IN
    group_carrier(general_linear_group K) /\
    (!i j. 1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2)
           ==> (ring_matrix_mul K (ring_matrix_scalar K z) m)$i$j =
               ring_mul K z ((m:A^2^2)$i$j)) /\
    ring_matrix_det K (ring_matrix_mul K (ring_matrix_scalar K z) m) =
    ring_mul K (ring_pow K z 2) (ring_matrix_det K m) /\
    lattice_vertex_action K (ring_matrix_mul K (ring_matrix_scalar K z) m)
      (standard_lattice_vertex (R,K) (h:B->A)) =
    lattice_vertex_action K m (standard_lattice_vertex (R,K) h)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MUL_GENERAL_LINEAR_GROUP THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_MATRIX_MUL_SCALAR; LAMBDA_BETA];
      ASM_SIMP_TAC[RING_MATRIX_DET_MUL; RING_MATRIX_SCALAR;
                   RING_MATRIX_DET_SCALAR; DIMINDEX_2];
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
                     `ring_matrix_scalar K z:A^2^2`; `m:A^2^2`;
                     `standard_lattice_vertex (R,K) (h:B->A)`]
        LATTICE_VERTEX_ACTION_MUL) THEN
      ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES] THEN
      DISCH_THEN(K ALL_TAC) THEN MATCH_MP_TAC LATTICE_VERTEX_ACTION_SCALAR THEN
      MAP_EVERY EXISTS_TAC [`R:B ring`; `h:B->A`] THEN
      ASM_SIMP_TAC[FIELD_UNIT; LATTICE_VERTEX_ACTION_IN_LATTICE_VERTICES;
                   STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES]];
    ALL_TAC] THEN
  ABBREV_TAC
   `m' = ring_matrix_mul K (ring_matrix_scalar K z) (m:A^2^2)` THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    DVR_INTEGRAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i j. 1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2)
          ==> (m':A^2^2)$i$j IN IMAGE (h:B->A) (ring_carrier R)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(m':A^2^2)$i'$j' = ring_mul K z ((m:A^2^2)$i'$j')`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "nf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the determinant of m' *)
  SUBGOAL_THEN
   `ring_matrix_det K (m':A^2^2) IN IMAGE (h:B->A) (ring_carrier R) /\
    ~(ring_matrix_det K m' = ring_0 K) /\
    (v:A->int)(ring_matrix_det K m') = k - &2 * e`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [SUBST1_TAC(ISPEC `m':A^2^2` RING_MAT2_EXPAND) THEN
      SUBGOAL_THEN
       `(m':A^2^2)$1$1 IN IMAGE (h:B->A) (ring_carrier R) /\
        m'$1$2 IN IMAGE h (ring_carrier R) /\
        m'$2$1 IN IMAGE h (ring_carrier R) /\
        m'$2$2 IN IMAGE h (ring_carrier R)`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        REWRITE_TAC[DIMINDEX_2; ARITH];
        ASM_SIMP_TAC[RING_MATRIX_DET_MAT2]];
      UNDISCH_TAC `(m':A^2^2) IN group_carrier(general_linear_group K)` THEN
      ASM_SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; FIELD_UNIT];
      ASM_SIMP_TAC[RING_POW_2] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= k - &2 * e:int` ASSUME_TAC THENL
   [USE_THEN "int" (MP_TAC o SPEC `ring_matrix_det K (m':A^2^2)`) THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `k' = num_of_int(k - &2 * e)` THEN
  SUBGOAL_THEN `&k' = k - &2 * e:int` ASSUME_TAC THENL
   [EXPAND_TAC "k'" THEN ASM_SIMP_TAC[INT_OF_NUM_OF_INT]; ALL_TAC] THEN
  (* det m' = h u' p^k' for a unit u' *)
  UNDISCH_THEN
   `ring_matrix_det K (m':A^2^2) =
    ring_mul K (ring_pow K z 2) (ring_matrix_det K (m:A^2^2))`
   (K ALL_TAC) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
                 `ring_matrix_det K (m':A^2^2)`; `k':num`]
    DVR_VALUATION_UNIT_POW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u':B` STRIP_ASSUME_TAC) THEN
  (* the distance *)
  SUBGOAL_THEN
   `graph_distance (bruhat_tits_edges (R,K) (h:B->A))
      (standard_lattice_vertex (R,K) h)
      (lattice_vertex_action K m (standard_lattice_vertex (R,K) h)) = k'`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `lattice_vertex_action K (m':A^2^2)
                    (standard_lattice_vertex (R,K) (h:B->A)) =
                  lattice_vertex_action K m (standard_lattice_vertex (R,K) h)`))
    THEN MATCH_MP_TAC BRUHAT_TITS_DISTANCE_STANDARD_ACTION_EQ THEN
    MAP_EVERY EXISTS_TAC [`p:B`; `u':B`] THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`i:num`; `j:num`; `w:B`] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Adjacent lattices and nested submodules.                                  *)
(* ------------------------------------------------------------------------- *)

(* An integral scalar maps an R-submodule of K^2 into itself.                *)
let LATTICE_SCALAR_INTEGRAL_SUBSET = prove
 (`!(R:B ring) (K:A ring) (h:B->A) L x.
        ring_homomorphism(R,K) h /\ submodule R (lattice_module (R,K) h) L /\
        x IN IMAGE h (ring_carrier R)
        ==> IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K x)) L
            SUBSET L`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `r:B` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) o
     GEN_REWRITE_RULE I [IN_IMAGE]))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [SUBMODULE_LATTICE_MODULE_ALT]) THEN
  RING_HOMOMORPHISM_CLAUSES_TAC THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `v:A^2` THEN
  DISCH_TAC THEN ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_SCALAR]);;

(* Adjacent full lattices have distinct vertices.                            *)
let ADJACENT_LATTICE_VERTEX_NE = prove
 (`!(R:B ring) (K:A ring) h L L'.
        DVR R /\ field_of_fractions (R,K) h /\
        full_lattice (R,K) h L /\ full_lattice (R,K) h L' /\
        adjacent_lattice (R,K) h L L'
        ==> ~(lattice_vertex (R,K) h L = lattice_vertex (R,K) h L')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  ASM_SIMP_TAC[LATTICE_VERTEX_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  UNDISCH_TAC
   `adjacent_lattice (R,K) (h:B->A) L
     (IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K c:A^2^2)) L)` THEN
  REWRITE_TAC[adjacent_lattice; PSUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier K /\ ~(c = ring_0 K)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`K:A ring`; `c:A`] FIELD_UNIT) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun t ->
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [full_lattice] o
      check (fun th -> concl th = t)) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FULL_LATTICE_IMP_SUBSET o
      check (fun th -> concl th = t)))
   [`full_lattice (R,K) (h:B->A) L`;
    `full_lattice (R,K) (h:B->A)
       (IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K c:A^2^2)) L)`]
  THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `w:B`; `c:A`]
    DVR_FIELD_DICHOTOMY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THENL
   [(* L = c^-1 (c L) is inside c L *)
    UNDISCH_TAC
     `~(IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K c:A^2^2)) L =
        L)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
                   `IMAGE (ring_matrix_vector_mul K
                            (ring_matrix_scalar K c:A^2^2)) L`;
                   `ring_inv K c:A`] LATTICE_SCALAR_INTEGRAL_SUBSET) THEN
    ASM_SIMP_TAC[IMAGE_RING_MATRIX_VECTOR_MUL_SCALAR_SCALAR; RING_INV;
                 FIELD_MUL_LINV; RING_MATRIX_SCALAR_1;
                 IMAGE_RING_MATRIX_VECTOR_MUL_1];
    (* c L = p (b L) is inside p L *)
    UNDISCH_TAC
     `~(IMAGE (ring_matrix_vector_mul K
               (ring_matrix_scalar K ((h:B->A) w):A^2^2)) L =
        IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K c:A^2^2)) L)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      concl th = `c = ring_mul K ((h:B->A) w) b`)) THEN
    SUBGOAL_THEN `(h:B->A) w IN ring_carrier K /\ (b:A) IN ring_carrier K`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_irreducible] o
        check (fun th -> concl th = `ring_irreducible R (w:B)`)) THEN
      STRIP_TAC THEN RING_HOMOMORPHISM_CLAUSES_TAC THEN
      UNDISCH_TAC `(b:A) IN IMAGE (h:B->A) (ring_carrier R)` THEN
      REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`K:A ring`; `b:A`; `(h:B->A) w`; `L:A^2->bool`]
      IMAGE_RING_MATRIX_VECTOR_MUL_SCALAR_SCALAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC IMAGE_SUBSET THEN
    MATCH_MP_TAC LATTICE_SCALAR_INTEGRAL_SUBSET THEN
    MAP_EVERY EXISTS_TAC [`R:B ring`; `h:B->A`] THEN ASM_REWRITE_TAC[]]);;

(* Adjacent full lattices give an edge of the tree.                          *)
let BRUHAT_TITS_ADJACENT_LATTICE_EDGE = prove
 (`!(R:B ring) (K:A ring) h L L'.
        DVR R /\ field_of_fractions (R,K) h /\
        full_lattice (R,K) h L /\ full_lattice (R,K) h L' /\
        adjacent_lattice (R,K) h L L'
        ==> {lattice_vertex (R,K) h L, lattice_vertex (R,K) h L'} IN
            bruhat_tits_edges (R,K) h`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[bruhat_tits_edges; IN_RELATION_GRAPH] THEN
  ASM_SIMP_TAC[LATTICE_VERTEX_IN_LATTICE_VERTICES;
               ADJACENT_LATTICE_VERTEX_NE] THEN
  DISJ1_TAC THEN MAP_EVERY EXISTS_TAC [`L:A^2->bool`; `L':A^2->bool`] THEN
  ASM_REWRITE_TAC[]);;

(* Two nested submodules strictly between p M and M are equal.               *)
let FULL_LATTICE_NESTED_SUBMODULES_EQ = prove
 (`!(R:B ring) (K:A ring) h p M R1 R2.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        full_lattice (R,K) h M /\
        submodule R (lattice_module (R,K) h) R1 /\
        submodule R (lattice_module (R,K) h) R2 /\
        (!v. v IN M
             ==> ring_matrix_vector_mul K (ring_matrix_scalar K (h p)) v IN
                 R1) /\
        R1 SUBSET R2 /\ R2 SUBSET M /\
        (?v. v IN R1 /\
             !w. w IN M
                 ==> ~(v = ring_matrix_vector_mul K
                             (ring_matrix_scalar K (h p)) w)) /\
        ~(R2 = M)
        ==> R1 = R2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN `ring_unit K ((h:B->A) p)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT] THEN
    ASM_SMT_TAC[ring_irreducible; RING_MONOMORPHISM_EQ_0;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `full_lattice (R,K) (h:B->A)
      (IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K (h p):A^2^2))
             M) /\
    IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K (h p):A^2^2)) M
      SUBSET R1 /\
    IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K (h p):A^2^2)) R2
      SUBSET
    IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K (h p):A^2^2)) M /\
    ~((v:A^2) IN
      IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K (h p):A^2^2)) M)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FULL_LATTICE_IMAGE THEN
      ASM_SIMP_TAC[RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC IMAGE_SUBSET THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_IMAGE] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`IMAGE (ring_matrix_vector_mul K
             (ring_matrix_scalar K ((h:B->A) p):A^2^2)) M`;
    `IMAGE (ring_matrix_vector_mul K
             (ring_matrix_scalar K ((h:B->A) p):A^2^2)) R2`;
    `R1:A^2->bool`; `R2:A^2->bool`; `M:A^2->bool`; `v:A^2`]
   (SET_RULE
     `!pM pR2 R1 R2 M (v:A^2).
        pM SUBSET R1 /\ pR2 SUBSET pM /\ v IN R1 /\ ~(v IN pM) /\
        R1 SUBSET R2 /\ R2 SUBSET M /\ ~(R2 = M) /\ ~(R1 = R2)
        ==> (pM PSUBSET R1 /\ R1 PSUBSET M) /\
            (pM PSUBSET R2 /\ R2 PSUBSET M) /\
            (pR2 PSUBSET R1 /\ R1 PSUBSET R2) /\
            pM SUBSET R2 /\ R1 SUBSET M`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `full_lattice (R,K) (h:B->A) R1 /\ full_lattice (R,K) h R2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FULL_LATTICE_BETWEEN THEN
    MAP_EVERY EXISTS_TAC
     [`p:B`; `M:A^2->bool`;
      `IMAGE (ring_matrix_vector_mul K
               (ring_matrix_scalar K ((h:B->A) p):A^2^2)) M`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `adjacent_lattice (R,K) (h:B->A) M R1 /\
    adjacent_lattice (R,K) h M R2 /\ adjacent_lattice (R,K) h R2 R1`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[adjacent_lattice] THEN REPEAT CONJ_TAC THEN
    EXISTS_TAC `p:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun (l1,l2) ->
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; l1; l2]
      BRUHAT_TITS_ADJACENT_LATTICE_EDGE))
   [`M:A^2->bool`,`R1:A^2->bool`; `M:A^2->bool`,`R2:A^2->bool`;
    `R2:A^2->bool`,`R1:A^2->bool`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] BRUHAT_TITS_TREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY (fun (u,w) ->
    MP_TAC(ISPECL [`lattice_vertices (R,K) (h:B->A)`;
                   `bruhat_tits_edges (R,K) (h:B->A)`;
                   `lattice_vertex (R,K) (h:B->A) M`; u; w]
      GRAPH_TREE_DISTANCE_EDGE))
   [`lattice_vertex (R,K) (h:B->A) M`, `lattice_vertex (R,K) (h:B->A) R1`;
    `lattice_vertex (R,K) (h:B->A) M`, `lattice_vertex (R,K) (h:B->A) R2`;
    `lattice_vertex (R,K) (h:B->A) R2`, `lattice_vertex (R,K) (h:B->A) R1`]
  THEN
  ASM_SIMP_TAC[GRAPH_DISTANCE_REFL; LATTICE_VERTEX_IN_LATTICE_VERTICES] THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Graphs: neighbours towards a vertex, balls, spheres and branches.         *)
(* ------------------------------------------------------------------------- *)

(* In a tree, a vertex has at most one neighbour closer to a given vertex.   *)
let GRAPH_TREE_CLOSER_NEIGHBOUR_UNIQUE = prove
 (`!V E v x y z:A.
        graph_tree V E /\ v IN V /\ {x,y} IN E /\ {x,z} IN E /\
        graph_distance E v y + 1 = graph_distance E v x /\
        graph_distance E v z + 1 = graph_distance E v x
        ==> y = z`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [graph_tree]) THEN
  SUBGOAL_THEN
   `!w:A. {x,w} IN E /\ graph_distance E v w + 1 = graph_distance E v x
          ==> ?p. simple_graph_path E p (graph_distance E v x) /\
                  p 0 = v /\ p (graph_distance E v w) = w /\
                  p (graph_distance E v x) = x`
  (LABEL_TAC "ext") THENL
   [X_GEN_TAC `w:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(w:A) IN V` ASSUME_TAC THENL
     [ASM_MESON_TAC[SIMPLE_GRAPH_EDGE]; ALL_TAC] THEN
    MP_TAC(ISPECL [`E:(A->bool)->bool`; `v:A`; `w:A`]
      GRAPH_DISTANCE_PATH) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[connected_graph]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:num->A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `\i. if i <= graph_distance E (v:A) w then p i else (x:A)` THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `graph_distance E (v:A) w + 1 = graph_distance E v x`)) THEN
    REWRITE_TAC[LE_0; LE_REFL; ARITH_RULE `~((n:num) + 1 <= n)`] THEN
    REWRITE_TAC[ASSUME `(p:num->A) 0 = v`;
                ASSUME `(p:num->A) (graph_distance E v w) = w`] THEN
    MATCH_MP_TAC SIMPLE_GRAPH_PATH_EXTEND THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ONCE_REWRITE_TAC[SET_RULE `{a:A,b} = {b,a}`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`E:(A->bool)->bool`; `p:num->A`; `i:num`]
      GRAPH_DISTANCE_LE) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC GRAPH_WALK_MONO THEN
      EXISTS_TAC `graph_distance E (v:A) w` THEN
      ASM_SIMP_TAC[SIMPLE_GRAPH_PATH_IMP_WALK];
      ASM_REWRITE_TAC[]] THEN
    UNDISCH_TAC `i <= graph_distance E (v:A) w` THEN
    UNDISCH_TAC `graph_distance E (v:A) w + 1 = graph_distance E v x` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "ext" (fun th -> MP_TAC(SPEC `y:A` th) THEN
                               MP_TAC(SPEC `z:A` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num->A` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `graph_distance E (v:A) z = graph_distance E v y`
  SUBST_ALL_TAC THENL
   [UNDISCH_TAC `graph_distance E (v:A) y + 1 = graph_distance E v x` THEN
    UNDISCH_TAC `graph_distance E (v:A) z + 1 = graph_distance E v x` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `p:num->A`; `q:num->A`;
                 `graph_distance E (v:A) x`; `graph_distance E (v:A) x`]
    GRAPH_TREE_PATH_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `graph_distance E (v:A) y`) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `graph_distance E (v:A) y + 1 = graph_distance E v x` THEN
    ARITH_TAC;
    ASM_REWRITE_TAC[]]);;

(* A vertex at distance n + 1 from v has a neighbour at distance n.          *)
let GRAPH_DISTANCE_CLOSER_NEIGHBOUR = prove
 (`!V E v x:A n.
        connected_graph V E /\ v IN V /\ x IN V /\
        graph_distance E v x = n + 1
        ==> ?y. {x,y} IN E /\ graph_distance E v y = n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`E:(A->bool)->bool`; `v:A`; `x:A`] GRAPH_DISTANCE_WALK) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[connected_graph]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(p:num->A) n` THEN CONJ_TAC THENL
   [UNDISCH_TAC `graph_walk E (p:num->A) (n + 1)` THEN
    REWRITE_TAC[graph_walk] THEN DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
    ASM_REWRITE_TAC[ARITH_RULE `n < n + 1`] THEN
    DISCH_TAC THEN ONCE_REWRITE_TAC[SET_RULE `{a:A,b} = {b,a}`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`E:(A->bool)->bool`; `p:num->A`; `n:num`]
      GRAPH_DISTANCE_LE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC GRAPH_WALK_MONO THEN EXISTS_TAC `n + 1` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`E:(A->bool)->bool`; `v:A`; `(p:num->A) n`; `x:A`]
    GRAPH_DISTANCE_EDGE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `(p:num->A) 0 = v`)) THEN
      MATCH_MP_TAC GRAPH_WALK_REACHABLE THEN MATCH_MP_TAC GRAPH_WALK_MONO THEN
      EXISTS_TAC `n + 1` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      UNDISCH_TAC `graph_walk E (p:num->A) (n + 1)` THEN
      REWRITE_TAC[graph_walk] THEN DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
      ASM_REWRITE_TAC[ARITH_RULE `n < n + 1`]];
    ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

(* Vertices at distance 1 are adjacent.                                      *)
let GRAPH_DISTANCE_EQ_1 = prove
 (`!E u v:A.
        graph_reachable E u v /\ graph_distance E u v = 1 ==> {u,v} IN E`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GRAPH_DISTANCE_WALK) THEN
  ASM_REWRITE_TAC[graph_walk] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num->A` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN ASM_REWRITE_TAC[ARITH]);;

(* An edge of a simple graph joins vertices at distance 1.                   *)
let SIMPLE_GRAPH_EDGE_DISTANCE = prove
 (`!V E u v:A.
        simple_graph V E /\ {u,v} IN E ==> graph_distance E u v = 1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `u:A`; `v:A`]
    SIMPLE_GRAPH_EDGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`E:(A->bool)->bool`; `u:A`; `u:A`; `v:A`]
    GRAPH_DISTANCE_EDGE) THEN
  ASM_REWRITE_TAC[GRAPH_REACHABLE_REFL; GRAPH_DISTANCE_REFL] THEN
  MP_TAC(ISPECL [`E:(A->bool)->bool`; `u:A`; `v:A`] GRAPH_DISTANCE_EQ_0) THEN
  ASM_SIMP_TAC[GRAPH_EDGE_IMP_REACHABLE] THEN ARITH_TAC);;

(* In a tree whose vertices all have k + 1 neighbours, the sphere of radius  *)
(* r + 1 has (k + 1) k^r elements.                                           *)
let GRAPH_TREE_SPHERE_HAS_SIZE = prove
 (`!V E v:A k r.
        graph_tree V E /\ v IN V /\
        (!x. x IN V ==> graph_neighbors E x HAS_SIZE (k + 1))
        ==> {w | w IN V /\ graph_distance E v w = r + 1} HAS_SIZE
            ((k + 1) * k EXP r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [graph_tree]) THEN
  SUBGOAL_THEN `!w:A. w IN V ==> graph_reachable E v w` ASSUME_TAC THENL
   [ASM_MESON_TAC[connected_graph]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:A. {x,y} IN E ==> x IN V /\ y IN V /\ ~(x = y) /\ {y,x} IN E`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `x:A`; `y:A`]
      SIMPLE_GRAPH_EDGE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[SET_RULE `{a:A,b} = {b,a}`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SPEC_TAC(`r:num`,`r:num`) THEN INDUCT_TAC THENL
   [(* the sphere of radius 1 is the set of neighbours of v *)
    REWRITE_TAC[EXP; MULT_CLAUSES; ADD_CLAUSES] THEN
    SUBGOAL_THEN
     `{w:A | w IN V /\ graph_distance E v w = 1} = graph_neighbors E v`
    (fun th -> ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_GRAPH_NEIGHBORS] THEN
    X_GEN_TAC `w:A` THEN EQ_TAC THENL
     [STRIP_TAC THEN MATCH_MP_TAC GRAPH_DISTANCE_EQ_1 THEN ASM_SIMP_TAC[];
      DISCH_TAC THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC SIMPLE_GRAPH_EDGE_DISTANCE THEN
      EXISTS_TAC `V:A->bool` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the sphere of radius r + 2 is the disjoint union of the children of    *)
  (* the vertices at distance r + 1                                         *)
  SUBGOAL_THEN
   `{w:A | w IN V /\ graph_distance E v w = SUC r + 1} =
    UNIONS {{w | w IN graph_neighbors E u /\ graph_distance E v w = r + 2} |
            u | u IN {w | w IN V /\ graph_distance E v w = r + 1}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNIONS; IN_ELIM_THM; IN_GRAPH_NEIGHBORS] THEN
    X_GEN_TAC `w:A` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `v:A`; `w:A`;
                     `r + 1`] GRAPH_DISTANCE_CLOSER_NEIGHBOUR) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC
       `{w:A | {u,w} IN E /\ graph_distance E v w = r + 2}` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [EXISTS_TAC `u:A` THEN ASM_SMT_TAC[];
        CONJ_TAC THENL [ASM_MESON_TAC[]; ASM_ARITH_TAC]];
      DISCH_THEN(X_CHOOSE_THEN `t:A->bool` (CONJUNCTS_THEN2
        (X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) MP_TAC)) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      CONJ_TAC THENL [ASM_SMT_TAC[]; ASM_ARITH_TAC]];
    ALL_TAC] THEN
  REWRITE_TAC[EXP; ARITH_RULE `(k + 1) * k * m = ((k + 1) * m) * k`] THEN
  MATCH_MP_TAC HAS_SIZE_UNIONS THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [(* a vertex at distance r + 1 has k children: all its neighbours but  *)
    (* the one at distance r                                              *)
    X_GEN_TAC `u:A` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `v:A`; `u:A`; `r:num`]
      GRAPH_DISTANCE_CLOSER_NEIGHBOUR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `{w:A | w IN graph_neighbors E u /\ graph_distance E v w = r + 2} =
      graph_neighbors E u DELETE y`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DELETE; IN_GRAPH_NEIGHBORS] THEN
      X_GEN_TAC `w:A` THEN EQ_TAC THENL
       [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
        ASM_ARITH_TAC;
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `v:A`; `u:A`;
                       `w:A`] GRAPH_TREE_DISTANCE_EDGE) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC(TAUT `F ==> p`) THEN
        UNDISCH_TAC `~(w:A = y)` THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC GRAPH_TREE_CLOSER_NEIGHBOUR_UNIQUE THEN
        MAP_EVERY EXISTS_TAC [`V:A->bool`; `E:(A->bool)->bool`; `v:A`;
                              `u:A`] THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `graph_neighbors E (u:A) HAS_SIZE (k + 1)` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[FINITE_DELETE; CARD_DELETE; IN_GRAPH_NEIGHBORS] THEN
    ARITH_TAC;
    (* children of distinct vertices are disjoint *)
    MAP_EVERY X_GEN_TAC [`u:A`; `u':A`] THEN
    REWRITE_TAC[IN_ELIM_THM; DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY;
                IN_GRAPH_NEIGHBORS] THEN
    STRIP_TAC THEN X_GEN_TAC `w:A` THEN STRIP_TAC THEN
    UNDISCH_TAC `~(u:A = u')` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC GRAPH_TREE_CLOSER_NEIGHBOUR_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`V:A->bool`; `E:(A->bool)->bool`; `v:A`; `w:A`] THEN
    ASM_SIMP_TAC[] THEN ASM_ARITH_TAC]);;

(* In such a tree the ball of radius d has 1 + sum_{r < d} (k + 1) k^r       *)
(* elements.                                                                 *)
let GRAPH_TREE_BALL_HAS_SIZE = prove
 (`!V E v:A k d.
        graph_tree V E /\ v IN V /\
        (!x. x IN V ==> graph_neighbors E x HAS_SIZE (k + 1))
        ==> {w | w IN V /\ graph_distance E v w <= d} HAS_SIZE
            (1 + nsum {r | r < d} (\r. (k + 1) * k EXP r))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [graph_tree]) THEN
  SPEC_TAC(`d:num`,`d:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[LT; EMPTY_GSPEC; NSUM_CLAUSES; ADD_CLAUSES; LE] THEN
    SUBGOAL_THEN `{w:A | w IN V /\ graph_distance E v w = 0} = {v}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
      X_GEN_TAC `w:A` THEN EQ_TAC THENL
       [STRIP_TAC THEN
        MP_TAC(ISPECL [`E:(A->bool)->bool`; `v:A`; `w:A`]
          GRAPH_DISTANCE_EQ_0) THEN
        ANTS_TAC THENL [ASM_MESON_TAC[connected_graph]; ASM_MESON_TAC[]];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[GRAPH_DISTANCE_REFL]];
      REWRITE_TAC[HAS_SIZE; FINITE_SING; CARD_SING]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{w:A | w IN V /\ graph_distance E v w <= SUC d} =
    {w | w IN V /\ graph_distance E v w <= d} UNION
    {w | w IN V /\ graph_distance E v w = d + 1}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNION] THEN GEN_TAC THEN
    MATCH_MP_TAC(TAUT `(q <=> r \/ s) ==> (p /\ q <=> p /\ r \/ p /\ s)`) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `{r | r < SUC d} = d INSERT {r | r < d}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT] THEN ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[NSUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
  ONCE_REWRITE_TAC[ARITH_RULE `1 + a + b = (1 + b) + a`] THEN
  MATCH_MP_TAC HAS_SIZE_UNION THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GRAPH_TREE_SPHERE_HAS_SIZE THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_ELIM_THM;
                NOT_IN_EMPTY] THEN GEN_TAC THEN
    MATCH_MP_TAC(TAUT `~(q /\ r) ==> ~((p /\ q) /\ (p /\ r))`) THEN
    ARITH_TAC]);;

(* In such a tree the branch at x1 away from its neighbour x0 has k^r        *)
(* vertices at depth r.                                                      *)
let GRAPH_TREE_BRANCH_HAS_SIZE = prove
 (`!V E x0 x1:A k r.
        graph_tree V E /\ {x0,x1} IN E /\
        (!x. x IN V ==> graph_neighbors E x HAS_SIZE (k + 1))
        ==> {x | x IN V /\ graph_distance E x1 x = r /\
                 graph_distance E x0 x = r + 1} HAS_SIZE (k EXP r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [graph_tree]) THEN
  SUBGOAL_THEN
   `!x y:A. {x,y} IN E ==> x IN V /\ y IN V /\ ~(x = y) /\ {y,x} IN E`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `x:A`; `y:A`]
      SIMPLE_GRAPH_EDGE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[SET_RULE `{a:A,b} = {b,a}`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x0:A) IN V /\ (x1:A) IN V /\ graph_distance E x0 x1 = 1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC SIMPLE_GRAPH_EDGE_DISTANCE THEN
    EXISTS_TAC `V:A->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:A. w IN V ==> graph_reachable E x0 w /\
                                  graph_reachable E x1 w`
  ASSUME_TAC THENL [ASM_SMT_TAC[connected_graph]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:A. w IN V
          ==> graph_distance E x0 w <= graph_distance E x1 w + 1`
  (LABEL_TAC "tri") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`E:(A->bool)->bool`; `x0:A`; `x1:A`; `w:A`]
      GRAPH_DISTANCE_TRIANGLE) THEN
    ASM_SIMP_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`r:num`,`r:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[EXP; ADD_CLAUSES] THEN
    SUBGOAL_THEN
     `{x:A | x IN V /\ graph_distance E x1 x = 0 /\
             graph_distance E x0 x = 1} = {x1}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
      X_GEN_TAC `x:A` THEN EQ_TAC THENL
       [STRIP_TAC THEN
        MP_TAC(ISPECL [`E:(A->bool)->bool`; `x1:A`; `x:A`]
          GRAPH_DISTANCE_EQ_0) THEN
        ASM_SIMP_TAC[] THEN MESON_TAC[];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[GRAPH_DISTANCE_REFL]];
      REWRITE_TAC[HAS_SIZE; FINITE_SING; CARD_SING]];
    ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN
  SUBGOAL_THEN
   `{x:A | x IN V /\ graph_distance E x1 x = SUC r /\
           graph_distance E x0 x = SUC r + 1} =
    UNIONS {{w | w IN graph_neighbors E u /\
                 graph_distance E x1 w = SUC r /\
                 graph_distance E x0 w = SUC r + 1} |
            u | u IN {x | x IN V /\ graph_distance E x1 x = r /\
                          graph_distance E x0 x = r + 1}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNIONS; IN_ELIM_THM; IN_GRAPH_NEIGHBORS] THEN
    X_GEN_TAC `w:A` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `x1:A`; `w:A`;
                     `r:num`] GRAPH_DISTANCE_CLOSER_NEIGHBOUR) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(u:A) IN V /\ {u,w} IN E` STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `graph_distance E x0 (u:A) = r + 1` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `x0:A`; `w:A`;
                       `u:A`] GRAPH_TREE_DISTANCE_EDGE) THEN
        USE_THEN "tri" (fun th -> MP_TAC(MP (SPEC `u:A` th)
          (ASSUME `(u:A) IN V`))) THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      EXISTS_TAC
       `{w:A | {u,w} IN E /\ graph_distance E x1 w = SUC r /\
               graph_distance E x0 w = SUC r + 1}` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [EXISTS_TAC `u:A` THEN ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `t:A->bool` (CONJUNCTS_THEN2
        (X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) MP_TAC)) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_TAC THEN REWRITE_TAC[EXP] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
  MATCH_MP_TAC HAS_SIZE_UNIONS THEN POP_ASSUM(fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [(* a vertex u at depth r has k children: all its neighbours but the    *)
    (* one nearer x0                                                        *)
    X_GEN_TAC `u:A` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `x0:A`; `u:A`;
                   `r:num`] GRAPH_DISTANCE_CLOSER_NEIGHBOUR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `{w:A | w IN graph_neighbors E u /\ graph_distance E x1 w = SUC r /\
             graph_distance E x0 w = SUC r + 1} =
      graph_neighbors E u DELETE y`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DELETE; IN_GRAPH_NEIGHBORS] THEN
      X_GEN_TAC `w:A` THEN EQ_TAC THENL
       [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
        ASM_ARITH_TAC;
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `graph_distance E x0 (w:A) = SUC r + 1` ASSUME_TAC THENL
         [MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `x0:A`; `u:A`;
                         `w:A`] GRAPH_TREE_DISTANCE_EDGE) THEN
          ASM_REWRITE_TAC[] THEN STRIP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
          MATCH_MP_TAC(TAUT `F ==> p`) THEN
          UNDISCH_TAC `~(w:A = y)` THEN REWRITE_TAC[] THEN
          MATCH_MP_TAC GRAPH_TREE_CLOSER_NEIGHBOUR_UNIQUE THEN
          MAP_EVERY EXISTS_TAC [`V:A->bool`; `E:(A->bool)->bool`; `x0:A`;
                                `u:A`] THEN
          ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
          ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `x1:A`; `u:A`;
                       `w:A`] GRAPH_TREE_DISTANCE_EDGE) THEN
        SUBGOAL_THEN `(w:A) IN V` ASSUME_TAC THENL
         [ASM_MESON_TAC[]; ALL_TAC] THEN
        USE_THEN "tri" (fun th -> MP_TAC(MP (SPEC `w:A` th)
          (ASSUME `(w:A) IN V`))) THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `graph_neighbors E (u:A) HAS_SIZE (k + 1)` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[FINITE_DELETE; CARD_DELETE; IN_GRAPH_NEIGHBORS] THEN
    ARITH_TAC;
    (* children of distinct vertices are disjoint *)
    MAP_EVERY X_GEN_TAC [`u:A`; `u':A`] THEN
    REWRITE_TAC[IN_ELIM_THM; DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY;
                IN_GRAPH_NEIGHBORS] THEN
    STRIP_TAC THEN X_GEN_TAC `w:A` THEN STRIP_TAC THEN
    UNDISCH_TAC `~(u:A = u')` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC GRAPH_TREE_CLOSER_NEIGHBOUR_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`V:A->bool`; `E:(A->bool)->bool`; `x1:A`;
                          `w:A`] THEN
    ASM_SIMP_TAC[] THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Neighbours and balls for a finite residue field.                          *)
(* ------------------------------------------------------------------------- *)

(* With q the size of R/(p), the standard vertex has q + 1 neighbours.       *)
let BRUHAT_TITS_STANDARD_NEIGHBOURS_HAS_SIZE = prove
 (`!(R:B ring) (K:A ring) h p.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        FINITE(ring_carrier(quotient_ring R (ideal_generated R {p})))
        ==> graph_neighbors (bruhat_tits_edges (R,K) h)
              (standard_lattice_vertex (R,K) h) HAS_SIZE
            (CARD(ring_carrier(quotient_ring R (ideal_generated R {p}))) +
             1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
  RING_HOMOMORPHISM_CLAUSES_TAC THEN
  ABBREV_TAC
   `n = ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) ((h:B->A) p)` THEN
  ABBREV_TAC
   `s = \t. ring_mat2 ((h:B->A) t) (ring_1 K) (ring_1 K) (ring_0 K)` THEN
  SUBGOAL_THEN
   `(n:A^2^2) IN group_carrier(general_linear_group K) /\
    (!t. t IN ring_carrier R
         ==> (s:B->A^2^2) t IN group_carrier(general_linear_group K))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN EXPAND_TAC "s" THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1] THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_MUL_RZERO;
                 RING_SUB_RZERO; RING_SUB_LZERO; RING_0; RING_1] THEN
    ASM_SIMP_TAC[RING_UNIT_NEG; RING_UNIT_1; FIELD_UNIT] THEN
    ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `n:A^2^2`;
                 `s:B->A^2^2`] BRUHAT_TITS_ADJACENT_STANDARD_VERTEX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "s" THEN REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fix")
   (CONJUNCTS_THEN2 (LABEL_TAC "nb") (CONJUNCTS_THEN2 (LABEL_TAC "eq")
     (LABEL_TAC "ne"))))) THEN
  ABBREV_TAC `std = standard_lattice_vertex (R,K) (h:B->A)` THEN
  SUBGOAL_THEN `std IN lattice_vertices (R,K) (h:B->A)` ASSUME_TAC THENL
   [EXPAND_TAC "std" THEN
    ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `graph_neighbors (bruhat_tits_edges (R,K) h) std =
    lattice_vertex_action K (n:A^2^2) std INSERT
    IMAGE (\t. lattice_vertex_action K
                 (ring_matrix_mul K ((s:B->A^2^2) t) n) std)
          (ring_carrier R)`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_INSERT; IN_IMAGE; IN_GRAPH_NEIGHBORS] THEN
    X_GEN_TAC `y:(A^2->bool)->bool` THEN EQ_TAC THENL
     [DISCH_TAC THEN
      USE_THEN "nb" (fun th -> MP_TAC(MP (SPEC `y:(A^2->bool)->bool` th)
        (ASSUME `{std:(A^2->bool)->bool,y} IN
                 bruhat_tits_edges (R,K) (h:B->A)`))) THEN
      MESON_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
     (X_CHOOSE_THEN `t:B` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `lattice_vertex_action K (ring_matrix_mul K ((s:B->A^2^2) t) n) std =
      lattice_vertex_action K (s t) (lattice_vertex_action K (n:A^2^2) std)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC LATTICE_VERTEX_ACTION_MUL THEN
      MAP_EVERY EXISTS_TAC [`R:B ring`; `h:B->A`] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`general_linear_group K:(A^2^2)group`;
                   `lattice_vertices (R,K) (h:B->A)`;
                   `bruhat_tits_edges (R,K) (h:B->A)`;
                   `lattice_vertex_action (K:A ring)`; `(s:B->A^2^2) t`;
                   `std:(A^2->bool)->bool`;
                   `lattice_vertex_action K (n:A^2^2) std`]
      GRAPH_ACTION_EDGE) THEN
    ASM_SIMP_TAC[GRAPH_ACTION_BRUHAT_TITS_EDGES];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM ADD1; HAS_SIZE_CLAUSES] THEN
  MAP_EVERY EXISTS_TAC
   [`lattice_vertex_action K (n:A^2^2) std`;
    `IMAGE (\t. lattice_vertex_action K
                  (ring_matrix_mul K ((s:B->A^2^2) t) n) std)
           (ring_carrier R)`] THEN
  REWRITE_TAC[IN_IMAGE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(INST_TYPE [`:B`,`:A`; `:(A^2->bool)->bool`,`:B`;
                            `:B->bool`,`:C`] HAS_SIZE_IMAGE_SAME_FIBRES) THEN
    EXISTS_TAC `ring_coset R (ideal_generated R {p:B})` THEN
    ASM_SIMP_TAC[RING_COSETS_HAS_SIZE; RING_IDEAL_IDEAL_GENERATED] THEN
    MAP_EVERY X_GEN_TAC [`t:B`; `t':B`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_COSET_EQ; RING_IDEAL_IDEAL_GENERATED;
                 IN_IDEAL_GENERATED_SING_EQ];
    ASM_SMT_TAC[]]);;

(* Every vertex has q + 1 neighbours.                                        *)
let BRUHAT_TITS_NEIGHBOURS_HAS_SIZE = prove
 (`!(R:B ring) (K:A ring) h p x.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
        x IN lattice_vertices (R,K) h
        ==> graph_neighbors (bruhat_tits_edges (R,K) h) x HAS_SIZE
            (CARD(ring_carrier(quotient_ring R (ideal_generated R {p}))) +
             1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `x:(A^2->bool)->bool`]
    EXISTS_LATTICE_VERTEX_ACTION_STANDARD_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
    (SUBST1_TAC o SYM))) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
    GRAPH_ACTION_BRUHAT_TITS_EDGES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [graph_action]) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
    SIMPLE_GRAPH_BRUHAT_TITS_EDGES) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `standard_lattice_vertex (R,K) (h:B->A) IN lattice_vertices (R,K) h`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES]; ALL_TAC] THEN
  SUBGOAL_THEN
   `graph_neighbors (bruhat_tits_edges (R,K) h)
      (lattice_vertex_action K (g:A^2^2) (standard_lattice_vertex (R,K) h)) =
    IMAGE (lattice_vertex_action K g)
      (graph_neighbors (bruhat_tits_edges (R,K) (h:B->A))
        (standard_lattice_vertex (R,K) h))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_IMAGE; IN_GRAPH_NEIGHBORS] THEN
    X_GEN_TAC `y:(A^2->bool)->bool` THEN EQ_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`lattice_vertices (R,K) (h:B->A)`;
                     `bruhat_tits_edges (R,K) (h:B->A)`;
                     `lattice_vertex_action K (g:A^2^2)
                        (standard_lattice_vertex (R,K) (h:B->A))`;
                     `y:(A^2->bool)->bool`] SIMPLE_GRAPH_EDGE) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`general_linear_group K:(A^2^2)group`;
                     `lattice_vertices (R,K) (h:B->A)`;
                     `lattice_vertex_action (K:A ring)`; `g:A^2^2`;
                     `y:(A^2->bool)->bool`] GROUP_ACTION_RINV) THEN
      MP_TAC(ISPECL [`general_linear_group K:(A^2^2)group`;
                     `lattice_vertices (R,K) (h:B->A)`;
                     `lattice_vertex_action (K:A ring)`; `g:A^2^2`;
                     `standard_lattice_vertex (R,K) (h:B->A)`]
        GROUP_ACTION_LINV) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
      EXISTS_TAC
       `lattice_vertex_action K (group_inv(general_linear_group K) g)
          (y:(A^2->bool)->bool)` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`general_linear_group K:(A^2^2)group`;
                     `lattice_vertices (R,K) (h:B->A)`;
                     `bruhat_tits_edges (R,K) (h:B->A)`;
                     `lattice_vertex_action (K:A ring)`;
                     `group_inv(general_linear_group K) (g:A^2^2)`;
                     `lattice_vertex_action K (g:A^2^2)
                        (standard_lattice_vertex (R,K) (h:B->A))`;
                     `y:(A^2->bool)->bool`] GRAPH_ACTION_EDGE) THEN
      ASM_SIMP_TAC[GROUP_INV];
      DISCH_THEN(X_CHOOSE_THEN `z:(A^2->bool)->bool`
        (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      MATCH_MP_TAC GRAPH_ACTION_EDGE THEN
      MAP_EVERY EXISTS_TAC [`general_linear_group K:(A^2^2)group`;
                            `lattice_vertices (R,K) (h:B->A)`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
  ASM_SIMP_TAC[BRUHAT_TITS_STANDARD_NEIGHBOURS_HAS_SIZE] THEN
  REWRITE_TAC[IN_GRAPH_NEIGHBORS] THEN
  MAP_EVERY X_GEN_TAC [`y:(A^2->bool)->bool`; `z:(A^2->bool)->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(INST [`y:(A^2->bool)->bool`,`x:(A^2->bool)->bool`;
               `z:(A^2->bool)->bool`,`y:(A^2->bool)->bool`]
   (ISPECL [`general_linear_group K:(A^2^2)group`;
            `lattice_vertices (R,K) (h:B->A)`;
            `lattice_vertex_action (K:A ring)`] GROUP_ACTION_INJECTIVE)) THEN
  MAP_EVERY (fun t ->
    MP_TAC(ISPECL [`lattice_vertices (R,K) (h:B->A)`;
                   `bruhat_tits_edges (R,K) (h:B->A)`;
                   `standard_lattice_vertex (R,K) (h:B->A)`; t]
      SIMPLE_GRAPH_EDGE))
   [`y:(A^2->bool)->bool`; `z:(A^2->bool)->bool`] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* The vertices within d of v are finite, 1 + sum_{r < d} (q + 1) q^r of     *)
(* them.                                                                     *)
let LATTICE_VERTEX_WITHIN_FINITE_CARD = prove
 (`!(R:B ring) (K:A ring) h p v d.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
        v IN lattice_vertices (R,K) h
        ==> FINITE {w | w IN lattice_vertices (R,K) h /\
                        lattice_vertex_within (R,K) h (h p) d v w} /\
            CARD {w | w IN lattice_vertices (R,K) h /\
                      lattice_vertex_within (R,K) h (h p) d v w} =
            1 + nsum {r | r < d}
                  (\r. (CARD(ring_carrier
                          (quotient_ring R (ideal_generated R {p}))) + 1) *
                       CARD(ring_carrier
                          (quotient_ring R (ideal_generated R {p}))) EXP r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{w | w IN lattice_vertices (R,K) h /\
         lattice_vertex_within (R,K) (h:B->A) (h p) d v w} =
    {w | w IN lattice_vertices (R,K) h /\
         graph_distance (bruhat_tits_edges (R,K) h) v w <= d}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `w:(A^2->bool)->bool` THEN
    ASM_CASES_TAC
     `(w:(A^2->bool)->bool) IN lattice_vertices (R,K) (h:B->A)` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LATTICE_VERTEX_WITHIN_EQ_DISTANCE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM HAS_SIZE] THEN
  MATCH_MP_TAC GRAPH_TREE_BALL_HAS_SIZE THEN
  ASM_SIMP_TAC[BRUHAT_TITS_TREE] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BRUHAT_TITS_NEIGHBOURS_HAS_SIZE THEN
  ASM_REWRITE_TAC[]);;
