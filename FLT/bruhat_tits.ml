(* ========================================================================= *)
(* The Bruhat-Tits tree of a discrete valuation ring R with field of         *)
(* fractions K is a tree: the theorems BRUHAT_TITS_TREE and                  *)
(* BRUHAT_TITS_TREE_CONNECTED_AND_COLORABLE_2; with the lattice-tree         *)
(* theorems FULL_LATTICE_TRIANGULAR and                                      *)
(* EXISTS_LATTICE_VERTEX_ACTION_STANDARD_EQ.                                 *)
(*                                                                           *)
(* Representation: as in FLT/lattice_tree.ml, with the vertices              *)
(* lattice_vertices (R,K) h, the edges bruhat_tits_edges (R,K) h and         *)
(* graph_tree of FLT/graphs.ml. A discrete valuation ring R with field       *)
(* of fractions K is DVR R /\ field_of_fractions (R,K) h; a uniformizer is   *)
(* an irreducible p of R, with the valuation dedekind_valuation (R,K) h      *)
(* (ideal_generated R {p}) of ANT/dedekind_valuation.ml; the integer power   *)
(* (h p)^n is group_zpow (unit_group K) (h p) n; connected means a nonempty  *)
(* connected graph.                                                          *)
(*                                                                           *)
(* Method (no new constants). For a full lattice L, the x-axis part {v$1 | v *)
(* IN L /\ v$2 = 0} and the second projection IMAGE (\v. v$2) L are          *)
(* R-multiples R s and R t (FULL_LATTICE_MULTIPLES). The parent of L, L +    *)
(* (1/p)(L meet (K x 0)), written {u | ?v w. v IN L /\ w IN L /\ w$2 = 0 /\  *)
(* u$2 = v$2 /\ w$1 = h p (u$1 - v$1)}, is full and adjacent to L, with      *)
(* x-axis part R(s/p) and second projection R t. The degree v(s) - v(t) is a *)
(* function of the vertex and drops by one from a vertex to its parent;      *)
(* adjacent lattices are a lattice and its parent, up to the factor p        *)
(* (ADJACENT_LATTICE_PARENT_CASES); iterated parents of two lattices with    *)
(* the same second projection meet (LATTICE_PARENT_ITER_MEET). A graph with  *)
(* such a parent map is a tree (GRAPH_TREE_PARENT).                          *)
(*                                                                           *)
(* Uses: ANT/dedekind_valuation.ml (DVRs and valuations), Library/iter.ml    *)
(* (ITER), Library/ring_groups.ml (unit_group), FLT/lattice_tree.ml.         *)
(*                                                                           *)
(* The tactics                                                               *)
(* RING_HOMOMORPHISM_CLAUSES_TAC and RING_IDENTITY_TAC are local helpers.    *)
(* ========================================================================= *)
(* Pruned for this repository: 55 of the 58 theorems of this file are kept.  *)

needs "Library/iter.ml";;
needs "Library/ring_groups.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "FLT/lattice_tree.ml";;
needs "Library/dickson.ml";;

(* ------------------------------------------------------------------------- *)
(* Two local tactics.                                                        *)
(* ------------------------------------------------------------------------- *)

(* The clauses of an assumption ring_homomorphism(r,k) f as assumptions, the *)
(* carrier clause as !x. x IN ring_carrier r ==> f x IN ring_carrier k.      *)
let RING_HOMOMORPHISM_CLAUSES_TAC =
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] o
    check (can (term_match []
      `ring_homomorphism(r:B ring,k:A ring) (f:B->A)`) o concl));;

(* A goal that is a ring identity, by RING_RULE, with the carrier conditions *)
(* of its atoms from the assumptions.                                        *)
let RING_IDENTITY_TAC : tactic =
  W(fun (asl,w) ->
    let th = RING_RULE w in
    MATCH_ACCEPT_TAC th ORELSE
    (MATCH_MP_TAC th THEN ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD;
                                       RING_SUB; RING_MUL]));;

(* ------------------------------------------------------------------------- *)
(* Trees from a parent map.                                                  *)
(* ------------------------------------------------------------------------- *)

(* An integer function on {0,...,n-1} has a maximum.                         *)
let NUMSEG_LT_INT_MAX = prove
 (`!n (g:num->int). ~(n = 0) ==> ?i. i < n /\ !j. j < n ==> g j <= g i`,
  INDUCT_TAC THEN REWRITE_TAC[NOT_SUC] THEN GEN_TAC THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `0` THEN
    REWRITE_TAC[ARITH_RULE `j < SUC 0 <=> j = 0`] THEN
    SIMP_TAC[INT_LE_REFL; ARITH];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:num->int`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `(g:num->int) i <= g n` THENL
   [EXISTS_TAC `n:num`; EXISTS_TAC `i:num`] THEN
  REWRITE_TAC[ARITH_RULE `j < SUC n <=> j < n \/ j = n`] THEN
  ASM_SIMP_TAC[ARITH_RULE `i < n ==> i < SUC n`; LT] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[INT_LE_REFL] THEN
  ASM_MESON_TAC[INT_LE_TRANS; INT_NOT_LE; INT_LT_IMP_LE]);;

(* A graph with a parent map f, lowering an integer depth d by one, in which *)
(* every edge joins a vertex to its parent and any two vertices have a       *)
(* common ancestor, is a tree.                                               *)
let GRAPH_TREE_PARENT = prove
 (`!V E (f:A->A) (d:A->int).
        simple_graph V E /\ ~(V = {}) /\
        (!x. x IN V ==> f x IN V /\ {x,f x} IN E /\ d(f x) = d x - &1) /\
        (!x y. {x,y} IN E ==> y = f x \/ x = f y) /\
        (!x y. x IN V /\ y IN V ==> ?m n. ITER m f x = ITER n f y)
        ==> graph_tree V E`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[graph_tree] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[connected_graph] THEN
    MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!k x:A. x IN V ==> ITER k f x IN V /\ graph_reachable E x (ITER k f x)`
    ASSUME_TAC THENL
     [INDUCT_TAC THEN REWRITE_TAC[ITER; GRAPH_REACHABLE_REFL] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC GRAPH_REACHABLE_TRANS THEN
      EXISTS_TAC `ITER k (f:A->A) x` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC GRAPH_EDGE_IMP_REACHABLE THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`u:A`; `v:A`]) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_TAC `n:num`)) THEN
    MATCH_MP_TAC GRAPH_REACHABLE_TRANS THEN
    EXISTS_TAC `ITER m (f:A->A) u` THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC GRAPH_REACHABLE_SYM THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`q:num->A`; `n:num`] THEN
  REWRITE_TAC[simple_graph_cycle; cyclic_edges; cyclic_indices; SUBSET;
              FORALL_IN_IMAGE; IN_ELIM_THM; INJ; IN_UNIV] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`n:num`; `\i. (d:A->int)((q:num->A) i)`]
    NUMSEG_LT_INT_MAX) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?j k. j < n /\ k < n /\ ~(j = k) /\ (i + 1) MOD n = j /\
          (k + 1) MOD n = (i:num)`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `i = 0` THENL
     [MAP_EVERY EXISTS_TAC [`1`; `n - 1`] THEN
      ASM_SIMP_TAC[ARITH_RULE `3 <= n ==> n - 1 + 1 = n`; MOD_REFL;
                   ARITH_RULE `3 <= n ==> ~(n = 0)`; MOD_LT;
                   ARITH_RULE `3 <= n ==> 0 + 1 < n`] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `i + 1 = n` THENL
     [MAP_EVERY EXISTS_TAC [`0`; `i - 1`] THEN
      ASM_SIMP_TAC[MOD_REFL; ARITH_RULE `3 <= n ==> ~(n = 0)`] THEN
      ASM_SIMP_TAC[ARITH_RULE `~(i = 0) ==> i - 1 + 1 = i`; MOD_LT] THEN
      ASM_ARITH_TAC;
      MAP_EVERY EXISTS_TAC [`i + 1`; `i - 1`] THEN
      ASM_SIMP_TAC[ARITH_RULE `~(i = 0) ==> i - 1 + 1 = i`; MOD_LT;
                   ARITH_RULE `i < n /\ ~(i + 1 = n) ==> i + 1 < n`] THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. {(q:num->A) i,y} IN E /\ (d:A->int) y <= d(q i) ==> y = f(q i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `(q:num->A) i`; `y:A`]
      SIMPLE_GRAPH_EDGE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC `!x y:A. {x,y} IN E ==> y = f x \/ x = f y` THEN
    DISCH_THEN(MP_TAC o SPECL [`(q:num->A) i`; `y:A`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC ASSUME_TAC) THEN
    MATCH_MP_TAC(TAUT `F ==> p`) THEN
    UNDISCH_TAC `(d:A->int) y <= d((q:num->A) i)` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `!x:A. x IN V
            ==> f x IN V /\ {x,f x} IN E /\ (d:A->int)(f x) = d x - &1` THEN
    DISCH_THEN(MP_TAC o SPEC `y:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2 th)]) THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `{(q:num->A) i,q j} IN E /\ {q i,q k} IN E`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `!x. x < n ==> {(q:num->A) x,q((x + 1) MOD n)} IN E` THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPEC `i:num` th) THEN MP_TAC(SPEC `k:num` th)) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[INSERT_AC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(q:num->A) j = f(q i) /\ q k = f(q i)` MP_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A uniformizer of a DVR and its valuation on K; the R-submodules of K.     *)
(* ------------------------------------------------------------------------- *)

(* Two uniformizers differ by a unit.                                        *)
let DVR_IRREDUCIBLE_ASSOCIATES = prove
 (`!(R:B ring) p w.
        DVR R /\ ring_irreducible R p /\ ring_irreducible R w
        ==> ?u. ring_unit R u /\ w = ring_mul R p u`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DVR]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [PID]) THEN
  SUBGOAL_THEN `ideal_generated R {p:B} = ideal_generated R {w}` MP_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      REWRITE_RULE[EXISTS_UNIQUE_THM] o GEN_REWRITE_RULE I [local_ring]) THEN
    ASM_MESON_TAC[RING_IRREDUCIBLE_EQ_MAXIMAL_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier R /\ w IN ring_carrier R`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ring_irreducible]; ALL_TAC] THEN
  ASM_SIMP_TAC[IDEALS_GENERATED_SING_EQ; INTEGRAL_DOMAIN_ASSOCIATES] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_INV) THEN
  EXISTS_TAC `ring_inv R u:B` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL_RINV; RING_INV; RING_MUL_RID;
               RING_UNIT_IN_CARRIER]);;

(* Every integer is a value.                                                 *)
let DVR_VALUATION_EXISTS = prove
 (`!(R:B ring) (K:A ring) h p (m:int).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p
        ==> ?c. c IN ring_carrier K /\ ~(c = ring_0 K) /\
                dedekind_valuation (R,K) h (ideal_generated R {p}) c = m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    DVR_UNIFORMIZER_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
  SUBGOAL_THEN `(h:B->A) p IN ring_carrier K /\ ~(h p = ring_0 K)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. ~(ring_pow K ((h:B->A) p) n = ring_0 K)` ASSUME_TAC THENL
   [GEN_TAC THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `n:num` SUBST1_TAC) (SPEC `m:int` INT_IMAGE)
  THENL
   [EXISTS_TAC `ring_pow K ((h:B->A) p) n`;
    EXISTS_TAC `ring_inv K (ring_pow K ((h:B->A) p) n)`] THEN
  ASM_SIMP_TAC[RING_POW; RING_INV; FIELD_INV_EQ_0; DEDEKIND_VALUATION_INV;
               DEDEKIND_VALUATION_POW; INT_MUL_RID]);;

let DVR_IN_IMAGE_VALUATION = prove
 (`!(R:B ring) (K:A ring) h p x.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        x IN ring_carrier K
        ==> (x IN IMAGE h (ring_carrier R) <=>
             x = ring_0 K \/
             &0 <= dedekind_valuation (R,K) h (ideal_generated R {p}) x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    DVR_UNIFORMIZER_VALUATION) THEN
  ASM_SIMP_TAC[]);;

(* The R-multiples of a nonzero y in K are 0 and the x with v y <= v x.      *)
let DVR_BALL_MULTIPLES = prove
 (`!(R:B ring) (K:A ring) h p y.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        y IN ring_carrier K /\ ~(y = ring_0 K)
        ==> {x | x IN ring_carrier K /\
                 (x = ring_0 K \/
                  dedekind_valuation (R,K) h (ideal_generated R {p}) y <=
                  dedekind_valuation (R,K) h (ideal_generated R {p}) x)} =
            IMAGE (\r. ring_mul K (h r) y) (ring_carrier R)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    DVR_UNIFORMIZER_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  RING_HOMOMORPHISM_CLAUSES_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:A` THEN
  REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_CASES_TAC `x = ring_0 K:A` THENL
     [DISCH_THEN(K ALL_TAC) THEN EXISTS_TAC `ring_0 R:B` THEN
      ASM_SIMP_TAC[RING_0; RING_MUL_LZERO];
      ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
    SUBGOAL_THEN `ring_div K x y IN IMAGE (h:B->A) (ring_carrier R)`
    MP_TAC THENL
     [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
                     `ring_div K x y:A`] DVR_IN_IMAGE_VALUATION) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_DIV]; DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[DEDEKIND_VALUATION_DIV; FIELD_DIV_EQ_0] THEN
      ASM_ARITH_TAC;
      REWRITE_TAC[IN_IMAGE] THEN MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `r:B` THEN DISCH_THEN(CONJUNCTS_THEN2
        (SUBST1_TAC o SYM) ASSUME_TAC) THEN
      ASM_REWRITE_TAC[ring_div] THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
                   RING_MUL_RID]];
    DISCH_THEN(X_CHOOSE_THEN `r:B` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    ASM_CASES_TAC `r = ring_0 R:B` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO] THEN DISJ2_TAC THEN
    SUBGOAL_THEN `(h:B->A) r IN ring_carrier K /\ ~(h r = ring_0 K)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0];
      ALL_TAC] THEN
    ASM_SIMP_TAC[DEDEKIND_VALUATION_MUL] THEN
    MATCH_MP_TAC(INT_ARITH `&0 <= a ==> y <= a + y:int`) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `(h:B->A) r`]
      DVR_IN_IMAGE_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p ==> (p <=> q) ==> q`) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]]);;

(* An R-submodule of K, nonzero, with values bounded below, is the set of    *)
(* multiples of one of its elements.                                         *)
let DVR_BALL_SUBMODULE = prove
 (`!(R:B ring) (K:A ring) h p J.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        J SUBSET ring_carrier K /\
        (!r x. r IN ring_carrier R /\ x IN J ==> ring_mul K (h r) x IN J) /\
        ~(J SUBSET {ring_0 K}) /\
        (?m. !x. x IN J /\ ~(x = ring_0 K)
                 ==> m <= dedekind_valuation (R,K) h (ideal_generated R {p}) x)
        ==> ?y. y IN J /\ ~(y = ring_0 K) /\
                J = {x | x IN ring_carrier K /\
                         (x = ring_0 K \/
                          dedekind_valuation (R,K) h (ideal_generated R {p}) y
                          <= dedekind_valuation (R,K) h (ideal_generated R {p})
                               x)}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
      (X_CHOOSE_TAC `m:int`))))))) THEN
  REWRITE_TAC[SUBSET; IN_SING; NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(fst(EQ_IMP_RULE(BETA_RULE(INST
   [`\d. ?y:A. y IN J /\ ~(y = ring_0 K) /\
             dedekind_valuation (R,K) h (ideal_generated R {p:B}) y - m = d`,
    `P:int->bool`] INT_WOP)))) THEN
  ANTS_TAC THENL
   [EXISTS_TAC
     `dedekind_valuation (R,K) h (ideal_generated R {p:B}) (x0:A) - m` THEN
    CONJ_TAC THENL [ALL_TAC; EXISTS_TAC `x0:A` THEN ASM_REWRITE_TAC[]] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x0:A`) THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d0:int` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) ASSUME_TAC))) THEN
  EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier K` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `z = ring_0 K:A` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `dedekind_valuation (R,K) h (ideal_generated R {p:B}) (z:A) - m`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ALL_TAC; EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[]] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `z:A`) THEN ASM_REWRITE_TAC[] THEN
      INT_ARITH_TAC;
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN INT_ARITH_TAC];
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `y:A`]
      DVR_BALL_MULTIPLES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]]);;

let DVR_BALL_EQ = prove
 (`!(R:B ring) (K:A ring) h p a b.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p
        ==> ({x | x IN ring_carrier K /\
                  (x = ring_0 K \/
                   a <= dedekind_valuation (R,K) h (ideal_generated R {p}) x)} =
             {x | x IN ring_carrier K /\
                  (x = ring_0 K \/
                   b <= dedekind_valuation (R,K) h (ideal_generated R {p})
                          x)} <=>
             a = b)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN
  REWRITE_TAC[GSYM INT_LE_ANTISYM; EXTENSION; IN_ELIM_THM] THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `b:int`]
      DVR_VALUATION_EXISTS);
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `a:int`]
      DVR_VALUATION_EXISTS)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:A`) THEN ASM_REWRITE_TAC[INT_LE_REFL]);;

let RING_MULTIPLES_CLOSED = prove
 (`!(R:B ring) (K:A ring) h c.
        ring_homomorphism(R,K) h /\ c IN ring_carrier K
        ==> IMAGE (\r. ring_mul K (h r) c) (ring_carrier R) SUBSET
            ring_carrier K /\
            ring_0 K IN IMAGE (\r. ring_mul K (h r) c) (ring_carrier R) /\
            (!x. x IN IMAGE (\r. ring_mul K (h r) c) (ring_carrier R)
                 ==> ring_neg K x IN
                     IMAGE (\r. ring_mul K (h r) c) (ring_carrier R)) /\
            (!x y. x IN IMAGE (\r. ring_mul K (h r) c) (ring_carrier R) /\
                   y IN IMAGE (\r. ring_mul K (h r) c) (ring_carrier R)
                   ==> ring_add K x y IN
                       IMAGE (\r. ring_mul K (h r) c) (ring_carrier R)) /\
            (!s x. s IN ring_carrier R /\
                   x IN IMAGE (\r. ring_mul K (h r) c) (ring_carrier R)
                   ==> ring_mul K (h s) x IN
                       IMAGE (\r. ring_mul K (h r) c) (ring_carrier R))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN RING_HOMOMORPHISM_CLAUSES_TAC THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REWRITE_TAC[IN_IMAGE] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MUL];
    EXISTS_TAC `ring_0 R:B` THEN ASM_SIMP_TAC[RING_0; RING_MUL_LZERO];
    X_GEN_TAC `r:B` THEN DISCH_TAC THEN EXISTS_TAC `ring_neg R r:B` THEN
    ASM_SIMP_TAC[RING_NEG; RING_MUL_LNEG];
    X_GEN_TAC `r:B` THEN DISCH_TAC THEN X_GEN_TAC `r':B` THEN DISCH_TAC THEN
    EXISTS_TAC `ring_add R r r':B` THEN
    ASM_SIMP_TAC[RING_ADD; RING_ADD_RDISTRIB];
    X_GEN_TAC `s:B` THEN DISCH_TAC THEN X_GEN_TAC `r:B` THEN DISCH_TAC THEN
    EXISTS_TAC `ring_mul R s r:B` THEN
    ASM_SIMP_TAC[RING_MUL; RING_MUL_ASSOC]]);;

(* The balls {x | x = 0 \/ m <= v x} are R-submodules.                       *)
let DVR_BALL_CLOSED = prove
 (`!(R:B ring) (K:A ring) h p m.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p
        ==> ring_0 K IN
            {x | x IN ring_carrier K /\
                 (x = ring_0 K \/
                  m <= dedekind_valuation (R,K) h (ideal_generated R {p}) x)} /\
            (!x. x IN
                 {x | x IN ring_carrier K /\
                      (x = ring_0 K \/
                       m <= dedekind_valuation (R,K) h (ideal_generated R {p})
                              x)}
                 ==> ring_neg K x IN
                     {x | x IN ring_carrier K /\
                          (x = ring_0 K \/
                           m <= dedekind_valuation (R,K) h
                                  (ideal_generated R {p}) x)}) /\
            (!x y. x IN
                   {x | x IN ring_carrier K /\
                        (x = ring_0 K \/
                         m <= dedekind_valuation (R,K) h
                                (ideal_generated R {p}) x)} /\
                   y IN
                   {x | x IN ring_carrier K /\
                        (x = ring_0 K \/
                         m <= dedekind_valuation (R,K) h
                                (ideal_generated R {p}) x)}
                   ==> ring_add K x y IN
                       {x | x IN ring_carrier K /\
                            (x = ring_0 K \/
                             m <= dedekind_valuation (R,K) h
                                    (ideal_generated R {p}) x)}) /\
            (!r x. r IN ring_carrier R /\
                   x IN
                   {x | x IN ring_carrier K /\
                        (x = ring_0 K \/
                         m <= dedekind_valuation (R,K) h
                                (ideal_generated R {p}) x)}
                   ==> ring_mul K (h r) x IN
                       {x | x IN ring_carrier K /\
                            (x = ring_0 K \/
                             m <= dedekind_valuation (R,K) h
                                    (ideal_generated R {p}) x)})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `m:int`]
    DVR_VALUATION_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `c:A`]
    DVR_BALL_MULTIPLES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `c:A`]
    RING_MULTIPLES_CLOSED) THEN
  ASM_SIMP_TAC[FIELD_OF_FRACTIONS_IMP_MONOMORPHISM]);;

let DVR_MULTIPLES_EQ_VALUATION = prove
 (`!(R:B ring) (K:A ring) h p s s'.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        s IN ring_carrier K /\ ~(s = ring_0 K) /\
        s' IN ring_carrier K /\ ~(s' = ring_0 K)
        ==> (IMAGE (\r. ring_mul K (h r) s) (ring_carrier R) =
             IMAGE (\r. ring_mul K (h r) s') (ring_carrier R) <=>
             dedekind_valuation (R,K) h (ideal_generated R {p}) s =
             dedekind_valuation (R,K) h (ideal_generated R {p}) s')`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `s:A`]
    DVR_BALL_MULTIPLES) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `s':A`]
    DVR_BALL_MULTIPLES) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC DVR_BALL_EQ THEN ASM_REWRITE_TAC[]);;

let DVR_NONUNIT_MULTIPLE = prove
 (`!(R:B ring) p r.
        DVR R /\ ring_irreducible R p /\ r IN ring_carrier R /\
        ~(ring_unit R r)
        ==> ?r'. r' IN ring_carrier R /\ r = ring_mul R p r'`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DVR]) THEN
  SUBGOAL_THEN `maximal_ideal R (ideal_generated R {p:B})` MP_TAC THENL
   [ASM_MESON_TAC[RING_IRREDUCIBLE_EQ_MAXIMAL_IDEAL]; ALL_TAC] THEN
  ASM_SIMP_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS] THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier R` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_irreducible]; ALL_TAC] THEN
  ASM_SIMP_TAC[IDEAL_GENERATED_SING] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `r:B`) THEN ASM_REWRITE_TAC[ring_divides] THEN
  MESON_TAC[]);;

(* An R-submodule between R(p a) and R a is one of them.                     *)
let DVR_MULTIPLES_BETWEEN = prove
 (`!(R:B ring) (K:A ring) h p J a.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        a IN ring_carrier K /\
        (!r x. r IN ring_carrier R /\ x IN J ==> ring_mul K (h r) x IN J) /\
        IMAGE (\r. ring_mul K (h r) (ring_mul K (h p) a)) (ring_carrier R)
        SUBSET J /\
        J SUBSET IMAGE (\r. ring_mul K (h r) a) (ring_carrier R)
        ==> J = IMAGE (\r. ring_mul K (h r) (ring_mul K (h p) a))
                      (ring_carrier R) \/
            J = IMAGE (\r. ring_mul K (h r) a) (ring_carrier R)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  RING_HOMOMORPHISM_CLAUSES_TAC THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier R /\ (h:B->A) p IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_irreducible]; ALL_TAC] THEN
  ASM_CASES_TAC `(a:A) IN J` THENL
   [DISJ2_TAC THEN ASM_REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    DISJ1_TAC THEN ASM_REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ]] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN IMAGE (\r. ring_mul K ((h:B->A) r) a)
                                (ring_carrier R)`
  MP_TAC THENL [ASM SET_TAC[]; REWRITE_TAC[IN_IMAGE]] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:B` STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `ring_unit R (r:B)` THENL
   [SUBGOAL_THEN `(a:A) IN J` (fun th -> ASM_SMT_TAC[th]) THEN
    SUBGOAL_THEN `a = ring_mul K ((h:B->A) (ring_inv R r)) x`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_mul R (ring_inv R r) r = ring_1 R /\
                    ring_inv R (r:B) IN ring_carrier R`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_MUL_LINV; RING_INV]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul K ((h:B->A) (ring_inv R r)) (h r) = ring_1 K /\
        h (ring_inv R r) IN ring_carrier K /\ h r IN ring_carrier K`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC
       `ring_mul K ((h:B->A) (ring_inv R r)) (h r) = ring_1 K` THEN
      MATCH_MP_TAC(RING_RULE
       `ring_mul (K:A ring) ir hr = ring_1 K
        ==> a = ring_mul K ir (ring_mul K hr a)`) THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_INV]];
    MP_TAC(ISPECL [`R:B ring`; `p:B`; `r:B`] DVR_NONUNIT_MULTIPLE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r':B` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `r':B` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (K:A ring) (ring_mul K hp hr) a =
      ring_mul K hr (ring_mul K hp a)`) THEN
    ASM_SIMP_TAC[]]);;

let RING_MONOMORPHISM_NOT_UNIT = prove
 (`!(R:B ring) (K:A ring) h p r.
        ring_monomorphism(R,K) h /\ p IN ring_carrier R /\ ~(ring_unit R p) /\
        r IN ring_carrier R
        ==> ~(ring_mul K (h r) (h p) = ring_1 K)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  RING_HOMOMORPHISM_CLAUSES_TAC THEN
  UNDISCH_TAC `~ring_unit R (p:B)` THEN REWRITE_TAC[ring_unit] THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `r:B` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL; RING_1] THEN
  ASM_MESON_TAC[RING_MUL_SYM]);;

let RING_MULTIPLES_SCALE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) c s.
        ring_homomorphism(R,K) h /\ c IN ring_carrier K /\ s IN ring_carrier K
        ==> IMAGE (ring_mul K c)
                  (IMAGE (\r. ring_mul K (h r) s) (ring_carrier R)) =
            IMAGE (\r. ring_mul K (h r) (ring_mul K c s)) (ring_carrier R)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM IMAGE_o] THEN
  MATCH_MP_TAC IMAGE_EQ THEN X_GEN_TAC `r:B` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  SUBGOAL_THEN `(h:B->A) r IN ring_carrier K` MP_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SPEC_TAC(`(h:B->A) r`,`a:A`) THEN GEN_TAC THEN DISCH_TAC THEN
  RING_IDENTITY_TAC);;

(* Integer powers of h p, in the unit group of K, and their values.          *)
let DVR_ZPOW_UNIFORMIZER = prove
 (`!(R:B ring) (K:A ring) h p n.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p
        ==> group_zpow (unit_group K) (h p) n IN ring_carrier K /\
            ~(group_zpow (unit_group K) (h p) n = ring_0 K) /\
            dedekind_valuation (R,K) h (ideal_generated R {p})
              (group_zpow (unit_group K) (h p) n) = n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    DVR_UNIFORMIZER_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:B->A) p IN ring_carrier K /\ ~(h p = ring_0 K)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:B->A) p IN group_carrier(unit_group K)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN `!m. ring_pow K ((h:B->A) p) m IN ring_carrier K /\
                    ~(ring_pow K (h p) m = ring_0 K)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0]; ALL_TAC] THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC) (SPEC `n:int` INT_IMAGE)
  THEN ASM_SIMP_TAC[GROUP_NPOW; GROUP_ZPOW_NEG; UNIT_GROUP_POW; UNIT_GROUP] THEN
  ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; DEDEKIND_VALUATION_INV;
               DEDEKIND_VALUATION_POW; INT_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* Vectors, 2x2 matrices and submodules of K^2.                              *)
(* ------------------------------------------------------------------------- *)

let SUBMODULE_LATTICE_MODULE_ALT = prove
 (`!(R:B ring) (K:A ring) (h:B->A) L.
        submodule R (lattice_module (R,K) h) L <=>
        (!v. v IN L ==> ring_vector K v) /\
        (lambda i. ring_0 K):A^2 IN L /\
        (!v. v IN L ==> (lambda i. ring_neg K (v$i)):A^2 IN L) /\
        (!v w. v IN L /\ w IN L
               ==> (lambda i. ring_add K (v$i) (w$i)):A^2 IN L) /\
        (!r v. r IN ring_carrier R /\ v IN L
               ==> (lambda i. ring_mul K (h r) (v$i)):A^2 IN L)`,
  REWRITE_TAC[submodule; lattice_module; subgroup_of; RING_VECTOR_GROUP;
              SUBSET; IN_ELIM_THM] THEN
  SMT_TAC[]);;

let LAMBDA_2_COMPONENTS = prove
 (`!f:num->A. ((lambda i. f i):A^2)$1 = f 1 /\ ((lambda i. f i):A^2)$2 = f 2`,
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH]);;

let SUBMODULE_RING_VECTOR_MODULE_2 = prove
 (`!(K:A ring) (T:A^2->bool).
        submodule K (ring_vector_module K) T <=>
        (!v. v IN T ==> ring_vector K v) /\
        (lambda i. ring_0 K):A^2 IN T /\
        (!v. v IN T ==> (lambda i. ring_neg K (v$i)):A^2 IN T) /\
        (!v w. v IN T /\ w IN T
               ==> (lambda i. ring_add K (v$i) (w$i)):A^2 IN T) /\
        (!c v. c IN ring_carrier K /\ v IN T
               ==> (lambda i. ring_mul K c (v$i)):A^2 IN T)`,
  REWRITE_TAC[submodule; ring_vector_module; subgroup_of; RING_VECTOR_GROUP;
              SUBSET; IN_ELIM_THM] THEN
  SMT_TAC[]);;

(* R-linear combinations of two vectors of an R-submodule of K^2.            *)
let LATTICE_SUBMODULE_COMBINATION = prove
 (`!(R:B ring) (K:A ring) (h:B->A) L a b v w.
        submodule R (lattice_module (R,K) h) L /\
        a IN ring_carrier R /\ b IN ring_carrier R /\ v IN L /\ w IN L
        ==> (lambda i. ring_add K (ring_mul K (h a) (v$i))
                                  (ring_mul K (h b) (w$i))):A^2 IN L`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUBMODULE_LATTICE_MODULE_ALT] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(lambda i. ring_add K
       (((lambda i. ring_mul K ((h:B->A) a) ((v:A^2)$i)):A^2)$i)
       (((lambda i. ring_mul K (h b) ((w:A^2)$i)):A^2)$i)):A^2 IN L`
  MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA]);;

let LATTICE_SUBMODULE_SUB = prove
 (`!(R:B ring) (K:A ring) (h:B->A) L u v.
        ring_homomorphism(R,K) h /\
        submodule R (lattice_module (R,K) h) L /\ u IN L /\ v IN L
        ==> (lambda i. ring_sub K (u$i) (v$i)):A^2 IN L`,
  REPEAT STRIP_TAC THEN RING_HOMOMORPHISM_CLAUSES_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `L:A^2->bool`;
                 `ring_1 R:B`; `ring_neg R (ring_1 R):B`; `u:A^2`; `v:A^2`]
    LATTICE_SUBMODULE_COMBINATION) THEN
  ASM_SIMP_TAC[RING_1; RING_NEG] THEN MATCH_MP_TAC EQ_IMP THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [SUBMODULE_LATTICE_MODULE_ALT]) THEN
  SUBGOAL_THEN `ring_vector K (u:A^2) /\ ring_vector K (v:A^2)` MP_TAC THENL
   [ASM_SIMP_TAC[]; REWRITE_TAC[ring_vector] THEN STRIP_TAC] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LNEG; RING_1; ring_sub]);;

let IN_STANDARD_LATTICE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (v:A^2).
        v IN standard_lattice (R,K) h <=>
        v$1 IN IMAGE h (ring_carrier R) /\ v$2 IN IMAGE h (ring_carrier R)`,
  REWRITE_TAC[standard_lattice; IN_ELIM_THM; DIMINDEX_2; FORALL_1_2]);;

(* A 2x2 matrix maps the standard lattice into itself iff its entries are    *)
(* integral.                                                                 *)
let IMAGE_MAT2_STANDARD_LATTICE_SUBSET = prove
 (`!(R:B ring) (K:A ring) (h:B->A) a b c d.
        ring_homomorphism(R,K) h /\
        a IN ring_carrier K /\ b IN ring_carrier K /\
        c IN ring_carrier K /\ d IN ring_carrier K
        ==> (IMAGE (ring_matrix_vector_mul K (ring_mat2 a b c d))
                   (standard_lattice (R,K) h) SUBSET
             standard_lattice (R,K) h <=>
             a IN IMAGE h (ring_carrier R) /\ b IN IMAGE h (ring_carrier R) /\
             c IN IMAGE h (ring_carrier R) /\ d IN IMAGE h (ring_carrier R))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!v:A^2. v IN standard_lattice (R,K) (h:B->A) ==> ring_vector K v`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
       STANDARD_LATTICE_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET; RING_VECTOR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN EQ_TAC THENL
   [DISCH_THEN(fun th ->
      MP_TAC(SPEC `ring_vector_basis K 1:A^2` th) THEN
      MP_TAC(SPEC `ring_vector_basis K 2:A^2` th)) THEN
    ASM_SIMP_TAC[RING_VECTOR_BASIS_IN_STANDARD_LATTICE;
                 RING_MATRIX_VECTOR_MUL_MAT2;
                 RING_VECTOR_RING_VECTOR_BASIS] THEN
    REWRITE_TAC[IN_STANDARD_LATTICE] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; ring_vector_basis] THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_ADD_RZERO;
                 RING_ADD_LZERO];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `a':B` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b':B` STRIP_ASSUME_TAC)
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `c':B` STRIP_ASSUME_TAC)
      (X_CHOOSE_THEN `d':B` STRIP_ASSUME_TAC)))) THEN
  X_GEN_TAC `v:A^2` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun th -> ASSUME_TAC(MATCH_MP th
   (ASSUME `(v:A^2) IN standard_lattice (R,K) (h:B->A)`))) THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_MAT2; RING_HOMOMORPHISM_IN_CARRIER] THEN
  UNDISCH_TAC `(v:A^2) IN standard_lattice (R,K) (h:B->A)` THEN
  REWRITE_TAC[IN_STANDARD_LATTICE] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXISTS_TAC `ring_add R (ring_mul R a' x) (ring_mul R b' y):B`;
    EXISTS_TAC `ring_add R (ring_mul R c' x) (ring_mul R d' y):B`] THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
  FIRST_ASSUM((fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                 MATCH_MP RING_HOMOMORPHISM_MUL th; RING_ADD; RING_MUL]) o
    check (can (MATCH_MP RING_HOMOMORPHISM_ADD))));;

let LATTICE_SCALAR_AXIS = prove
 (`!(K:A ring) c (L:A^2->bool).
        integral_domain K /\ c IN ring_carrier K /\ ~(c = ring_0 K) /\
        (!v. v IN L ==> ring_vector K v)
        ==> {v$1 | v IN IMAGE (ring_matrix_vector_mul K
                                (ring_matrix_scalar K c))
                               L /\
                   v$2 = ring_0 K} =
            IMAGE (ring_mul K c) {v$1 | v IN L /\ v$2 = ring_0 K}`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC `x:A` THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `v:A^2` (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `u:A^2` STRIP_ASSUME_TAC) ASSUME_TAC)
     SUBST1_TAC)) THEN
    SUBGOAL_THEN `ring_vector K (u:A^2)` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
    REWRITE_TAC[RING_VECTOR_2] THEN STRIP_TAC THEN
    EXISTS_TAC `(u:A^2)$1` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_SCALAR; LAMBDA_2_COMPONENTS];
      EXISTS_TAC `u:A^2` THEN ASM_REWRITE_TAC[]] THEN
    UNDISCH_TAC `(v:A^2)$2 = ring_0 K` THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_SCALAR; LAMBDA_2_COMPONENTS;
                 INTEGRAL_DOMAIN_MUL_EQ_0];
    DISCH_THEN(X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 SUBST1_TAC
     (X_CHOOSE_THEN `u:A^2` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `ring_vector K (u:A^2)` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
    REWRITE_TAC[RING_VECTOR_2] THEN STRIP_TAC THEN
    EXISTS_TAC
     `ring_matrix_vector_mul K (ring_matrix_scalar K c) (u:A^2)` THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_SCALAR; LAMBDA_2_COMPONENTS;
                 RING_MUL_RZERO] THEN
    EXISTS_TAC `u:A^2` THEN ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_SCALAR]]);;

let LATTICE_SCALAR_SECOND = prove
 (`!(K:A ring) c (L:A^2->bool).
        c IN ring_carrier K /\ (!v. v IN L ==> ring_vector K v)
        ==> IMAGE (\v:A^2. v$2)
              (IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K c)) L) =
            IMAGE (ring_mul K c) (IMAGE (\v:A^2. v$2) L)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM IMAGE_o] THEN
  MATCH_MP_TAC IMAGE_EQ THEN X_GEN_TAC `v:A^2` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[o_THM; RING_MATRIX_VECTOR_MUL_SCALAR; LAMBDA_2_COMPONENTS]);;

(* Units of R act trivially on R-submodules.                                 *)
let LATTICE_SCALAR_UNIT = prove
 (`!(R:B ring) (K:A ring) (h:B->A) L u.
        ring_homomorphism(R,K) h /\ submodule R (lattice_module (R,K) h) L /\
        ring_unit R u
        ==> IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K (h u))) L =
            L`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [SUBMODULE_LATTICE_MODULE_ALT]) THEN
  RING_HOMOMORPHISM_CLAUSES_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_INV) THEN
  SUBGOAL_THEN `(u:B) IN ring_carrier R /\ ring_inv R u IN ring_carrier R /\
                ring_mul R u (ring_inv R u) = ring_1 R`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_MUL_RINV]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:B->A) u IN ring_carrier K /\
                h (ring_inv R u) IN ring_carrier K /\
                ring_mul K (h u) (h (ring_inv R u)) = ring_1 K`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `v:A^2` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_SCALAR];
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `v:A^2` THEN DISCH_TAC THEN
    EXISTS_TAC
     `(lambda i. ring_mul K ((h:B->A) (ring_inv R u)) ((v:A^2)$i)):A^2` THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `ring_vector K (v:A^2)` MP_TAC THENL
     [ASM_SIMP_TAC[]; REWRITE_TAC[RING_VECTOR_2] THEN STRIP_TAC] THEN
    SUBGOAL_THEN
     `ring_vector K ((lambda i. ring_mul K ((h:B->A) (ring_inv R u))
                                   ((v:A^2)$i)):A^2)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_VECTOR_2; LAMBDA_2_COMPONENTS; RING_MUL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_SCALAR] THEN
    REWRITE_TAC[RING_VECTOR_2_EQ; LAMBDA_2_COMPONENTS] THEN
    CONJ_TAC THEN UNDISCH_TAC
     `ring_mul K ((h:B->A) u) (h (ring_inv R u)) = ring_1 K` THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (K:A ring) hu hi = ring_1 K
      ==> v1 = ring_mul K hu (ring_mul K hi v1)`) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Full lattices: their x-axis parts and second projections.                 *)
(* ------------------------------------------------------------------------- *)

let FULL_LATTICE_VALUATION_BOUND = prove
 (`!(R:B ring) (K:A ring) h p L.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        full_lattice (R,K) h L
        ==> ?m. !v. v IN L
                    ==> (v$1 = ring_0 K \/
                         m <= dedekind_valuation (R,K) h (ideal_generated R {p})
                                (v$1)) /\
                        (v$2 = ring_0 K \/
                         m <= dedekind_valuation (R,K) h (ideal_generated R {p})
                                (v$2))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `L:A^2->bool`]
    FULL_LATTICE_ALT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `b:A^2->bool` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  SUBGOAL_THEN `(b:A^2->bool) SUBSET {v | ring_vector K v}` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `L:A^2->bool`]
      FULL_LATTICE_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[RING_VECTOR_GROUP] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?m. !v:A^2. v IN b
                ==> (v$1 = ring_0 K \/
                     m <= dedekind_valuation (R,K) h (ideal_generated R {p:B})
                            (v$1)) /\
                    (v$2 = ring_0 K \/
                     m <= dedekind_valuation (R,K) h (ideal_generated R {p})
                            (v$2))`
  MP_TAC THENL
   [UNDISCH_TAC `(b:A^2->bool) SUBSET {v | ring_vector K v}` THEN
    UNDISCH_TAC `FINITE(b:A^2->bool)` THEN
    SPEC_TAC(`b:A^2->bool`,`b:A^2->bool`) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    REWRITE_TAC[NOT_IN_EMPTY; INSERT_SUBSET; IN_INSERT; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:A^2`; `s:A^2->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
    DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `m:int`) THEN
    EXISTS_TAC
     `min m (min (dedekind_valuation (R,K) h (ideal_generated R {p:B})
                   ((x:A^2)$1))
                 (dedekind_valuation (R,K) h (ideal_generated R {p})
                   (x$2)))` THEN
    X_GEN_TAC `v:A^2` THEN STRIP_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN DISJ2_TAC THEN INT_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPEC `v:A^2`) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MONO_AND THEN CONJ_TAC THEN MATCH_MP_TAC MONO_OR THEN
      REWRITE_TAC[] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:int` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `m:int`]
    DVR_BALL_CLOSED) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(L:A^2->bool) SUBSET
    {v | (v$1 IN ring_carrier K /\
          (v$1 = ring_0 K \/
           m <= dedekind_valuation (R,K) h (ideal_generated R {p:B})
                  (v$1))) /\
         (v$2 IN ring_carrier K /\
          (v$2 = ring_0 K \/
           m <= dedekind_valuation (R,K) h (ideal_generated R {p})
                  (v$2)))}`
  MP_TAC THENL
   [UNDISCH_THEN
     `module_span R (lattice_module (R:B ring,K:A ring) (h:B->A)) b = L`
     (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[lattice_module] THEN MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
    REWRITE_TAC[GSYM lattice_module] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBMODULE_LATTICE_MODULE_ALT; IN_ELIM_THM;
                  LAMBDA_2_COMPONENTS; RING_VECTOR_2] THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
      X_GEN_TAC `v:A^2` THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_vector K (v:A^2)` MP_TAC THENL
       [ASM SET_TAC[];
        REWRITE_TAC[RING_VECTOR_2] THEN STRIP_TAC] THEN
      ASM_SIMP_TAC[]];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]]);;

let FULL_LATTICE_NONDEGENERATE = prove
 (`!(R:B ring) (K:A ring) h L.
        field_of_fractions (R,K) h /\ full_lattice (R,K) h L
        ==> (?v:A^2. v IN L /\ ~(v$2 = ring_0 K)) /\
            (?v:A^2. v IN L /\ v$2 = ring_0 K /\ ~(v$1 = ring_0 K))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  RING_HOMOMORPHISM_CLAUSES_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [full_lattice]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [SUBMODULE_LATTICE_MODULE_ALT]) THEN
  SUBGOAL_THEN
   `!T. submodule K (ring_vector_module K) T /\ (L:A^2->bool) SUBSET T
        ==> group_carrier(ring_vector_group K:(A^2)group) SUBSET T`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_THEN
     `module_span K (ring_vector_module K) (L:A^2->bool) =
      group_carrier(ring_vector_group K)` (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ring_vector_module] THEN MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
    ASM_REWRITE_TAC[GSYM ring_vector_module] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?u:A^2. u IN L /\ ~(u$2 = ring_0 K)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(MESON[]
     `((!u:A^2. u IN L ==> u$2 = ring_0 K) ==> F)
      ==> ?u. u IN L /\ ~(u$2 = ring_0 K)`) THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o
      SPEC `{v:A^2 | ring_vector K v /\ v$2 = ring_0 K}`) THEN
    REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[SUBMODULE_RING_VECTOR_MODULE_2; IN_ELIM_THM;
                    LAMBDA_2_COMPONENTS; RING_VECTOR_2] THEN
        SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL; RING_NEG_0;
                 RING_ADD_LZERO; RING_MUL_RZERO];
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[]];
      REWRITE_TAC[SUBSET; RING_VECTOR_GROUP; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `ring_vector_basis K 2:A^2`) THEN
      REWRITE_TAC[RING_VECTOR_RING_VECTOR_BASIS] THEN
      SIMP_TAC[ring_vector_basis; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL [EXISTS_TAC `u:A^2` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_vector K (u:A^2)` MP_TAC THENL
   [ASM_SIMP_TAC[]; REWRITE_TAC[RING_VECTOR_2] THEN STRIP_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `((!v:A^2. v IN L /\ v$2 = ring_0 K ==> v$1 = ring_0 K) ==> F)
    ==> ?v. v IN L /\ v$2 = ring_0 K /\ ~(v$1 = ring_0 K)`) THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `{v:A^2 | ring_vector K v /\
             ring_mul K ((u:A^2)$2) (v$1) = ring_mul K (u$1) (v$2)}`) THEN
  REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[SUBMODULE_RING_VECTOR_MODULE_2; IN_ELIM_THM;
                  LAMBDA_2_COMPONENTS; RING_VECTOR_2] THEN
      ASM_SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL; RING_MUL_RZERO;
                   RING_MUL_RNEG; RING_ADD_LDISTRIB] THEN
      REPEAT STRIP_TAC THEN
      UNDISCH_TAC `ring_mul K ((u:A^2)$2) ((v:A^2)$1) = ring_mul K (u$1) (v$2)`
      THEN MATCH_MP_TAC(RING_RULE
       `ring_mul (K:A ring) u2 v1 = ring_mul K u1 v2
        ==> ring_mul K u2 (ring_mul K c v1) =
            ring_mul K u1 (ring_mul K c v2)`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `v:A^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_vector K (v:A^2)` MP_TAC THENL
     [ASM_SIMP_TAC[]; REWRITE_TAC[RING_VECTOR_2] THEN STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o SPEC `ring_div K ((v:A^2)$2) ((u:A^2)$2)` o
      CONJUNCT2 o CONJUNCT2 o GEN_REWRITE_RULE I [field_of_fractions]) THEN
    ASM_SIMP_TAC[RING_DIV] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:B` (X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `L:A^2->bool`;
                   `b:B`; `ring_neg R a:B`; `v:A^2`; `u:A^2`]
      LATTICE_SUBMODULE_COMBINATION) THEN
    ASM_SIMP_TAC[RING_NEG] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `(lambda i. ring_add K (ring_mul K ((h:B->A) b) ((v:A^2)$i))
                  (ring_mul K (ring_neg K (h a)) ((u:A^2)$i))):A^2`) THEN
    ASM_REWRITE_TAC[LAMBDA_2_COMPONENTS] THEN
    SUBGOAL_THEN
     `ring_mul K (ring_div K ((v:A^2)$2) ((u:A^2)$2)) (u$2) = v$2`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[ring_div; GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
                   RING_MUL_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN `(h:B->A) a IN ring_carrier K /\ h b IN ring_carrier K /\
                  ~(h b = ring_0 K)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[] THEN ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0];
      ALL_TAC] THEN
    ANTS_TAC THENL
     [UNDISCH_TAC
       `ring_mul K ((h:B->A) b) (ring_div K ((v:A^2)$2) ((u:A^2)$2)) = h a` THEN
      UNDISCH_TAC
       `ring_mul K (ring_div K ((v:A^2)$2) ((u:A^2)$2)) (u$2) = v$2` THEN
      MATCH_MP_TAC(TAUT `(q /\ p ==> r) ==> p ==> q ==> r`) THEN
      MATCH_MP_TAC(RING_RULE
       `ring_mul (K:A ring) hb x = ha /\ ring_mul K x u2 = v2
        ==> ring_add K (ring_mul K hb v2) (ring_mul K (ring_neg K ha) u2) =
            ring_0 K`) THEN
      ASM_SIMP_TAC[RING_DIV];
      ALL_TAC] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`K:A ring`; `(h:B->A) b`] THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    UNDISCH_TAC
     `ring_mul K ((h:B->A) b) (ring_div K ((v:A^2)$2) ((u:A^2)$2)) = h a` THEN
    UNDISCH_TAC
     `ring_mul K (ring_div K ((v:A^2)$2) ((u:A^2)$2)) (u$2) = v$2` THEN
    UNDISCH_TAC
     `ring_add K (ring_mul K ((h:B->A) b) ((v:A^2)$1))
                 (ring_mul K (ring_neg K (h a)) ((u:A^2)$1)) = ring_0 K` THEN
    MATCH_MP_TAC(TAUT `(q /\ p /\ r ==> s) ==> r ==> p ==> q ==> s`) THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (K:A ring) hb x = ha /\ ring_mul K x u2 = v2 /\
      ring_add K (ring_mul K hb v1) (ring_mul K (ring_neg K ha) u1) = ring_0 K
      ==> ring_mul K hb (ring_mul K u2 v1) =
          ring_mul K hb (ring_mul K u1 v2)`) THEN
    ASM_SIMP_TAC[RING_DIV];
    REWRITE_TAC[SUBSET; RING_VECTOR_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_vector_basis K 1:A^2`) THEN
    REWRITE_TAC[RING_VECTOR_RING_VECTOR_BASIS] THEN
    SIMP_TAC[ring_vector_basis; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO]]);;

(* The x-axis part and the second projection of a full lattice are           *)
(* R-multiples of nonzero elements.                                          *)
let FULL_LATTICE_MULTIPLES = prove
 (`!(R:B ring) (K:A ring) h p L.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        full_lattice (R,K) h L
        ==> ?s t. s IN ring_carrier K /\ ~(s = ring_0 K) /\
                  t IN ring_carrier K /\ ~(t = ring_0 K) /\
                  {v$1 | v IN L /\ v$2 = ring_0 K} =
                  IMAGE (\r. ring_mul K (h r) s) (ring_carrier R) /\
                  IMAGE (\v:A^2. v$2) L =
                  IMAGE (\r. ring_mul K (h r) t) (ring_carrier R)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  RING_HOMOMORPHISM_CLAUSES_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L:A^2->bool`]
    FULL_LATTICE_VALUATION_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `m:int`) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `L:A^2->bool`]
    FULL_LATTICE_NONDEGENERATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `u:A^2` STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `w:A^2` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [full_lattice]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [SUBMODULE_LATTICE_MODULE_ALT]) THEN
  SUBGOAL_THEN
   `!v:A^2. v IN L ==> v$1 IN ring_carrier K /\ v$2 IN ring_carrier K`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_VECTOR_2]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
                 `IMAGE (\v:A^2. v$2) L`]
    DVR_BALL_SUBMODULE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `r:B` THEN DISCH_TAC THEN X_GEN_TAC `v:A^2` THEN DISCH_TAC THEN
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `(lambda i. ring_mul K ((h:B->A) r) ((v:A^2)$i)):A^2` THEN
      ASM_SIMP_TAC[LAMBDA_2_COMPONENTS];
      REWRITE_TAC[SUBSET; IN_SING; NOT_FORALL_THM; NOT_IMP;
                  EXISTS_IN_IMAGE] THEN
      EXISTS_TAC `u:A^2` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `m:int` THEN REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
                 `{(v:A^2)$1 | v IN L /\ v$2 = ring_0 K}`]
    DVR_BALL_SUBMODULE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
      X_GEN_TAC `r:B` THEN DISCH_TAC THEN X_GEN_TAC `v:A^2` THEN
      REPEAT DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `(lambda i. ring_mul K ((h:B->A) r) ((v:A^2)$i)):A^2` THEN
      ASM_SIMP_TAC[LAMBDA_2_COMPONENTS; RING_MUL_RZERO];
      REWRITE_TAC[SUBSET; IN_SING; NOT_FORALL_THM; NOT_IMP;
                  EXISTS_IN_GSPEC] THEN
      EXISTS_TAC `w:A^2` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `m:int` THEN REWRITE_TAC[IMP_CONJ; FORALL_IN_GSPEC] THEN
      ASM_SMT_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC)] THEN
  MAP_EVERY EXISTS_TAC [`s:A`; `t:A`] THEN
  SUBGOAL_THEN `(s:A) IN ring_carrier K /\ (t:A) IN ring_carrier K`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THEN MATCH_MP_TAC DVR_BALL_MULTIPLES THEN ASM_REWRITE_TAC[]);;

(* M SUBSET N with the same x-axis part and second projection are equal.     *)
let LATTICE_SUBMODULE_EQ_PARTS = prove
 (`!(R:B ring) (K:A ring) (h:B->A) M N.
        ring_homomorphism(R,K) h /\
        submodule R (lattice_module (R,K) h) M /\
        submodule R (lattice_module (R,K) h) N /\ M SUBSET N /\
        {v$1 | v IN M /\ v$2 = ring_0 K} = {v$1 | v IN N /\ v$2 = ring_0 K} /\
        IMAGE (\v:A^2. v$2) M = IMAGE (\v:A^2. v$2) N
        ==> M = N`,
  REPEAT STRIP_TAC THEN RING_HOMOMORPHISM_CLAUSES_TAC THEN
  SUBGOAL_THEN
   `!v:A^2. v IN N ==> v$1 IN ring_carrier K /\ v$2 IN ring_carrier K`
  ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [SUBMODULE_LATTICE_MODULE_ALT] o
      check (fun th -> rand(concl th) = `N:A^2->bool`)) THEN
    ASM_SMT_TAC[RING_VECTOR_2];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `u:A^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(u:A^2)$2 IN IMAGE (\v:A^2. v$2) M` MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `u:A^2` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:A^2` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `(v:A^2) IN N` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `N:A^2->bool`;
                 `u:A^2`; `v:A^2`] LATTICE_SUBMODULE_SUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sub K ((u:A^2)$1) ((v:A^2)$1) IN
    {(v:A^2)$1 | v IN M /\ v$2 = ring_0 K}`
  MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `(lambda i. ring_sub K ((u:A^2)$i) ((v:A^2)$i)):A^2` THEN
    ASM_REWRITE_TAC[LAMBDA_2_COMPONENTS] THEN
    MATCH_MP_TAC RING_SUB_REFL THEN ASM_SIMP_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:A^2` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `M:A^2->bool`;
                 `ring_1 R:B`; `ring_1 R:B`; `v:A^2`; `q:A^2`]
    LATTICE_SUBMODULE_COMBINATION) THEN
  ASM_SIMP_TAC[RING_1] THEN MATCH_MP_TAC EQ_IMP THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `(u:A^2)$1 IN ring_carrier K /\ (v:A^2)$1 IN ring_carrier K /\
                v$2 IN ring_carrier K`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[RING_VECTOR_2_EQ; LAMBDA_2_COMPONENTS] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o
    check (fun th -> rand(concl th) = `(q:A^2)$1`)) THEN
  ASM_SIMP_TAC[RING_MUL_LID; RING_ADD_RZERO; RING_SUB; RING_0] THEN
  MATCH_MP_TAC(RING_RULE `ring_add (K:A ring) v1 (ring_sub K u1 v1) = u1`) THEN
  ASM_REWRITE_TAC[]);;

let LATTICE_SUBMODULE_SUBSET_COMMON = prove
 (`!(R:B ring) (K:A ring) (h:B->A) M N t w.
        ring_homomorphism(R,K) h /\
        submodule R (lattice_module (R,K) h) M /\
        submodule R (lattice_module (R,K) h) N /\
        {v$1 | v IN M /\ v$2 = ring_0 K} SUBSET
        {v$1 | v IN N /\ v$2 = ring_0 K} /\
        IMAGE (\v:A^2. v$2) M SUBSET
        IMAGE (\r. ring_mul K (h r) t) (ring_carrier R) /\
        w IN M /\ w IN N /\ w$2 = t
        ==> M SUBSET N`,
  REPEAT STRIP_TAC THEN RING_HOMOMORPHISM_CLAUSES_TAC THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `u:A^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!v:A^2. v IN M ==> v$1 IN ring_carrier K /\ v$2 IN ring_carrier K`
  ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [SUBMODULE_LATTICE_MODULE_ALT] o
      check (fun th -> rand(concl th) = `M:A^2->bool`)) THEN
    ASM_SMT_TAC[RING_VECTOR_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:A^2)$2 IN IMAGE (\r. ring_mul K ((h:B->A) r) t)
                                   (ring_carrier R)`
  MP_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
      check (fun th -> can (term_match [] `IMAGE (\v:A^2. v$2) M SUBSET s`)
                           (concl th))) THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `u:A^2` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:B` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `M:A^2->bool`;
                 `ring_1 R:B`; `ring_neg R r:B`; `u:A^2`; `w:A^2`]
    LATTICE_SUBMODULE_COMBINATION) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_1; RING_NEG]; DISCH_TAC] THEN
  SUBGOAL_THEN `(u:A^2)$1 IN ring_carrier K /\ (w:A^2)$1 IN ring_carrier K /\
                (h:B->A) r IN ring_carrier K /\ t IN ring_carrier K`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add K ((u:A^2)$1) (ring_neg K (ring_mul K ((h:B->A) r) ((w:A^2)$1)))
    IN {(v:A^2)$1 | v IN N /\ v$2 = ring_0 K}`
  MP_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
      check (fun th -> can (term_match []
        `{(v:A^2)$1 | v IN M /\ v$2 = ring_0 K} SUBSET s`) (concl th))) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC
     `(lambda i. ring_add K (ring_mul K ((h:B->A) (ring_1 R)) ((u:A^2)$i))
                   (ring_mul K (h (ring_neg R r)) ((w:A^2)$i))):A^2` THEN
    ASM_REWRITE_TAC[LAMBDA_2_COMPONENTS] THEN
    ASM_SIMP_TAC[RING_1; RING_NEG; RING_MUL_LID; RING_MUL_LNEG; RING_MUL;
                 RING_ADD_RNEG];
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:A^2` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `N:A^2->bool`;
                 `ring_1 R:B`; `r:B`; `q:A^2`; `w:A^2`]
    LATTICE_SUBMODULE_COMBINATION) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_1]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[RING_VECTOR_2_EQ; LAMBDA_2_COMPONENTS] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o
    check (fun th -> rand(concl th) = `(q:A^2)$1`)) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_add (K:A ring)
        (ring_mul K (ring_1 K) (ring_add K u1 (ring_neg K (ring_mul K a w1))))
        (ring_mul K a w1) = u1`) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[RING_MUL_LID; RING_0; RING_ADD_LZERO; RING_MUL]]);;

(* Two submodules with the same parts, the second projection R t, and a      *)
(* common vector with second coordinate t are equal.                         *)
let LATTICE_SUBMODULE_EQ_COMMON = prove
 (`!(R:B ring) (K:A ring) (h:B->A) M N t w.
        ring_homomorphism(R,K) h /\
        submodule R (lattice_module (R,K) h) M /\
        submodule R (lattice_module (R,K) h) N /\
        {v$1 | v IN M /\ v$2 = ring_0 K} = {v$1 | v IN N /\ v$2 = ring_0 K} /\
        IMAGE (\v:A^2. v$2) M =
        IMAGE (\r. ring_mul K (h r) t) (ring_carrier R) /\
        IMAGE (\v:A^2. v$2) N =
        IMAGE (\r. ring_mul K (h r) t) (ring_carrier R) /\
        w IN M /\ w IN N /\ w$2 = t
        ==> M = N`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ] THEN
  CONJ_TAC THEN MATCH_MP_TAC LATTICE_SUBMODULE_SUBSET_COMMON THEN
  MAP_EVERY EXISTS_TAC [`R:B ring`; `K:A ring`; `h:B->A`; `t:A`; `w:A^2`] THEN
  ASM_REWRITE_TAC[SUBSET_REFL]);;

(* A submodule with x-axis part R s and second projection R t is spanned by  *)
(* (s,0) and any of its vectors with second coordinate t.                    *)
let LATTICE_SUBMODULE_TWO_GENERATORS = prove
 (`!(R:B ring) (K:A ring) (h:B->A) L s t e w.
        ring_homomorphism(R,K) h /\
        submodule R (lattice_module (R,K) h) L /\
        {v$1 | v IN L /\ v$2 = ring_0 K} =
        IMAGE (\r. ring_mul K (h r) s) (ring_carrier R) /\
        IMAGE (\v:A^2. v$2) L =
        IMAGE (\r. ring_mul K (h r) t) (ring_carrier R) /\
        e IN L /\ e$1 = s /\ e$2 = ring_0 K /\ w IN L /\ w$2 = t
        ==> module_span R (lattice_module (R,K) h) {e,w} = L`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_LATTICE_MODULE) THEN
  RING_HOMOMORPHISM_CLAUSES_TAC THEN
  ABBREV_TAC `S = module_span R (lattice_module (R:B ring,K:A ring) (h:B->A))
                              {e:A^2,w}` THEN
  SUBGOAL_THEN `submodule R (lattice_module (R:B ring,K:A ring) (h:B->A)) S`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(S:A^2->bool) SUBSET L` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[lattice_module] THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
    REWRITE_TAC[GSYM lattice_module] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:A^2) IN S /\ (w:A^2) IN S` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [SUBMODULE_LATTICE_MODULE_ALT] o
      check (fun th -> rand(concl th) = `L:A^2->bool`)) THEN
    EXPAND_TAC "S" THEN REWRITE_TAC[lattice_module] THEN
    CONJ_TAC THEN MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET THEN
    REWRITE_TAC[RING_VECTOR_GROUP; SUBSET; IN_INSERT; NOT_IN_EMPTY;
                IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC LATTICE_SUBMODULE_EQ_PARTS THEN
  MAP_EVERY EXISTS_TAC [`R:B ring`; `K:A ring`; `h:B->A`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [SUBMODULE_LATTICE_MODULE_ALT] o
    check (fun th -> rand(concl th) = `S:A^2->bool`)) THEN
  CONJ_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM SET_TAC[];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `r:B` THEN
    DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `(lambda i. ring_mul K ((h:B->A) r) ((e:A^2)$i)):A^2` THEN
    ASM_SIMP_TAC[LAMBDA_2_COMPONENTS; RING_MUL_RZERO];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM SET_TAC[];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `r:B` THEN
    DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `(lambda i. ring_mul K ((h:B->A) r) ((w:A^2)$i)):A^2` THEN
    ASM_SIMP_TAC[LAMBDA_2_COMPONENTS]]);;

(* ------------------------------------------------------------------------- *)
(* The parent of a lattice.                                                  *)
(* ------------------------------------------------------------------------- *)

(* The parent L + (1/p)(L meet (K x 0)) of an R-submodule L of K^2.          *)
let PARENT_LATTICE_SUBMODULE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) p L.
        ring_homomorphism(R,K) h /\ p IN ring_carrier R /\
        submodule R (lattice_module (R,K) h) L
        ==> submodule R (lattice_module (R,K) h)
             {u:A^2 | ring_vector K u /\
                      ?v w. v IN L /\ w IN L /\ w$2 = ring_0 K /\
                            u$2 = v$2 /\
                            w$1 = ring_mul K (h p) (ring_sub K (u$1) (v$1))}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (STRIP_ASSUME_TAC o
     GEN_REWRITE_RULE I [SUBMODULE_LATTICE_MODULE_ALT]))) THEN
  RING_HOMOMORPHISM_CLAUSES_TAC THEN
  SUBGOAL_THEN `(h:B->A) p IN ring_carrier K` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:A^2. v IN L ==> v$1 IN ring_carrier K /\ v$2 IN ring_carrier K`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_VECTOR_2]; ALL_TAC] THEN
  REWRITE_TAC[SUBMODULE_LATTICE_MODULE_ALT; IN_ELIM_THM] THEN
  REWRITE_TAC[RING_VECTOR_2; LAMBDA_2_COMPONENTS; RING_0] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    MAP_EVERY EXISTS_TAC
     [`(lambda i. ring_0 K):A^2`; `(lambda i. ring_0 K):A^2`] THEN
    ASM_REWRITE_TAC[LAMBDA_2_COMPONENTS] THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_0; RING_MUL_RZERO];
    X_GEN_TAC `u:A^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (X_CHOOSE_THEN `v:A^2` (X_CHOOSE_THEN `w:A^2` STRIP_ASSUME_TAC))) THEN
    ASM_SIMP_TAC[RING_NEG] THEN
    MAP_EVERY EXISTS_TAC
     [`(lambda i. ring_neg K ((v:A^2)$i)):A^2`;
      `(lambda i. ring_neg K ((w:A^2)$i)):A^2`] THEN
    ASM_SIMP_TAC[LAMBDA_2_COMPONENTS; RING_NEG_0] THEN
    SUBGOAL_THEN `(v:A^2)$1 IN ring_carrier K /\ v$2 IN ring_carrier K`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    RING_IDENTITY_TAC;
    MAP_EVERY X_GEN_TAC [`u:A^2`; `u':A^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (X_CHOOSE_THEN `v:A^2` (X_CHOOSE_THEN `w:A^2` STRIP_ASSUME_TAC)))
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (X_CHOOSE_THEN `v':A^2` (X_CHOOSE_THEN `w':A^2`
          STRIP_ASSUME_TAC)))) THEN
    ASM_SIMP_TAC[RING_ADD] THEN
    MAP_EVERY EXISTS_TAC
     [`(lambda i. ring_add K ((v:A^2)$i) ((v':A^2)$i)):A^2`;
      `(lambda i. ring_add K ((w:A^2)$i) ((w':A^2)$i)):A^2`] THEN
    ASM_SIMP_TAC[LAMBDA_2_COMPONENTS; RING_ADD_LZERO; RING_0] THEN
    SUBGOAL_THEN `(v:A^2)$1 IN ring_carrier K /\ (v':A^2)$1 IN ring_carrier K`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    RING_IDENTITY_TAC;
    MAP_EVERY X_GEN_TAC [`r:B`; `u:A^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (X_CHOOSE_THEN `v:A^2` (X_CHOOSE_THEN `w:A^2` STRIP_ASSUME_TAC)))) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    MAP_EVERY EXISTS_TAC
     [`(lambda i. ring_mul K ((h:B->A) r) ((v:A^2)$i)):A^2`;
      `(lambda i. ring_mul K ((h:B->A) r) ((w:A^2)$i)):A^2`] THEN
    ASM_SIMP_TAC[LAMBDA_2_COMPONENTS; RING_MUL_RZERO] THEN
    SUBGOAL_THEN `(v:A^2)$1 IN ring_carrier K /\ (h:B->A) r IN ring_carrier K`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    RING_IDENTITY_TAC]);;

let PARENT_LATTICE_SUPERSET = prove
 (`!(R:B ring) (K:A ring) (h:B->A) p L.
        ring_homomorphism(R,K) h /\ p IN ring_carrier R /\
        submodule R (lattice_module (R,K) h) L
        ==> L SUBSET
            {u:A^2 | ring_vector K u /\
                     ?v w. v IN L /\ w IN L /\ w$2 = ring_0 K /\
                           u$2 = v$2 /\
                           w$1 = ring_mul K (h p) (ring_sub K (u$1) (v$1))}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (STRIP_ASSUME_TAC o
     GEN_REWRITE_RULE I [SUBMODULE_LATTICE_MODULE_ALT]))) THEN
  RING_HOMOMORPHISM_CLAUSES_TAC THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `u:A^2` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`u:A^2`; `(lambda i. ring_0 K):A^2`] THEN
  ASM_REWRITE_TAC[LAMBDA_2_COMPONENTS] THEN
  SUBGOAL_THEN `ring_vector K (u:A^2)` MP_TAC THENL
   [ASM_SIMP_TAC[]; REWRITE_TAC[RING_VECTOR_2] THEN STRIP_TAC] THEN
  ASM_SIMP_TAC[RING_SUB_REFL; RING_MUL_RZERO]);;

let PARENT_LATTICE_SCALAR_SUBSET = prove
 (`!(R:B ring) (K:A ring) (h:B->A) p L.
        ring_homomorphism(R,K) h /\ p IN ring_carrier R /\
        submodule R (lattice_module (R,K) h) L
        ==> IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K (h p)))
             {u:A^2 | ring_vector K u /\
                      ?v w. v IN L /\ w IN L /\ w$2 = ring_0 K /\
                            u$2 = v$2 /\
                            w$1 = ring_mul K (h p) (ring_sub K (u$1) (v$1))}
            SUBSET L`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [SUBMODULE_LATTICE_MODULE_ALT]) THEN
  RING_HOMOMORPHISM_CLAUSES_TAC THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `u:A^2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `v:A^2` (X_CHOOSE_THEN `w:A^2` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `L:A^2->bool`;
                 `p:B`; `ring_1 R:B`; `v:A^2`; `w:A^2`]
    LATTICE_SUBMODULE_COMBINATION) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_1]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_SCALAR] THEN
  REWRITE_TAC[RING_VECTOR_2_EQ; LAMBDA_2_COMPONENTS] THEN
  SUBGOAL_THEN `ring_vector K (u:A^2) /\ ring_vector K (v:A^2)` MP_TAC THENL
   [ASM_SIMP_TAC[]; REWRITE_TAC[RING_VECTOR_2] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `(h:B->A) p IN ring_carrier K` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN RING_IDENTITY_TAC);;

let PARENT_LATTICE_SECOND = prove
 (`!(R:B ring) (K:A ring) (h:B->A) p L.
        ring_homomorphism(R,K) h /\ p IN ring_carrier R /\
        submodule R (lattice_module (R,K) h) L
        ==> IMAGE (\v:A^2. v$2)
             {u:A^2 | ring_vector K u /\
                      ?v w. v IN L /\ w IN L /\ w$2 = ring_0 K /\
                            u$2 = v$2 /\
                            w$1 = ring_mul K (h p) (ring_sub K (u$1) (v$1))} =
            IMAGE (\v:A^2. v$2) L`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    MATCH_MP_TAC IMAGE_SUBSET THEN
    MATCH_MP_TAC PARENT_LATTICE_SUPERSET THEN EXISTS_TAC `R:B ring` THEN
    ASM_REWRITE_TAC[]]);;

(* The x-axis part of the parent is 1/p times that of L.                     *)
let PARENT_LATTICE_AXIS = prove
 (`!(R:B ring) (K:A ring) (h:B->A) p L.
        ring_homomorphism(R,K) h /\ p IN ring_carrier R /\
        submodule R (lattice_module (R,K) h) L
        ==> {u$1 | u IN
                   {u:A^2 | ring_vector K u /\
                            ?v w. v IN L /\ w IN L /\ w$2 = ring_0 K /\
                                  u$2 = v$2 /\
                                  w$1 = ring_mul K (h p)
                                          (ring_sub K (u$1) (v$1))} /\
                   u$2 = ring_0 K} =
            {x | x IN ring_carrier K /\
                 ring_mul K (h p) x IN {v$1 | v IN L /\ v$2 = ring_0 K}}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [SUBMODULE_LATTICE_MODULE_ALT]) THEN
  RING_HOMOMORPHISM_CLAUSES_TAC THEN
  SUBGOAL_THEN `(h:B->A) p IN ring_carrier K` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:A^2. v IN L ==> v$1 IN ring_carrier K /\ v$2 IN ring_carrier K`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_VECTOR_2]; ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:A` THEN
  REWRITE_TAC[IN_ELIM_THM; RING_VECTOR_2] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `u:A^2` (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
        (X_CHOOSE_THEN `v:A^2` (X_CHOOSE_THEN `w:A^2` STRIP_ASSUME_TAC)))
       ASSUME_TAC) (SUBST_ALL_TAC o SYM))) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `L:A^2->bool`;
                   `p:B`; `ring_1 R:B`; `v:A^2`; `w:A^2`]
      LATTICE_SUBMODULE_COMBINATION) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_1]; DISCH_TAC] THEN
    EXISTS_TAC
     `(lambda i. ring_add K (ring_mul K ((h:B->A) p) ((v:A^2)$i))
                   (ring_mul K (h (ring_1 R)) ((w:A^2)$i))):A^2` THEN
    ASM_REWRITE_TAC[LAMBDA_2_COMPONENTS] THEN
    SUBGOAL_THEN `(v:A^2)$1 IN ring_carrier K /\ v$2 IN ring_carrier K`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `(u:A^2)$2 = (v:A^2)$2` THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_RZERO; RING_ADD_LZERO; RING_0] THEN
    RING_IDENTITY_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `q:A^2` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `(lambda i. if i = 1 then x else ring_0 K):A^2` THEN
    REWRITE_TAC[LAMBDA_2_COMPONENTS; ARITH] THEN ASM_REWRITE_TAC[RING_0] THEN
    MAP_EVERY EXISTS_TAC [`(lambda i. ring_0 K):A^2`; `q:A^2`] THEN
    ASM_REWRITE_TAC[LAMBDA_2_COMPONENTS] THEN
    ASM_SIMP_TAC[RING_SUB_RZERO]]);;

let PARENT_LATTICE_AXIS_MULTIPLES = prove
 (`!(R:B ring) (K:A ring) (h:B->A) p L s.
        field K /\ ring_homomorphism(R,K) h /\ p IN ring_carrier R /\
        ~(h p = ring_0 K) /\ submodule R (lattice_module (R,K) h) L /\
        s IN ring_carrier K /\
        {v$1 | v IN L /\ v$2 = ring_0 K} =
        IMAGE (\r. ring_mul K (h r) s) (ring_carrier R)
        ==> {u$1 | u IN
                   {u:A^2 | ring_vector K u /\
                            ?v w. v IN L /\ w IN L /\ w$2 = ring_0 K /\
                                  u$2 = v$2 /\
                                  w$1 = ring_mul K (h p)
                                          (ring_sub K (u$1) (v$1))} /\
                   u$2 = ring_0 K} =
            IMAGE (\r. ring_mul K (h r) (ring_div K s (h p))) (ring_carrier R)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L:A^2->bool`]
    PARENT_LATTICE_AXIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  RING_HOMOMORPHISM_CLAUSES_TAC THEN
  SUBGOAL_THEN `(h:B->A) p IN ring_carrier K` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul K (ring_inv K ((h:B->A) p)) (h p) = ring_1 K /\
                ring_inv K (h p) IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_MUL_LINV; RING_INV]; ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:A` THEN
  REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `r:B` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `r:B` THEN ASM_REWRITE_TAC[ring_div] THEN
    SUBGOAL_THEN `(h:B->A) r IN ring_carrier K` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `ring_mul K ((h:B->A) p) x = ring_mul K (h r) s` THEN
    UNDISCH_TAC `ring_mul K (ring_inv K ((h:B->A) p)) (h p) = ring_1 K` THEN
    REWRITE_TAC[IMP_IMP] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (K:A ring) ip hp = ring_1 K /\
      ring_mul K hp x = ring_mul K hr s
      ==> x = ring_mul K hr (ring_mul K s ip)`) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `r:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(h:B->A) r IN ring_carrier K` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; RING_DIV] THEN EXISTS_TAC `r:B` THEN
    ASM_REWRITE_TAC[ring_div] THEN
    UNDISCH_TAC `ring_mul K (ring_inv K ((h:B->A) p)) (h p) = ring_1 K` THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (K:A ring) ip hp = ring_1 K
      ==> ring_mul K hp (ring_mul K hr (ring_mul K s ip)) =
          ring_mul K hr s`) THEN
    ASM_REWRITE_TAC[]]);;

(* The parent of a full lattice is full.                                     *)
let FULL_LATTICE_PARENT = prove
 (`!(R:B ring) (K:A ring) h p L.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        full_lattice (R,K) h L
        ==> full_lattice (R,K) h
             {u:A^2 | ring_vector K u /\
                      ?v w. v IN L /\ w IN L /\ w$2 = ring_0 K /\
                            u$2 = v$2 /\
                            w$1 = ring_mul K (h p) (ring_sub K (u$1) (v$1))}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
  RING_HOMOMORPHISM_CLAUSES_TAC THEN
  SUBGOAL_THEN `(h:B->A) p IN ring_carrier K /\ ~(h p = ring_0 K)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L:A^2->bool`]
    FULL_LATTICE_MULTIPLES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A` (X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [full_lattice]) THEN
  ABBREV_TAC
   `P = {u:A^2 | ring_vector K u /\
                 ?v w:A^2. v IN L /\ w IN L /\ w$2 = ring_0 K /\
                       u$2 = v$2 /\
                       w$1 = ring_mul K ((h:B->A) p)
                               (ring_sub K (u$1) (v$1))}` THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L:A^2->bool`]
    PARENT_LATTICE_SUBMODULE) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L:A^2->bool`]
    PARENT_LATTICE_SUPERSET) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L:A^2->bool`]
    PARENT_LATTICE_SECOND) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L:A^2->bool`;
                 `s:A`] PARENT_LATTICE_AXIS_MULTIPLES) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[FULL_LATTICE_ALT] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_div K s ((h:B->A) p) IN {(v:A^2)$1 | v IN P /\ v$2 = ring_0 K}`
    MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `ring_1 R:B` THEN
      ASM_SIMP_TAC[RING_1; RING_HOMOMORPHISM_1; RING_MUL_LID; RING_DIV];
      REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `q:A^2` STRIP_ASSUME_TAC)] THEN
    SUBGOAL_THEN `(t:A) IN IMAGE (\v:A^2. v$2) L` MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `ring_1 R:B` THEN
      ASM_SIMP_TAC[RING_1; RING_HOMOMORPHISM_1; RING_MUL_LID];
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:A^2` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC `{q:A^2,w}` THEN
    REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; INSERT_SUBSET; EMPTY_SUBSET] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC LATTICE_SUBMODULE_TWO_GENERATORS THEN
    MAP_EVERY EXISTS_TAC [`ring_div K s ((h:B->A) p)`; `t:A`] THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[ring_vector_module] THEN MATCH_MP_TAC MODULE_SPAN_SUBSET THEN
      REWRITE_TAC[GSYM ring_vector_module; MODULE_RING_VECTOR_MODULE];
      UNDISCH_THEN
       `module_span K (ring_vector_module K) (L:A^2->bool) =
        group_carrier(ring_vector_group K)`
       (fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
      MATCH_MP_TAC MODULE_SPAN_MONO THEN ASM_REWRITE_TAC[]]]);;

(* The parent commutes with scalars.                                         *)
let PARENT_LATTICE_SCALAR = prove
 (`!(R:B ring) (K:A ring) (h:B->A) p (L:A^2->bool) c.
        field K /\ ring_homomorphism(R,K) h /\ p IN ring_carrier R /\
        (!v. v IN L ==> ring_vector K v) /\
        c IN ring_carrier K /\ ~(c = ring_0 K)
        ==> {u:A^2 | ring_vector K u /\
                     ?v w. v IN IMAGE (ring_matrix_vector_mul K
                                        (ring_matrix_scalar K c)) L /\
                           w IN IMAGE (ring_matrix_vector_mul K
                                        (ring_matrix_scalar K c)) L /\
                           w$2 = ring_0 K /\ u$2 = v$2 /\
                           w$1 = ring_mul K (h p) (ring_sub K (u$1) (v$1))} =
            IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K c))
             {u:A^2 | ring_vector K u /\
                      ?v w. v IN L /\ w IN L /\ w$2 = ring_0 K /\
                            u$2 = v$2 /\
                            w$1 = ring_mul K (h p) (ring_sub K (u$1) (v$1))}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `(h:B->A) p IN ring_carrier K` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv K (c:A) IN ring_carrier (K:A ring) /\
                ring_mul K (ring_inv K c) c = ring_1 K /\
                ring_mul K c (ring_inv K c) = ring_1 K`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV; FIELD_MUL_RINV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!M. (!v:A^2. v IN M ==> ring_vector K v)
        ==> IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K c)) M =
            IMAGE (\x:A^2. (lambda i. ring_mul K c (x$i)):A^2) M`
  (fun th -> W(fun (asl,w) ->
     let tms = find_terms (can (term_match []
       `IMAGE (ring_matrix_vector_mul (K:A ring) (ring_matrix_scalar K c))
              (M:A^2->bool)`)) w in
     MAP_EVERY (fun t -> MP_TAC(SPEC (rand t) th)) tms)) THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC IMAGE_EQ THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_SCALAR];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IN_ELIM_THM] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `u:A^2` THEN
  REWRITE_TAC[IN_ELIM_THM; IN_IMAGE; RING_VECTOR_2] THEN
  REWRITE_TAC[RIGHT_EXISTS_AND_THM; EXISTS_IN_IMAGE] THEN
  REWRITE_TAC[LAMBDA_2_COMPONENTS] THEN
  SUBGOAL_THEN
   `!x:A^2. x IN L ==> x$1 IN ring_carrier K /\ x$2 IN ring_carrier K`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_VECTOR_2]; ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (X_CHOOSE_THEN `v:A^2` (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `x:A^2` STRIP_ASSUME_TAC)
       (X_CHOOSE_THEN `w:A^2` (CONJUNCTS_THEN2
         (X_CHOOSE_THEN `y:A^2` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC))))) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o
      check (fun th -> lhs(concl th) = `v:A^2`)) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o
      check (fun th -> lhs(concl th) = `w:A^2`)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LAMBDA_2_COMPONENTS]) THEN
    SUBGOAL_THEN
     `(x:A^2)$1 IN ring_carrier K /\ x$2 IN ring_carrier K /\
      (y:A^2)$1 IN ring_carrier K /\ y$2 IN ring_carrier K`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `(lambda i. ring_mul K (ring_inv K c) ((u:A^2)$i)):A^2` THEN
    REWRITE_TAC[RING_VECTOR_2_EQ; LAMBDA_2_COMPONENTS] THEN
    ASM_SIMP_TAC[RING_MUL] THEN REWRITE_TAC[LAMBDA_2_COMPONENTS] THEN
    CONJ_TAC THENL
     [CONJ_TAC THEN
      UNDISCH_TAC `ring_mul K (c:A) (ring_inv K c) = ring_1 K` THEN
      MATCH_MP_TAC(RING_RULE
       `ring_mul (K:A ring) c ic = ring_1 K
        ==> u1 = ring_mul K c (ring_mul K ic u1)`) THEN
      ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    EXISTS_TAC `x:A^2` THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `y:A^2` THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `ring_mul K (c:A) ((y:A^2)$2) = ring_0 K` THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0];
      UNDISCH_TAC `ring_mul K (ring_inv K c) (c:A) = ring_1 K` THEN
      MATCH_MP_TAC(RING_RULE
       `ring_mul (K:A ring) ic c = ring_1 K
        ==> ring_mul K ic (ring_mul K c x2) = x2`) THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC
       `ring_mul K (c:A) ((y:A^2)$1) =
        ring_mul K ((h:B->A) p) (ring_sub K ((u:A^2)$1)
                                  (ring_mul K c ((x:A^2)$1)))` THEN
      UNDISCH_TAC `ring_mul K (ring_inv K c) (c:A) = ring_1 K` THEN
      REWRITE_TAC[IMP_IMP] THEN
      MATCH_MP_TAC(RING_RULE
       `ring_mul (K:A ring) ic c = ring_1 K /\
        ring_mul K c y1 = ring_mul K hp (ring_sub K u1 (ring_mul K c x1))
        ==> y1 = ring_mul K hp (ring_sub K (ring_mul K ic u1) x1)`) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `x0:A^2` (CONJUNCTS_THEN2 SUBST1_TAC
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (X_CHOOSE_THEN `v:A^2`
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `w:A^2`
          STRIP_ASSUME_TAC)))))) THEN
    SUBGOAL_THEN
     `(v:A^2)$1 IN ring_carrier K /\ v$2 IN ring_carrier K /\
      (w:A^2)$1 IN ring_carrier K /\ w$2 IN ring_carrier K`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[LAMBDA_2_COMPONENTS] THEN ASM_SIMP_TAC[RING_MUL] THEN
    EXISTS_TAC `(lambda i. ring_mul K c ((v:A^2)$i)):A^2` THEN
    CONJ_TAC THENL [EXISTS_TAC `v:A^2` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `(lambda i. ring_mul K c ((w:A^2)$i)):A^2` THEN
    CONJ_TAC THENL [EXISTS_TAC `w:A^2` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[LAMBDA_2_COMPONENTS] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (K:A ring) c (ring_mul K hp (ring_sub K x1 v1)) =
      ring_mul K hp (ring_sub K (ring_mul K c x1) (ring_mul K c v1))`) THEN
    ASM_REWRITE_TAC[]]);;

(* The parent is adjacent to the lattice.                                    *)
let ADJACENT_PARENT_LATTICE = prove
 (`!(R:B ring) (K:A ring) h p L.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        full_lattice (R,K) h L
        ==> adjacent_lattice (R,K) h
             {u:A^2 | ring_vector K u /\
                      ?v w. v IN L /\ w IN L /\ w$2 = ring_0 K /\
                            u$2 = v$2 /\
                            w$1 = ring_mul K (h p) (ring_sub K (u$1) (v$1))}
             L`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
  RING_HOMOMORPHISM_CLAUSES_TAC THEN
  SUBGOAL_THEN `(h:B->A) p IN ring_carrier K /\ ~(h p = ring_0 K)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L:A^2->bool`]
    FULL_LATTICE_MULTIPLES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A` (X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [full_lattice]) THEN
  ABBREV_TAC
   `P = {u:A^2 | ring_vector K u /\
                 ?v w:A^2. v IN L /\ w IN L /\ w$2 = ring_0 K /\
                       u$2 = v$2 /\
                       w$1 = ring_mul K ((h:B->A) p)
                               (ring_sub K (u$1) (v$1))}` THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L:A^2->bool`]
    PARENT_LATTICE_SUPERSET) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L:A^2->bool`]
    PARENT_LATTICE_SECOND) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L:A^2->bool`]
    PARENT_LATTICE_SCALAR_SUBSET) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L:A^2->bool`;
                 `s:A`] PARENT_LATTICE_AXIS_MULTIPLES) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[adjacent_lattice; PSUBSET] THEN EXISTS_TAC `p:B` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN DISCH_TAC THENL
   [(* p P = L contradicts the second projections *)
    SUBGOAL_THEN `(t:A) IN IMAGE (\v:A^2. v$2) L` MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `ring_1 R:B` THEN ASM_SIMP_TAC[RING_1; RING_MUL_LID];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)
      [SYM th]) THEN
    MP_TAC(ISPECL [`K:A ring`; `(h:B->A) p`; `P:A^2->bool`]
      LATTICE_SCALAR_SECOND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "P" THEN SIMP_TAC[IN_ELIM_THM];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `r:B` STRIP_ASSUME_TAC))) THEN
    UNDISCH_TAC `(t:A) = ring_mul K ((h:B->A) p) y` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `r:B`]
      RING_MONOMORPHISM_NOT_UNIT) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC [`K:A ring`; `t:A`] THEN
    ASM_SIMP_TAC[RING_MUL; RING_1] THEN
    UNDISCH_TAC `(t:A) = ring_mul K ((h:B->A) p) (ring_mul K (h r) t)` THEN
    MATCH_MP_TAC(RING_RULE
     `t = ring_mul (K:A ring) hp (ring_mul K hr t)
      ==> ring_mul K (ring_mul K hr hp) t = ring_mul K (ring_1 K) t`) THEN
    ASM_SIMP_TAC[];
    (* L = P contradicts the x-axis parts *)
    SUBGOAL_THEN
     `ring_div K s ((h:B->A) p) IN {(v:A^2)$1 | v IN P /\ v$2 = ring_0 K}`
    MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `ring_1 R:B` THEN
      ASM_SIMP_TAC[RING_1; RING_MUL_LID; RING_DIV];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o
      check (fun th -> concl th = `L:A^2->bool = P`)) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:B` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `r:B`]
      RING_MONOMORPHISM_NOT_UNIT) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC [`K:A ring`; `s:A`] THEN
    ASM_SIMP_TAC[RING_MUL; RING_1] THEN
    UNDISCH_TAC `ring_div K s ((h:B->A) p) = ring_mul K (h r) s` THEN
    SUBGOAL_THEN `ring_mul K (ring_inv K ((h:B->A) p)) (h p) = ring_1 K /\
                  ring_inv K (h p) IN ring_carrier K /\ h r IN ring_carrier K`
    MP_TAC THENL [ASM_SIMP_TAC[FIELD_MUL_LINV; RING_INV]; ALL_TAC] THEN
    REWRITE_TAC[ring_div] THEN STRIP_TAC THEN
    UNDISCH_TAC `ring_mul K (ring_inv K ((h:B->A) p)) (h p) = ring_1 K` THEN
    REWRITE_TAC[IMP_IMP] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (K:A ring) ip hp = ring_1 K /\
      ring_mul K s ip = ring_mul K hr s
      ==> ring_mul K (ring_mul K hr hp) s = ring_mul K (ring_1 K) s`) THEN
    ASM_SIMP_TAC[]]);;

(* A lattice L' inside L with the same second projection and x-axis part p R *)
(* s has parent L.                                                           *)
let PARENT_LATTICE_EQ_UP = prove
 (`!(R:B ring) (K:A ring) h p L L' s t.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        full_lattice (R,K) h L /\ full_lattice (R,K) h L' /\ L' SUBSET L /\
        s IN ring_carrier K /\ t IN ring_carrier K /\
        {v$1 | v IN L /\ v$2 = ring_0 K} =
        IMAGE (\r. ring_mul K (h r) s) (ring_carrier R) /\
        IMAGE (\v:A^2. v$2) L =
        IMAGE (\r. ring_mul K (h r) t) (ring_carrier R) /\
        {v$1 | v IN L' /\ v$2 = ring_0 K} =
        IMAGE (\r. ring_mul K (h r) (ring_mul K (h p) s)) (ring_carrier R) /\
        IMAGE (\v:A^2. v$2) L' = IMAGE (\r. ring_mul K (h r) t) (ring_carrier R)
        ==> {u:A^2 | ring_vector K u /\
                     ?v w. v IN L' /\ w IN L' /\ w$2 = ring_0 K /\
                           u$2 = v$2 /\
                           w$1 = ring_mul K (h p) (ring_sub K (u$1) (v$1))} =
            L`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
  RING_HOMOMORPHISM_CLAUSES_TAC THEN
  SUBGOAL_THEN `(h:B->A) p IN ring_carrier K /\ ~(h p = ring_0 K)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [full_lattice] o
    check (can (term_match []
      `full_lattice (x:B ring#A ring) (y:B->A) (z:A^2->bool)`) o concl))) THEN
  SUBGOAL_THEN
   `!v:A^2. v IN L ==> v$1 IN ring_carrier K /\ v$2 IN ring_carrier K`
  ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [SUBMODULE_LATTICE_MODULE_ALT] o
      check (fun th -> rand(concl th) = `L:A^2->bool`)) THEN
    ASM_SMT_TAC[RING_VECTOR_2];
    ALL_TAC] THEN
  MATCH_MP_TAC LATTICE_SUBMODULE_EQ_PARTS THEN
  MAP_EVERY EXISTS_TAC [`R:B ring`; `K:A ring`; `h:B->A`] THEN
  ASM_SIMP_TAC[PARENT_LATTICE_SUBMODULE] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L':A^2->bool`]
    PARENT_LATTICE_SECOND) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L':A^2->bool`;
                 `ring_mul K ((h:B->A) p) s`]
    PARENT_LATTICE_AXIS_MULTIPLES) THEN
  ASM_SIMP_TAC[RING_MUL] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `ring_div K (ring_mul K ((h:B->A) p) s) (h p) = s`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[ring_div] THEN
    SUBGOAL_THEN `ring_mul K ((h:B->A) p) (ring_inv K (h p)) = ring_1 K /\
                  ring_inv K (h p) IN ring_carrier K`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_MUL_RINV; RING_INV]; ALL_TAC] THEN
    UNDISCH_TAC
     `ring_mul K ((h:B->A) p) (ring_inv K (h p)) = ring_1 K` THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (K:A ring) hp ip = ring_1 K
      ==> ring_mul K (ring_mul K hp s) ip = s`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `u:A^2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
   (X_CHOOSE_THEN `v:A^2` (X_CHOOSE_THEN `w:A^2` STRIP_ASSUME_TAC))) THEN
  REWRITE_TAC[RING_VECTOR_2] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v:A^2) IN L` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(v:A^2)$1 IN ring_carrier K /\ v$2 IN ring_carrier K`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(w:A^2)$1 IN {(v:A^2)$1 | v IN L' /\ v$2 = ring_0 K}`
  MP_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `w:A^2` THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_IMAGE]] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_sub K ((u:A^2)$1) ((v:A^2)$1) =
                ring_mul K ((h:B->A) r) s`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`K:A ring`; `(h:B->A) p`] THEN
    SUBGOAL_THEN `(h:B->A) r IN ring_carrier K` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL] THEN RING_IDENTITY_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub K ((u:A^2)$1) ((v:A^2)$1) IN
    {(v:A^2)$1 | v IN L /\ v$2 = ring_0 K}`
  MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `r:B` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:A^2` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `L:A^2->bool`;
                 `ring_1 R:B`; `ring_1 R:B`; `v:A^2`; `q:A^2`]
    LATTICE_SUBMODULE_COMBINATION) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_1]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[RING_VECTOR_2_EQ; LAMBDA_2_COMPONENTS] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o
    check (fun th -> rand(concl th) = `(q:A^2)$1`)) THEN
  REWRITE_TAC[ASSUME `(h:B->A)(ring_1 R) = ring_1 K`] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_add (K:A ring) (ring_mul K (ring_1 K) v1)
        (ring_mul K (ring_1 K) (ring_sub K u1 v1)) = u1`) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_0; RING_ADD_RZERO; RING_MUL_RZERO]]);;

(* A lattice L' containing p L with x-axis part R s and second projection p  *)
(* R t is p times the parent of L.                                           *)
let PARENT_LATTICE_EQ_DOWN = prove
 (`!(R:B ring) (K:A ring) h p L L' s t.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        full_lattice (R,K) h L /\ full_lattice (R,K) h L' /\
        IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K (h p))) L
        SUBSET L' /\
        s IN ring_carrier K /\ t IN ring_carrier K /\
        {v$1 | v IN L /\ v$2 = ring_0 K} =
        IMAGE (\r. ring_mul K (h r) s) (ring_carrier R) /\
        IMAGE (\v:A^2. v$2) L =
        IMAGE (\r. ring_mul K (h r) t) (ring_carrier R) /\
        {v$1 | v IN L' /\ v$2 = ring_0 K} =
        IMAGE (\r. ring_mul K (h r) s) (ring_carrier R) /\
        IMAGE (\v:A^2. v$2) L' =
        IMAGE (\r. ring_mul K (h r) (ring_mul K (h p) t)) (ring_carrier R)
        ==> IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K (h p)))
             {u:A^2 | ring_vector K u /\
                      ?v w. v IN L /\ w IN L /\ w$2 = ring_0 K /\
                            u$2 = v$2 /\
                            w$1 = ring_mul K (h p) (ring_sub K (u$1) (v$1))} =
            L'`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
  RING_HOMOMORPHISM_CLAUSES_TAC THEN
  SUBGOAL_THEN `(h:B->A) p IN ring_carrier K /\ ~(h p = ring_0 K)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L:A^2->bool`]
    FULL_LATTICE_PARENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `P = {u:A^2 | ring_vector K u /\
                 ?v w:A^2. v IN L /\ w IN L /\ w$2 = ring_0 K /\
                       u$2 = v$2 /\
                       w$1 = ring_mul K ((h:B->A) p)
                               (ring_sub K (u$1) (v$1))}` THEN
  SUBGOAL_THEN
   `full_lattice (R,K) (h:B->A)
      (IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K (h p))) P)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FULL_LATTICE_IMAGE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L:A^2->bool`]
    PARENT_LATTICE_SECOND) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L:A^2->bool`;
                 `s:A`] PARENT_LATTICE_AXIS_MULTIPLES) THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [full_lattice] o
    check (can (term_match []
      `full_lattice (x:B ring#A ring) (y:B->A) (z:A^2->bool)`) o concl))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `!v:A^2. v IN P ==> ring_vector K v` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MATCH_MP_TAC LATTICE_SUBMODULE_EQ_PARTS THEN
  MAP_EVERY EXISTS_TAC [`R:B ring`; `K:A ring`; `h:B->A`] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[LATTICE_SCALAR_AXIS; LATTICE_SCALAR_SECOND] THEN
  SUBGOAL_THEN `ring_div K s ((h:B->A) p) IN ring_carrier K /\
                ring_mul K (h p) (ring_div K s (h p)) = s`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_DIV] THEN REWRITE_TAC[ring_div] THEN
    SUBGOAL_THEN `ring_mul K ((h:B->A) p) (ring_inv K (h p)) = ring_1 K /\
                  ring_inv K (h p) IN ring_carrier K`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_MUL_RINV; RING_INV]; ALL_TAC] THEN
    UNDISCH_TAC
     `ring_mul K ((h:B->A) p) (ring_inv K (h p)) = ring_1 K` THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (K:A ring) hp ip = ring_1 K
      ==> ring_mul K hp (ring_mul K s ip) = s`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MULTIPLES_SCALE] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN EXPAND_TAC "P" THEN
  REWRITE_TAC[IN_ELIM_THM; RING_VECTOR_2] THEN X_GEN_TAC `u:A^2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (X_CHOOSE_THEN `v:A^2` (X_CHOOSE_THEN `w:A^2` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!x:A^2. x IN L ==> x$1 IN ring_carrier K /\ x$2 IN ring_carrier K`
  ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [SUBMODULE_LATTICE_MODULE_ALT] o
      check (fun th -> rand(concl th) = `L:A^2->bool`)) THEN
    ASM_SMT_TAC[RING_VECTOR_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v:A^2)$1 IN ring_carrier K /\ v$2 IN ring_carrier K /\
                (w:A^2)$1 IN ring_carrier K`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(w:A^2)$1 IN {(v:A^2)$1 | v IN L' /\ v$2 = ring_0 K}`
  MP_TAC THENL
   [UNDISCH_TAC
     `{(v:A^2)$1 | v IN L' /\ v$2 = ring_0 K} =
      IMAGE (\r. ring_mul K ((h:B->A) r) s) (ring_carrier R)` THEN
    DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC
     `{(v:A^2)$1 | v IN L /\ v$2 = ring_0 K} =
      IMAGE (\r. ring_mul K ((h:B->A) r) s) (ring_carrier R)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `w:A^2` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:A^2` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `ring_matrix_vector_mul K (ring_matrix_scalar K ((h:B->A) p)) (v:A^2) IN L'`
  MP_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
      check (fun th -> can (term_match []
        `IMAGE (ring_matrix_vector_mul (K:A ring) (ring_matrix_scalar K c))
               (L:A^2->bool) SUBSET L'`) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_SCALAR; RING_VECTOR_2] THEN
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `L':A^2->bool`;
                 `ring_1 R:B`; `ring_1 R:B`;
                 `(lambda i. ring_mul K ((h:B->A) p) ((v:A^2)$i)):A^2`;
                 `q:A^2`]
    LATTICE_SUBMODULE_COMBINATION) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_1]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_SCALAR; RING_VECTOR_2] THEN
  REWRITE_TAC[RING_VECTOR_2_EQ; LAMBDA_2_COMPONENTS] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o
    check (fun th -> rand(concl th) = `(q:A^2)$1`)) THEN
  REWRITE_TAC[ASSUME `(h:B->A)(ring_1 R) = ring_1 K`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_add (K:A ring) (ring_mul K (ring_1 K) (ring_mul K hp v1))
        (ring_mul K (ring_1 K) (ring_mul K hp (ring_sub K u1 v1))) =
      ring_mul K hp u1`) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[RING_MUL_LID; RING_0; RING_ADD_RZERO; RING_MUL_RZERO;
                 RING_MUL]]);;

(* Adjacent lattices are a lattice and its parent, up to the factor p.       *)
let ADJACENT_LATTICE_PARENT_CASES = prove
 (`!(R:B ring) (K:A ring) h p L L'.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        full_lattice (R,K) h L /\ full_lattice (R,K) h L' /\
        adjacent_lattice (R,K) h L L'
        ==> L = {u:A^2 | ring_vector K u /\
                         ?v w. v IN L' /\ w IN L' /\ w$2 = ring_0 K /\
                               u$2 = v$2 /\
                               w$1 = ring_mul K (h p)
                                       (ring_sub K (u$1) (v$1))} \/
            L' = IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K (h p)))
                  {u:A^2 | ring_vector K u /\
                           ?v w. v IN L /\ w IN L /\ w$2 = ring_0 K /\
                                 u$2 = v$2 /\
                                 w$1 = ring_mul K (h p)
                                         (ring_sub K (u$1) (v$1))}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
  RING_HOMOMORPHISM_CLAUSES_TAC THEN
  SUBGOAL_THEN `(h:B->A) p IN ring_carrier K /\ ~(h p = ring_0 K)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [adjacent_lattice]) THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K ((h:B->A) w)))
          (L:A^2->bool) =
    IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K (h p))) L`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [MP_TAC(ISPECL [`R:B ring`; `p:B`; `w:B`] DVR_IRREDUCIBLE_ASSOCIATES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:B` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`K:A ring`; `(h:B->A) u`; `(h:B->A) p`; `L:A^2->bool`]
      IMAGE_RING_MATRIX_VECTOR_MUL_SCALAR_SCALAR) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[FULL_LATTICE_IMP_SUBSET]; DISCH_THEN(SUBST1_TAC o SYM)]
    THEN AP_TERM_TAC THEN
    MATCH_MP_TAC LATTICE_SCALAR_UNIT THEN EXISTS_TAC `R:B ring` THEN
    ASM_SMT_TAC[full_lattice];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L:A^2->bool`]
    FULL_LATTICE_MULTIPLES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A` (X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!x:A^2. x IN L ==> ring_vector K x`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `L:A^2->bool`]
      FULL_LATTICE_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET; RING_VECTOR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC
   `pL = IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K ((h:B->A) p)))
               (L:A^2->bool)` THEN
  SUBGOAL_THEN
   `{(v:A^2)$1 | v IN pL /\ v$2 = ring_0 K} =
    IMAGE (\r. ring_mul K ((h:B->A) r) (ring_mul K (h p) s)) (ring_carrier R) /\
    IMAGE (\v:A^2. v$2) pL =
    IMAGE (\r. ring_mul K ((h:B->A) r) (ring_mul K (h p) t)) (ring_carrier R)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "pL" THEN
    ASM_SIMP_TAC[LATTICE_SCALAR_AXIS; LATTICE_SCALAR_SECOND] THEN
    ASM_SIMP_TAC[RING_MULTIPLES_SCALE];
    ALL_TAC] THEN
  SUBGOAL_THEN `full_lattice (R,K) (h:B->A) pL` ASSUME_TAC THENL
   [EXPAND_TAC "pL" THEN MATCH_MP_TAC FULL_LATTICE_IMAGE THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[PSUBSET] o
    check (can (term_match [] `(a:A^2->bool) PSUBSET b`) o concl))) THEN
  SUBGOAL_THEN `submodule R (lattice_module (R,K) (h:B->A)) L'` ASSUME_TAC
  THENL [ASM_SMT_TAC[full_lattice]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [SUBMODULE_LATTICE_MODULE_ALT]) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
                 `{(v:A^2)$1 | v IN L' /\ v$2 = ring_0 K}`; `s:A`]
    DVR_MULTIPLES_BETWEEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
      X_GEN_TAC `r:B` THEN DISCH_TAC THEN X_GEN_TAC `v:A^2` THEN
      REPEAT DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `(lambda i. ring_mul K ((h:B->A) r) ((v:A^2)$i)):A^2` THEN
      ASM_SIMP_TAC[LAMBDA_2_COMPONENTS; RING_MUL_RZERO];
      REWRITE_TAC[GSYM(ASSUME
       `{(v:A^2)$1 | v IN pL /\ v$2 = ring_0 K} =
        IMAGE (\r. ring_mul K ((h:B->A) r) (ring_mul K (h p) s))
              (ring_carrier R)`)] THEN
      ASM SET_TAC[];
      REWRITE_TAC[GSYM(ASSUME
       `{(v:A^2)$1 | v IN L /\ v$2 = ring_0 K} =
        IMAGE (\r. ring_mul K ((h:B->A) r) s) (ring_carrier R)`)] THEN
      ASM SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
                 `IMAGE (\v:A^2. v$2) L'`; `t:A`]
    DVR_MULTIPLES_BETWEEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `r:B` THEN DISCH_TAC THEN X_GEN_TAC `v:A^2` THEN
      DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `(lambda i. ring_mul K ((h:B->A) r) ((v:A^2)$i)):A^2` THEN
      ASM_SIMP_TAC[LAMBDA_2_COMPONENTS];
      REWRITE_TAC[GSYM(ASSUME
       `IMAGE (\v:A^2. v$2) pL =
        IMAGE (\r. ring_mul K ((h:B->A) r) (ring_mul K (h p) t))
              (ring_carrier R)`)] THEN
      MATCH_MP_TAC IMAGE_SUBSET THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM(ASSUME
       `IMAGE (\v:A^2. v$2) L =
        IMAGE (\r. ring_mul K ((h:B->A) r) t) (ring_carrier R)`)] THEN
      MATCH_MP_TAC IMAGE_SUBSET THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  STRIP_TAC THEN STRIP_TAC THENL
   [(* P2 = p R t, K1 = p R s: L' = pL *)
    MATCH_MP_TAC(TAUT `F ==> p`) THEN
    UNDISCH_TAC `~(pL:A^2->bool = L')` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC LATTICE_SUBMODULE_EQ_PARTS THEN
    MAP_EVERY EXISTS_TAC [`R:B ring`; `K:A ring`; `h:B->A`] THEN
    ASM_SMT_TAC[full_lattice];
    (* P2 = p R t, K1 = R s: down *)
    DISJ2_TAC THEN CONV_TAC SYM_CONV THEN EXPAND_TAC "pL" THEN
    MATCH_MP_TAC PARENT_LATTICE_EQ_DOWN THEN
    MAP_EVERY EXISTS_TAC [`R:B ring`; `s:A`; `t:A`] THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "pL" THEN ASM_REWRITE_TAC[];
    (* P2 = R t, K1 = p R s: up *)
    DISJ1_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC PARENT_LATTICE_EQ_UP THEN
    MAP_EVERY EXISTS_TAC [`R:B ring`; `s:A`; `t:A`] THEN ASM_REWRITE_TAC[];
    (* P2 = R t, K1 = R s: L' = L *)
    MATCH_MP_TAC(TAUT `F ==> p`) THEN
    UNDISCH_TAC `~(L':A^2->bool = L)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC LATTICE_SUBMODULE_EQ_PARTS THEN
    MAP_EVERY EXISTS_TAC [`R:B ring`; `K:A ring`; `h:B->A`] THEN
    ASM_SMT_TAC[full_lattice]]);;

let ITER_PARENT_LATTICE = prove
 (`!(R:B ring) (K:A ring) h p L s t.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        full_lattice (R,K) h L /\ s IN ring_carrier K /\ t IN ring_carrier K /\
        {v$1 | v IN L /\ v$2 = ring_0 K} =
        IMAGE (\r. ring_mul K (h r) s) (ring_carrier R) /\
        IMAGE (\v:A^2. v$2) L = IMAGE (\r. ring_mul K (h r) t) (ring_carrier R)
        ==> !k. full_lattice (R,K) h
                  (ITER k (\L. {u:A^2 | ring_vector K u /\
                                        ?v w. v IN L /\ w IN L /\
                                              w$2 = ring_0 K /\ u$2 = v$2 /\
                                              w$1 = ring_mul K (h p)
                                                 (ring_sub K (u$1) (v$1))})
                        L) /\
                L SUBSET
                  ITER k (\L. {u:A^2 | ring_vector K u /\
                                       ?v w. v IN L /\ w IN L /\
                                             w$2 = ring_0 K /\ u$2 = v$2 /\
                                             w$1 = ring_mul K (h p)
                                                (ring_sub K (u$1) (v$1))})
                       L /\
                {v$1 | v IN
                       ITER k (\L. {u:A^2 | ring_vector K u /\
                                            ?v w. v IN L /\ w IN L /\
                                                  w$2 = ring_0 K /\
                                                  u$2 = v$2 /\
                                                  w$1 = ring_mul K (h p)
                                                    (ring_sub K (u$1) (v$1))})
                            L /\
                       v$2 = ring_0 K} =
                IMAGE (\r. ring_mul K (h r)
                             (ring_div K s (ring_pow K (h p) k)))
                      (ring_carrier R) /\
                IMAGE (\v:A^2. v$2)
                  (ITER k (\L. {u:A^2 | ring_vector K u /\
                                        ?v w. v IN L /\ w IN L /\
                                              w$2 = ring_0 K /\ u$2 = v$2 /\
                                              w$1 = ring_mul K (h p)
                                                 (ring_sub K (u$1) (v$1))})
                        L) =
                IMAGE (\r. ring_mul K (h r) t) (ring_carrier R)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
  RING_HOMOMORPHISM_CLAUSES_TAC THEN
  SUBGOAL_THEN `(h:B->A) p IN ring_carrier K /\ ~(h p = ring_0 K)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
  INDUCT_TAC THEN REWRITE_TAC[ITER] THENL
   [ASM_SIMP_TAC[SUBSET_REFL; RING_POW_0; RING_DIV_1];
    FIRST_X_ASSUM STRIP_ASSUME_TAC THEN BETA_TAC] THEN
  ABBREV_TAC
   `N = ITER k (\L. {u:A^2 | ring_vector K u /\
                             ?v w. v IN L /\ w IN L /\
                                   w$2 = ring_0 K /\ u$2 = v$2 /\
                                   w$1 = ring_mul K ((h:B->A) p)
                                      (ring_sub K (u$1) (v$1))}) L` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [full_lattice] o
    check (fun th -> concl th = `full_lattice (R,K) (h:B->A) N`)) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `N:A^2->bool`]
    PARENT_LATTICE_SECOND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[FULL_LATTICE_PARENT] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `N:A^2->bool` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC PARENT_LATTICE_SUPERSET THEN
    EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div K s (ring_pow K ((h:B->A) p) (SUC k)) =
    ring_div K (ring_div K s (ring_pow K (h p) k)) (h p)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_div; ring_pow] THEN
    SUBGOAL_THEN `ring_pow K ((h:B->A) p) k IN ring_carrier K /\
                  ~(ring_pow K (h p) k = ring_0 K)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_INV_MUL; RING_MUL_ASSOC; RING_INV; RING_POW] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (K:A ring) (ring_mul K s ia) ib =
      ring_mul K (ring_mul K s ib) ia`) THEN
    ASM_SIMP_TAC[RING_INV; RING_POW];
    ALL_TAC] THEN
  MATCH_MP_TAC PARENT_LATTICE_AXIS_MULTIPLES THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_DIV; RING_POW]);;

(* Two full lattices with the same second projection have a common iterated  *)
(* parent.                                                                   *)
let LATTICE_PARENT_ITER_MEET = prove
 (`!(R:B ring) (K:A ring) h p L M t.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        full_lattice (R,K) h L /\ full_lattice (R,K) h M /\
        t IN ring_carrier K /\ ~(t = ring_0 K) /\
        IMAGE (\v:A^2. v$2) L =
        IMAGE (\r. ring_mul K (h r) t) (ring_carrier R) /\
        IMAGE (\v:A^2. v$2) M = IMAGE (\r. ring_mul K (h r) t) (ring_carrier R)
        ==> ?k j. ITER k (\L. {u:A^2 | ring_vector K u /\
                                       ?v w. v IN L /\ w IN L /\
                                             w$2 = ring_0 K /\ u$2 = v$2 /\
                                             w$1 = ring_mul K (h p)
                                                (ring_sub K (u$1) (v$1))}) L =
                  ITER j (\L. {u:A^2 | ring_vector K u /\
                                       ?v w. v IN L /\ w IN L /\
                                             w$2 = ring_0 K /\ u$2 = v$2 /\
                                             w$1 = ring_mul K (h p)
                                                (ring_sub K (u$1) (v$1))}) M`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
  RING_HOMOMORPHISM_CLAUSES_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    DVR_UNIFORMIZER_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:B->A) p IN ring_carrier K /\ ~(h p = ring_0 K)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L:A^2->bool`]
    FULL_LATTICE_MULTIPLES) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `M:A^2->bool`]
    FULL_LATTICE_MULTIPLES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s':A` (X_CHOOSE_THEN `t':A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A` (X_CHOOSE_THEN `t'':A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))))))) THEN
  SUBGOAL_THEN
   `!N:A^2->bool. full_lattice (R,K) (h:B->A) N /\
                  IMAGE (\v:A^2. v$2) N =
                  IMAGE (\r. ring_mul K (h r) t) (ring_carrier R)
                  ==> ?w. w IN N /\ w$2 = t /\ w$1 IN ring_carrier K`
  ASSUME_TAC THENL
   [X_GEN_TAC `N:A^2->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(t:A) IN IMAGE (\v:A^2. v$2) N` MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `ring_1 R:B` THEN ASM_SIMP_TAC[RING_1; RING_MUL_LID];
      REWRITE_TAC[IN_IMAGE] THEN MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `w:A^2` THEN
      DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC) THEN
      ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `N:A^2->bool`]
      FULL_LATTICE_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET; RING_VECTOR_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `w:A^2`) THEN
    ASM_SIMP_TAC[RING_VECTOR_2];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `L:A^2->bool`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `M:A^2->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w':A^2` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A^2` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `d = ring_sub K ((w:A^2)$1) ((w':A^2)$1)` THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier K` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  ABBREV_TAC
   `e = min (dedekind_valuation (R,K) (h:B->A) (ideal_generated R {p}) s)
            (min (dedekind_valuation (R,K) h (ideal_generated R {p}) s')
                 (if d = ring_0 K
                  then dedekind_valuation (R,K) h (ideal_generated R {p}) s
                  else dedekind_valuation (R,K) h (ideal_generated R {p})
                         d))` THEN
  MAP_EVERY EXISTS_TAC
   [`num_of_int(dedekind_valuation (R,K) (h:B->A) (ideal_generated R {p}) s -
                e)`;
    `num_of_int(dedekind_valuation (R,K) (h:B->A) (ideal_generated R {p}) s' -
                e)`] THEN
  SUBGOAL_THEN
   `e <= dedekind_valuation (R,K) (h:B->A) (ideal_generated R {p}) s /\
    e <= dedekind_valuation (R,K) h (ideal_generated R {p}) s' /\
    (d = ring_0 K \/
     e <= dedekind_valuation (R,K) h (ideal_generated R {p}) d)`
  (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THENL
   [EXPAND_TAC "e" THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `k = num_of_int(dedekind_valuation (R,K) (h:B->A) (ideal_generated R {p}) s -
                   e)` THEN
  ABBREV_TAC
   `j = num_of_int(dedekind_valuation (R,K) (h:B->A) (ideal_generated R {p})
                     s' -
                   e)` THEN
  SUBGOAL_THEN
   `&k = dedekind_valuation (R,K) (h:B->A) (ideal_generated R {p}) s - e /\
    &j = dedekind_valuation (R,K) h (ideal_generated R {p}) s' - e`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN EXPAND_TAC "j" THEN CONJ_TAC THEN
    MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (term_match [] `(e:int) <= x`) (concl th)))) THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L:A^2->bool`;
                 `s:A`; `t:A`] ITER_PARENT_LATTICE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o SPEC `k:num`)] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `M:A^2->bool`;
                 `s':A`; `t:A`] ITER_PARENT_LATTICE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o SPEC `j:num`)] THEN
  ABBREV_TAC
   `N2 = ITER j (\L. {u:A^2 | ring_vector K u /\
                              ?v w. v IN L /\ w IN L /\
                                    w$2 = ring_0 K /\ u$2 = v$2 /\
                                    w$1 = ring_mul K ((h:B->A) p)
                                       (ring_sub K (u$1) (v$1))}) M` THEN
  ABBREV_TAC
   `N1 = ITER k (\L. {u:A^2 | ring_vector K u /\
                              ?v w. v IN L /\ w IN L /\
                                    w$2 = ring_0 K /\ u$2 = v$2 /\
                                    w$1 = ring_mul K ((h:B->A) p)
                                       (ring_sub K (u$1) (v$1))}) L` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_div K s' (ring_pow K ((h:B->A) p) j) IN ring_carrier K /\
    ~(ring_div K s' (ring_pow K (h p) j) = ring_0 K) /\
    dedekind_valuation (R,K) h (ideal_generated R {p})
      (ring_div K s' (ring_pow K (h p) j)) = e /\
    ring_div K s (ring_pow K ((h:B->A) p) k) IN ring_carrier K /\
    ~(ring_div K s (ring_pow K (h p) k) = ring_0 K) /\
    dedekind_valuation (R,K) h (ideal_generated R {p})
      (ring_div K s (ring_pow K (h p) k)) = e`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `!n. ring_pow K ((h:B->A) p) n IN ring_carrier K /\
                      ~(ring_pow K (h p) n = ring_0 K)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_DIV; FIELD_DIV_EQ_0; DEDEKIND_VALUATION_DIV;
                 DEDEKIND_VALUATION_POW] THEN
    ASM_REWRITE_TAC[INT_MUL_RID] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC LATTICE_SUBMODULE_EQ_COMMON THEN
  MAP_EVERY EXISTS_TAC [`R:B ring`; `K:A ring`; `h:B->A`; `t:A`; `w:A^2`] THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [full_lattice] o
    check (can (term_match []
      `full_lattice (x:B ring#A ring) (y:B->A) (z:A^2->bool)`) o concl))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
                   `ring_div K s (ring_pow K ((h:B->A) p) k)`;
                   `ring_div K s' (ring_pow K ((h:B->A) p) j)`]
      DVR_MULTIPLES_EQ_VALUATION) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(d:A) IN {(v:A^2)$1 | v IN N2 /\ v$2 = ring_0 K}` MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
                   `ring_div K s' (ring_pow K ((h:B->A) p) j)`]
      DVR_BALL_MULTIPLES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:A^2` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `N2:A^2->bool`;
                 `ring_1 R:B`; `ring_1 R:B`; `w':A^2`; `q:A^2`]
    LATTICE_SUBMODULE_COMBINATION) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_1] THEN ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[RING_VECTOR_2_EQ; LAMBDA_2_COMPONENTS] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o
    check (fun th -> rand(concl th) = `(q:A^2)$1`)) THEN
  REWRITE_TAC[ASSUME `(h:B->A)(ring_1 R) = ring_1 K`] THEN
  CONJ_TAC THENL
   [EXPAND_TAC "d" THEN
    MATCH_MP_TAC(RING_RULE
     `ring_add (K:A ring) (ring_mul K (ring_1 K) w1')
        (ring_mul K (ring_1 K) (ring_sub K w1 w1')) = w1`) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[RING_MUL_LID; RING_ADD_RZERO; RING_0]]);;

(* ------------------------------------------------------------------------- *)
(* The degree and the parent on vertices.                                    *)
(* ------------------------------------------------------------------------- *)

(* The degree v(s) - v(t) of a full lattice with x-axis part R s and second  *)
(* projection R t is a function of its vertex.                               *)
let LATTICE_VERTEX_DEGREE_EXISTS = prove
 (`!(R:B ring) (K:A ring) h p.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p
        ==> ?d. !L s t.
                  full_lattice (R,K) h L /\
                  s IN ring_carrier K /\ ~(s = ring_0 K) /\
                  t IN ring_carrier K /\ ~(t = ring_0 K) /\
                  {v$1 | v IN L /\ v$2 = ring_0 K} =
                  IMAGE (\r. ring_mul K (h r) s) (ring_carrier R) /\
                  IMAGE (\v:A^2. v$2) L =
                  IMAGE (\r. ring_mul K (h r) t) (ring_carrier R)
                  ==> d(lattice_vertex (R,K) h L) =
                      dedekind_valuation (R,K) h (ideal_generated R {p}) s -
                      dedekind_valuation (R,K) h (ideal_generated R {p}) t`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    DVR_UNIFORMIZER_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* invariance under a unit scalar *)
  SUBGOAL_THEN
   `!L L' c s t s' t'.
        full_lattice (R,K) h L /\ ring_unit K c /\
        L' = IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K c)) L /\
        s IN ring_carrier K /\ ~(s = ring_0 K) /\
        t IN ring_carrier K /\ ~(t = ring_0 K) /\
        s' IN ring_carrier K /\ ~(s' = ring_0 K) /\
        t' IN ring_carrier K /\ ~(t' = ring_0 K) /\
        {(v:A^2)$1 | v IN L /\ v$2 = ring_0 K} =
        IMAGE (\r. ring_mul K ((h:B->A) r) s) (ring_carrier R) /\
        IMAGE (\v:A^2. v$2) L =
        IMAGE (\r. ring_mul K ((h:B->A) r) t) (ring_carrier R) /\
        {(v:A^2)$1 | v IN L' /\ v$2 = ring_0 K} =
        IMAGE (\r. ring_mul K ((h:B->A) r) s') (ring_carrier R) /\
        IMAGE (\v:A^2. v$2) L' =
        IMAGE (\r. ring_mul K ((h:B->A) r) t') (ring_carrier R)
        ==> dedekind_valuation (R,K) h (ideal_generated R {p}) s' -
            dedekind_valuation (R,K) h (ideal_generated R {p}) t' =
            dedekind_valuation (R,K) h (ideal_generated R {p}) s -
            dedekind_valuation (R,K) h (ideal_generated R {p}) t`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o
      check (fun th -> lhs(concl th) = `L':A^2->bool`)) THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier K /\ ~(c = ring_0 K)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[FIELD_UNIT]; ALL_TAC] THEN
    SUBGOAL_THEN `!v:A^2. v IN L ==> ring_vector K v` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `L:A^2->bool`]
        FULL_LATTICE_IMP_SUBSET) THEN
      ASM_REWRITE_TAC[SUBSET; RING_VECTOR_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    UNDISCH_TAC
     `IMAGE (\v:A^2. v$2)
       (IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K c)) L) =
      IMAGE (\r. ring_mul K ((h:B->A) r) t') (ring_carrier R)` THEN
    UNDISCH_TAC
     `{(v:A^2)$1 | v IN IMAGE (ring_matrix_vector_mul K
                                (ring_matrix_scalar K c)) L /\
                   v$2 = ring_0 K} =
      IMAGE (\r. ring_mul K ((h:B->A) r) s') (ring_carrier R)` THEN
    ASM_SIMP_TAC[LATTICE_SCALAR_AXIS; LATTICE_SCALAR_SECOND;
                 RING_MULTIPLES_SCALE] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
                   `ring_mul K c (s:A)`; `s':A`]
      DVR_MULTIPLES_EQ_VALUATION) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
                   `ring_mul K c (t:A)`; `t':A`]
      DVR_MULTIPLES_EQ_VALUATION) THEN
    ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[DEDEKIND_VALUATION_MUL] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC
   `\x. @n:int. ?L s t. L IN x /\ full_lattice (R,K) (h:B->A) L /\
                        s IN ring_carrier K /\ ~(s = ring_0 K) /\
                        t IN ring_carrier K /\ ~(t = ring_0 K) /\
                        {(v:A^2)$1 | v IN L /\ v$2 = ring_0 K} =
                        IMAGE (\r. ring_mul K (h r) s) (ring_carrier R) /\
                        IMAGE (\v:A^2. v$2) L =
                        IMAGE (\r. ring_mul K (h r) t) (ring_carrier R) /\
                        n = dedekind_valuation (R,K) h (ideal_generated R {p})
                              s -
                            dedekind_valuation (R,K) h (ideal_generated R {p})
                              t`
  THEN
  MAP_EVERY X_GEN_TAC [`L:A^2->bool`; `s:A`; `t:A`] THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `n:int` THEN
  BETA_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `L':A^2->bool` (X_CHOOSE_THEN `s':A`
      (X_CHOOSE_THEN `t':A` STRIP_ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`L:A^2->bool`; `L':A^2->bool`] THEN
    UNDISCH_TAC `(L':A^2->bool) IN lattice_vertex (R,K) (h:B->A) L` THEN
    REWRITE_TAC[IN_LATTICE_VERTEX] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `{(v:A^2)$1 | v IN L' /\ v$2 = ring_0 K} =
      IMAGE (\r. ring_mul K ((h:B->A) r) s') (ring_carrier R)` THEN
    UNDISCH_TAC
     `IMAGE (\v:A^2. v$2) L' =
      IMAGE (\r. ring_mul K ((h:B->A) r) t') (ring_carrier R)` THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN
    MAP_EVERY EXISTS_TAC [`L:A^2->bool`; `s:A`; `t:A`] THEN
    ASM_SIMP_TAC[LATTICE_VERTEX_REFL]]);;

(* The parent on vertices.                                                   *)
let LATTICE_VERTEX_PARENT_EXISTS = prove
 (`!(R:B ring) (K:A ring) h p.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p
        ==> ?par. !L. full_lattice (R,K) h L
                      ==> par(lattice_vertex (R,K) h L) =
                          lattice_vertex (R,K) h
                           {u:A^2 | ring_vector K u /\
                                    ?v w. v IN L /\ w IN L /\
                                          w$2 = ring_0 K /\ u$2 = v$2 /\
                                          w$1 = ring_mul K (h p)
                                                  (ring_sub K (u$1) (v$1))}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
  EXISTS_TAC
   `\x:(A^2->bool)->bool. lattice_vertex (R,K) (h:B->A)
         {u:A^2 | ring_vector K u /\
                  ?v w:A^2. v IN (@L. L IN x) /\ w IN (@L. L IN x) /\
                        w$2 = ring_0 K /\ u$2 = v$2 /\
                        w$1 = ring_mul K (h p) (ring_sub K (u$1) (v$1))}` THEN
  X_GEN_TAC `L:A^2->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
                 `lattice_vertex (R,K) (h:B->A) L`]
    LATTICE_VERTICES_REPRESENTATIVE) THEN
  ASM_SIMP_TAC[LATTICE_VERTEX_IN_LATTICE_VERTICES] THEN
  ABBREV_TAC `L0 = @L'. L' IN lattice_vertex (R,K) (h:B->A) L` THEN
  REWRITE_TAC[IN_LATTICE_VERTEX] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)) STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o
    check (fun th -> lhs(concl th) = `L0:A^2->bool`)) THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier K /\ ~(c = ring_0 K)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[FIELD_UNIT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L:A^2->bool`;
                 `c:A`] PARENT_LATTICE_SCALAR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `L:A^2->bool`]
      FULL_LATTICE_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET; RING_VECTOR_GROUP; IN_ELIM_THM];
    DISCH_THEN SUBST1_TAC] THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L:A^2->bool`]
    FULL_LATTICE_PARENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  W(fun (asl,w) ->
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; rand(lhs w); rand(rhs w)]
      LATTICE_VERTEX_EQ)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FULL_LATTICE_IMAGE THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP];
    DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[]]);;

let LATTICE_VERTEX_PARENT_DEGREE = prove
 (`!(R:B ring) (K:A ring) h p par d.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        (!L. full_lattice (R,K) h L
             ==> par(lattice_vertex (R,K) h L) =
                 lattice_vertex (R,K) h
                  {u:A^2 | ring_vector K u /\
                           ?v w. v IN L /\ w IN L /\
                                 w$2 = ring_0 K /\ u$2 = v$2 /\
                                 w$1 = ring_mul K (h p)
                                         (ring_sub K (u$1) (v$1))}) /\
        (!L s t.
            full_lattice (R,K) h L /\
            s IN ring_carrier K /\ ~(s = ring_0 K) /\
            t IN ring_carrier K /\ ~(t = ring_0 K) /\
            {v$1 | v IN L /\ v$2 = ring_0 K} =
            IMAGE (\r. ring_mul K (h r) s) (ring_carrier R) /\
            IMAGE (\v:A^2. v$2) L =
            IMAGE (\r. ring_mul K (h r) t) (ring_carrier R)
            ==> d(lattice_vertex (R,K) h L) =
                dedekind_valuation (R,K) h (ideal_generated R {p}) s -
                dedekind_valuation (R,K) h (ideal_generated R {p}) t)
        ==> !x. x IN lattice_vertices (R,K) h
                ==> par x IN lattice_vertices (R,K) h /\
                    {x,par x} IN bruhat_tits_edges (R,K) h /\
                    d(par x):int = d x - &1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "par")
     (LABEL_TAC "deg"))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
  RING_HOMOMORPHISM_CLAUSES_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    DVR_UNIFORMIZER_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:B->A) p IN ring_carrier K /\ ~(h p = ring_0 K)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
  X_GEN_TAC `x:(A^2->bool)->bool` THEN
  DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [IN_LATTICE_VERTICES]) THEN
  DISCH_THEN(X_CHOOSE_THEN `L:A^2->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    SUBST1_TAC)) THEN
  USE_THEN "par" (fun th -> ASM_SIMP_TAC[th]) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L:A^2->bool`]
    FULL_LATTICE_PARENT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `P = {u:A^2 | ring_vector K u /\
                 ?v w:A^2. v IN L /\ w IN L /\ w$2 = ring_0 K /\
                       u$2 = v$2 /\
                       w$1 = ring_mul K ((h:B->A) p)
                               (ring_sub K (u$1) (v$1))}` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `d(lattice_vertex (R,K) (h:B->A) P):int = d(lattice_vertex (R,K) h L) - &1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L:A^2->bool`]
      FULL_LATTICE_MULTIPLES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:A` (X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC)) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [full_lattice] o
      check (fun th -> concl th = `full_lattice (R,K) (h:B->A) L`)) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L:A^2->bool`]
      PARENT_LATTICE_SECOND) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L:A^2->bool`;
                   `s:A`] PARENT_LATTICE_AXIS_MULTIPLES) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    USE_THEN "deg" (MP_TAC o ISPECL
     [`P:A^2->bool`; `ring_div K s ((h:B->A) p)`; `t:A`]) THEN
    USE_THEN "deg" (MP_TAC o ISPECL [`L:A^2->bool`; `s:A`; `t:A`]) THEN
    ASM_SIMP_TAC[RING_DIV; FIELD_DIV_EQ_0] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN
    ASM_SIMP_TAC[DEDEKIND_VALUATION_DIV] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[LATTICE_VERTEX_IN_LATTICE_VERTICES] THEN
  REWRITE_TAC[bruhat_tits_edges; IN_RELATION_GRAPH] THEN
  ASM_SIMP_TAC[LATTICE_VERTEX_IN_LATTICE_VERTICES] THEN CONJ_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `d:((A^2->bool)->bool)->int`) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`P:A^2->bool`; `L:A^2->bool`] THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "P" THEN
    MATCH_MP_TAC ADJACENT_PARENT_LATTICE THEN ASM_REWRITE_TAC[]]);;

let LATTICE_VERTEX_PARENT_EDGES = prove
 (`!(R:B ring) (K:A ring) h p par.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        (!L. full_lattice (R,K) h L
             ==> par(lattice_vertex (R,K) h L) =
                 lattice_vertex (R,K) h
                  {u:A^2 | ring_vector K u /\
                           ?v w. v IN L /\ w IN L /\
                                 w$2 = ring_0 K /\ u$2 = v$2 /\
                                 w$1 = ring_mul K (h p)
                                         (ring_sub K (u$1) (v$1))})
        ==> !x y. {x,y} IN bruhat_tits_edges (R,K) h
                  ==> y = par x \/ x = par y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "par")))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
  SUBGOAL_THEN `(h:B->A) p IN ring_carrier K /\ ~(h p = ring_0 K)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!L L'. full_lattice (R,K) (h:B->A) L /\ full_lattice (R,K) h L' /\
           adjacent_lattice (R,K) h L L'
           ==> lattice_vertex (R,K) h L = par(lattice_vertex (R,K) h L') \/
               lattice_vertex (R,K) h L' = par(lattice_vertex (R,K) h L)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`L:A^2->bool`; `L':A^2->bool`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L:A^2->bool`;
                   `L':A^2->bool`] ADJACENT_LATTICE_PARENT_CASES) THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "par" (fun th -> ASM_SIMP_TAC[th]) THEN
    STRIP_TAC THENL
     [DISJ1_TAC THEN AP_TERM_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISJ2_TAC THEN FIRST_X_ASSUM SUBST1_TAC] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L:A^2->bool`]
      FULL_LATTICE_PARENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN
    W(fun (asl,w) ->
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; rand(lhs w);
                     rand(rhs w)] LATTICE_VERTEX_EQ)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FULL_LATTICE_IMAGE THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP THEN
      ASM_SIMP_TAC[FIELD_UNIT];
      DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `(h:B->A) p` THEN
      ASM_SIMP_TAC[FIELD_UNIT]];
    ALL_TAC] THEN
  REWRITE_TAC[bruhat_tits_edges; IN_RELATION_GRAPH] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SMT_TAC[]);;

let LATTICE_VERTEX_PARENT_ANCESTOR = prove
 (`!(R:B ring) (K:A ring) h p par.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        (!L. full_lattice (R,K) h L
             ==> par(lattice_vertex (R,K) h L) =
                 lattice_vertex (R,K) h
                  {u:A^2 | ring_vector K u /\
                           ?v w. v IN L /\ w IN L /\
                                 w$2 = ring_0 K /\ u$2 = v$2 /\
                                 w$1 = ring_mul K (h p)
                                         (ring_sub K (u$1) (v$1))})
        ==> !x y. x IN lattice_vertices (R,K) h /\
                  y IN lattice_vertices (R,K) h
                  ==> ?m n. ITER m par x = ITER n par y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "par")))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  RING_HOMOMORPHISM_CLAUSES_TAC THEN
  SUBGOAL_THEN
   `!n L. full_lattice (R,K) (h:B->A) L
          ==> full_lattice (R,K) h
               (ITER n (\L. {u:A^2 | ring_vector K u /\
                                     ?v w. v IN L /\ w IN L /\
                                           w$2 = ring_0 K /\ u$2 = v$2 /\
                                           w$1 = ring_mul K (h p)
                                              (ring_sub K (u$1) (v$1))}) L) /\
              ITER n par (lattice_vertex (R,K) h L) =
              lattice_vertex (R,K) h
               (ITER n (\L. {u:A^2 | ring_vector K u /\
                                     ?v w. v IN L /\ w IN L /\
                                           w$2 = ring_0 K /\ u$2 = v$2 /\
                                           w$1 = ring_mul K (h p)
                                              (ring_sub K (u$1) (v$1))}) L)`
  (LABEL_TAC "iter") THENL
   [INDUCT_TAC THEN REWRITE_TAC[ITER] THEN X_GEN_TAC `L:A^2->bool` THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `L:A^2->bool`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    BETA_TAC THEN
    USE_THEN "par" (fun th -> ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC FULL_LATTICE_PARENT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_LATTICE_VERTICES] THEN
  MAP_EVERY X_GEN_TAC [`x:(A^2->bool)->bool`; `y:(A^2->bool)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `L:A^2->bool` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
   (X_CHOOSE_THEN `M:A^2->bool` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L:A^2->bool`]
    FULL_LATTICE_MULTIPLES) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `M:A^2->bool`]
    FULL_LATTICE_MULTIPLES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s':A` (X_CHOOSE_THEN `t':A` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A` (X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ring_div K t (t':A) IN ring_carrier K /\
                ~(ring_div K t t' = ring_0 K) /\
                ring_mul K (ring_div K t t') t' = t`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_DIV; FIELD_DIV_EQ_0] THEN
    REWRITE_TAC[ring_div] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; FIELD_MUL_LINV; RING_INV;
                 RING_MUL_RID];
    ALL_TAC] THEN
  ABBREV_TAC `c = ring_div K t (t':A)` THEN
  ABBREV_TAC
   `M' = IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K c))
               (M:A^2->bool)` THEN
  SUBGOAL_THEN `full_lattice (R,K) (h:B->A) M'` ASSUME_TAC THENL
   [EXPAND_TAC "M'" THEN MATCH_MP_TAC FULL_LATTICE_IMAGE THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN `lattice_vertex (R,K) (h:B->A) M = lattice_vertex (R,K) h M'`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `M:A^2->bool`;
                   `M':A^2->bool`] LATTICE_VERTEX_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `c:A` THEN ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\v:A^2. v$2) M' =
    IMAGE (\r. ring_mul K ((h:B->A) r) t) (ring_carrier R)`
  ASSUME_TAC THENL
   [EXPAND_TAC "M'" THEN
    MP_TAC(ISPECL [`K:A ring`; `c:A`; `M:A^2->bool`] LATTICE_SCALAR_SECOND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `M:A^2->bool`]
        FULL_LATTICE_IMP_SUBSET) THEN
      ASM_REWRITE_TAC[SUBSET; RING_VECTOR_GROUP; IN_ELIM_THM];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RING_MULTIPLES_SCALE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L:A^2->bool`;
                 `M':A^2->bool`; `t:A`] LATTICE_PARENT_ITER_MEET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_TAC `n:num`)) THEN
  MAP_EVERY EXISTS_TAC [`m:num`; `n:num`] THEN
  USE_THEN "iter" (fun th -> ASM_SIMP_TAC[th]));;

let BRUHAT_TITS_TREE = prove
 (`!(R:B ring) (K:A ring) h.
        DVR R /\ field_of_fractions (R,K) h
        ==> graph_tree (lattice_vertices (R,K) h) (bruhat_tits_edges (R,K) h)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `p:B` o MATCH_MP DVR_EXISTS_IRREDUCIBLE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    LATTICE_VERTEX_PARENT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `par:((A^2->bool)->bool)->((A^2->bool)->bool)`) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    LATTICE_VERTEX_DEGREE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `d:((A^2->bool)->bool)->int`) THEN
  MATCH_MP_TAC GRAPH_TREE_PARENT THEN
  MAP_EVERY EXISTS_TAC
   [`par:((A^2->bool)->bool)->((A^2->bool)->bool)`;
    `d:((A^2->bool)->bool)->int`] THEN
  REWRITE_TAC[SIMPLE_GRAPH_BRUHAT_TITS_EDGES] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `standard_lattice_vertex (R,K) (h:B->A)` THEN
    ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES];
    MATCH_MP_TAC LATTICE_VERTEX_PARENT_DEGREE THEN
    EXISTS_TAC `p:B` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC LATTICE_VERTEX_PARENT_EDGES THEN
    EXISTS_TAC `p:B` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC LATTICE_VERTEX_PARENT_ANCESTOR THEN
    EXISTS_TAC `p:B` THEN ASM_REWRITE_TAC[]]);;

(* Integer powers are group_zpow in the unit group of K.                     *)
let FULL_LATTICE_TRIANGULAR = prove
 (`!(R:B ring) (K:A ring) h p L.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        full_lattice (R,K) h L
        ==> ?c n beta g.
              ring_unit K c /\ beta IN ring_carrier K /\
              g IN group_carrier(general_linear_group K) /\
              g = ring_mat2 (group_zpow (unit_group K) (h p) n) beta
                            (ring_0 K) (ring_1 K) /\
              L = IMAGE (ring_matrix_vector_mul K
                          (ring_matrix_mul K (ring_matrix_scalar K c) g))
                        (standard_lattice (R,K) h)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  RING_HOMOMORPHISM_CLAUSES_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    DVR_UNIFORMIZER_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L:A^2->bool`]
    FULL_LATTICE_MULTIPLES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A` (X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [full_lattice]) THEN
  SUBGOAL_THEN
   `!v:A^2. v IN L ==> v$1 IN ring_carrier K /\ v$2 IN ring_carrier K`
  ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [SUBMODULE_LATTICE_MODULE_ALT]) THEN
    ASM_SMT_TAC[RING_VECTOR_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `?w:A^2. w IN L /\ w$2 = t` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(t:A) IN IMAGE (\v:A^2. v$2) L` MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `ring_1 R:B` THEN ASM_SIMP_TAC[RING_1; RING_MUL_LID];
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:A^2)$1 IN ring_carrier K` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `n = dedekind_valuation (R,K) (h:B->A) (ideal_generated R {p}) s -
        dedekind_valuation (R,K) h (ideal_generated R {p}) t` THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `n:int`]
    DVR_ZPOW_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `z = group_zpow (unit_group K) ((h:B->A) p) n` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_div K ((w:A^2)$1) t IN ring_carrier K /\
                ring_mul K t (ring_div K (w$1) t) = w$1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_DIV] THEN REWRITE_TAC[ring_div] THEN
    SUBGOAL_THEN `ring_mul K (t:A) (ring_inv K t) = ring_1 K /\
                  ring_inv K t IN ring_carrier K`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_MUL_RINV; RING_INV]; ALL_TAC] THEN
    UNDISCH_TAC `ring_mul K (t:A) (ring_inv K t) = ring_1 K` THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (K:A ring) t it = ring_1 K
      ==> ring_mul K t (ring_mul K w1 it) = w1`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `beta = ring_div K ((w:A^2)$1) t` THEN
  MAP_EVERY EXISTS_TAC
   [`t:A`; `n:int`; `beta:A`;
    `ring_mat2 (z:A) beta (ring_0 K) (ring_1 K)`] THEN
  ASM_SIMP_TAC[FIELD_UNIT; IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1;
               RING_MUL_RID; RING_MUL_RZERO; RING_SUB_RZERO; RING_MUL] THEN
  (* R(t z) = R s *)
  SUBGOAL_THEN
   `IMAGE (\r. ring_mul K ((h:B->A) r) (ring_mul K t z)) (ring_carrier R) =
    IMAGE (\r. ring_mul K (h r) s) (ring_carrier R)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
                   `ring_mul K t (z:A)`; `s:A`] DVR_MULTIPLES_EQ_VALUATION) THEN
    ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[DEDEKIND_VALUATION_MUL] THEN
    MP_TAC(ASSUME
     `dedekind_valuation (R,K) (h:B->A) (ideal_generated R {p}) s -
      dedekind_valuation (R,K) h (ideal_generated R {p}) t = n`) THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  (* the matrix on vectors *)
  SUBGOAL_THEN
   `!v:A^2. ring_vector K v
            ==> ring_matrix_vector_mul K
                  (ring_matrix_mul K (ring_matrix_scalar K t)
                    (ring_mat2 z beta (ring_0 K) (ring_1 K))) v =
                (lambda i. if i = 1
                           then ring_add K (ring_mul K (ring_mul K t z) (v$1))
                                           (ring_mul K ((w:A^2)$1) (v$2))
                           else ring_mul K t (v$2))`
  ASSUME_TAC THENL
   [X_GEN_TAC `v:A^2` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [RING_VECTOR_2]) THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_ASSOC; RING_MATRIX_SCALAR;
                 RING_MATRIX_MAT2; RING_0; RING_1] THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_MAT2; RING_0; RING_1] THEN
    W(fun (asl,w) -> MP_TAC(ISPECL [`K:A ring`; `t:A`;
      rand(lhand w)] RING_MATRIX_VECTOR_MUL_SCALAR)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_VECTOR_2; LAMBDA_2_COMPONENTS; ARITH] THEN
      REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[RING_VECTOR_2_EQ; LAMBDA_2_COMPONENTS; ARITH] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o
        check (fun th -> rand(concl th) = `(w:A^2)$1`)) THEN
      RING_IDENTITY_TAC;
      RING_IDENTITY_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul K t (z:A) IN {(v:A^2)$1 | v IN L /\ v$2 = ring_0 K}`
  MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      can (term_match [] `IMAGE (\r. ring_mul K ((h:B->A) r) (ring_mul K t z))
                                (ring_carrier R) = x`) (concl th))) THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_1 R:B` THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_LID; RING_MUL];
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:A^2` STRIP_ASSUME_TAC)] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `u:A^2` THEN
  REWRITE_TAC[IN_IMAGE; IN_STANDARD_LATTICE] THEN EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(u:A^2)$2 IN IMAGE (\v:A^2. v$2) L` MP_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `u:A^2` THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_IMAGE]] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `L:A^2->bool`;
                   `ring_1 R:B`; `ring_neg R b:B`; `u:A^2`; `w:A^2`]
      LATTICE_SUBMODULE_COMBINATION) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_1; RING_NEG]; DISCH_TAC] THEN
    SUBGOAL_THEN
     `((lambda i. ring_add K (ring_mul K ((h:B->A) (ring_1 R)) ((u:A^2)$i))
                    (ring_mul K (h (ring_neg R b)) ((w:A^2)$i))):A^2)$1 IN
      {(v:A^2)$1 | v IN L /\ v$2 = ring_0 K}`
    MP_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC
       `(lambda i. ring_add K (ring_mul K ((h:B->A) (ring_1 R)) ((u:A^2)$i))
                    (ring_mul K (h (ring_neg R b)) ((w:A^2)$i))):A^2` THEN
      ASM_REWRITE_TAC[LAMBDA_2_COMPONENTS] THEN
      SUBGOAL_THEN `(h:B->A) b IN ring_carrier K` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_1; RING_NEG; RING_MUL_LNEG] THEN
      RING_IDENTITY_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      can (term_match [] `IMAGE (\r. ring_mul K ((h:B->A) r) (ring_mul K t z))
                                (ring_carrier R) = x`) (concl th))) THEN
    REWRITE_TAC[IN_IMAGE; LAMBDA_2_COMPONENTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(lambda i. if i = 1 then (h:B->A) a else h b):A^2` THEN
    REWRITE_TAC[LAMBDA_2_COMPONENTS; ARITH] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[FUN_IN_IMAGE]] THEN
    SUBGOAL_THEN `ring_vector K
      ((lambda i. if i = 1 then (h:B->A) a else h b):A^2)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_VECTOR_2; LAMBDA_2_COMPONENTS; ARITH];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[RING_VECTOR_2_EQ; LAMBDA_2_COMPONENTS; ARITH] THEN
    SUBGOAL_THEN `(h:B->A) a IN ring_carrier K /\ (u:A^2)$1 IN ring_carrier K /\
                  (q:A^2)$1 IN ring_carrier K /\ h b IN ring_carrier K`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> can (term_match []
        `ring_add (K:A ring) (ring_mul K (ring_1 K) ((u:A^2)$1)) x = y`)
        (concl th))) THEN
      ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC(RING_RULE
       `ring_add (K:A ring) (ring_mul K (ring_1 K) u1)
          (ring_mul K (ring_neg K hb) w1) = ring_mul K ha q1
        ==> u1 = ring_add K (ring_mul K q1 ha) (ring_mul K w1 hb)`) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN RING_IDENTITY_TAC];
    DISCH_THEN(X_CHOOSE_THEN `x:A^2` (CONJUNCTS_THEN2 SUBST1_TAC
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC)
                      (X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC)))) THEN
    SUBGOAL_THEN `ring_vector K (x:A^2)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_VECTOR_2]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `L:A^2->bool`;
                   `a:B`; `b:B`; `q:A^2`; `w:A^2`]
      LATTICE_SUBMODULE_COMBINATION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[RING_VECTOR_2_EQ; LAMBDA_2_COMPONENTS; ARITH] THEN
    SUBGOAL_THEN `(h:B->A) a IN ring_carrier K /\
                  (h:B->A) b IN ring_carrier K /\
                  (q:A^2)$1 IN ring_carrier K`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_THEN `ring_mul K t (z:A) = (q:A^2)$1` (SUBST1_TAC o SYM) THEN
    CONJ_TAC THEN RING_IDENTITY_TAC]);;

let EXISTS_LATTICE_VERTEX_ACTION_STANDARD_EQ = prove
 (`!(R:B ring) (K:A ring) h x.
        DVR R /\ field_of_fractions (R,K) h /\ x IN lattice_vertices (R,K) h
        ==> ?g. g IN group_carrier(general_linear_group K) /\
                lattice_vertex_action K g (standard_lattice_vertex (R,K) h) =
                x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `p:B` o MATCH_MP DVR_EXISTS_IRREDUCIBLE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_LATTICE_VERTICES]) THEN
  DISCH_THEN(X_CHOOSE_THEN `L:A^2->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    SUBST1_TAC)) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L:A^2->bool`]
    FULL_LATTICE_TRIANGULAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `n:int` (X_CHOOSE_THEN
    `beta:A` (X_CHOOSE_THEN `g:A^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (K ALL_TAC) SUBST1_TAC)))))))) THEN
  EXISTS_TAC `ring_matrix_mul K (ring_matrix_scalar K c) (g:A^2^2)` THEN
  SUBGOAL_THEN
   `ring_matrix_mul K (ring_matrix_scalar K c) (g:A^2^2) IN
    group_carrier(general_linear_group K)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
    MATCH_MP_TAC GROUP_MUL THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP];
    ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[standard_lattice_vertex; LATTICE_VERTEX_ACTION_VERTEX;
               FULL_LATTICE_STANDARD_LATTICE]);;
