(* ========================================================================= *)
(* Topology of the adeles. Section 1 is the restricted product topology. For *)
(* topologies tops i and subsets u i, restricted_product_topology k tops u   *)
(* lives on the restricted product of the topspaces, the x IN                *)
(* cartesian_product k (\i. topspace(tops i)) with x i IN u i for all but    *)
(* finitely many i (TOPSPACE_RESTRICTED_PRODUCT_TOPOLOGY). It is generated   *)
(* by the boxes cartesian_product k v with every v i open and v i = u i for  *)
(* all but finitely many i, which are open                                   *)
(* (OPEN_IN_RESTRICTED_PRODUCT_CARTESIAN_PRODUCT) and, when the u i are      *)
(* open, form a base (OPEN_IN_RESTRICTED_PRODUCT_TOPOLOGY; Neukirch,         *)
(* Algebraic Number Theory, ch. VI, section 1). For open u i it is finer     *)
(* than the product topology (CONTINUOUS_MAP_RESTRICTED_PRODUCT_INCLUSION),  *)
(* so the projections are continuous, and it agrees with the product         *)
(* topology on every box whose factors lie in the u i for all but finitely   *)
(* many i (SUBTOPOLOGY_RESTRICTED_PRODUCT_TOPOLOGY). It is Hausdorff when    *)
(* every tops i is (HAUSDORFF_SPACE_RESTRICTED_PRODUCT_TOPOLOGY), compact on *)
(* products of compact sets almost all inside the u i                        *)
(* (COMPACT_IN_RESTRICTED_PRODUCT_TOPOLOGY), locally compact when every tops *)
(* i is and every u i is compact                                             *)
(* (LOCALLY_COMPACT_SPACE_RESTRICTED_PRODUCT_TOPOLOGY), and second countable *)
(* when k is countable and every tops i is second countable                  *)
(* (SECOND_COUNTABLE_RESTRICTED_PRODUCT_TOPOLOGY). Componentwise continuous  *)
(* maps of one or two arguments that carry the u i into the u' i are         *)
(* continuous on restricted products                                         *)
(* (CONTINUOUS_MAP_RESTRICTED_PRODUCT_UNARY,                                 *)
(* CONTINUOUS_MAP_RESTRICTED_PRODUCT_BINARY).                                *)
(*                                                                           *)
(* Section 2 defines topological rings (topological_ring), beside the        *)
(* topological groups of FLT/profinite.ml: addition, negation and            *)
(* multiplication are continuous, so the additive group is a topological     *)
(* group (TOPOLOGICAL_RING_ADDITIVE_GROUP). The restricted product of        *)
(* topological rings with respect to open subrings is a topological ring     *)
(* (TOPOLOGICAL_RING_RESTRICTED_PRODUCT_RING), and likewise for topological  *)
(* groups and open subgroups (TOPOLOGICAL_GROUP_RESTRICTED_PRODUCT_GROUP).   *)
(*                                                                           *)
(* Section 3 gives the finite adeles of a Dedekind domain r their topology.  *)
(* Each K_P is a topological ring for the valuation topology                 *)
(* adic_completion_field_topology r P, in which O_P is open and closed, and  *)
(* compact when r/P is finite (ADIC_COMPLETION_FIELD_TOPOLOGY, from          *)
(* FLT/localfield_topology.ml). The finite adele topology                    *)
(* finite_adele_topology r is their restricted product with respect to the   *)
(* O_P. With it the finite adeles form a Hausdorff topological ring          *)
(* (TOPOLOGICAL_RING_FINITE_ADELE_RING,                                      *)
(* HAUSDORFF_SPACE_FINITE_ADELE_TOPOLOGY), in which the integral adeles are  *)
(* an open and closed subring with the product topology                      *)
(* (OPEN_IN_INTEGRAL_FINITE_ADELES, CLOSED_IN_INTEGRAL_FINITE_ADELES,        *)
(* SUBTOPOLOGY_INTEGRAL_FINITE_ADELES). When every residue field r/P is      *)
(* finite, as for a ring of integers, the integral adeles are compact and    *)
(* the finite adeles locally compact (COMPACT_IN_INTEGRAL_FINITE_ADELES,     *)
(* LOCALLY_COMPACT_SPACE_FINITE_ADELE_TOPOLOGY). When r is countable they    *)
(* are second countable (SECOND_COUNTABLE_FINITE_ADELE_TOPOLOGY). Section 4  *)
(* shows that a field of fractions k of r                                    *)
(* is dense in the finite adeles (FINITE_ADELE_MAP_DENSE_TOPOLOGY)           *)
(* and that the closure of r                                                 *)
(* is the integral adeles (INTEGRAL_FINITE_ADELES_CLOSURE).                  *)
(* ========================================================================= *)
(* Pruned for this repository: 52 of the 55 theorems of this file are kept.  *)

needs "Multivariate/metric.ml";;
needs "Library/ring_groups.ml";;
needs "FLT/profinite.ml";;
needs "FLT/adeles.ml";;
needs "FLT/localfield_topology.ml";;

(* ------------------------------------------------------------------------- *)
(* Restricted product topology. The subbase is the boxes cartesian_product k *)
(* v with v i open in tops i for every i and v i = u i for all but finitely  *)
(* many i, taken relative to the restricted product of the topspaces. Every  *)
(* such box lies in that space and is open. When the u i are open the boxes  *)
(* are closed under finite intersections and cover the space (at x, take u i *)
(* where x i IN u i and the whole space elsewhere), so they form a base. A   *)
(* box of the product topology contains, around each of its points x in the  *)
(* space, the restricted box obtained by intersecting each factor with u i   *)
(* where x i IN u i; so the inclusion into the product topology is           *)
(* continuous, and a product of closed sets almost all inside the u i is     *)
(* closed. Conversely, on a box W whose factors w i lie in u i for all but   *)
(* finitely many i, a restricted box meets W in the same set as the product  *)
(* box obtained by replacing its factors v i = u i by the whole space        *)
(* wherever w i SUBSET u i, so the two topologies agree on W. Compactness of *)
(* such W then comes from Tychonoff (COMPACT_IN_CARTESIAN_PRODUCT); local    *)
(* compactness from the box with a compact neighbourhood at the finitely     *)
(* many i with x i NOTIN u i and u i elsewhere; second countability from the *)
(* boxes with factors from countable bases on a finite set of coordinates    *)
(* and u i elsewhere, countably many when k is countable. For a              *)
(* componentwise map (x,y) |-> (f i (x i) (y i)) and a target box v around   *)
(* its value, continuity of the f i gives open a i and b i around x i and y  *)
(* i with f i (a i, b i) inside v i at the finitely many i where v i, x i or *)
(* y i leaves u i, and the product of the boxes with these factors there and *)
(* u i elsewhere maps into the box v.                                        *)
(* ------------------------------------------------------------------------- *)

let restricted_product_topology = new_definition
 `restricted_product_topology k (tops:K->A topology) (u:K->A->bool) =
        topology
         (ARBITRARY UNION_OF
           (FINITE INTERSECTION_OF
             {cartesian_product k v | v |
              (!i. i IN k ==> open_in (tops i) (v i)) /\
              FINITE {i | i IN k /\ ~(v i = u i)}}
            relative_to
             {x | x IN cartesian_product k (\i. topspace(tops i)) /\
                  FINITE {i | i IN k /\ ~(x i IN u i)}}))`;;

let TOPSPACE_RESTRICTED_PRODUCT_TOPOLOGY = prove
 (`!k (tops:K->A topology) u.
        topspace(restricted_product_topology k tops u) =
        {x | x IN cartesian_product k (\i. topspace(tops i)) /\
             FINITE {i | i IN k /\ ~(x i IN u i)}}`,
  REWRITE_TAC[restricted_product_topology; TOPSPACE_SUBBASE]);;

let CARTESIAN_PRODUCT_SUBSET_RESTRICTED_PRODUCT = prove
 (`!k (tops:K->A topology) u v.
        (!i. i IN k ==> v i SUBSET topspace(tops i)) /\
        FINITE {i | i IN k /\ ~(v i SUBSET u i)}
        ==> cartesian_product k v SUBSET
            topspace(restricted_product_topology k tops u)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[TOPSPACE_RESTRICTED_PRODUCT_TOPOLOGY; SUBSET; IN_ELIM_THM;
              IN_CARTESIAN_PRODUCT] THEN
  X_GEN_TAC `x:K->A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    FINITE_SUBSET)) THEN
  ASM SET_TAC[]);;

let OPEN_IN_RESTRICTED_PRODUCT_CARTESIAN_PRODUCT = prove
 (`!k (tops:K->A topology) u v.
        (!i. i IN k ==> open_in (tops i) (v i)) /\
        FINITE {i | i IN k /\ ~(v i = u i)}
        ==> open_in (restricted_product_topology k tops u)
                    (cartesian_product k v)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K->bool`; `tops:K->A topology`; `u:K->A->bool`;
                 `v:K->A->bool`]
    CARTESIAN_PRODUCT_SUBSET_RESTRICTED_PRODUCT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[OPEN_IN_SUBSET] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      FINITE_SUBSET)) THEN
    SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[TOPSPACE_RESTRICTED_PRODUCT_TOPOLOGY] THEN
  REWRITE_TAC[restricted_product_topology; OPEN_IN_SUBBASE] THEN
  DISCH_TAC THEN MATCH_MP_TAC ARBITRARY_UNION_OF_INC THEN
  REWRITE_TAC[relative_to] THEN
  EXISTS_TAC `cartesian_product k (v:K->A->bool)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_INTERSECTION_OF_INC THEN
    GEN_REWRITE_TAC I [GSYM IN] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `v:K->A->bool` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC(SET_RULE `s SUBSET r ==> r INTER s = s:(K->A)->bool`) THEN
    ASM_REWRITE_TAC[]]);;

let OPEN_IN_RESTRICTED_PRODUCT_TOPOLOGY = prove
 (`!k (tops:K->A topology) u s.
        (!i. i IN k ==> open_in (tops i) (u i))
        ==> (open_in (restricted_product_topology k tops u) s <=>
             !x. x IN s
                 ==> ?v. (!i. i IN k ==> open_in (tops i) (v i)) /\
                         FINITE {i | i IN k /\ ~(v i = u i)} /\
                         x IN cartesian_product k v /\
                         cartesian_product k v SUBSET s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[restricted_product_topology; OPEN_IN_SUBBASE] THEN
  ABBREV_TAC
   `R = {x | x IN cartesian_product k (\i. topspace((tops:K->A topology) i)) /\
             FINITE {i | i IN k /\ ~(x i IN u i)}}` THEN
  SUBGOAL_THEN
   `!v. (!i. i IN k ==> open_in (tops i) (v i)) /\
        FINITE {i | i IN k /\ ~(v i = (u:K->A->bool) i)}
        ==> cartesian_product k v SUBSET (R:(K->A)->bool)`
  (LABEL_TAC "sub") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "R" THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
    X_GEN_TAC `x:K->A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[OPEN_IN_SUBSET; SUBSET]; ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      FINITE_SUBSET)) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN (R:(K->A)->bool)
        ==> ?v. (!i. i IN k ==> open_in (tops i) (v i)) /\
                FINITE {i | i IN k /\ ~(v i = (u:K->A->bool) i)} /\
                x IN cartesian_product k v`
  (LABEL_TAC "cov") THENL
   [EXPAND_TAC "R" THEN REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
    X_GEN_TAC `x:K->A` THEN STRIP_TAC THEN
    EXISTS_TAC `\i. if (x:K->A) i IN u i then (u:K->A->bool) i
                    else topspace((tops:K->A topology) i)` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `i:K` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[OPEN_IN_TOPSPACE];
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
        FINITE_SUBSET)) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. (FINITE INTERSECTION_OF
          {cartesian_product k v | v |
           (!i. i IN k ==> open_in ((tops:K->A topology) i) (v i)) /\
           FINITE {i | i IN k /\ ~(v i = (u:K->A->bool) i)}}
         relative_to R) w
        ==> w = R \/
            ?v. (!i. i IN k ==> open_in (tops i) (v i)) /\
                FINITE {i | i IN k /\ ~(v i = u i)} /\
                w = cartesian_product k v`
  (LABEL_TAC "fin") THENL
   [REWRITE_TAC[FORALL_RELATIVE_TO; FORALL_INTERSECTION_OF] THEN
    REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    REWRITE_TAC[INTERS_0; INTER_UNIV] THEN
    MAP_EVERY X_GEN_TAC [`c:(K->A)->bool`; `t:((K->A)->bool)->bool`] THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM IN] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `v0:K->A->bool` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INTERS_INSERT] THEN
    SUBGOAL_THEN `cartesian_product k (v0:K->A->bool) SUBSET R`
    ASSUME_TAC THENL
     [USE_THEN "sub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN DISJ2_TAC THENL
     [EXISTS_TAC `v0:K->A->bool` THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      EXISTS_TAC `\i. (v0:K->A->bool) i INTER v i` THEN
      ASM_SIMP_TAC[OPEN_IN_INTER] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `{i | i IN k /\ ~((v0:K->A->bool) i = u i)} UNION
                    {i | i IN k /\ ~((v:K->A->bool) i = u i)}` THEN
        ASM_REWRITE_TAC[FINITE_UNION] THEN SET_TAC[];
        REWRITE_TAC[GSYM INTER_CARTESIAN_PRODUCT] THEN ASM SET_TAC[]]];
    ALL_TAC] THEN
  REWRITE_TAC[ARBITRARY_UNION_OF_ALT] THEN EQ_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `x:K->A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:K->A`) THEN ASM_REWRITE_TAC[] THENL
   [DISCH_THEN(X_CHOOSE_THEN `w:(K->A)->bool` STRIP_ASSUME_TAC) THEN
    USE_THEN "fin" (MP_TAC o SPEC `w:(K->A)->bool`) THEN
    ANTS_TAC THENL [GEN_REWRITE_TAC I [GSYM IN] THEN ASM_REWRITE_TAC[];
                    ALL_TAC] THEN
    STRIP_TAC THENL
     [USE_THEN "cov" (MP_TAC o SPEC `x:K->A`) THEN
      ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:K->A->bool` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      TRANS_TAC SUBSET_TRANS `R:(K->A)->bool` THEN CONJ_TAC THENL
       [USE_THEN "sub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ASM SET_TAC[]];
      EXISTS_TAC `v:K->A->bool` THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `v:K->A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `cartesian_product k (v:K->A->bool)` THEN
    ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC I [IN] THEN
    REWRITE_TAC[relative_to] THEN
    EXISTS_TAC `cartesian_product k (v:K->A->bool)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_INTERSECTION_OF_INC THEN
      GEN_REWRITE_TAC I [GSYM IN] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `v:K->A->bool` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC(SET_RULE `s SUBSET r ==> r INTER s = s:(K->A)->bool`) THEN
      USE_THEN "sub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

let CONTINUOUS_MAP_RESTRICTED_PRODUCT_INCLUSION = prove
 (`!k (tops:K->A topology) u.
        (!i. i IN k ==> open_in (tops i) (u i))
        ==> continuous_map (restricted_product_topology k tops u,
                            product_topology k tops) (\x. x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. i IN k ==> (u:K->A->bool) i SUBSET topspace(tops i)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[OPEN_IN_SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[continuous_map] THEN CONJ_TAC THENL
   [REWRITE_TAC[TOPSPACE_RESTRICTED_PRODUCT_TOPOLOGY;
                TOPSPACE_PRODUCT_TOPOLOGY; o_DEF; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `w:(K->A)->bool` THEN
  REWRITE_TAC[OPEN_IN_PRODUCT_TOPOLOGY_ALT] THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN
  X_GEN_TAC `x:K->A` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `EXTENSIONAL k (x:K->A) /\ (!i. i IN k ==> x i IN topspace(tops i)) /\
    FINITE {i | i IN k /\ ~(x i IN (u:K->A->bool) i)}`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(x:K->A) IN topspace(restricted_product_topology k tops u)` THEN
    REWRITE_TAC[TOPSPACE_RESTRICTED_PRODUCT_TOPOLOGY; IN_ELIM_THM;
                IN_CARTESIAN_PRODUCT] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:K->A`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:K->A->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `cartesian_product k
     (\i. (v:K->A->bool) i INTER
          (if (x:K->A) i IN u i then u i else topspace(tops i)))` THEN
  SUBGOAL_THEN
   `open_in (restricted_product_topology k tops u)
     (cartesian_product k
       (\i. (v:K->A->bool) i INTER
            (if (x:K->A) i IN u i then u i else topspace(tops i))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC OPEN_IN_RESTRICTED_PRODUCT_CARTESIAN_PRODUCT THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:K` THEN DISCH_TAC THEN MATCH_MP_TAC OPEN_IN_INTER THEN
      ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[OPEN_IN_TOPSPACE];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{i | i IN k /\ ~((v:K->A->bool) i = topspace(tops i))}
                  UNION {i | i IN k /\ ~((x:K->A) i IN u i)}` THEN
      ASM_REWRITE_TAC[FINITE_UNION] THEN
      REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN X_GEN_TAC `i:K` THEN
      ASM_CASES_TAC `(x:K->A) i IN u i` THEN ASM_REWRITE_TAC[] THEN
      ASM SET_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_INTER] THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC(SET_RULE
     `s SUBSET t /\ s SUBSET w ==> s SUBSET {x:K->A | x IN t /\ x IN w}`) THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC SUBSET_TRANS `cartesian_product k (v:K->A->bool)` THEN
    ASM_REWRITE_TAC[SUBSET_CARTESIAN_PRODUCT] THEN DISJ2_TAC THEN
    REWRITE_TAC[INTER_SUBSET]]);;

let CONTINUOUS_MAP_RESTRICTED_PRODUCT_PROJECTION = prove
 (`!k (tops:K->A topology) u i.
        (!i. i IN k ==> open_in (tops i) (u i)) /\ i IN k
        ==> continuous_map (restricted_product_topology k tops u,tops i)
                           (\x. x i)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:K->A. x i) = (\x. x i) o (\x. x)` SUBST1_TAC THENL
   [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `product_topology k (tops:K->A topology)` THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_RESTRICTED_PRODUCT_INCLUSION;
               CONTINUOUS_MAP_PRODUCT_PROJECTION]);;

let CLOSED_IN_RESTRICTED_PRODUCT_CARTESIAN_PRODUCT = prove
 (`!k (tops:K->A topology) u c.
        (!i. i IN k ==> open_in (tops i) (u i)) /\
        (!i. i IN k ==> closed_in (tops i) (c i)) /\
        FINITE {i | i IN k /\ ~(c i SUBSET u i)}
        ==> closed_in (restricted_product_topology k tops u)
                      (cartesian_product k c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K->bool`; `tops:K->A topology`; `u:K->A->bool`]
    CONTINUOUS_MAP_RESTRICTED_PRODUCT_INCLUSION) THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_CLOSED_IN] THEN
  DISCH_THEN(MP_TAC o SPEC `cartesian_product k (c:K->A->bool)` o
    CONJUNCT2) THEN
  ASM_REWRITE_TAC[CLOSED_IN_CARTESIAN_PRODUCT] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  MATCH_MP_TAC(SET_RULE `s SUBSET t ==> {x:K->A | x IN t /\ x IN s} = s`) THEN
  MATCH_MP_TAC CARTESIAN_PRODUCT_SUBSET_RESTRICTED_PRODUCT THEN
  ASM_SIMP_TAC[CLOSED_IN_SUBSET]);;

let HAUSDORFF_SPACE_RESTRICTED_PRODUCT_TOPOLOGY = prove
 (`!k (tops:K->A topology) u.
        (!i. i IN k ==> open_in (tops i) (u i) /\ hausdorff_space (tops i))
        ==> hausdorff_space (restricted_product_topology k tops u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K->bool`; `tops:K->A topology`; `u:K->A->bool`]
    CONTINUOUS_MAP_RESTRICTED_PRODUCT_INCLUSION) THEN
  ASM_SIMP_TAC[continuous_map] THEN STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] HAUSDORFF_SPACE_EXPANSIVE) THEN
  EXISTS_TAC
   `subtopology (product_topology k (tops:K->A topology))
                (topspace(restricted_product_topology k tops u))` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN ASM SET_TAC[];
    X_GEN_TAC `s:(K->A)->bool` THEN REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:(K->A)->bool` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:(K->A)->bool`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    SET_TAC[];
    MATCH_MP_TAC HAUSDORFF_SPACE_SUBTOPOLOGY THEN
    ASM_SIMP_TAC[HAUSDORFF_SPACE_PRODUCT_TOPOLOGY]]);;

let SUBTOPOLOGY_RESTRICTED_PRODUCT_TOPOLOGY = prove
 (`!k (tops:K->A topology) u w.
        (!i. i IN k ==> open_in (tops i) (u i)) /\
        (!i. i IN k ==> w i SUBSET topspace(tops i)) /\
        FINITE {i | i IN k /\ ~(w i SUBSET u i)}
        ==> subtopology (restricted_product_topology k tops u)
                        (cartesian_product k w) =
            subtopology (product_topology k tops) (cartesian_product k w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K->bool`; `tops:K->A topology`; `u:K->A->bool`;
                 `w:K->A->bool`]
    CARTESIAN_PRODUCT_SUBSET_RESTRICTED_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K->bool`; `tops:K->A topology`; `u:K->A->bool`]
    CONTINUOUS_MAP_RESTRICTED_PRODUCT_INCLUSION) THEN
  ASM_SIMP_TAC[continuous_map] THEN STRIP_TAC THEN
  REWRITE_TAC[TOPOLOGY_EQ] THEN X_GEN_TAC `s:(K->A)->bool` THEN
  EQ_TAC THEN DISCH_TAC THENL
   [ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN
    X_GEN_TAC `x:K->A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [OPEN_IN_SUBTOPOLOGY]) THEN
    DISCH_THEN(X_CHOOSE_THEN `t:(K->A)->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:K->bool`; `tops:K->A topology`; `u:K->A->bool`;
                   `t:(K->A)->bool`] OPEN_IN_RESTRICTED_PRODUCT_TOPOLOGY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:K->A`) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:K->A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(x:K->A) IN cartesian_product k w` MP_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_CARTESIAN_PRODUCT]) THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN STRIP_TAC THEN
    EXISTS_TAC
     `cartesian_product k
       (\i. if (v:K->A->bool) i = u i /\ (w:K->A->bool) i SUBSET u i
            then topspace((tops:K->A topology) i) else v i) INTER
      cartesian_product k w` THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
      EXISTS_TAC
       `cartesian_product k
         (\i. if (v:K->A->bool) i = u i /\ (w:K->A->bool) i SUBSET u i
              then topspace((tops:K->A topology) i) else v i)` THEN
      REWRITE_TAC[OPEN_IN_CARTESIAN_PRODUCT_GEN] THEN DISJ2_TAC THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `{i | i IN k /\ ~((v:K->A->bool) i = u i)} UNION
                    {i | i IN k /\ ~((w:K->A->bool) i SUBSET u i)}` THEN
        ASM_REWRITE_TAC[FINITE_UNION] THEN
        REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN MESON_TAC[];
        X_GEN_TAC `i:K` THEN DISCH_TAC THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[OPEN_IN_TOPSPACE]];
      ASM_REWRITE_TAC[IN_INTER; IN_CARTESIAN_PRODUCT] THEN
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[] THEN ASM SET_TAC[];
      TRANS_TAC SUBSET_TRANS `(t:(K->A)->bool) INTER cartesian_product k w` THEN
      CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
      MATCH_MP_TAC(SET_RULE
       `!v. a INTER w SUBSET v /\ v SUBSET t
            ==> a INTER w SUBSET t INTER (w:(K->A)->bool)`) THEN
      EXISTS_TAC `cartesian_product k (v:K->A->bool)` THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; IN_INTER; IN_CARTESIAN_PRODUCT] THEN
      X_GEN_TAC `y:K->A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `i:K`)) THEN
      ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[]];
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [OPEN_IN_SUBTOPOLOGY]) THEN
    DISCH_THEN(X_CHOOSE_THEN `t:(K->A)->bool` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
    EXISTS_TAC
     `{x | x IN topspace(restricted_product_topology k tops u) /\
           (x:K->A) IN t}` THEN
    ASM_SIMP_TAC[] THEN ASM SET_TAC[]]);;

let COMPACT_IN_RESTRICTED_PRODUCT_TOPOLOGY = prove
 (`!k (tops:K->A topology) u w.
        (!i. i IN k ==> open_in (tops i) (u i)) /\
        (!i. i IN k ==> compact_in (tops i) (w i)) /\
        FINITE {i | i IN k /\ ~(w i SUBSET u i)}
        ==> compact_in (restricted_product_topology k tops u)
                       (cartesian_product k w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. i IN k ==> (w:K->A->bool) i SUBSET topspace(tops i)`
  ASSUME_TAC THENL [ASM_MESON_TAC[COMPACT_IN_SUBSET_TOPSPACE]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`restricted_product_topology k (tops:K->A topology) u`;
    `cartesian_product k (w:K->A->bool)`;
    `cartesian_product k (w:K->A->bool)`] COMPACT_IN_SUBTOPOLOGY) THEN
  REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[SUBTOPOLOGY_RESTRICTED_PRODUCT_TOPOLOGY] THEN
  ASM_REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; SUBSET_REFL;
                  COMPACT_IN_CARTESIAN_PRODUCT]);;

let LOCALLY_COMPACT_SPACE_RESTRICTED_PRODUCT_TOPOLOGY = prove
 (`!k (tops:K->A topology) u.
        (!i. i IN k ==> open_in (tops i) (u i) /\ compact_in (tops i) (u i) /\
                        locally_compact_space (tops i))
        ==> locally_compact_space (restricted_product_topology k tops u)`,
  REWRITE_TAC[FORALL_AND_THM; TAUT
   `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[locally_compact_space] THEN
  X_GEN_TAC `x:K->A` THEN
  REWRITE_TAC[TOPSPACE_RESTRICTED_PRODUCT_TOPOLOGY; IN_ELIM_THM;
              IN_CARTESIAN_PRODUCT] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. ?a c. i IN k
              ==> open_in ((tops:K->A topology) i) a /\
                  compact_in (tops i) c /\ (x:K->A) i IN a /\ a SUBSET c`
  MP_TAC THENL
   [X_GEN_TAC `i:K` THEN ASM_CASES_TAC `(i:K) IN k` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_THEN
     `!i. i IN k ==> locally_compact_space ((tops:K->A topology) i)`
     (MP_TAC o SPEC `i:K`) THEN
    ASM_REWRITE_TAC[locally_compact_space] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM]] THEN
  MAP_EVERY X_GEN_TAC [`a:K->A->bool`; `c:K->A->bool`] THEN DISCH_TAC THEN
  EXISTS_TAC `cartesian_product k
               (\i. if (x:K->A) i IN u i then u i else a i)` THEN
  EXISTS_TAC `cartesian_product k
               (\i. if (x:K->A) i IN u i then u i else c i)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_IN_RESTRICTED_PRODUCT_CARTESIAN_PRODUCT THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:K` THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
        FINITE_SUBSET)) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]];
    MATCH_MP_TAC COMPACT_IN_RESTRICTED_PRODUCT_TOPOLOGY THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:K` THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
        FINITE_SUBSET)) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `i:K` THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[SUBSET_REFL]];
    ASM_REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    REWRITE_TAC[SUBSET_CARTESIAN_PRODUCT] THEN DISJ2_TAC THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[SUBSET_REFL]]);;

let SECOND_COUNTABLE_RESTRICTED_PRODUCT_TOPOLOGY = prove
 (`!k (tops:K->A topology) u.
        COUNTABLE k /\
        (!i. i IN k ==> open_in (tops i) (u i) /\ second_countable (tops i))
        ==> second_countable (restricted_product_topology k tops u)`,
  REWRITE_TAC[FORALL_AND_THM; TAUT
   `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    GEN_REWRITE_RULE (BINDER_CONV o RAND_CONV) [second_countable]) THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:K->(A->bool)->bool`) THEN
  REWRITE_TAC[second_countable] THEN
  EXISTS_TAC
   `UNIONS {IMAGE (\b. cartesian_product k
                        (\i. if i IN f then b i else (u:K->A->bool) i))
                  (cartesian_product f (B:K->(A->bool)->bool)) |
            f | f SUBSET k /\ FINITE f}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC COUNTABLE_UNIONS THEN CONJ_TAC THENL
     [ONCE_REWRITE_TAC[SIMPLE_IMAGE_GEN] THEN MATCH_MP_TAC COUNTABLE_IMAGE THEN
      ASM_SIMP_TAC[COUNTABLE_FINITE_SUBSETS];
      REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `f:K->bool` THEN
      STRIP_TAC THEN MATCH_MP_TAC COUNTABLE_IMAGE THEN
      REWRITE_TAC[COUNTABLE_CARTESIAN_PRODUCT] THEN DISJ2_TAC THEN
      ASM_SIMP_TAC[FINITE_RESTRICT] THEN ASM SET_TAC[]];
    REWRITE_TAC[FORALL_IN_UNIONS; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    REWRITE_TAC[FORALL_IN_GSPEC; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `f:K->bool` THEN STRIP_TAC THEN
    X_GEN_TAC `b:K->A->bool` THEN REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC OPEN_IN_RESTRICTED_PRODUCT_CARTESIAN_PRODUCT THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:K` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `(i:K) IN k` (fun th -> ASM_MESON_TAC[th]) THEN
      ASM SET_TAC[];
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
        FINITE_SUBSET)) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]];
    MAP_EVERY X_GEN_TAC [`w:(K->A)->bool`; `x:K->A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:K->bool`; `tops:K->A topology`; `u:K->A->bool`;
                   `w:(K->A)->bool`] OPEN_IN_RESTRICTED_PRODUCT_TOPOLOGY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:K->A`) THEN
    ASM_REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:K->A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!i. ?c. i IN k
              ==> c IN (B:K->(A->bool)->bool) i /\ (x:K->A) i IN c /\
                  c SUBSET v i`
    MP_TAC THENL
     [X_GEN_TAC `i:K` THEN ASM_CASES_TAC `(i:K) IN k` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o C MP (ASSUME `(i:K) IN k`) o SPEC `i:K` o
        check (free_in `B:K->(A->bool)->bool` o concl)) THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[SKOLEM_THM] THEN
      DISCH_THEN(X_CHOOSE_TAC `c:K->A->bool`)] THEN
    EXISTS_TAC
     `cartesian_product k
       (\i. if i IN {i | i IN k /\ ~((v:K->A->bool) i = u i)} then c i
            else u i)` THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[IN_UNIONS; EXISTS_IN_GSPEC] THEN
      EXISTS_TAC `{i | i IN k /\ ~((v:K->A->bool) i = u i)}` THEN
      ASM_REWRITE_TAC[SUBSET_RESTRICT; IN_IMAGE] THEN
      EXISTS_TAC
       `RESTRICTION {i | i IN k /\ ~((v:K->A->bool) i = u i)}
                    (c:K->A->bool)` THEN
      REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN CONJ_TAC THENL
       [AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
        X_GEN_TAC `i:K` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[]];
      ASM_REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[] THEN ASM_SMT_TAC[];
      TRANS_TAC SUBSET_TRANS `cartesian_product k (v:K->A->bool)` THEN
      ASM_REWRITE_TAC[SUBSET_CARTESIAN_PRODUCT] THEN DISJ2_TAC THEN
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[SUBSET_REFL] THEN
      ASM_SMT_TAC[SUBSET_REFL]]]);;

let CONTINUOUS_MAP_RESTRICTED_PRODUCT_BINARY = prove
 (`!k (tops1:K->A topology) (tops2:K->B topology) (tops3:K->C topology)
     u1 u2 u3 (f:K->A->B->C).
        (!i. i IN k
             ==> open_in (tops1 i) (u1 i) /\ open_in (tops2 i) (u2 i) /\
                 open_in (tops3 i) (u3 i) /\
                 continuous_map (prod_topology (tops1 i) (tops2 i),tops3 i)
                                (\z. f i (FST z) (SND z)) /\
                 (!x y. x IN u1 i /\ y IN u2 i ==> f i x y IN u3 i))
        ==> continuous_map
             (prod_topology (restricted_product_topology k tops1 u1)
                            (restricted_product_topology k tops2 u2),
              restricted_product_topology k tops3 u3)
             (\z. RESTRICTION k (\i. f i (FST z i) (SND z i)))`,
  REWRITE_TAC[FORALL_AND_THM; TAUT
   `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "u1") (CONJUNCTS_THEN2
   (LABEL_TAC "u2") (CONJUNCTS_THEN2 (LABEL_TAC "u3") (CONJUNCTS_THEN2
   (LABEL_TAC "cont") (LABEL_TAC "clos"))))) THEN
  SUBGOAL_THEN
   `!i a b. i IN k /\ a IN topspace((tops1:K->A topology) i) /\
            b IN topspace((tops2:K->B topology) i)
            ==> (f:K->A->B->C) i a b IN topspace((tops3:K->C topology) i)`
  (LABEL_TAC "top") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "cont" (MP_TAC o C MP (ASSUME `(i:K) IN k`) o SPEC `i:K`) THEN
    REWRITE_TAC[continuous_map] THEN
    DISCH_THEN(MP_TAC o SPEC `(a:A,b:B)` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY; IN_CROSS];
    ALL_TAC] THEN
  REWRITE_TAC[CONTINUOUS_MAP_EQ_TOPCONTINUOUS_AT; topcontinuous_at] THEN
  REWRITE_TAC[FORALL_PAIR_THM; TOPSPACE_PROD_TOPOLOGY; IN_CROSS] THEN
  MAP_EVERY X_GEN_TAC [`x:K->A`; `y:K->B`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:K->A`; `b:K->B`] THEN
    REWRITE_TAC[TOPSPACE_RESTRICTED_PRODUCT_TOPOLOGY; IN_ELIM_THM;
                RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN STRIP_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `i:K` THEN DISCH_TAC THEN USE_THEN "top" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{i | i IN k /\ ~((a:K->A) i IN u1 i)} UNION
                  {i | i IN k /\ ~((b:K->B) i IN u2 i)}` THEN
      ASM_REWRITE_TAC[FINITE_UNION] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION; RESTRICTION] THEN
      X_GEN_TAC `i:K` THEN ASM_CASES_TAC `(i:K) IN k` THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `EXTENSIONAL k (x:K->A) /\ (!i. i IN k ==> x i IN topspace(tops1 i)) /\
    FINITE {i | i IN k /\ ~(x i IN (u1:K->A->bool) i)} /\
    EXTENSIONAL k (y:K->B) /\ (!i. i IN k ==> y i IN topspace(tops2 i)) /\
    FINITE {i | i IN k /\ ~(y i IN (u2:K->B->bool) i)}`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(x:K->A) IN topspace(restricted_product_topology k tops1 u1)`;
      `(y:K->B) IN topspace(restricted_product_topology k tops2 u2)`] THEN
    REWRITE_TAC[TOPSPACE_RESTRICTED_PRODUCT_TOPOLOGY; IN_ELIM_THM;
                IN_CARTESIAN_PRODUCT] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `w:(K->C)->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K->bool`; `tops3:K->C topology`; `u3:K->C->bool`;
                 `w:(K->C)->bool`] OPEN_IN_RESTRICTED_PRODUCT_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `RESTRICTION k (\i. (f:K->A->B->C) i ((x:K->A) i) ((y:K->B) i))`) THEN
  ASM_REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:K->C->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!i. ?a b. i IN k
              ==> open_in ((tops1:K->A topology) i) a /\
                  open_in ((tops2:K->B topology) i) b /\
                  (x:K->A) i IN a /\ (y:K->B) i IN b /\
                  (!p q. p IN a /\ q IN b
                         ==> (f:K->A->B->C) i p q IN (v:K->C->bool) i)`
  MP_TAC THENL
   [X_GEN_TAC `i:K` THEN ASM_CASES_TAC `(i:K) IN k` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "cont" (MP_TAC o C MP (ASSUME `(i:K) IN k`) o SPEC `i:K`) THEN
    REWRITE_TAC[continuous_map] THEN
    DISCH_THEN(MP_TAC o SPEC `(v:K->C->bool) i` o CONJUNCT2) THEN
    ASM_SIMP_TAC[OPEN_IN_PROD_TOPOLOGY_ALT] THEN
    DISCH_THEN(MP_TAC o SPECL [`(x:K->A) i`; `(y:K->B) i`]) THEN
    ASM_SIMP_TAC[IN_ELIM_THM; TOPSPACE_PROD_TOPOLOGY; IN_CROSS] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:A->bool` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:B->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`p:A`; `q:B`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    DISCH_THEN(MP_TAC o SPEC `(p:A,q:B)`) THEN
    ASM_REWRITE_TAC[IN_CROSS; IN_ELIM_THM] THEN SIMP_TAC[];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:K->A->bool`
     (X_CHOOSE_THEN `b:K->B->bool` (LABEL_TAC "ab")))] THEN
  ABBREV_TAC
   `J = {i | i IN k /\ ~((v:K->C->bool) i = u3 i)} UNION
        {i | i IN k /\ ~((x:K->A) i IN u1 i)} UNION
        {i | i IN k /\ ~((y:K->B) i IN u2 i)}` THEN
  SUBGOAL_THEN `FINITE(J:K->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN ASM_REWRITE_TAC[FINITE_UNION]; ALL_TAC] THEN
  EXISTS_TAC
   `cartesian_product k (\i. if i IN J then (a:K->A->bool) i else u1 i)
    CROSS
    cartesian_product k (\i. if i IN J then (b:K->B->bool) i else u2 i)` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[OPEN_IN_CROSS] THEN REPEAT DISJ2_TAC THEN CONJ_TAC THEN
    MATCH_MP_TAC OPEN_IN_RESTRICTED_PRODUCT_CARTESIAN_PRODUCT THEN
    REWRITE_TAC[] THEN
    (CONJ_TAC THENL
      [X_GEN_TAC `i:K` THEN DISCH_TAC THEN COND_CASES_TAC THEN
       ASM_SIMP_TAC[];
       MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `J:K->bool` THEN
       ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]]);
    REWRITE_TAC[IN_CROSS; IN_CARTESIAN_PRODUCT] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `~((i:K) IN J)` THEN EXPAND_TAC "J" THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[];
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_CARTESIAN_PRODUCT] THEN
    MAP_EVERY X_GEN_TAC [`p:K->A`; `q:K->B`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(p:K->A) i IN (if i IN J then (a:K->A->bool) i else u1 i) /\
      (q:K->B) i IN (if i IN J then (b:K->B->bool) i else u2 i)`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `(i:K) IN J` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [USE_THEN "ab" (MP_TAC o C MP (ASSUME `(i:K) IN k`) o SPEC `i:K`) THEN
      DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `(v:K->C->bool) i = u3 i` SUBST1_TAC THENL
       [UNDISCH_TAC `~((i:K) IN J)` THEN EXPAND_TAC "J" THEN
        REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
        MESON_TAC[];
        USE_THEN "clos" (MP_TAC o C MP (ASSUME `(i:K) IN k`) o
          SPEC `i:K`) THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]]);;

let CONTINUOUS_MAP_RESTRICTED_PRODUCT_UNARY = prove
 (`!k (tops:K->A topology) (tops':K->B topology) u u' (f:K->A->B).
        (!i. i IN k
             ==> open_in (tops i) (u i) /\ open_in (tops' i) (u' i) /\
                 continuous_map (tops i,tops' i) (f i) /\
                 (!x. x IN u i ==> f i x IN u' i))
        ==> continuous_map (restricted_product_topology k tops u,
                            restricted_product_topology k tops' u')
                           (\x. RESTRICTION k (\i. f i (x i)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K->bool`; `tops:K->A topology`; `tops:K->A topology`;
    `tops':K->B topology`; `u:K->A->bool`; `u:K->A->bool`;
    `u':K->B->bool`; `\i (x:A) (y:A). (f:K->A->B) i x`]
   CONTINUOUS_MAP_RESTRICTED_PRODUCT_BINARY) THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_OF_FST; ETA_AX] THEN
  MESON_TAC[CONTINUOUS_MAP_ON_EMPTY]);;

(* The identity map between two restricted product topologies is continuous  *)
(* when it is so factorwise and the open sets are nested                     *)
(* (CONTINUOUS_MAP_RESTRICTED_PRODUCT_ID).                                   *)
let CONTINUOUS_MAP_RESTRICTED_PRODUCT_ID = prove
 (`!k (tops:K->A topology) tops' u u'.
        (!i. i IN k
             ==> open_in (tops i) (u i) /\ open_in (tops' i) (u' i) /\
                 continuous_map (tops i,tops' i) (\x. x) /\
                 u i SUBSET u' i)
        ==> continuous_map (restricted_product_topology k tops u,
                            restricted_product_topology k tops' u')
                           (\x. x)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC `\x:K->A. RESTRICTION k (\i. (\i:K x:A. x) i (x i))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[TOPSPACE_RESTRICTED_PRODUCT_TOPOLOGY; IN_ELIM_THM;
                cartesian_product; ETA_AX; RESTRICTION_UNIQUE] THEN
    MESON_TAC[];
    MATCH_MP_TAC CONTINUOUS_MAP_RESTRICTED_PRODUCT_UNARY THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:K`) THEN
    ASM_REWRITE_TAC[SUBSET] THEN SIMP_TAC[]]);;

let RESTRICTED_PRODUCT_TOPOLOGY_TOPSPACE = prove
 (`!k (tops:K->A topology).
        restricted_product_topology k tops (\i. topspace(tops i)) =
        product_topology k tops`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(MESON[SUBTOPOLOGY_TOPSPACE]
   `!s. topspace a = s /\ topspace b = s /\ subtopology a s = subtopology b s
        ==> a = b:(K->A)topology`) THEN
  EXISTS_TAC `cartesian_product k (\i. topspace((tops:K->A topology) i))` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[TOPSPACE_RESTRICTED_PRODUCT_TOPOLOGY] THEN
    MATCH_MP_TAC(SET_RULE
     `(!x. x IN s ==> P x) ==> {x:K->A | x IN s /\ P x} = s`) THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{}:K->bool` THEN
    REWRITE_TAC[FINITE_EMPTY] THEN ASM SET_TAC[];
    REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; o_DEF];
    MATCH_MP_TAC SUBTOPOLOGY_RESTRICTED_PRODUCT_TOPOLOGY THEN
    REWRITE_TAC[OPEN_IN_TOPSPACE; SUBSET_REFL; EMPTY_GSPEC; FINITE_EMPTY]]);;

let SECOND_COUNTABLE_PRODUCT_TOPOLOGY = prove
 (`!k (tops:K->A topology).
        COUNTABLE k /\ (!i. i IN k ==> second_countable (tops i))
        ==> second_countable (product_topology k tops)`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM RESTRICTED_PRODUCT_TOPOLOGY_TOPSPACE] THEN
  MATCH_MP_TAC SECOND_COUNTABLE_RESTRICTED_PRODUCT_TOPOLOGY THEN
  ASM_SIMP_TAC[OPEN_IN_TOPSPACE]);;

let SECOND_COUNTABLE_PROD_TOPOLOGY = prove
 (`!(top1:A topology) (top2:B topology).
        second_countable top1 /\ second_countable top2
        ==> second_countable (prod_topology top1 top2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[second_countable] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `b1:(A->bool)->bool` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `b2:(B->bool)->bool` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `IMAGE (\(u,v). (u:A->bool) CROSS (v:B->bool)) (b1 CROSS b2)` THEN
  ASM_SIMP_TAC[COUNTABLE_IMAGE; COUNTABLE_CROSS; FORALL_IN_IMAGE;
               FORALL_PAIR_THM; IN_CROSS; OPEN_IN_CROSS] THEN
  MAP_EVERY X_GEN_TAC [`w:A#B->bool`; `x:A`; `y:B`] THEN
  REWRITE_TAC[OPEN_IN_PROD_TOPOLOGY_ALT] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `y:B`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A->bool` (X_CHOOSE_THEN `v:B->bool`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`v:B->bool`; `y:B`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`u:A->bool`; `x:A`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u':A->bool` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `v':B->bool` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[EXISTS_IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN
  MAP_EVERY EXISTS_TAC [`u':A->bool`; `v':B->bool`] THEN
  ASM_REWRITE_TAC[IN_CROSS] THEN
  TRANS_TAC SUBSET_TRANS `(u:A->bool) CROSS (v:B->bool)` THEN
  ASM_REWRITE_TAC[SUBSET_CROSS]);;

(* ------------------------------------------------------------------------- *)
(* Topological rings. A topological ring is a ring with a topology on its    *)
(* carrier in which addition and multiplication, from prod_topology top top  *)
(* with the pair split by FST and SND as for topological_group, and negation *)
(* are continuous. Sums, negatives, products and differences of continuous   *)
(* maps into it are then continuous, and a subring is a topological ring     *)
(* with the subspace topology. In a restricted product of topological rings  *)
(* r i with respect to open subrings s i, the ring operations are            *)
(* componentwise and carry the s i into themselves, so the restricted        *)
(* product ring is a topological ring for the restricted product topology;   *)
(* the same argument applies to topological groups with open subgroups.      *)
(* ------------------------------------------------------------------------- *)

let topological_ring = new_definition
 `topological_ring (r:A ring) (top:A topology) <=>
        topspace top = ring_carrier r /\
        continuous_map (prod_topology top top,top)
                       (\z. ring_add r (FST z) (SND z)) /\
        continuous_map (top,top) (ring_neg r) /\
        continuous_map (prod_topology top top,top)
                       (\z. ring_mul r (FST z) (SND z))`;;

let TOPOLOGICAL_RING_ADDITIVE_GROUP = prove
 (`!r (top:A topology).
        topological_ring r top <=>
        topological_group (ring_additive_group r) top /\
        continuous_map (prod_topology top top,top)
                       (\z. ring_mul r (FST z) (SND z))`,
  REWRITE_TAC[topological_ring; topological_group; RING_ADDITIVE_GROUP] THEN
  REWRITE_TAC[CONJ_ASSOC]);;

let CONTINUOUS_MAP_RING_ADD = prove
 (`!r (top:A topology) (top':B topology) f g.
        topological_ring r top /\
        continuous_map (top',top) f /\ continuous_map (top',top) g
        ==> continuous_map (top',top) (\x. ring_add r (f x) (g x))`,
  REWRITE_TAC[topological_ring] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x. ring_add r ((f:B->A) x) (g x)) =
    (\z. ring_add r (FST z) (SND z)) o (\x. f x,g x)`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `prod_topology (top:A topology) top` THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRED]);;

let CONTINUOUS_MAP_RING_NEG = prove
 (`!r (top:A topology) (top':B topology) f.
        topological_ring r top /\ continuous_map (top',top) f
        ==> continuous_map (top',top) (\x. ring_neg r (f x))`,
  REWRITE_TAC[topological_ring] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x. ring_neg r ((f:B->A) x)) = ring_neg r o f`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[]);;

let CONTINUOUS_MAP_RING_MUL = prove
 (`!r (top:A topology) (top':B topology) f g.
        topological_ring r top /\
        continuous_map (top',top) f /\ continuous_map (top',top) g
        ==> continuous_map (top',top) (\x. ring_mul r (f x) (g x))`,
  REWRITE_TAC[topological_ring] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x. ring_mul r ((f:B->A) x) (g x)) =
    (\z. ring_mul r (FST z) (SND z)) o (\x. f x,g x)`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `prod_topology (top:A topology) top` THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRED]);;

let CONTINUOUS_MAP_RING_SUB = prove
 (`!r (top:A topology) (top':B topology) f g.
        topological_ring r top /\
        continuous_map (top',top) f /\ continuous_map (top',top) g
        ==> continuous_map (top',top) (\x. ring_sub r (f x) (g x))`,
  REWRITE_TAC[ring_sub] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_RING_ADD THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_RING_NEG THEN ASM_REWRITE_TAC[]);;

let TOPOLOGICAL_RING_SUBRING = prove
 (`!r (top:A topology) s.
        topological_ring r top /\ s subring_of r
        ==> topological_ring (subring_generated r s) (subtopology top s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of] o
    check (fun th -> concl th = `(s:A->bool) subring_of r`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_ring]) THEN
  REWRITE_TAC[topological_ring; TOPSPACE_SUBTOPOLOGY;
              CONJUNCT2 SUBRING_GENERATED] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REPEAT CONJ_TAC THENL
   [ASM SET_TAC[];
    REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_RING_ADD THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`subtopology top (s:A->bool)`;
                     `subtopology top (s:A->bool)`] CONTINUOUS_MAP_FST) THEN
      MP_TAC(ISPECL [`subtopology top (s:A->bool)`;
                     `subtopology top (s:A->bool)`] CONTINUOUS_MAP_SND) THEN
      SIMP_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY];
      REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY; TOPSPACE_SUBTOPOLOGY; SUBSET;
                  FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS; IN_INTER;
                  FST; SND] THEN
      ASM_SIMP_TAC[]];
    REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; SUBSET; FORALL_IN_IMAGE; IN_INTER] THEN
      ASM_SIMP_TAC[]];
    REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`subtopology top (s:A->bool)`;
                     `subtopology top (s:A->bool)`] CONTINUOUS_MAP_FST) THEN
      MP_TAC(ISPECL [`subtopology top (s:A->bool)`;
                     `subtopology top (s:A->bool)`] CONTINUOUS_MAP_SND) THEN
      SIMP_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY];
      REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY; TOPSPACE_SUBTOPOLOGY; SUBSET;
                  FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS; IN_INTER;
                  FST; SND] THEN
      ASM_SIMP_TAC[]]]);;

(* The units of a topological ring form a topological group in the subspace  *)
(* topology once inversion is continuous there                               *)
(* (TOPOLOGICAL_GROUP_RING_UNITS).                                           *)
let TOPOLOGICAL_GROUP_RING_UNITS = prove
 (`!r (top:A topology).
        topological_ring r top /\
        continuous_map (subtopology top {x | ring_unit r x},top) (ring_inv r)
        ==> topological_group (unit_group r)
                              (subtopology top {x | ring_unit r x})`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [topological_ring] th)) THEN
  REWRITE_TAC[topological_group; UNIT_GROUP; TOPSPACE_SUBTOPOLOGY] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ring_unit] THEN SET_TAC[];
    REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`subtopology (top:A topology) {x | ring_unit r x}`;
        `subtopology (top:A topology) {x | ring_unit r x}`]
       CONTINUOUS_MAP_FST) THEN
      MP_TAC(ISPECL
       [`subtopology (top:A topology) {x | ring_unit r x}`;
        `subtopology (top:A topology) {x | ring_unit r x}`]
       CONTINUOUS_MAP_SND) THEN
      SIMP_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY];
      REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY; TOPSPACE_SUBTOPOLOGY; SUBSET;
                  FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS; IN_INTER;
                  IN_ELIM_THM] THEN
      SIMP_TAC[RING_UNIT_MUL]];
    REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; SUBSET; FORALL_IN_IMAGE; IN_INTER;
                IN_ELIM_THM] THEN
    SIMP_TAC[RING_UNIT_INV]]);;

let TOPOLOGICAL_RING_PRODUCT_RING = prove
 (`!k (r:K->A ring) tops.
        (!i. i IN k ==> topological_ring (r i) (tops i))
        ==> topological_ring (product_ring k r) (product_topology k tops)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i IN k ==> topspace((tops:K->A topology) i) = ring_carrier(r i)`
  ASSUME_TAC THENL [ASM_MESON_TAC[topological_ring]; ALL_TAC] THEN
  REWRITE_TAC[topological_ring; TOPSPACE_PRODUCT_TOPOLOGY; PRODUCT_RING] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[cartesian_product; o_THM] THEN ASM_SIMP_TAC[];
    REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_RING_ADD THEN ASM_SIMP_TAC[] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `(\x:(K->A)#(K->A). FST x i) = (\y. y i) o FST`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC];
      SUBGOAL_THEN `(\x:(K->A)#(K->A). SND x i) = (\y. y i) o SND`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC]] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `product_topology k (tops:K->A topology)` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND;
                 CONTINUOUS_MAP_PRODUCT_PROJECTION];
    REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_RING_NEG THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_PRODUCT_PROJECTION];
    REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN ASM_SIMP_TAC[] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `(\x:(K->A)#(K->A). FST x i) = (\y. y i) o FST`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC];
      SUBGOAL_THEN `(\x:(K->A)#(K->A). SND x i) = (\y. y i) o SND`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC]] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `product_topology k (tops:K->A topology)` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND;
                 CONTINUOUS_MAP_PRODUCT_PROJECTION]]);;

let TOPOLOGICAL_RING_PROD_RING = prove
 (`!(r:A ring) (r':B ring) top top'.
        topological_ring r top /\ topological_ring r' top'
        ==> topological_ring (prod_ring r r') (prod_topology top top')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[topological_ring] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY; PROD_RING] THEN
  REWRITE_TAC[LAMBDA_PAIR] THEN
  REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_RING_ADD THEN ASM_REWRITE_TAC[topological_ring];
    MATCH_MP_TAC CONTINUOUS_MAP_RING_ADD THEN ASM_REWRITE_TAC[topological_ring];
    MATCH_MP_TAC CONTINUOUS_MAP_RING_NEG THEN ASM_REWRITE_TAC[topological_ring];
    MATCH_MP_TAC CONTINUOUS_MAP_RING_NEG THEN ASM_REWRITE_TAC[topological_ring];
    MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN ASM_REWRITE_TAC[topological_ring];
    MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN ASM_REWRITE_TAC[topological_ring]]
  THEN REWRITE_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND] THEN
  REPEAT CONJ_TAC THEN
  REWRITE_TAC[GSYM o_DEF] THEN MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  MESON_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND]);;

let TOPOLOGICAL_RING_RESTRICTED_PRODUCT_RING = prove
 (`!k (r:K->A ring) s tops.
        (!i. i IN k
             ==> topological_ring (r i) (tops i) /\ s i subring_of r i /\
                 open_in (tops i) (s i))
        ==> topological_ring (restricted_product_ring k r s)
                             (restricted_product_topology k tops s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. i IN k
        ==> open_in ((tops:K->A topology) i) (s i) /\
            s i subring_of (r:K->A ring) i /\
            topspace(tops i) = ring_carrier(r i) /\
            continuous_map (prod_topology (tops i) (tops i),tops i)
                           (\z. ring_add (r i) (FST z) (SND z)) /\
            continuous_map (tops i,tops i) (ring_neg (r i)) /\
            continuous_map (prod_topology (tops i) (tops i),tops i)
                           (\z. ring_mul (r i) (FST z) (SND z)) /\
            (!x y. x IN s i /\ y IN s i ==> ring_add (r i) x y IN s i) /\
            (!x. x IN s i ==> ring_neg (r i) x IN s i) /\
            (!x y. x IN s i /\ y IN s i ==> ring_mul (r i) x y IN s i)`
  MP_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:K`) THEN
    ASM_REWRITE_TAC[topological_ring] THEN
    DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN MP_TAC th) THEN
    REWRITE_TAC[subring_of] THEN SIMP_TAC[];
    REWRITE_TAC[FORALL_AND_THM; TAUT
     `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
    STRIP_TAC] THEN
  REWRITE_TAC[topological_ring] THEN
  ASM_SIMP_TAC[RESTRICTED_PRODUCT_RING] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[TOPSPACE_RESTRICTED_PRODUCT_TOPOLOGY] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL
     [`k:K->bool`; `tops:K->A topology`; `tops:K->A topology`;
      `tops:K->A topology`; `s:K->A->bool`; `s:K->A->bool`;
      `s:K->A->bool`; `\i. ring_add ((r:K->A ring) i)`]
     CONTINUOUS_MAP_RESTRICTED_PRODUCT_BINARY) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL
     [`k:K->bool`; `tops:K->A topology`; `tops:K->A topology`;
      `s:K->A->bool`; `s:K->A->bool`; `\i. ring_neg ((r:K->A ring) i)`]
     CONTINUOUS_MAP_RESTRICTED_PRODUCT_UNARY) THEN
    ASM_SIMP_TAC[ETA_AX];
    MP_TAC(ISPECL
     [`k:K->bool`; `tops:K->A topology`; `tops:K->A topology`;
      `tops:K->A topology`; `s:K->A->bool`; `s:K->A->bool`;
      `s:K->A->bool`; `\i. ring_mul ((r:K->A ring) i)`]
     CONTINUOUS_MAP_RESTRICTED_PRODUCT_BINARY) THEN
    ASM_SIMP_TAC[]]);;

let TOPOLOGICAL_GROUP_RESTRICTED_PRODUCT_GROUP = prove
 (`!k (G:K->A group) h tops.
        (!i. i IN k
             ==> topological_group (G i) (tops i) /\ h i subgroup_of G i /\
                 open_in (tops i) (h i))
        ==> topological_group (restricted_product_group k G h)
                              (restricted_product_topology k tops h)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. i IN k
        ==> open_in ((tops:K->A topology) i) (h i) /\
            h i subgroup_of (G:K->A group) i /\
            topspace(tops i) = group_carrier(G i) /\
            continuous_map (prod_topology (tops i) (tops i),tops i)
                           (\z. group_mul (G i) (FST z) (SND z)) /\
            continuous_map (tops i,tops i) (group_inv (G i)) /\
            (!x y. x IN h i /\ y IN h i ==> group_mul (G i) x y IN h i) /\
            (!x. x IN h i ==> group_inv (G i) x IN h i)`
  MP_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:K`) THEN
    ASM_REWRITE_TAC[topological_group] THEN
    DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN MP_TAC th) THEN
    REWRITE_TAC[subgroup_of] THEN SIMP_TAC[];
    REWRITE_TAC[FORALL_AND_THM; TAUT
     `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
    STRIP_TAC] THEN
  REWRITE_TAC[topological_group] THEN
  ASM_SIMP_TAC[RESTRICTED_PRODUCT_GROUP] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[TOPSPACE_RESTRICTED_PRODUCT_TOPOLOGY] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL
     [`k:K->bool`; `tops:K->A topology`; `tops:K->A topology`;
      `tops:K->A topology`; `h:K->A->bool`; `h:K->A->bool`;
      `h:K->A->bool`; `\i. group_mul ((G:K->A group) i)`]
     CONTINUOUS_MAP_RESTRICTED_PRODUCT_BINARY) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL
     [`k:K->bool`; `tops:K->A topology`; `tops:K->A topology`;
      `h:K->A->bool`; `h:K->A->bool`; `\i. group_inv ((G:K->A group) i)`]
     CONTINUOUS_MAP_RESTRICTED_PRODUCT_UNARY) THEN
    ASM_SIMP_TAC[ETA_AX]]);;

(* ------------------------------------------------------------------------- *)
(* The topology of the finite adeles (Neukirch, ch. VI, section 1). An       *)
(* absolute value f on a field is continuous for addition, negation and      *)
(* multiplication (CONTINUOUS_MAP_ABSOLUTE_VALUE_ADD_FIELD, _NEG_FIELD and   *)
(* _MUL_FIELD), so it makes the field a topological ring                     *)
(* (TOPOLOGICAL_RING_ABSOLUTE_VALUE). On K_P we fix the absolute value       *)
(* 2^(-v_P), where v_P is the valuation of the DVR O_P; the theorems hold    *)
(* for every base c > 1, and only one is needed. Its topology                *)
(* adic_completion_field_topology r P makes K_P a Hausdorff topological ring *)
(* in which O_P, the closed unit ball, is open and closed, and compact, with *)
(* K_P locally compact, when r/P is finite. The finite adele topology is the *)
(* restricted product of these with respect to the O_P, so the theorems of   *)
(* sections 1 and 2 apply: the finite adele ring is a Hausdorff topological  *)
(* ring, the integral adeles are the open and closed box of the O_P, which   *)
(* carries the product topology, and with finite residue fields they are     *)
(* compact by Tychonoff, and the finite adeles are locally compact. Its      *)
(* basic open sets are the boxes of open v P with v P = O_P for almost all P *)
(* (OPEN_IN_FINITE_ADELE_TOPOLOGY). For second countability let r be         *)
(* countable. Every ideal of r is finitely generated, so there are countably *)
(* many ideals (COUNTABLE_NOETHERIAN_RING_IDEALS), and in particular         *)
(* countably many places; the field of fractions of r is countable           *)
(* (COUNTABLE_FIELD_OF_FRACTIONS) and dense in K_P                           *)
(* (DEDEKIND_ADIC_COMPLETION_FIELD_DENSE_TOPOLOGY), so K_P is separable and  *)
(* metrizable, hence second countable, and section 1 applies.                *)
(* ------------------------------------------------------------------------- *)

let TOPOLOGICAL_RING_ABSOLUTE_VALUE = prove
 (`!k (f:A->real).
        field k /\ absolute_value k f
        ==> topological_ring k (mtopology(absolute_value_metric k f))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[topological_ring] THEN
  ASM_SIMP_TAC[TOPSPACE_MTOPOLOGY; ABSOLUTE_VALUE_METRIC_FIELD;
               CONTINUOUS_MAP_ABSOLUTE_VALUE_NEG_FIELD;
               REWRITE_RULE[LAMBDA_PAIR] CONTINUOUS_MAP_ABSOLUTE_VALUE_ADD_FIELD;
               REWRITE_RULE[LAMBDA_PAIR] CONTINUOUS_MAP_ABSOLUTE_VALUE_MUL_FIELD]);;

(* So the units of a field with an absolute value form a topological group   *)
(* (TOPOLOGICAL_GROUP_ABSOLUTE_VALUE_UNITS), inversion being continuous off  *)
(* 0 (CONTINUOUS_MAP_ABSOLUTE_VALUE_INV).                                    *)
let TOPOLOGICAL_GROUP_ABSOLUTE_VALUE_UNITS = prove
 (`!k (f:A->real).
        field k /\ absolute_value k f
        ==> topological_group (unit_group k)
             (subtopology (mtopology(absolute_value_metric k f))
                          {x | ring_unit k x})`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TOPOLOGICAL_GROUP_RING_UNITS THEN
  ASM_SIMP_TAC[TOPOLOGICAL_RING_ABSOLUTE_VALUE] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`]
    CONTINUOUS_MAP_ABSOLUTE_VALUE_INV) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN BINOP_TAC THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN ASM_SIMP_TAC[EXTENSION; IN_DELETE; IN_ELIM_THM;
                                FIELD_UNIT]);;

let adic_completion_field_topology = new_definition
 `adic_completion_field_topology (r:A ring) (P:A->bool) =
        mtopology(absolute_value_metric
         (fraction_ring(adic_completion_ring r P))
         (\x. if x = ring_0(fraction_ring(adic_completion_ring r P)) then &0
              else &2 zpow --(dedekind_valuation
                     (adic_completion_ring r P,
                      fraction_ring(adic_completion_ring r P))
                     (ring_fractionate (adic_completion_ring r P)
                       {a | ring_regular (adic_completion_ring r P) a})
                     (ideal_generated (adic_completion_ring r P)
                       (IMAGE (adic_completion_ring_map r P) P)) x)))`;;

let ADIC_COMPLETION_FIELD_TOPOLOGY = prove
 (`!(r:A ring) P.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r})
        ==> topological_ring (fraction_ring(adic_completion_ring r P))
                             (adic_completion_field_topology r P) /\
            hausdorff_space (adic_completion_field_topology r P) /\
            open_in (adic_completion_field_topology r P)
                    (IMAGE (ring_fractionate (adic_completion_ring r P)
                             {a | ring_regular (adic_completion_ring r P) a})
                           (ring_carrier(adic_completion_ring r P))) /\
            closed_in (adic_completion_field_topology r P)
                      (IMAGE (ring_fractionate (adic_completion_ring r P)
                               {a | ring_regular (adic_completion_ring r P) a})
                             (ring_carrier(adic_completion_ring r P))) /\
            (FINITE(ring_carrier(quotient_ring r P))
             ==> compact_in (adic_completion_field_topology r P)
                   (IMAGE (ring_fractionate (adic_completion_ring r P)
                            {a | ring_regular (adic_completion_ring r P) a})
                          (ring_carrier(adic_completion_ring r P))) /\
                 locally_compact_space (adic_completion_field_topology r P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[adic_completion_field_topology] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `P:A->bool`;
    `fraction_ring(adic_completion_ring (r:A ring) P)`;
    `ring_fractionate (adic_completion_ring r P)
       {a | ring_regular (adic_completion_ring (r:A ring) P) a}`;
    `ideal_generated (adic_completion_ring r P)
       (IMAGE (adic_completion_ring_map r P) (P:A->bool))`;
    `&2:real`;
    `\x. if x = ring_0(fraction_ring(adic_completion_ring (r:A ring) P))
         then &0
         else &2 zpow --(dedekind_valuation
                (adic_completion_ring r P,
                 fraction_ring(adic_completion_ring r P))
                (ring_fractionate (adic_completion_ring r P)
                  {a | ring_regular (adic_completion_ring r P) a})
                (ideal_generated (adic_completion_ring r P)
                  (IMAGE (adic_completion_ring_map r P) P)) x)`]
   DEDEKIND_ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
  ASM_REWRITE_TAC[REAL_ARITH `&1 < &2:real`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TOPOLOGICAL_RING_ABSOLUTE_VALUE THEN
  ASM_SIMP_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `adic_completion_ring (r:A ring) P`
    FIELD_OF_FRACTIONS_FRACTION_RING) THEN
  ASM_SIMP_TAC[DVR_IMP_DEDEKIND; DEDEKIND_IMP_INTEGRAL_DOMAIN] THEN
  SIMP_TAC[field_of_fractions]);;

let finite_adele_topology = new_definition
 `finite_adele_topology (r:A ring) =
        restricted_product_topology {P | prime_ideal r P /\ ~(P = {ring_0 r})}
         (adic_completion_field_topology r)
         (\P. IMAGE (ring_fractionate (adic_completion_ring r P)
                      {a | ring_regular (adic_completion_ring r P) a})
                    (ring_carrier(adic_completion_ring r P)))`;;

let TOPOLOGICAL_RING_FINITE_ADELE_RING = prove
 (`!r:A ring.
        dedekind_domain r
        ==> topological_ring (finite_adele_ring r) (finite_adele_topology r)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[finite_adele_ring; finite_adele_topology] THEN
  MATCH_MP_TAC TOPOLOGICAL_RING_RESTRICTED_PRODUCT_RING THEN
  REWRITE_TAC[IN_ELIM_THM; SUBRING_ADIC_COMPLETION_INTEGERS] THEN
  ASM_SIMP_TAC[ADIC_COMPLETION_FIELD_TOPOLOGY]);;

let TOPSPACE_FINITE_ADELE_TOPOLOGY = prove
 (`!r:A ring.
        dedekind_domain r
        ==> topspace(finite_adele_topology r) =
            ring_carrier(finite_adele_ring r)`,
  SIMP_TAC[REWRITE_RULE[topological_ring] TOPOLOGICAL_RING_FINITE_ADELE_RING]);;

let HAUSDORFF_SPACE_FINITE_ADELE_TOPOLOGY = prove
 (`!r:A ring.
        dedekind_domain r ==> hausdorff_space (finite_adele_topology r)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[finite_adele_topology] THEN
  MATCH_MP_TAC HAUSDORFF_SPACE_RESTRICTED_PRODUCT_TOPOLOGY THEN
  ASM_SIMP_TAC[IN_ELIM_THM; ADIC_COMPLETION_FIELD_TOPOLOGY]);;

let OPEN_IN_INTEGRAL_FINITE_ADELES = prove
 (`!r:A ring.
        dedekind_domain r
        ==> open_in (finite_adele_topology r) (integral_finite_adeles r)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[finite_adele_topology; integral_finite_adeles] THEN
  MATCH_MP_TAC OPEN_IN_RESTRICTED_PRODUCT_CARTESIAN_PRODUCT THEN
  ASM_SIMP_TAC[IN_ELIM_THM; ADIC_COMPLETION_FIELD_TOPOLOGY; EMPTY_GSPEC;
               FINITE_EMPTY]);;

let CLOSED_IN_INTEGRAL_FINITE_ADELES = prove
 (`!r:A ring.
        dedekind_domain r
        ==> closed_in (finite_adele_topology r) (integral_finite_adeles r)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[finite_adele_topology; integral_finite_adeles] THEN
  MATCH_MP_TAC CLOSED_IN_RESTRICTED_PRODUCT_CARTESIAN_PRODUCT THEN
  ASM_SIMP_TAC[IN_ELIM_THM; ADIC_COMPLETION_FIELD_TOPOLOGY; SUBSET_REFL;
               EMPTY_GSPEC; FINITE_EMPTY]);;

let COMPACT_IN_INTEGRAL_FINITE_ADELES = prove
 (`!r:A ring.
        dedekind_domain r /\
        (!P. prime_ideal r P /\ ~(P = {ring_0 r})
             ==> FINITE(ring_carrier(quotient_ring r P)))
        ==> compact_in (finite_adele_topology r) (integral_finite_adeles r)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[finite_adele_topology; integral_finite_adeles] THEN
  MATCH_MP_TAC COMPACT_IN_RESTRICTED_PRODUCT_TOPOLOGY THEN
  ASM_SIMP_TAC[IN_ELIM_THM; ADIC_COMPLETION_FIELD_TOPOLOGY; SUBSET_REFL;
               EMPTY_GSPEC; FINITE_EMPTY]);;

(* A global element x lies in the integral coset c + d * (integral finite    *)
(* adeles), d nonzero, iff x = c + d * a for some a in r.                    *)
let FINITE_ADELE_MAP_IN_INTEGRAL_COSET = prove
 (`!r k (h:A->B) c d x.
        dedekind_domain r /\ field_of_fractions (r,k) h /\
        c IN ring_carrier k /\ d IN ring_carrier r /\ ~(d = ring_0 r) /\
        x IN ring_carrier k
        ==> (finite_adele_map (r,k) h x IN
             IMAGE (\z. ring_add (finite_adele_ring r)
                          (finite_adele_map (r,k) h c)
                          (ring_mul (finite_adele_ring r)
                            (finite_adele_map (r,k) h (h d)) z))
                   (integral_finite_adeles r) <=>
             ?a. a IN ring_carrier r /\
                 x = ring_add k c (ring_mul k (h d) (h a)))`,
  let lemma1 = RING_RULE
   `!R u c e z:Z.
        u IN ring_carrier R /\ c IN ring_carrier R /\ e IN ring_carrier R /\
        z IN ring_carrier R /\ ring_mul R u e = ring_1 R
        ==> ring_mul R u (ring_sub R (ring_add R c (ring_mul R e z)) c) = z`
  and lemma2 = RING_RULE
   `!R x c e i:Z.
        x IN ring_carrier R /\ c IN ring_carrier R /\ e IN ring_carrier R /\
        i IN ring_carrier R /\ ring_mul R e i = ring_1 R
        ==> x = ring_add R c (ring_mul R e (ring_mul R i (ring_sub R x c)))` in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:B ring) /\ ring_monomorphism(r,k) (h:A->B)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[field_of_fractions]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,k) (h:A->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_monomorphism]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`]
    RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP t th))
     [RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_SUB;
      REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER]) THEN
  SUBGOAL_THEN `(h:A->B) d IN ring_carrier k /\ ~(h d = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ASM_SMT_TAC[ring_monomorphism; RING_HOMOMORPHISM_0; RING_0]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN
     `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `z IN ring_carrier(finite_adele_ring(r:A ring))` ASSUME_TAC
    THENL
     [ASM_SMT_TAC[INTEGRAL_FINITE_ADELES_SUBRING; subring_of; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul k (ring_inv k ((h:A->B) d)) (ring_sub k x c)
     IN ring_carrier k`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_INV; RING_SUB];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (finite_adele_ring r)
        (finite_adele_map (r,k) h (ring_inv k ((h:A->B) d)))
        (finite_adele_map (r,k) h (h d)) = ring_1(finite_adele_ring r)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `finite_adele_map (r,k) (h:A->B)
                   (ring_mul k (ring_inv k (h d)) (h d))` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_HOMOMORPHISM_MUL; RING_INV];
        ASM_SIMP_TAC[FIELD_MUL_LINV] THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_1]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `finite_adele_map (r,k) h
       (ring_mul k (ring_inv k ((h:A->B) d))
                (ring_sub k x c)) = z`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_SUB; RING_INV;
                   RING_SUB] THEN
      MATCH_MP_TAC lemma1 THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_INV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`;
                   `ring_mul k (ring_inv k ((h:A->B) d)) (ring_sub k x c)`]
      FINITE_ADELE_MAP_INTEGRAL) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC lemma2 THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV];
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `finite_adele_map (r,k) (h:A->B) (h a)` THEN
    SUBGOAL_THEN `(h:A->B) a IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL; RING_MUL];
      ASM_SIMP_TAC[FINITE_ADELE_MAP_INTEGRAL; FUN_IN_IMAGE]]]);;

let LOCALLY_COMPACT_SPACE_FINITE_ADELE_TOPOLOGY = prove
 (`!r:A ring.
        dedekind_domain r /\
        (!P. prime_ideal r P /\ ~(P = {ring_0 r})
             ==> FINITE(ring_carrier(quotient_ring r P)))
        ==> locally_compact_space (finite_adele_topology r)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[finite_adele_topology] THEN
  MATCH_MP_TAC LOCALLY_COMPACT_SPACE_RESTRICTED_PRODUCT_TOPOLOGY THEN
  ASM_SIMP_TAC[IN_ELIM_THM; ADIC_COMPLETION_FIELD_TOPOLOGY]);;

let OPEN_IN_FINITE_ADELE_TOPOLOGY = prove
 (`!r s:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool.
        dedekind_domain r
        ==> (open_in (finite_adele_topology r) s <=>
             !x. x IN s
                 ==> ?v. (!P. prime_ideal r P /\ ~(P = {ring_0 r})
                              ==> open_in (adic_completion_field_topology r P)
                                          (v P)) /\
                         FINITE
                          {P | prime_ideal r P /\ ~(P = {ring_0 r}) /\
                               ~(v P =
                                 IMAGE (ring_fractionate
                                         (adic_completion_ring r P)
                                         {a | ring_regular
                                               (adic_completion_ring r P) a})
                                       (ring_carrier
                                         (adic_completion_ring r P)))} /\
                         x IN cartesian_product
                               {P | prime_ideal r P /\ ~(P = {ring_0 r})} v /\
                         cartesian_product
                          {P | prime_ideal r P /\ ~(P = {ring_0 r})} v
                         SUBSET s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[finite_adele_topology] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) OPEN_IN_RESTRICTED_PRODUCT_TOPOLOGY o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_ELIM_THM; ADIC_COMPLETION_FIELD_TOPOLOGY]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM; CONJ_ASSOC]);;

let COUNTABLE_NOETHERIAN_RING_IDEALS = prove
 (`!r:A ring.
        noetherian_ring r /\ COUNTABLE(ring_carrier r)
        ==> COUNTABLE {j | ring_ideal r j}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC COUNTABLE_SUBSET THEN
  EXISTS_TAC `IMAGE (ideal_generated (r:A ring))
                    {s | s SUBSET ring_carrier r /\ FINITE s}` THEN
  ASM_SIMP_TAC[COUNTABLE_IMAGE; COUNTABLE_FINITE_SUBSETS] THEN
  GEN_REWRITE_TAC I [SUBSET] THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
  X_GEN_TAC `j:A->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:A->bool` o
    GEN_REWRITE_RULE I [noetherian_ring]) THEN
  ASM_REWRITE_TAC[finitely_generated_ideal] THEN MESON_TAC[]);;

let COUNTABLE_FIELD_OF_FRACTIONS = prove
 (`!r k (h:A->B).
        field_of_fractions (r,k) h /\ COUNTABLE(ring_carrier r)
        ==> COUNTABLE(ring_carrier k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  MATCH_MP_TAC COUNTABLE_SUBSET THEN
  EXISTS_TAC `IMAGE (\(a,b). ring_mul k (ring_inv k ((h:A->B) b)) (h a))
                    (ring_carrier r CROSS ring_carrier r)` THEN
  ASM_SIMP_TAC[COUNTABLE_IMAGE; COUNTABLE_CROSS] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:A` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(h:A->B) b IN ring_carrier k /\ ~(h b = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `ring_monomorphism(r,k) (h:A->B)` THEN
      REWRITE_TAC[ring_monomorphism; ring_homomorphism] THEN ASM SET_TAC[];
      ASM_SIMP_TAC[RING_MONOMORPHISM_EQ_0]];
    ALL_TAC] THEN
  UNDISCH_TAC `ring_mul k ((h:A->B) b) x = h a` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV; RING_MUL_LID]);;

let SECOND_COUNTABLE_ADIC_COMPLETION_FIELD_TOPOLOGY = prove
 (`!(r:A ring) P.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        COUNTABLE(ring_carrier r)
        ==> second_countable (adic_completion_field_topology r P)`,
  let lemma = prove
   (`!r k (h:A->B) P.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        field_of_fractions (r,k) h /\ COUNTABLE(ring_carrier r)
        ==> second_countable (adic_completion_field_topology r P)`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SEPARABLE_METRIZABLE_IMP_SECOND_COUNTABLE THEN
    CONJ_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[adic_completion_field_topology;
                  METRIZABLE_SPACE_MTOPOLOGY]] THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
    ASM_REWRITE_TAC[topological_ring] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `k:B ring`; `h:A->B`; `P:A->bool`;
      `fraction_ring(adic_completion_ring (r:A ring) P)`;
      `ring_fractionate (adic_completion_ring r P)
         {a | ring_regular (adic_completion_ring (r:A ring) P) a}`;
      `ideal_generated (adic_completion_ring r P)
         (IMAGE (adic_completion_ring_map r P) (P:A->bool))`;
      `&2:real`;
      `\x. if x = ring_0(fraction_ring(adic_completion_ring (r:A ring) P))
           then &0
           else &2 zpow --(dedekind_valuation
                  (adic_completion_ring r P,
                   fraction_ring(adic_completion_ring r P))
                  (ring_fractionate (adic_completion_ring r P)
                    {a | ring_regular (adic_completion_ring r P) a})
                  (ideal_generated (adic_completion_ring r P)
                    (IMAGE (adic_completion_ring_map r P) P)) x)`]
     DEDEKIND_ADIC_COMPLETION_FIELD_DENSE_TOPOLOGY) THEN
    ASM_REWRITE_TAC[REAL_ARITH `&1 < &2:real`;
                    GSYM adic_completion_field_topology] THEN
    DISCH_TAC THEN REWRITE_TAC[separable_space] THEN
    EXISTS_TAC
     `IMAGE (fraction_field_map (r,k) (h:A->B)
              (fraction_ring(adic_completion_ring r P))
              (ring_fractionate (adic_completion_ring r P)
                {a | ring_regular (adic_completion_ring r P) a} o
               adic_completion_ring_map r P))
            (ring_carrier k)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC COUNTABLE_IMAGE THEN
      MATCH_MP_TAC COUNTABLE_FIELD_OF_FRACTIONS THEN
      EXISTS_TAC `r:A ring` THEN EXISTS_TAC `h:A->B` THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `P:A->bool`]
        DEDEKIND_ADIC_COMPLETION_FIELD) THEN
      ASM_REWRITE_TAC[ring_monomorphism; ring_homomorphism] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[]]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `fraction_ring(r:A ring)`;
                 `ring_fractionate (r:A ring) {a | ring_regular r a}`;
                 `P:A->bool`] lemma) THEN
  ASM_SIMP_TAC[FIELD_OF_FRACTIONS_FRACTION_RING;
               DEDEKIND_IMP_INTEGRAL_DOMAIN]);;

let SECOND_COUNTABLE_FINITE_ADELE_TOPOLOGY = prove
 (`!r:A ring.
        dedekind_domain r /\ COUNTABLE(ring_carrier r)
        ==> second_countable (finite_adele_topology r)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[finite_adele_topology] THEN
  MATCH_MP_TAC SECOND_COUNTABLE_RESTRICTED_PRODUCT_TOPOLOGY THEN
  ASM_SIMP_TAC[IN_ELIM_THM; ADIC_COMPLETION_FIELD_TOPOLOGY;
               SECOND_COUNTABLE_ADIC_COMPLETION_FIELD_TOPOLOGY] THEN
  MATCH_MP_TAC COUNTABLE_SUBSET THEN
  EXISTS_TAC `{j | ring_ideal (r:A ring) j}` THEN
  ASM_SIMP_TAC[COUNTABLE_NOETHERIAN_RING_IDEALS; DEDEKIND_IMP_NOETHERIAN] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[PRIME_IMP_RING_IDEAL]);;

let FINITE_ADELE_COMMON_DENOMINATOR = prove
 (`!r k (h:A->B) s.
        dedekind_domain r /\ field_of_fractions (r,k) h /\
        FINITE s /\ s SUBSET ring_carrier(finite_adele_ring r)
        ==> ?d. d IN ring_carrier r /\ ~(d = ring_0 r) /\
                !a. a IN s
                    ==> ring_mul (finite_adele_ring r)
                         (finite_adele_map (r,k) h (h d)) a
                        IN integral_finite_adeles r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`]
    RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_IMP_INTEGRAL_DOMAIN o
    check (fun th -> concl th = `dedekind_domain (r:A ring)`)) THEN
  SUBGOAL_THEN
   `!d. d IN ring_carrier r
        ==> finite_adele_map (r,k) (h:A->B) (h d) IN integral_finite_adeles r`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `(h:A->B) d`]
      FINITE_ADELE_MAP_INTEGRAL) THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `ring_homomorphism(r,k) (h:A->B)` THEN
    REWRITE_TAC[ring_homomorphism] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `r:A ring` INTEGRAL_FINITE_ADELES_SUBRING) THEN
  REWRITE_TAC[subring_of] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `(s:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool) SUBSET
    ring_carrier(finite_adele_ring r)` THEN
  UNDISCH_TAC
   `FINITE(s:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)` THEN
  SPEC_TAC(`s:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`,
           `s:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `ring_1 r:A` THEN
    ASM_SIMP_TAC[RING_1; INTEGRAL_DOMAIN_NONTRIVIAL; NOT_IN_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `s:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`] THEN
  REWRITE_TAC[INSERT_SUBSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`;
                 `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
    FINITE_ADELE_DENOMINATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_mul r d e:A` THEN
  ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0; FORALL_IN_INSERT] THEN
  SUBGOAL_THEN
   `finite_adele_map (r,k) (h:A->B) (h(ring_mul r d e)) =
    ring_mul (finite_adele_ring r) (finite_adele_map (r,k) h (h d))
                                   (finite_adele_map (r,k) h (h e))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `(h:A->B) d IN ring_carrier k /\ h e IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism(r,k) (h:A->B)` THEN
      REWRITE_TAC[ring_homomorphism] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_adele_map (r,k) (h:A->B) (h d) IN integral_finite_adeles r /\
    finite_adele_map (r,k) (h:A->B) (h e) IN integral_finite_adeles r`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_mul (finite_adele_ring r)
       (ring_mul (finite_adele_ring r) (finite_adele_map (r,k) (h:A->B) (h d))
         (finite_adele_map (r,k) h (h e))) a =
      ring_mul (finite_adele_ring r) (finite_adele_map (r,k) h (h d))
       (ring_mul (finite_adele_ring r) (finite_adele_map (r,k) h (h e)) a)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(GSYM RING_MUL_ASSOC) THEN ASM SET_TAC[];
      ASM_SIMP_TAC[]];
    X_GEN_TAC `b:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_mul (finite_adele_ring r)
       (ring_mul (finite_adele_ring r) (finite_adele_map (r,k) (h:A->B) (h d))
         (finite_adele_map (r,k) h (h e))) b =
      ring_mul (finite_adele_ring r) (finite_adele_map (r,k) h (h e))
       (ring_mul (finite_adele_ring r) (finite_adele_map (r,k) h (h d)) b)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_mul (R:C ring) (ring_mul R x y) z =
        ring_mul R y (ring_mul R x z)`) THEN
      ASM SET_TAC[];
      ASM_SIMP_TAC[]]]);;

let FINITE_ADELE_COMPACT_DENOMINATOR = prove
 (`!r k (h:A->B) c.
        dedekind_domain r /\ field_of_fractions (r,k) h /\
        compact_in (finite_adele_topology r) c
        ==> ?d. d IN ring_carrier r /\ ~(d = ring_0 r) /\
                !a. a IN c
                    ==> ring_mul (finite_adele_ring r)
                         (finite_adele_map (r,k) h (h d)) a
                        IN integral_finite_adeles r`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TOPSPACE_FINITE_ADELE_TOPOLOGY) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TOPOLOGICAL_RING_FINITE_ADELE_RING) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [compact_in]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC
   `{{a | a IN ring_carrier(finite_adele_ring (r:A ring)) /\
          ring_sub (finite_adele_ring r) a b IN integral_finite_adeles r} |
     (b:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN c}`)) THEN
  REWRITE_TAC[FORALL_IN_GSPEC] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `b:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL
       [`finite_adele_ring (r:A ring)`; `finite_adele_topology (r:A ring)`;
        `finite_adele_topology (r:A ring)`;
        `\a:(A->bool)->(num->A->bool)#(num->A->bool)->bool. a`;
        `\a:(A->bool)->(num->A->bool)#(num->A->bool)->bool.
           (b:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
       CONTINUOUS_MAP_RING_SUB) THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST] THEN
      ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[continuous_map] THEN
      DISCH_THEN(MP_TAC o SPEC `integral_finite_adeles (r:A ring)` o
        CONJUNCT2) THEN
      ASM_SIMP_TAC[OPEN_IN_INTEGRAL_FINITE_ADELES];
      REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM] THEN
      X_GEN_TAC `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
      DISCH_TAC THEN
      EXISTS_TAC `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `a IN ring_carrier(finite_adele_ring (r:A ring))` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_SUB_REFL] THEN
      MP_TAC(ISPEC `r:A ring` INTEGRAL_FINITE_ADELES_SUBRING) THEN
      SIMP_TAC[subring_of]];
    ALL_TAC] THEN
  REWRITE_TAC[SIMPLE_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `V:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)->bool`
   STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`\b:(A->bool)->(num->A->bool)#(num->A->bool)->bool.
       {a | a IN ring_carrier(finite_adele_ring (r:A ring)) /\
            ring_sub (finite_adele_ring r) a b IN integral_finite_adeles r}`;
    `c:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`;
    `V:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)->bool`]
   FINITE_SUBSET_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `f:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`;
                 `f:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`]
    FINITE_ADELE_COMMON_DENOMINATOR) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `?b. b IN f /\
        ring_sub (finite_adele_ring r) a b IN integral_finite_adeles (r:A ring)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(c:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool) SUBSET
      UNIONS V` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC
     `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_adele_map (r,k) (h:A->B) (h d) IN integral_finite_adeles r`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `(h:A->B) d`]
      FINITE_ADELE_MAP_INTEGRAL) THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `field_of_fractions (r,k) (h:A->B)` THEN
    REWRITE_TAC[field_of_fractions; ring_monomorphism; ring_homomorphism] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `r:A ring` INTEGRAL_FINITE_ADELES_SUBRING) THEN
  REWRITE_TAC[subring_of] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `a IN ring_carrier(finite_adele_ring (r:A ring)) /\
    b IN ring_carrier(finite_adele_ring (r:A ring))`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (finite_adele_ring r) (finite_adele_map (r,k) (h:A->B) (h d)) a =
    ring_add (finite_adele_ring r)
     (ring_mul (finite_adele_ring r) (finite_adele_map (r,k) h (h d))
               (ring_sub (finite_adele_ring r) a b))
     (ring_mul (finite_adele_ring r) (finite_adele_map (r,k) h (h d)) b)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_mul (R:C ring) x a =
      ring_add R (ring_mul R x (ring_sub R a b)) (ring_mul R x b)`) THEN
    ASM SET_TAC[];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Density. In K_P the sets of z with y - z IN m^N, for the maximal ideal m  *)
(* of O_P, form a decreasing base of neighbourhoods of y                     *)
(* (ADIC_COMPLETION_FIELD_TOPOLOGY_NEIGHBOURHOOD): the absolute value of an  *)
(* element of m^N is at most 2^(-N), which is eventually below the radius of *)
(* any ball around y (DVR_ABSOLUTE_VALUE_NEIGHBOURHOOD). A basic open box    *)
(* around a finite adele a is open at the P of a finite set S and O_P        *)
(* elsewhere; it contains the a_P + m^(n P) at the P IN S for suitable n     *)
(* P. The simultaneous approximation (FINITE_ADELE_MAP_DENSE, from the       *)
(* approximation theorem for Dedekind domains) gives x IN k with a_P - x IN  *)
(* m^N at the P IN S, for N the largest n P, and a - x integral. Then x lies *)
(* in the box, since at P NOTIN S both a_P and a_P - x lie in O_P. So k is   *)
(* dense in the finite adeles (FINITE_ADELE_MAP_DENSE_TOPOLOGY). In the same *)
(* way, from INTEGRAL_FINITE_ADELES_APPROXIMATION, every integral adele is a *)
(* limit of elements of r, and the integral adeles are closed and contain r, *)
(* so they are the closure of r (INTEGRAL_FINITE_ADELES_CLOSURE).            *)
(* ------------------------------------------------------------------------- *)

let DVR_ABSOLUTE_VALUE_NEIGHBOURHOOD = prove
 (`!r k (h:A->B) m c f v y.
        DVR r /\ maximal_ideal r m /\ field_of_fractions (r,k) h /\
        &1 < c /\
        (!x. f x = if x = ring_0 k then &0
                   else c zpow --(dedekind_valuation (r,k) h m x)) /\
        open_in (mtopology(absolute_value_metric k f)) v /\ y IN v
        ==> ?n. !N z. n <= N /\ z IN ring_carrier k /\
                      ring_sub k y z IN IMAGE h (ideal_pow r m N)
                      ==> z IN v`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "f") STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `m:A->bool`; `c:real`;
                 `f:B->real`] DVR_ABSOLUTE_VALUE_UNIT_BALL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n b. b IN ideal_pow (r:A ring) m n
          ==> (f:B->real)((h:A->B) b) <= c zpow --(&n)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(b:A) IN ring_carrier r` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `n:num`]
        RING_IDEAL_IDEAL_POW) THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN ASM SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `m:A->bool`;
                   `c:real`; `f:B->real`; `b:A`; `n:num`]
      DVR_ABSOLUTE_VALUE_IDEAL_POW) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "f" (K ALL_TAC) THEN
  SUBGOAL_THEN `field (k:B ring) /\ absolute_value k (f:B->real)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE] THEN
    UNDISCH_TAC `field_of_fractions (r,k) (h:A->B)` THEN
    SIMP_TAC[field_of_fractions];
    ALL_TAC] THEN
  UNDISCH_TAC `open_in (mtopology(absolute_value_metric k (f:B->real))) v` THEN
  REWRITE_TAC[OPEN_IN_MTOPOLOGY] THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_METRIC_FIELD] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`inv(c:real)`; `e:real`] REAL_ARCH_POW_INV) THEN
  ASM_SIMP_TAC[REAL_INV_LT_1] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`N:num`; `z:B`] THEN REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[IN_MBALL; ABSOLUTE_VALUE_METRIC_FIELD] THEN
  TRANS_TAC REAL_LET_TRANS `inv(c:real) pow n` THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS `inv(c:real) pow N` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_POW_INV; GSYM REAL_ZPOW_NUM; GSYM REAL_ZPOW_NEG] THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC REAL_POW_MONO_INV THEN ASM_SIMP_TAC[REAL_LE_INV_EQ] THEN
    CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_INV_LT_1]]]);;

let ADIC_COMPLETION_FIELD_TOPOLOGY_NEIGHBOURHOOD = prove
 (`!(r:A ring) P v y.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        open_in (adic_completion_field_topology r P) v /\ y IN v
        ==> ?n. !N z.
              n <= N /\
              z IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
              ring_sub (fraction_ring(adic_completion_ring r P)) y z IN
              IMAGE (ring_fractionate (adic_completion_ring r P)
                      {a | ring_regular (adic_completion_ring r P) a})
                    (ideal_pow (adic_completion_ring r P)
                      (ideal_generated (adic_completion_ring r P)
                        (IMAGE (adic_completion_ring_map r P) P)) N)
              ==> z IN v`,
  REWRITE_TAC[adic_completion_field_topology] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC DVR_ABSOLUTE_VALUE_NEIGHBOURHOOD THEN
  EXISTS_TAC `&2:real` THEN
  EXISTS_TAC
   `\x. if x = ring_0(fraction_ring(adic_completion_ring (r:A ring) P))
        then &0
        else &2 zpow --(dedekind_valuation
               (adic_completion_ring r P,
                fraction_ring(adic_completion_ring r P))
               (ring_fractionate (adic_completion_ring r P)
                 {a | ring_regular (adic_completion_ring r P) a})
               (ideal_generated (adic_completion_ring r P)
                 (IMAGE (adic_completion_ring_map r P) P)) x)` THEN
  ASM_REWRITE_TAC[REAL_ARITH `&1 < &2:real`] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[FIELD_OF_FRACTIONS_FRACTION_RING; DVR_IMP_DEDEKIND;
               DEDEKIND_IMP_INTEGRAL_DOMAIN]);;

let FINITE_ADELE_MAP_DENSE_TOPOLOGY = prove
 (`!r k (h:A->B).
        dedekind_domain r /\ field_of_fractions (r,k) h
        ==> finite_adele_topology r closure_of
            IMAGE (finite_adele_map (r,k) h) (ring_carrier k) =
            ring_carrier(finite_adele_ring r)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TOPSPACE_FINITE_ADELE_TOPOLOGY) THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[CLOSURE_OF_SUBSET_TOPSPACE];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_CLOSURE_OF] THEN
  X_GEN_TAC `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool` THEN
  STRIP_TAC THEN
  UNDISCH_TAC
   `open_in (finite_adele_topology r)
     (w:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)` THEN
  ASM_SIMP_TAC[OPEN_IN_FINITE_ADELE_TOPOLOGY] THEN
  DISCH_THEN(MP_TAC o SPEC
   `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN
   `v:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool`
   STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!P. ?n. prime_ideal r P /\ ~(P = {ring_0 r})
            ==> !N z.
                 n <= N /\
                 z IN ring_carrier
                       (fraction_ring(adic_completion_ring (r:A ring) P)) /\
                 ring_sub (fraction_ring(adic_completion_ring r P))
                  ((a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P)
                  z IN
                 IMAGE (ring_fractionate (adic_completion_ring r P)
                         {a | ring_regular (adic_completion_ring r P) a})
                       (ideal_pow (adic_completion_ring r P)
                         (ideal_generated (adic_completion_ring r P)
                           (IMAGE (adic_completion_ring_map r P) P)) N)
                 ==> z IN
                     (v:(A->bool)->((num->A->bool)#(num->A->bool)->bool)
                        ->bool) P`
  MP_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN
    ASM_CASES_TAC `prime_ideal r (P:A->bool) /\ ~(P = {ring_0 r})` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ADIC_COMPLETION_FIELD_TOPOLOGY_NEIGHBOURHOOD THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC
     `(a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
      cartesian_product {P | prime_ideal r P /\ ~(P = {ring_0 r})} v` THEN
    ASM_SIMP_TAC[IN_CARTESIAN_PRODUCT; IN_ELIM_THM];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:(A->bool)->num` (LABEL_TAC "n"))] THEN
  MP_TAC(ISPEC
   `IMAGE (n:(A->bool)->num)
     {P | prime_ideal r P /\ ~(P = {ring_0 r}) /\
          ~((v:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool) P =
            IMAGE (ring_fractionate (adic_completion_ring r P)
                    {a | ring_regular (adic_completion_ring r P) a})
                  (ring_carrier (adic_completion_ring r P)))}`
   num_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (LABEL_TAC "N")) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:B ring`; `h:A->B`;
    `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `{P | prime_ideal r P /\ ~(P = {ring_0 r}) /\
          ~((v:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool) P =
            IMAGE (ring_fractionate (adic_completion_ring r P)
                    {a | ring_regular (adic_completion_ring r P) a})
                  (ring_carrier (adic_completion_ring r P)))}`;
    `N:num`] FINITE_ADELE_MAP_DENSE) THEN
  ASM_SIMP_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "int") (LABEL_TAC "loc")))) THEN
  EXISTS_TAC `finite_adele_map (r,k) (h:A->B) x` THEN
  ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
  SUBGOAL_THEN
   `finite_adele_map (r,k) (h:A->B) x IN ring_carrier(finite_adele_ring r)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`]
      RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    ASM_REWRITE_TAC[ring_homomorphism] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "car"))
    (K ALL_TAC)) THEN
  REMOVE_THEN "int" MP_TAC THEN
  REWRITE_TAC[FINITE_ADELE_RING_SUB; integral_finite_adeles;
              RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
  DISCH_THEN(LABEL_TAC "int") THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  ASM_REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P IN
    (v:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool) P`
  MP_TAC THENL
   [UNDISCH_TAC
     `(a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
      cartesian_product {P | prime_ideal r P /\ ~(P = {ring_0 r})} v` THEN
    ASM_SIMP_TAC[IN_CARTESIAN_PRODUCT; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `(v:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool) P =
    IMAGE (ring_fractionate (adic_completion_ring r P)
            {a | ring_regular (adic_completion_ring r P) a})
          (ring_carrier (adic_completion_ring r P))` THEN
  ASM_REWRITE_TAC[] THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN
     `finite_adele_map (r,k) (h:A->B) x P =
      ring_sub (fraction_ring(adic_completion_ring r P))
       ((a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P)
       (ring_sub (fraction_ring(adic_completion_ring r P)) (a P)
         (finite_adele_map (r,k) h x P))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(RING_RULE
       `ring_sub (K:C ring) a (ring_sub K a b) = b`) THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
          SUBRING_ADIC_COMPLETION_INTEGERS) THEN
        REWRITE_TAC[subring_of] THEN ASM_SMT_TAC[];
        USE_THEN "car" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC IN_SUBRING_SUB THEN
      ASM_REWRITE_TAC[SUBRING_ADIC_COMPLETION_INTEGERS] THEN
      REMOVE_THEN "int" (MP_TAC o SPEC `P:A->bool`) THEN
      ASM_REWRITE_TAC[]];
    DISCH_TAC THEN
    REMOVE_THEN "n" (MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`N:num`; `finite_adele_map (r,k) (h:A->B) x P`]) THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [USE_THEN "N" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "car" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REMOVE_THEN "loc" (MP_TAC o SPEC `P:A->bool`) THEN
      ASM_REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM]]]);;

(* FINITE_ADELE_MAP_DENSE_CONTINUOUS_EQ, for any Dedekind domain and for any *)
(* continuous maps into a Hausdorff space: k is dense in its finite adeles,  *)
(* and two continuous maps that agree on the image of k agree on the finite  *)
(* adeles.                                                                   *)

let FINITE_ADELE_MAP_DENSE_CONTINUOUS_EQ = prove
 (`!r k (h:A->B).
        dedekind_domain r /\ field_of_fractions (r,k) h
        ==> finite_adele_topology r closure_of
            IMAGE (finite_adele_map (r,k) h) (ring_carrier k) =
            ring_carrier(finite_adele_ring r) /\
            !top (f:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->C) g.
              hausdorff_space top /\
              continuous_map (finite_adele_topology r,top) f /\
              continuous_map (finite_adele_topology r,top) g /\
              (!x. x IN ring_carrier k
                   ==> f(finite_adele_map (r,k) h x) =
                       g(finite_adele_map (r,k) h x))
              ==> !a. a IN ring_carrier(finite_adele_ring r) ==> f a = g a`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_ADELE_MAP_DENSE_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  MATCH_MP_TAC FORALL_IN_CLOSURE_OF_EQ THEN
  EXISTS_TAC `top:C topology` THEN ASM_REWRITE_TAC[FORALL_IN_IMAGE]);;

let INTEGRAL_FINITE_ADELES_CLOSURE = prove
 (`!r k (h:A->B).
        dedekind_domain r /\ field_of_fractions (r,k) h
        ==> finite_adele_topology r closure_of
            IMAGE (finite_adele_map (r,k) h o h) (ring_carrier r) =
            integral_finite_adeles r`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!b. b IN ring_carrier r ==> (h:A->B) b IN ring_carrier k`
  ASSUME_TAC THENL
   [UNDISCH_TAC `field_of_fractions (r,k) (h:A->B)` THEN
    SIMP_TAC[field_of_fractions; ring_monomorphism; ring_homomorphism;
             SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN
    ASM_SIMP_TAC[CLOSED_IN_INTEGRAL_FINITE_ADELES] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN
    X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[FINITE_ADELE_MAP_INTEGRAL; FUN_IN_IMAGE];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_CLOSURE_OF] THEN
  X_GEN_TAC `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY] THEN
    MP_TAC(ISPEC `r:A ring` INTEGRAL_FINITE_ADELES_SUBRING) THEN
    REWRITE_TAC[subring_of] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `w:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool` THEN
  STRIP_TAC THEN
  UNDISCH_TAC
   `open_in (finite_adele_topology r)
     (w:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)` THEN
  ASM_SIMP_TAC[OPEN_IN_FINITE_ADELE_TOPOLOGY] THEN
  DISCH_THEN(MP_TAC o SPEC
   `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN
   `v:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool`
   STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!P. ?n. prime_ideal r P /\ ~(P = {ring_0 r})
            ==> !N z.
                 n <= N /\
                 z IN ring_carrier
                       (fraction_ring(adic_completion_ring (r:A ring) P)) /\
                 ring_sub (fraction_ring(adic_completion_ring r P))
                  ((a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P)
                  z IN
                 IMAGE (ring_fractionate (adic_completion_ring r P)
                         {a | ring_regular (adic_completion_ring r P) a})
                       (ideal_pow (adic_completion_ring r P)
                         (ideal_generated (adic_completion_ring r P)
                           (IMAGE (adic_completion_ring_map r P) P)) N)
                 ==> z IN
                     (v:(A->bool)->((num->A->bool)#(num->A->bool)->bool)
                        ->bool) P`
  MP_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN
    ASM_CASES_TAC `prime_ideal r (P:A->bool) /\ ~(P = {ring_0 r})` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ADIC_COMPLETION_FIELD_TOPOLOGY_NEIGHBOURHOOD THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC
     `(a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
      cartesian_product {P | prime_ideal r P /\ ~(P = {ring_0 r})} v` THEN
    ASM_SIMP_TAC[IN_CARTESIAN_PRODUCT; IN_ELIM_THM];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:(A->bool)->num` (LABEL_TAC "n"))] THEN
  MP_TAC(ISPEC
   `IMAGE (n:(A->bool)->num)
     {P | prime_ideal r P /\ ~(P = {ring_0 r}) /\
          ~((v:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool) P =
            IMAGE (ring_fractionate (adic_completion_ring r P)
                    {a | ring_regular (adic_completion_ring r P) a})
                  (ring_carrier (adic_completion_ring r P)))}`
   num_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (LABEL_TAC "N")) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `{P | prime_ideal r P /\ ~(P = {ring_0 r}) /\
          ~((v:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool) P =
            IMAGE (ring_fractionate (adic_completion_ring r P)
                    {a | ring_regular (adic_completion_ring r P) a})
                  (ring_carrier (adic_completion_ring r P)))}`;
    `N:num`; `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
   INTEGRAL_FINITE_ADELES_APPROXIMATION) THEN
  ASM_SIMP_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "loc"))) THEN
  EXISTS_TAC `(finite_adele_map (r,k) (h:A->B) o h) x` THEN
  ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  REWRITE_TAC[o_THM; finite_adele_map; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
  X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:A` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `adic_completion_ring_map r P (x:A) IN
    ring_carrier(adic_completion_ring r P)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] DEDEKIND_ADIC_COMPLETION) THEN
    ASM_REWRITE_TAC[ring_monomorphism; ring_homomorphism] THEN
    STRIP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `(v:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool) P =
    IMAGE (ring_fractionate (adic_completion_ring r P)
            {a | ring_regular (adic_completion_ring r P) a})
          (ring_carrier (adic_completion_ring r P))` THENL
   [ASM_SIMP_TAC[FUN_IN_IMAGE];
    REMOVE_THEN "n" (MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`N:num`;
      `ring_fractionate (adic_completion_ring r P)
        {a | ring_regular (adic_completion_ring r P) a}
        (adic_completion_ring_map r P (x:A))`]) THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [USE_THEN "N" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
        SUBRING_ADIC_COMPLETION_INTEGERS) THEN
      REWRITE_TAC[subring_of] THEN ASM SET_TAC[];
      REMOVE_THEN "loc" (MP_TAC o SPEC `P:A->bool`) THEN
      ASM_REWRITE_TAC[]]]);;
