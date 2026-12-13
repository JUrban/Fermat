(* ========================================================================= *)
(* The Krull topology, generically (Serre, Galois Cohomology, I.1.1;         *)
(* Sharifi, Group and Galois Cohomology, 2.3, pp. 70-71; NSW I, p. 3). For G *)
(* a subgroup of symmetric_group X the pointwise stabilizers of finite       *)
(* subsets of X form a base of neighbourhoods of 1                           *)
(* (POINTWISE_TOPOLOGY_OPEN_SUBGROUPS). Stabilizers are normal for G-stable  *)
(* subsets (NORMAL_SUBGROUP_POINTWISE_STABILIZER). The definition of the     *)
(* topology (pointwise_topology) and the other theorems are in               *)
(* Multivariate/metric.ml and Multivariate/profinite_groups.ml.              *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 3 theorems of this file is kept.     *)

needs "Library/symmetric_group.ml";;
needs "FLT/profinite.ml";;

(* ------------------------------------------------------------------------- *)
(* Groups of permutations (Sharifi, Definition 2.3.2 and Lemma 2.3.4,        *)
(* p. 70). For G a subgroup of symmetric_group X, the group                  *)
(* subgroup_generated (symmetric_group X) G with pointwise_topology G is a   *)
(* topological group (TOPOLOGICAL_GROUP_POINTWISE_TOPOLOGY): the fibre of    *)
(* (f,g) |-> (f o g) x over y is the union over w of {f | f w = y} CROSS {g  *)
(* | g x = w}, and that of f |-> inverse f x is {f | f y = x}. The pointwise *)
(* stabilizer of a set k is a subgroup (POINTWISE_STABILIZER_SUBGROUP),      *)
(* closed (CLOSED_IN_POINTWISE_STABILIZER), open for k finite                *)
(* (OPEN_IN_POINTWISE_STABILIZER), and normal for k stable under G           *)
(* (NORMAL_SUBGROUP_POINTWISE_STABILIZER). Permutations of X fix the points  *)
(* outside X, so the stabilizers of finite subsets of X form a base of       *)
(* neighbourhoods of 1 (POINTWISE_TOPOLOGY_OPEN_SUBGROUPS), and a subgroup   *)
(* is open iff it contains one of them                                       *)
(* (OPEN_IN_POINTWISE_TOPOLOGY_SUBGROUP). The topology is also the subspace  *)
(* topology, through g |-> RESTRICTION X g, of the product over X of         *)
(* discrete copies of X, the inverse being f |-> (\x. if x IN X then f x     *)
(* else x) (HOMEOMORPHIC_MAP_POINTWISE_RESTRICTION).                         *)
(* ------------------------------------------------------------------------- *)

let POINTWISE_TOPOLOGY_OPEN_SUBGROUPS = prove
 (`!X G w:(A->A)->bool.
        G subgroup_of symmetric_group X /\
        open_in (pointwise_topology G) w /\ I IN w
        ==> ?k. FINITE k /\ k SUBSET X /\
                {g | g IN G /\ !x. x IN k ==> g x = x} SUBSET w`,
  (* Multivariate/profinite_groups.ml *)
  ACCEPT_TAC POINTWISE_TOPOLOGY_NEIGHBOURHOOD_STABILIZER);;

