(* ========================================================================= *)
(* Topological and profinite groups (NSW I.1, pp. 3-6; Serre, Galois         *)
(* Cohomology, I.1.1; Milne, ADT, I.0). G/U is finite for U open normal in a *)
(* profinite group (PROFINITE_GROUP_FINITE_INDEX), and finite intersections  *)
(* of open normal subgroups are open normal                                  *)
(* (OPEN_NORMAL_SUBGROUP_INTERS_NONEMPTY,                                    *)
(* OPEN_NORMAL_SUBGROUP_INTERS_CARRIER, the latter allowing the empty        *)
(* family). The p-adic integers Z_p = lim Z/p^n are profinite                *)
(* (padic_integer_group, PROFINITE_GROUP_PADIC_INTEGER_GROUP). The           *)
(* definitions (topological_group, profinite_group) and the other theorems   *)
(* are in Multivariate/profinite_groups.ml and Multivariate/metric.ml.       *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 7 theorems of this file are kept.    *)

needs "Multivariate/metric.ml";;
needs "Library/grouptheory.ml";;
needs "Multivariate/profinite_groups.ml";;

(* ------------------------------------------------------------------------- *)
(* Topological groups. Multiplication is continuous on prod_topology top     *)
(* top, with the pair split by FST and SND, and inversion is continuous.     *)
(* Translations x |-> a x and x |-> x a, and inversion, are homeomorphisms,  *)
(* with inverses the translations by a^-1 and inversion itself. Left and     *)
(* right cosets of an open set are open (right cosets as images,             *)
(* RIGHT_COSET_AS_IMAGE), so the complement of an open subgroup, a union of  *)
(* cosets, is open, and a subgroup is the union of the translates of any     *)
(* open neighbourhood of 1 inside it.                                        *)
(* ------------------------------------------------------------------------- *)

(* A group isomorphism that is the identity map transfers topological groups *)
(* (TOPOLOGICAL_GROUP_ISOMORPHISM_I), so that the unit groups of products    *)
(* and restricted products can be replaced by products and restricted        *)
(* products of unit groups.                                                  *)
let TOPOLOGICAL_GROUP_ISOMORPHISM_I = prove
 (`!G H (top:A topology).
        group_isomorphism(G,H) I
        ==> (topological_group G top <=> topological_group H top)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `group_carrier G = group_carrier (H:A group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_ISOMORPHISM; IMAGE_I]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G ==> group_inv G x = group_inv H (x:A)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[GROUP_HOMOMORPHISM_INV; I_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier G /\ y IN group_carrier G
          ==> group_mul G x y = group_mul H x (y:A)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_HOMOMORPHISM_MUL; I_THM]; ALL_TAC] THEN
  REWRITE_TAC[topological_group] THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `topspace(top:A topology) = group_carrier H` THEN
  ASM_REWRITE_TAC[] THEN
  BINOP_TAC THEN EQ_TAC THEN DISCH_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  FIRST_ASSUM(fun th -> EXISTS_TAC (rand(concl th))) THEN
  ASM_REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY; FORALL_PAIR_THM; IN_CROSS] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
   `group_carrier G = group_carrier (H:A group)`]) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Profinite groups (NSW (1.1.3) and (1.1.4), pp. 5-6; Serre, Galois         *)
(* Cohomology, I.1.1, Proposition 0). The base condition is taken as the     *)
(* definition: every open set containing 1 contains an open normal subgroup. *)
(* Compactness bounds the index of an open subgroup, since its cosets form a *)
(* disjoint open cover: any finite subcover must contain all of them. Closed *)
(* subgroups, quotients by closed normal subgroups and inverse limits come   *)
(* later.                                                                    *)
(* ------------------------------------------------------------------------- *)

let PROFINITE_GROUP_FINITE_INDEX = prove
 (`!G (top:K topology) h.
        profinite_group G top /\ h subgroup_of G /\ open_in top h
        ==> FINITE(group_cosets G h)`,
  REWRITE_TAC[profinite_group] THEN
  MESON_TAC[COMPACT_TOPOLOGICAL_GROUP_FINITE_INDEX]);;

let PROFINITE_GROUP_FINITE_LEFT_COSETS = prove
 (`!G (top:K topology) h.
        profinite_group G top /\ h subgroup_of G /\ open_in top h
        ==> FINITE {left_coset G g h |g| g IN group_carrier G}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`] CARD_EQ_LEFT_RIGHT_COSETS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o MATCH_MP CARD_FINITE_CONG) THEN
  REWRITE_TAC[GSYM group_cosets] THEN
  MATCH_MP_TAC PROFINITE_GROUP_FINITE_INDEX THEN
  EXISTS_TAC `top:K topology` THEN ASM_REWRITE_TAC[]);;

let OPEN_NORMAL_SUBGROUP_INTERS_CARRIER = prove
 (`!G (top:K topology) f.
        topological_group G top /\ FINITE f /\
        (!u. u IN f ==> u normal_subgroup_of G /\ open_in top u)
        ==> (group_carrier G INTER INTERS f) normal_subgroup_of G /\
            open_in top (group_carrier G INTER INTERS f)`,
  (* Multivariate/profinite_groups.ml *)
  MATCH_ACCEPT_TAC OPEN_NORMAL_SUBGROUP_INTERS);;

