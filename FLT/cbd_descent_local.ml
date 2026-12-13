(* ========================================================================= *)
(* Langlands-Tunnell at 3: the local half of the first descent. For a cyclic *)
(* extension l of k of prime degree (2 or 3) with generator sg, comparison   *)
(* levels (Uk0,s) over k and (Ul,S) over l (S the primes above s, Ul stable  *)
(* under sg, Iwahori at a split prime u) and a nonzero simple class space    *)
(* over l that is stable under the twist: a pair (ph,f) of the class         *)
(* matching for a level Uk over k inside Uk0 with nonzero twisted trace of   *)
(* ph on the class space (D12_D1).                                           *)
(* Definitions: FLT/cbd_defs.ml.                                             *)
(*                                                                           *)
(* GENERAL STATEMENTS:                                                       *)
(*   TOPOLOGICAL_GROUP_MUL_NEIGHBOURHOODS,                                   *)
(*   TOPOLOGICAL_GROUP_LOCALLY_CONSTANT_TRANSLATES,                          *)
(*   TOPOLOGICAL_GROUP_LOCALLY_CONSTANT_COMPACT_TRANSLATES,                  *)
(*   TOPOLOGICAL_GROUP_LOCALLY_CONSTANT_BI_INVARIANT: on a topological group *)
(*     a locally constant function that is constant off a compact set is     *)
(*     invariant on both sides under an open subgroup (no hypothesis on      *)
(*     small subgroups: the subgroup is the two-sided stabilizer of the      *)
(*     function, open because it contains a neighbourhood of the identity)   *)
(*   IN_IMAGE_INJECTIVE_ON                                                   *)
(*   IMAGE_ITER, ITER_ORBIT_MONOTONE_EQ: a family of sets that grows along a *)
(*     map is constant on an orbit                                           *)
(*   CPRODUCT_INDICATOR_SPLIT                                                *)
(*   LOCALLY_CONSTANT_COMPACT_SUPPORT_HOMEOMORPHIC_MAP                       *)
(*   IS_LOCAL_TEST_FN_BI_INVARIANT: a local test                             *)
(*     function is invariant on both sides under an open subgroup of the     *)
(*     integral group                                                        *)
(*                                                                           *)
(* THE INTERFACE:                                                            *)
(*   D12_D1_SPLIT_UNIT   at a prime p of k with more than one prime above it *)
(*                       the fibre tensor of the indicators of the local     *)
(*                       groups of an sg-stable level Ul matches the power   *)
(*                       deg - 1 of the volume of Uv times the indicator of  *)
(*                       Uv, an open compact subgroup of the integral group  *)
(*                       at p: the images of the local groups under the      *)
(*                       isomorphisms of the completions are one group       *)
(*                       (D1B_SPLIT_STEP, D1B_SPLIT_GROUP: the fibre is one  *)
(*                       orbit of sg), then LS_SPLIT_TENSOR and              *)
(*                       ARE_MATCHING_ON_EQ_ON_GROUP                         *)
(*   D12_D1              from D12_D1_TENSOR (a pure tensor                   *)
(*                       ph over l of nonzero twisted trace whose components *)
(*                       above the primes with more than one prime above are *)
(*                       the indicators of the local groups): the partner at *)
(*                       infinity (D1B_ARCH_PARTNER), the partners at the    *)
(*                       primes of s (D1B_LOCAL_PARTNER: at u by             *)
(*                       LS_REGULAR_PAIR, at the other primes with several   *)
(*                       primes above by D12_D1_SPLIT_UNIT, at the primes    *)
(*                       with one prime above by                             *)
(*                       ARE_MATCHING_LOCAL_EXISTS_NONSPLIT_GENERATOR), the  *)
(*                       level over k (GPS_LEVEL_RESTRICT) and the pure      *)
(*                       tensor over k (STF_PURE_EXISTS)                     *)
(*                                                                           *)
(* The file uses PRIME_FIBRE_GALOIS_CYCLE (FLT/splitfibre.ml);               *)
(* CR_ARCH_PARTNER (FLT/cbd_real_partner.ml);                                *)
(* ARE_MATCHING_LOCAL_EXISTS_NONSPLIT_GENERATOR                              *)
(* (FLT/cbd_bad_matchnonsplit.ml); 2 of its lemmas                           *)
(* (FLT/cbd_descent_trace.ml); GPS_LEVEL_RESTRICT and 1 of its lemmas        *)
(* (FLT/cbd_descent_levels.ml); D12_D1_TENSOR (FLT/cbd_descent_tensor.ml);   *)
(* LS_SPLIT_ISO_GROUP, ARE_MATCHING_ON_EQ_ON_GROUP                           *)
(* (FLT/cbd_split_tensor.ml); LS_SPLIT_TENSOR, LS_REGULAR_PAIR               *)
(* (FLT/cbd_split_corollaries.ml); LS_TRANSPORT_LOCAL_GROUP                  *)
(* (FLT/cbd_split_transport.ml); LS_K3 (FLT/cbd_split_k3_join.ml). Numeral   *)
(* priorities are pinned for the text and the interface is restored at the   *)
(* end; type_invention_error is on for the text.                             *)
(* ========================================================================= *)

let cbd_descent_local_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
(* Levels with prescribed local groups. Test functions, unit                 *)
(* factorizations, levels and their local groups. The primes above a         *)
(* split prime.                                                              *)
type_invention_error := false;;
needs "FLT/cbd_descent_levels.ml";;
type_invention_error := false;;
needs "FLT/cbd_stf_testfn.ml";;
type_invention_error := false;;
needs "FLT/splitfibre.ml";;
(* The file of d1c: D12_D1_TENSOR (the Hecke algebra half of D12_D1).        *)
type_invention_error := false;;
needs "FLT/cbd_descent_tensor.ml";;
(* IN_SUBGROUP_DOUBLE_TRANSLATE, IS_LOCAL_TEST_FN_CMUL and                   *)
(* HOMEOMORPHIC_MAP_PRODUCT_PROJECTION_SING of FLT/cbd_orb_measure.ml.       *)
type_invention_error := false;;
needs "FLT/cbd_descent_trace.ml";;
type_invention_error := false;;
needs "FLT/cbd_orb_measure.ml";;
(* The designated partner at the place C over R.                             *)
type_invention_error := false;;
needs "FLT/cbd_real_partner.ml";;
(* Matching at the primes with one prime above (the non-split bad places).   *)
type_invention_error := false;;
needs "FLT/cbd_bad_matchnonsplit.ml";;
(* LS_SPLIT_ISO_GROUP, ARE_MATCHING_ON_EQ_ON_GROUP.                          *)
type_invention_error := false;;
needs "FLT/cbd_split_tensor.ml";;
(* LS_SPLIT_TENSOR, LS_REGULAR_PAIR.                                         *)
type_invention_error := false;;
needs "FLT/cbd_split_corollaries.ml";;
(* LS_K3.                                                                    *)
type_invention_error := false;;
needs "FLT/cbd_split_k3_join.ml";;
(* LS_TRANSPORT_LOCAL_GROUP.                                                 *)
type_invention_error := false;;
needs "FLT/cbd_split_transport.ml";;
type_invention_error := true;;

let cbd_descent_local_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* The free variable of a goal with a given name.                            *)

let d1b_fv ((asl,w):goal) (name:string) =
  try find (fun v -> fst(dest_var v) = name)
           (freesl (w :: map (concl o snd) asl))
  with Failure _ -> failwith ("d1b_fv: no free variable "^name);;

(* A theorem specialized to the free variables of the goal with the given    *)
(* names, passed on.                                                         *)

let D1B_SPEC (names:string list) (th:thm) (ttac:thm_tactic) : tactic =
  fun gl -> ttac (SPECL (map (d1b_fv gl) names) th) gl;;

(* Strip existential quantifiers, with the given names.                      *)

let rec D1B_CHOOSE (names:string list) (ttac:thm_tactic) (th:thm) : tactic =
  match names with
    [] -> ttac th
  | n::rest -> let v = fst(dest_exists(concl th)) in
               X_CHOOSE_THEN (mk_var(n,type_of v)) (D1B_CHOOSE rest ttac) th;;

(* Existential witnesses: the free variables of the goal with these names.   *)

let D1B_EXISTS (names:string list) : tactic =
  fun gl -> MAP_EVERY EXISTS_TAC (map (d1b_fv gl) names) gl;;

(* D1B_SPEC with type instantiation.                                         *)

let D1B_ISPEC (names:string list) (th:thm) (ttac:thm_tactic) : tactic =
  fun gl -> ttac (ISPECL (map (d1b_fv gl) names) th) gl;;

(* The conjuncts of a theorem as assumptions: labelled with the given names, *)
(* unlabelled for the name "", dropped for the name "_".                     *)

let D1B_LABELS (names:string list) : thm_tactic =
  fun th ->
    let cs = CONJUNCTS th in
    if length cs <> length names then failwith "D1B_LABELS: length" else
    EVERY(map2 (fun n c -> if n = "" then ASSUME_TAC c
                           else if n = "_" then ALL_TAC
                           else LABEL_TAC n c) names cs);;
(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Topological groups. The product maps a neighbourhood of (a,b) into a      *)
(* given neighbourhood of a b; a function that is locally constant at a      *)
(* point a is constant on the products y x z for x near a and y, z near the  *)
(* identity; on a compact set one neighbourhood of the identity serves all   *)
(* points; hence a locally constant function that is constant off a compact  *)
(* set is invariant on both sides under an open subgroup.                    *)
(* ------------------------------------------------------------------------- *)

let TOPOLOGICAL_GROUP_MUL_NEIGHBOURHOODS = prove
 (`!(G:A group) top u a b.
        topological_group G top /\ open_in top u /\
        a IN group_carrier G /\ b IN group_carrier G /\
        group_mul G a b IN u
        ==> ?v w. open_in top v /\ open_in top w /\ a IN v /\ b IN w /\
                  !x y. x IN v /\ y IN w ==> group_mul G x y IN u`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
  MP_TAC(ISPECL [`\z. group_mul G (FST z) (SND z):A`;
                 `prod_topology (top:A topology) top`; `top:A topology`;
                 `u:A->bool`] OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
  ASM_REWRITE_TAC[OPEN_IN_PROD_TOPOLOGY_ALT] THEN
  DISCH_THEN(MP_TAC o SPECL [`a:A`; `b:A`]) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; TOPSPACE_PROD_TOPOLOGY; IN_CROSS] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
  MESON_TAC[]);;

let TOPOLOGICAL_GROUP_LOCALLY_CONSTANT_TRANSLATES = prove
 (`!(G:A group) top (f:A->B) a.
        topological_group G top /\ a IN group_carrier G /\
        (?v. open_in top v /\ a IN v /\ !x. x IN v ==> f x = f a)
        ==> ?u n. open_in top u /\ open_in top n /\ a IN u /\
                  group_id G IN n /\
                  !x y z. x IN u /\ y IN n /\ z IN n
                          ==> f(group_mul G y (group_mul G x z)) = f x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `v:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "con")))))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [topological_group]) THEN
  SUBGOAL_THEN
   `!(s:A->bool) x. open_in top s /\ x IN s ==> x IN group_carrier G`
  (LABEL_TAC "car") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `v:A->bool`; `a:A`;
                 `group_id G:A`] TOPOLOGICAL_GROUP_MUL_NEIGHBOURHOODS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_RID]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v1:A->bool` (X_CHOOSE_THEN `w1:A->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "m1"))))))) THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `v1:A->bool`;
                 `group_id G:A`; `a:A`]
    TOPOLOGICAL_GROUP_MUL_NEIGHBOURHOODS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w2:A->bool` (X_CHOOSE_THEN `v2:A->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "m2"))))))) THEN
  MAP_EVERY EXISTS_TAC [`v2:A->bool`; `(w1:A->bool) INTER w2`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    MATCH_MP_TAC OPEN_IN_INTER THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[IN_INTER];
    ALL_TAC] THEN
  REWRITE_TAC[IN_INTER] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`; `z:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(x:A) IN group_carrier G /\ y IN group_carrier G /\
    z IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN USE_THEN "car" MATCH_MP_TAC THENL
     [EXISTS_TAC `v2:A->bool`; EXISTS_TAC `w2:A->bool`;
      EXISTS_TAC `w1:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN v1` ASSUME_TAC THENL
   [SUBGOAL_THEN `(x:A) = group_mul G (group_id G) x` SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_LID]; ALL_TAC] THEN
    USE_THEN "m2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN v` ASSUME_TAC THENL
   [SUBGOAL_THEN `(x:A) = group_mul G x (group_id G)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_RID]; ALL_TAC] THEN
    USE_THEN "m1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(group_mul G y (group_mul G x z):A) IN v` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_mul G y (group_mul G x z):A = group_mul G (group_mul G y x) z`
    SUBST1_TAC THENL
     [MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "m1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "m2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `(f:A->B) a` THEN CONJ_TAC THENL
   [USE_THEN "con" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    CONV_TAC SYM_CONV THEN USE_THEN "con" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;
let TOPOLOGICAL_GROUP_LOCALLY_CONSTANT_COMPACT_TRANSLATES = prove
 (`!(G:A group) top (f:A->B) c.
        topological_group G top /\ compact_in top c /\
        (!a. a IN c
             ==> ?v. open_in top v /\ a IN v /\ !x. x IN v ==> f x = f a)
        ==> ?n. open_in top n /\ group_id G IN n /\
                !x y z. x IN c /\ y IN n /\ z IN n
                        ==> f(group_mul G y (group_mul G x z)) = f x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "lc"))) THEN
  SUBGOAL_THEN `!a:A. a IN c ==> a IN group_carrier G` (LABEL_TAC "cg") THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
    FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [topological_group]) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. ?u n.
        a IN c
        ==> open_in top u /\ open_in top n /\ a IN u /\ group_id G IN n /\
            !x y z. x IN u /\ y IN n /\ z IN n
                    ==> (f:A->B)(group_mul G y (group_mul G x z)) = f x`
  MP_TAC THENL
   [X_GEN_TAC `a:A` THEN ASM_CASES_TAC `(a:A) IN c` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC TOPOLOGICAL_GROUP_LOCALLY_CONSTANT_TRANSLATES THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "cg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "lc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM]] THEN
  MAP_EVERY X_GEN_TAC [`u:A->A->bool`; `n:A->A->bool`] THEN
  DISCH_THEN(LABEL_TAC "un") THEN
  FIRST_ASSUM(MP_TAC o SPEC `IMAGE (u:A->A->bool) c` o CONJUNCT2 o
    GEN_REWRITE_RULE I [compact_in]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE; SUBSET; IN_UNIONS; EXISTS_IN_IMAGE] THEN
    CONJ_TAC THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    USE_THEN "un" (MP_TAC o SPEC `a:A`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THENL
     [SIMP_TAC[];
      STRIP_TAC THEN EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `uu:(A->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "cov")))) THEN
  MP_TAC(ISPECL [`u:A->A->bool`; `c:A->bool`; `uu:(A->bool)->bool`]
    FINITE_SUBSET_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "tc" o REWRITE_RULE[SUBSET])
                    SUBST_ALL_TAC))) THEN
  EXISTS_TAC
   `INTERS ((topspace top:A->bool) INSERT IMAGE (n:A->A->bool) t)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_IN_INTERS THEN
    ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; NOT_INSERT_EMPTY] THEN
    REWRITE_TAC[FORALL_IN_INSERT; FORALL_IN_IMAGE; OPEN_IN_TOPSPACE] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    USE_THEN "un" (MP_TAC o SPEC `a:A`) THEN
    ANTS_TAC THENL
     [USE_THEN "tc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; SIMP_TAC[]];
    REWRITE_TAC[INTERS_INSERT; IN_INTER; INTERS_IMAGE; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [topological_group]) THEN
      REWRITE_TAC[GROUP_ID];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      USE_THEN "un" (MP_TAC o SPEC `a:A`) THEN
      ANTS_TAC THENL
       [USE_THEN "tc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; SIMP_TAC[]]];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`; `z:A`] THEN
    REWRITE_TAC[INTERS_INSERT; IN_INTER; INTERS_IMAGE; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    USE_THEN "cov" (MP_TAC o SPEC `x:A` o
      REWRITE_RULE[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    USE_THEN "un" (MP_TAC o SPEC `a:A`) THEN
    ANTS_TAC THENL
     [USE_THEN "tc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
    ASM_SIMP_TAC[]]);;
let TOPOLOGICAL_GROUP_LOCALLY_CONSTANT_BI_INVARIANT = prove
 (`!(G:A group) top (f:A->B) b.
        topological_group G top /\
        (!a. a IN topspace top
             ==> ?v. open_in top v /\ a IN v /\ !x. x IN v ==> f x = f a) /\
        (?c. compact_in top c /\
             !a. a IN topspace top /\ ~(a IN c) ==> f a = b)
        ==> ?h. h subgroup_of G /\ open_in top h /\
                !x y z. x IN group_carrier G /\ y IN h /\ z IN h
                        ==> f(group_mul G y (group_mul G x z)) = f x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "lc")
   (X_CHOOSE_THEN `c:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "sup"))))) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [topological_group]) THEN
  DISCH_THEN(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  SUBGOAL_THEN `!a:A. a IN c ==> a IN group_carrier G` (LABEL_TAC "cg") THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
    ASM_REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `f:A->B`; `c:A->bool`]
    TOPOLOGICAL_GROUP_LOCALLY_CONSTANT_COMPACT_TRANSLATES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    USE_THEN "lc" MATCH_MP_TAC THEN USE_THEN "cg" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nn")))) THEN
  SUBGOAL_THEN `!y:A. y IN n ==> y IN group_carrier G` (LABEL_TAC "ng") THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  (* the two-sided invariance for x in the whole group *)
  SUBGOAL_THEN
   `!x y z:A.
        x IN group_carrier G /\ y IN n /\ group_inv G y IN n /\
        z IN n /\ group_inv G z IN n
        ==> (f:A->B)(group_mul G y (group_mul G x z)) = f x`
  (LABEL_TAC "key") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(y:A) IN group_carrier G /\ z IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN USE_THEN "ng" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `(x:A) IN c` THENL
     [USE_THEN "nn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `(group_mul G y (group_mul G x z):A) IN c` THENL
     [CONV_TAC SYM_CONV THEN
      SUBGOAL_THEN
       `(f:A->B) x =
        f(group_mul G (group_inv G y)
           (group_mul G (group_mul G y (group_mul G x z)) (group_inv G z)))`
      SUBST1_TAC THENL
       [AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC(GROUP_RULE
         `!G x y z:A.
            x IN group_carrier G /\ y IN group_carrier G /\
            z IN group_carrier G
            ==> group_mul G (group_inv G y)
                 (group_mul G (group_mul G y (group_mul G x z))
                              (group_inv G z)) = x`) THEN
        ASM_REWRITE_TAC[];
        USE_THEN "nn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      TRANS_TAC EQ_TRANS `b:B` THEN CONJ_TAC THENL
       [USE_THEN "sup" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL];
        CONV_TAC SYM_CONV THEN USE_THEN "sup" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  ABBREV_TAC
   `hh = {h:A | h IN group_carrier G /\
                !x. x IN group_carrier G
                    ==> (f:A->B)(group_mul G h x) = f x /\
                        f(group_mul G x h) = f x}` THEN
  SUBGOAL_THEN `(hh:A->bool) subgroup_of G` ASSUME_TAC THENL
   [EXPAND_TAC "hh" THEN
    REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [SIMP_TAC[];
      REWRITE_TAC[GROUP_ID];
      SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID];
      X_GEN_TAC `h:A` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hi")) THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN CONJ_TAC THEN
      CONV_TAC SYM_CONV THENL
       [SUBGOAL_THEN
         `(f:A->B) x = f(group_mul G h (group_mul G (group_inv G h) x))`
        SUBST1_TAC THENL
         [AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
          MATCH_MP_TAC(GROUP_RULE
           `!G h x:A.
              h IN group_carrier G /\ x IN group_carrier G
              ==> group_mul G h (group_mul G (group_inv G h) x) = x`) THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        USE_THEN "hi" (MP_TAC o SPEC `group_mul G (group_inv G h) x:A`) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; SIMP_TAC[]];
        SUBGOAL_THEN
         `(f:A->B) x = f(group_mul G (group_mul G x (group_inv G h)) h)`
        SUBST1_TAC THENL
         [AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
          MATCH_MP_TAC(GROUP_RULE
           `!G h x:A.
              h IN group_carrier G /\ x IN group_carrier G
              ==> group_mul G (group_mul G x (group_inv G h)) h = x`) THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        USE_THEN "hi" (MP_TAC o SPEC `group_mul G x (group_inv G h):A`) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; SIMP_TAC[]]];
      MAP_EVERY X_GEN_TAC [`h1:A`; `h2:A`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "p1"))
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "p2"))) THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN CONJ_TAC THENL
       [SUBGOAL_THEN
         `group_mul G (group_mul G h1 h2) x:A =
          group_mul G h1 (group_mul G h2 x)`
        SUBST1_TAC THENL
         [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_ASSOC THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        TRANS_TAC EQ_TRANS `(f:A->B)(group_mul G h2 x)` THEN CONJ_TAC THENL
         [USE_THEN "p1" (MP_TAC o SPEC `group_mul G h2 x:A`) THEN
          ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; SIMP_TAC[]];
          USE_THEN "p2" (MP_TAC o SPEC `x:A`) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
        SUBGOAL_THEN
         `group_mul G x (group_mul G h1 h2):A =
          group_mul G (group_mul G x h1) h2`
        SUBST1_TAC THENL
         [MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        TRANS_TAC EQ_TRANS `(f:A->B)(group_mul G x h1)` THEN CONJ_TAC THENL
         [USE_THEN "p2" (MP_TAC o SPEC `group_mul G x h1:A`) THEN
          ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; SIMP_TAC[]];
          USE_THEN "p1" (MP_TAC o SPEC `x:A`) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]]]];
    ALL_TAC] THEN
  EXISTS_TAC `hh:A->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_IN_SUBGROUP_NEIGHBOURHOOD THEN
    EXISTS_TAC `G:A group` THEN
    EXISTS_TAC `(n:A->bool) INTER IMAGE (group_inv G) n` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_INTER THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`G:A group`; `top:A topology`; `group_id G:A`;
                     `n:A->bool`] OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
      ASM_SIMP_TAC[GROUP_ID];
      REWRITE_TAC[IN_INTER; IN_IMAGE] THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `group_id G:A` THEN ASM_REWRITE_TAC[GROUP_INV_ID];
      EXPAND_TAC "hh" THEN
      REWRITE_TAC[SUBSET; IN_INTER; IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `h:A` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `j:A`
       (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))) THEN
      SUBGOAL_THEN `(j:A) IN group_carrier G` ASSUME_TAC THENL
       [USE_THEN "ng" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN CONJ_TAC THENL
       [SUBGOAL_THEN
         `group_mul G (group_inv G j) x:A =
          group_mul G (group_inv G j) (group_mul G x (group_id G))`
        SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_MUL_RID]; ALL_TAC] THEN
        USE_THEN "key" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[GROUP_INV_INV; GROUP_INV_ID];
        SUBGOAL_THEN
         `group_mul G x (group_inv G j):A =
          group_mul G (group_id G) (group_mul G x (group_inv G j))`
        SUBST1_TAC THENL
         [ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
        USE_THEN "key" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[GROUP_INV_INV; GROUP_INV_ID]]];
    EXPAND_TAC "hh" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`; `z:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "py"))
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pz")))) THEN
    TRANS_TAC EQ_TRANS `(f:A->B)(group_mul G x z)` THEN CONJ_TAC THENL
     [USE_THEN "py" (MP_TAC o SPEC `group_mul G x z:A`) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; SIMP_TAC[]];
      USE_THEN "pz" (MP_TAC o SPEC `x:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]]]);;
(* ------------------------------------------------------------------------- *)
(* Sets: membership in the image of a subset under a map that is             *)
(* injective on a larger set.                                                *)
(* ------------------------------------------------------------------------- *)

let IN_IMAGE_INJECTIVE_ON = prove
 (`!(f:A->B) s t x.
        (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\
        t SUBSET s /\ x IN s
        ==> (f x IN IMAGE f t <=> x IN t)`,
  SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Iteration: the image under an iterate; a family of sets t x that grows    *)
(* along a map f is constant on a set that f maps to itself and on which     *)
(* any two points are joined by an iterate of f.                             *)
(* ------------------------------------------------------------------------- *)

let IMAGE_ITER = prove
 (`!(f:A->A) n s. IMAGE (ITER n f) s = ITER n (IMAGE f) s`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ITER_POINTLESS; IMAGE_I; IMAGE_o; ITER; o_THM; I_THM]);;

let ITER_ORBIT_MONOTONE_EQ = prove
 (`!(f:A->A) (s:A->bool) (t:A->B->bool).
        (!x. x IN s ==> f x IN s) /\
        (!x y. x IN s /\ y IN s ==> ?n. y = ITER n f x) /\
        (!x. x IN s ==> t x SUBSET t (f x))
        ==> !x y. x IN s /\ y IN s ==> t x = t y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "inv")
   (CONJUNCTS_THEN2 (LABEL_TAC "orb") (LABEL_TAC "sub"))) THEN
  SUBGOAL_THEN
   `!n (x:A). x IN s
              ==> ITER n f x IN s /\ (t x:B->bool) SUBSET t (ITER n f x)`
  (LABEL_TAC "chain") THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[ITER; SUBSET_REFL];
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[ITER] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      CONJ_TAC THENL
       [USE_THEN "inv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      TRANS_TAC SUBSET_TRANS `(t:A->B->bool) (ITER n f x)` THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "sub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [USE_THEN "orb" (MP_TAC o SPECL [`x:A`; `y:A`]);
    USE_THEN "orb" (MP_TAC o SPECL [`y:A`; `x:A`])] THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` SUBST1_TAC) THENL
   [USE_THEN "chain" (MP_TAC o SPECL [`n:num`; `x:A`]);
    USE_THEN "chain" (MP_TAC o SPECL [`n:num`; `y:A`])] THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]));;

(* ------------------------------------------------------------------------- *)
(* Complex products: the product of indicators with one factor split off.    *)
(* ------------------------------------------------------------------------- *)

let CPRODUCT_INDICATOR_SPLIT = prove
 (`!(s:A->bool) P a.
        FINITE s /\ a IN s
        ==> cproduct s (\x. if P x then Cx(&1) else Cx(&0)) =
            (if P a then Cx(&1) else Cx(&0)) *
            (if !x. x IN s /\ ~(x = a) ==> P x then Cx(&1) else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`P:A->bool`; `s:A->bool`] CPRODUCT_INDICATOR) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_RESTRICT THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_CASES_TAC `(P:A->bool) a` THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO] THENL
   [AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN ASM_MESON_TAC[];
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Topology: a locally constant function that is constant off a compact set  *)
(* stays so when composed with a homeomorphism.                              *)
(* ------------------------------------------------------------------------- *)

let LOCALLY_CONSTANT_COMPACT_SUPPORT_HOMEOMORPHIC_MAP = prove
 (`!(top:A topology) (top':B topology) (q:A->B) (f:B->C) (f':A->C) b.
        homeomorphic_map (top,top') q /\
        (!x. x IN topspace top ==> f' x = f(q x)) /\
        (!y. y IN topspace top'
             ==> ?v. open_in top' v /\ y IN v /\ !z. z IN v ==> f z = f y) /\
        (?c. compact_in top' c /\
             !y. y IN topspace top' /\ ~(y IN c) ==> f y = b)
        ==> (!x. x IN topspace top
                 ==> ?v. open_in top v /\ x IN v /\
                         !z. z IN v ==> f' z = f' x) /\
            (?c. compact_in top c /\
                 !x. x IN topspace top /\ ~(x IN c) ==> f' x = b)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ff")
   (CONJUNCTS_THEN2 (LABEL_TAC "lc")
     (X_CHOOSE_THEN `c:B->bool` (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "sup")))))) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `r:B->A` MP_TAC o
    GEN_REWRITE_RULE I [HOMEOMORPHIC_MAP_MAPS]) THEN
  REWRITE_TAC[homeomorphic_maps] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cq") (CONJUNCTS_THEN2
   (LABEL_TAC "cr") (CONJUNCTS_THEN2 (LABEL_TAC "rq") (LABEL_TAC "qr")))) THEN
  SUBGOAL_THEN `!x:A. x IN topspace top ==> (q:A->B) x IN topspace top'`
  (LABEL_TAC "qt") THENL
   [USE_THEN "cq" (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[continuous_map]);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    USE_THEN "lc" (MP_TAC o SPEC `(q:A->B) x`) THEN
    ANTS_TAC THENL
     [USE_THEN "qt" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:B->bool` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "vc")))) THEN
    EXISTS_TAC `{z:A | z IN topspace top /\ (q:A->B) z IN v}` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `top':B topology` THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      X_GEN_TAC `z:A` THEN STRIP_TAC THEN
      TRANS_TAC EQ_TRANS `(f:B->C)((q:A->B) z)` THEN CONJ_TAC THENL
       [USE_THEN "ff" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS `(f:B->C)((q:A->B) x)` THEN CONJ_TAC THENL
       [USE_THEN "vc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        CONV_TAC SYM_CONV THEN USE_THEN "ff" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]]];
    EXISTS_TAC `IMAGE (r:B->A) c` THEN CONJ_TAC THENL
     [MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top':B topology` THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      TRANS_TAC EQ_TRANS `(f:B->C)((q:A->B) x)` THEN CONJ_TAC THENL
       [USE_THEN "ff" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "sup" MATCH_MP_TAC THEN CONJ_TAC THENL
       [USE_THEN "qt" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_TAC THEN
      UNDISCH_TAC `~((x:A) IN IMAGE (r:B->A) c)` THEN
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `(q:A->B) x` THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN USE_THEN "rq" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Local test functions: a local test function is invariant on both sides    *)
(* under an open subgroup of the integral group.                             *)
(* ------------------------------------------------------------------------- *)

let IS_LOCAL_TEST_FN_BI_INVARIANT = prove
 (`!(k:A ring) p fv.
   number_field k /\ prime_ideal (ring_of_integers k) p /\
   ~(p = {ring_0 k}) /\
   is_local_test_fn k p fv
   ==> ?V. V subgroup_of
           general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers k) p)) /\
           V SUBSET local_integral_set k p /\
           open_in
             (general_linear_topology
                (fraction_ring(adic_completion_ring (ring_of_integers k) p))
                (adic_completion_field_topology (ring_of_integers k) p)) V /\
           (!x y z.
                x IN group_carrier
                       (general_linear_group
                         (fraction_ring
                           (adic_completion_ring (ring_of_integers k) p))) /\
                y IN V /\ z IN V
                ==> fv(group_mul
                        (general_linear_group
                          (fraction_ring
                            (adic_completion_ring (ring_of_integers k) p))) y
                        (group_mul
                          (general_linear_group
                            (fraction_ring
                              (adic_completion_ring (ring_of_integers k) p)))
                          x z)) =
                    fv x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (ASSUME_TAC o
      REWRITE_RULE[is_local_test_fn; LET_DEF; LET_END_DEF])))) THEN
  SUBGOAL_THEN `~(p = {ring_0(ring_of_integers(k:A ring))})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] STF_TOPOLOGICAL_GROUP_LOCAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] COMPACT_OPEN_LOCAL_INTEGRAL_SET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers(k:A ring)) p))
     :(((num->A->bool)#(num->A->bool)->bool)^2^2)group`;
    `general_linear_topology
      (fraction_ring(adic_completion_ring (ring_of_integers(k:A ring)) p))
      (adic_completion_field_topology (ring_of_integers k) p)
     :(((num->A->bool)#(num->A->bool)->bool)^2^2)topology`;
    `fv:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
    `Cx(&0)`]
   TOPOLOGICAL_GROUP_LOCALLY_CONSTANT_BI_INVARIANT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `hh:((num->A->bool)#(num->A->bool)->bool)^2^2->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `(hh:((num->A->bool)#(num->A->bool)->bool)^2^2->bool) INTER
    local_integral_set k p` THEN
  REWRITE_TAC[INTER_SUBSET; IN_INTER] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_INTER THEN
    ASM_REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP];
    MATCH_MP_TAC OPEN_IN_INTER THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;
(* ========================================================================= *)
(* Part 1: D12_D1_SPLIT_UNIT. At a prime p of k with more than one prime     *)
(* above it the fibre is one cycle of primes under sg, the completions at    *)
(* the primes P above p are identified with the completion at p by           *)
(* isomorphisms ee P, and for a level Ul that is stable under sg the images  *)
(* A P = IMAGE (ring_matrix_map (ee P)) (IMAGE (local_at l P) Ul) of the     *)
(* local groups are ONE open compact subgroup Uv of the integral group at p: *)
(* A P lies in A (IMAGE sg P) (D1B_SPLIT_STEP: the completion map of sg      *)
(* carries the local group at P into that at IMAGE sg P and commutes with    *)
(* the ee), and the fibre is one orbit (D1B_SPLIT_GROUP). The fibre tensor   *)
(* of the indicators of the local groups is then, on GL2 of the fibre ring,  *)
(* the semi-local function of LS_SPLIT_TENSOR for the indicator of Uv.       *)
(* ========================================================================= *)

(* A set whose size is a prime number is not empty and not a singleton.      *)

let D1B_HAS_SIZE_PRIME = prove
 (`!(s:A->bool) n.
        s HAS_SIZE n /\ prime n ==> (?x. x IN s) /\ ~(?a. s = {a})`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `s:A->bool = {}` THENL
   [ASM_REWRITE_TAC[HAS_SIZE; CARD_CLAUSES; FINITE_EMPTY] THEN
    MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  STRIP_TAC THEN CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` SUBST_ALL_TAC) THEN
  UNDISCH_TAC `{a:A} HAS_SIZE n` THEN
  REWRITE_TAC[HAS_SIZE; CARD_SING; FINITE_SING] THEN
  ASM_MESON_TAC[PRIME_1]);;

(* The image of the local group at P lies in that at IMAGE sg P.             *)

let D1B_SPLIT_STEP = prove
 (`!(k:A ring) (l:B ring) h sg sl Ul p
    (ee:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
        ->(num->A->bool)#(num->A->bool)->bool) P.
     cbd_cyclic_extension (k,l) h sg /\
     cbd_level l sl Ul /\
     (!x. x IN Ul ==> sigma_adelic_act l sg x IN Ul) /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     ~(?w. prime_fibre (k,l) h p = {w}) /\
     prime_fibre (k,l) h p SUBSET sl /\
     (!Q. Q IN prime_fibre (k,l) h p
          ==> ring_isomorphism
                (fraction_ring(adic_completion_ring (ring_of_integers l) Q),
                 fraction_ring(adic_completion_ring (ring_of_integers k) p))
                (ee Q) /\
              (!a. a IN ring_carrier
                         (fraction_ring
                           (adic_completion_ring (ring_of_integers k) p))
                   ==> ee Q (adic_completion_field_hom
                              (ring_of_integers k,ring_of_integers l) h p Q
                              a) = a)) /\
     P IN prime_fibre (k,l) h p
     ==> IMAGE (ring_matrix_map (ee P)) (IMAGE (local_at l P) Ul) SUBSET
         IMAGE (ring_matrix_map (ee (IMAGE sg P)))
               (IMAGE (local_at l (IMAGE sg P)) Ul)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(D1B_LABELS
   ["cyc"; ""; "stab"; ""; ""; ""; "sub"; "eehyp"; ""]) THEN
  USE_THEN "cyc" (STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
  D1B_ISPEC ["k"; "l"; "h"; "p"; "P"] PRIME_FIBRE_NONZERO MP_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; STRIP_TAC] THEN
  D1B_SPEC ["k"; "l"; "h"; "sg"; "P"] LS_TRANSPORT_LOCAL_GROUP MP_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "tr" o last o CONJUNCTS) THEN
  D1B_SPEC ["k"; "l"; "h"; "sg"; "p"; "ee"] LS_SPLIT_ISO_GROUP MP_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `P:B->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "eesg" o last o CONJUNCTS) THEN
  D1B_ISPEC ["l"; "sl"; "Ul"; "P"] STF_LEVEL_LOCAL_IMAGE_SUBGROUP MP_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "lp" o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  D1B_ISPEC ["l"; "sl"; "Ul"] STF_LEVEL_FACTS MP_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "ua" o REWRITE_RULE[SUBSET] o CONJUNCT1 o
    CONJUNCT2) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC
   `ring_matrix_map
      (adic_completion_field_hom
         (ring_of_integers(l:B ring),ring_of_integers l) sg P (IMAGE sg P))
      (local_at l P x)` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN USE_THEN "eesg" MATCH_MP_TAC THEN
    USE_THEN "lp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `sigma_adelic_act (l:B ring) sg x` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "tr" MATCH_MP_TAC THEN
      USE_THEN "ua" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "stab" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* All the images are one group.                                             *)

let D1B_SPLIT_GROUP = prove
 (`!(k:A ring) (l:B ring) h sg sl Ul p
    (ee:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
        ->(num->A->bool)#(num->A->bool)->bool).
     cbd_cyclic_extension (k,l) h sg /\
     cbd_level l sl Ul /\
     (!x. x IN Ul ==> sigma_adelic_act l sg x IN Ul) /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     ~(?w. prime_fibre (k,l) h p = {w}) /\
     prime_fibre (k,l) h p SUBSET sl /\
     (!Q. Q IN prime_fibre (k,l) h p
          ==> ring_isomorphism
                (fraction_ring(adic_completion_ring (ring_of_integers l) Q),
                 fraction_ring(adic_completion_ring (ring_of_integers k) p))
                (ee Q) /\
              (!a. a IN ring_carrier
                         (fraction_ring
                           (adic_completion_ring (ring_of_integers k) p))
                   ==> ee Q (adic_completion_field_hom
                              (ring_of_integers k,ring_of_integers l) h p Q
                              a) = a))
     ==> !P Q. P IN prime_fibre (k,l) h p /\ Q IN prime_fibre (k,l) h p
               ==> IMAGE (ring_matrix_map (ee P))
                         (IMAGE (local_at l P) Ul) =
                   IMAGE (ring_matrix_map (ee Q))
                         (IMAGE (local_at l Q) Ul)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(D1B_LABELS ["cyc"; ""; ""; ""; ""; ""; ""; ""]) THEN
  USE_THEN "cyc" (STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
  W(fun (asl,w) ->
      let pv,bod = dest_forall w in
      let tp = lhs(snd(dest_imp(snd(strip_forall bod)))) in
      MP_TAC(ISPECL
       [`IMAGE (sg:B->B)`; `prime_fibre (k:A ring,l:B ring) h p`;
        mk_abs(pv,tp)] ITER_ORBIT_MONOTONE_EQ)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC GALOIS_PRIME_FIBRE_IMAGE THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`P:B->bool`; `Q:B->bool`] THEN STRIP_TAC THEN
      D1B_SPEC ["k"; "l"; "h"; "sg"; "p"; "P"] PRIME_FIBRE_GALOIS_CYCLE
        MP_TAC THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `Q:B->bool` o CONJUNCT2) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `n:num` (ASSUME_TAC o CONJUNCT2) o
        CONJUNCT1) THEN
      EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[IMAGE_ITER];
      X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      D1B_SPEC ["k"; "l"; "h"; "sg"; "sl"; "Ul"; "p"; "ee"; "P"]
        D1B_SPLIT_STEP MP_TAC THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]];
    DISCH_THEN(ACCEPT_TAC o BETA_RULE)]);;

(* The image at one prime P: an open compact subgroup of the integral group  *)
(* at p; membership in it reads membership in the local group at P.          *)

let D1B_SPLIT_IMAGE_FACTS = prove
 (`!(k:A ring) (l:B ring) h sg sl Ul p
    (ee:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
        ->(num->A->bool)#(num->A->bool)->bool) P.
     cbd_cyclic_extension (k,l) h sg /\
     cbd_level l sl Ul /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     ~(?w. prime_fibre (k,l) h p = {w}) /\
     prime_fibre (k,l) h p SUBSET sl /\
     (!Q. Q IN prime_fibre (k,l) h p
          ==> ring_isomorphism
                (fraction_ring(adic_completion_ring (ring_of_integers l) Q),
                 fraction_ring(adic_completion_ring (ring_of_integers k) p))
                (ee Q) /\
              (!a. a IN ring_carrier
                         (fraction_ring
                           (adic_completion_ring (ring_of_integers k) p))
                   ==> ee Q (adic_completion_field_hom
                              (ring_of_integers k,ring_of_integers l) h p Q
                              a) = a)) /\
     P IN prime_fibre (k,l) h p
     ==> IMAGE (ring_matrix_map (ee P)) (IMAGE (local_at l P) Ul)
         subgroup_of
         general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers k) p)) /\
         IMAGE (ring_matrix_map (ee P)) (IMAGE (local_at l P) Ul) SUBSET
         local_integral_set k p /\
         open_in
           (general_linear_topology
              (fraction_ring(adic_completion_ring (ring_of_integers k) p))
              (adic_completion_field_topology (ring_of_integers k) p))
           (IMAGE (ring_matrix_map (ee P)) (IMAGE (local_at l P) Ul)) /\
         compact_in
           (general_linear_topology
              (fraction_ring(adic_completion_ring (ring_of_integers k) p))
              (adic_completion_field_topology (ring_of_integers k) p))
           (IMAGE (ring_matrix_map (ee P)) (IMAGE (local_at l P) Ul)) /\
         (!x. x IN group_carrier
                    (general_linear_group
                      (fraction_ring
                        (adic_completion_ring (ring_of_integers l) P)))
              ==> (ring_matrix_map (ee P) x IN
                   IMAGE (ring_matrix_map (ee P))
                         (IMAGE (local_at l P) Ul) <=>
                   x IN IMAGE (local_at l P) Ul))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(D1B_LABELS ["cyc"; ""; ""; ""; ""; "sub"; "eehyp"; ""]) THEN
  USE_THEN "cyc" (STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
  D1B_ISPEC ["k"; "l"; "h"; "p"; "P"] PRIME_FIBRE_NONZERO MP_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; STRIP_TAC] THEN
  SUBGOAL_THEN `(P:B->bool) IN sl` ASSUME_TAC THENL
   [USE_THEN "sub" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  D1B_SPEC ["k"; "l"; "h"; "sg"; "p"; "ee"] LS_SPLIT_ISO_GROUP MP_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `P:B->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(D1B_LABELS ["gi"; "hm"; "int"; "_"; "_"]) THEN
  D1B_ISPEC ["l"; "sl"; "Ul"; "P"] STF_LEVEL_LOCAL_IMAGE_SUBGROUP MP_TAC THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; DISCH_THEN(LABEL_TAC "gsub")] THEN
  D1B_ISPEC ["l"; "sl"; "Ul"; "P"] STF_LEVEL_LOCAL_IMAGE_COMPACT_OPEN
    MP_TAC THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gcpt") (LABEL_TAC "gopen"))] THEN
  SUBGOAL_THEN
   `IMAGE (local_at (l:B ring) P) Ul SUBSET local_integral_set l P`
  (LABEL_TAC "gint") THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC STF_LEVEL_LOCAL_AT_INTEGRAL THEN
    D1B_EXISTS ["sl"; "Ul"] THEN ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "gi" (fun gi -> USE_THEN "gsub" (fun gs ->
      ACCEPT_TAC(MATCH_MP SUBGROUP_OF_HOMOMORPHIC_IMAGE
        (CONJ (MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM gi) gs))));
    USE_THEN "int" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC IMAGE_SUBSET THEN
    USE_THEN "gint" ACCEPT_TAC;
    USE_THEN "hm" (MP_TAC o MATCH_MP HOMEOMORPHIC_IMP_OPEN_MAP) THEN
    REWRITE_TAC[open_map] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "gopen" ACCEPT_TAC;
    USE_THEN "hm" (fun hm -> USE_THEN "gcpt" (fun gc ->
      ACCEPT_TAC(MATCH_MP IMAGE_COMPACT_IN
        (CONJ gc (MATCH_MP HOMEOMORPHIC_IMP_CONTINUOUS_MAP hm)))));
    GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC IN_IMAGE_INJECTIVE_ON THEN
    USE_THEN "gsub" (fun gs ->
      EXISTS_TAC(rand(concl(MATCH_MP SUBGROUP_OF_IMP_SUBSET gs)))) THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "gi" (ACCEPT_TAC o CONJUNCT2 o CONJUNCT2 o
        REWRITE_RULE[GROUP_ISOMORPHISM]);
      USE_THEN "gsub" (ACCEPT_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET);
      FIRST_ASSUM ACCEPT_TAC]]);;
(* The statement D12_D1_SPLIT_UNIT.                                          *)

let D12_D1_SPLIT_UNIT = prove
 (`!(k:A ring) (l:B ring) h sg sl Ul p.
   cbd_cyclic_extension (k,l) h sg /\
   cbd_level l sl Ul /\
   (!g. g IN Ul ==> sigma_adelic_act l sg g IN Ul) /\
   prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
   ~(?w. prime_fibre (k,l) h p = {w}) /\
   prime_fibre (k,l) h p SUBSET sl
   ==> ?Uv. Uv subgroup_of
            general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) p)) /\
            Uv SUBSET local_integral_set k p /\
            open_in
              (general_linear_topology
                 (fraction_ring(adic_completion_ring (ring_of_integers k) p))
                 (adic_completion_field_topology (ring_of_integers k) p))
              Uv /\
            is_local_test_fn k p (\x. if x IN Uv then Cx(&1) else Cx(&0)) /\
            (!Q. Q IN prime_fibre (k,l) h p
                 ==> is_local_test_fn l Q
                       (\x. if x IN IMAGE (local_at l Q) Ul
                            then Cx(&1) else Cx(&0))) /\
            are_matching_local (k,l) h p sg
              (cbd_fibre_tensor (k,l) h p
                 (\Q x. if x IN IMAGE (local_at l Q) Ul
                        then Cx(&1) else Cx(&0)))
              (\x. Cx(measure_value (local_haar k p) Uv pow
                      (extension_degree (k,l) h - 1)) *
                   (if x IN Uv then Cx(&1) else Cx(&0)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(D1B_LABELS ["cyc"; ""; "stab"; ""; ""; ""; "sub"]) THEN
  USE_THEN "cyc" (STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
  SUBGOAL_THEN `~(p = {ring_0(ring_of_integers(k:A ring))})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  D1B_SPEC ["k"; "l"; "h"; "sg"; "p"] PRIME_FIBRE_SPLIT_COMPLETELY MP_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN
     `ee:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
         ->(num->A->bool)#(num->A->bool)->bool`
     (LABEL_TAC "eehyp")))) THEN
  MP_TAC(ISPECL [`prime_fibre (k:A ring,l:B ring) h p`;
                 `extension_degree (k:A ring,l:B ring) h`]
    D1B_HAS_SIZE_PRIME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `w0:B->bool` o CONJUNCT1) THEN
  SUBGOAL_THEN `FINITE(prime_fibre (k:A ring,l:B ring) h p)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_PRIME_FIBRE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  D1B_SPEC ["k"; "l"; "h"; "sg"; "sl"; "Ul"; "p"; "ee"] D1B_SPLIT_GROUP
    MP_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "same")] THEN
  D1B_SPEC ["k"; "l"; "h"; "sg"; "sl"; "Ul"; "p"; "ee"; "w0"]
    D1B_SPLIT_IMAGE_FACTS MP_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `Uv = IMAGE (ring_matrix_map
                 ((ee:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
                      ->(num->A->bool)#(num->A->bool)->bool) w0))
               (IMAGE (local_at (l:B ring) w0) Ul)` THEN
  DISCH_THEN(D1B_LABELS ["usub"; "uint"; "uopen"; "ucpt"; "_"]) THEN
  SUBGOAL_THEN
   `is_local_test_fn (k:A ring) p
      (\x. if x IN Uv then Cx(&1) else Cx(&0))`
  (LABEL_TAC "utest") THENL
   [MATCH_MP_TAC STF_LOCAL_INDICATOR_TEST_FN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `Uv:((num->A->bool)#(num->A->bool)->bool)^2^2->bool` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC STF_LOCAL_INDICATOR_TEST_FN THEN
    D1B_ISPEC ["k"; "l"; "h"; "p"; "Q"] PRIME_FIBRE_NONZERO MP_TAC THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    MATCH_MP_TAC STF_LEVEL_LOCAL_IMAGE_COMPACT_OPEN THEN
    EXISTS_TAC `sl:(B->bool)->bool` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "sub" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the matching: LS_SPLIT_TENSOR for the indicator of Uv *)
  D1B_SPEC ["k"; "l"; "h"; "sg"; "p"; "ee"; "w0"; "Uv"] LS_SPLIT_TENSOR
   (MP_TAC o SPEC
     `\x:((num->A->bool)#(num->A->bool)->bool)^2^2.
          if x IN Uv then Cx(&1) else Cx(&0)`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2
      GENERAL_LINEAR_GROUP)))] THEN
    AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL
     [`general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers(k:A ring)) p))
       :(((num->A->bool)#(num->A->bool)->bool)^2^2)group`;
      `Uv:((num->A->bool)#(num->A->bool)->bool)^2^2->bool`;
      `x:((num->A->bool)#(num->A->bool)->bool)^2^2`;
      `y:((num->A->bool)#(num->A->bool)->bool)^2^2`]
     IN_SUBGROUP_MUL_CANCEL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      USE_THEN "usub" (MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
        MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "mt" o REWRITE_RULE[are_matching_local]) THEN
  REWRITE_TAC[are_matching_local] THEN
  USE_THEN "mt" (fun th ->
    W(fun (asl,w) ->
        let targs = snd(strip_comb(concl th))
        and gargs = snd(strip_comb w) in
        MP_TAC(ISPECL
         (fst(chop_list 9 targs) @
          [el 9 targs; el 9 gargs; el 10 targs; el 10 gargs])
         ARE_MATCHING_ON_EQ_ON_GROUP))) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [D1B_ISPEC ["k"; "l"; "h"; "p"] SEMILOCAL_HAAR MP_TAC THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      D1B_ISPEC ["k"; "p"] LOCAL_HAAR MP_TAC THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      MATCH_MP_TAC SIGMA_TENSOR_RING_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
      (* the two semi-local functions agree on GL2 of the fibre ring *)
      GEN_TAC THEN
      DISCH_THEN(fun th -> ASSUME_TAC th THEN
        LABEL_TAC "comp" (CONJUNCT2(REWRITE_RULE
         [COMPLETION_FIBRE_PRIME_FIBRE; GENERAL_LINEAR_GROUP_PRODUCT_RING]
         th))) THEN
      REWRITE_TAC[cbd_fibre_tensor] THEN ASM_REWRITE_TAC[] THEN
      W(fun (asl,w) ->
          let bw0 = rand(rator(rator(lhand(rand w)))) in
          let w0v = d1b_fv (asl,w) "w0" in
          let fib = rand(rator(lhand w)) in
          MP_TAC(BETA_RULE(ISPECL [fib; mk_abs(w0v,bw0); w0v]
            CPRODUCT_INDICATOR_SPLIT))) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `Q:B->bool` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
      AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      CONV_TAC SYM_CONV THEN
      D1B_SPEC ["k"; "l"; "h"; "sg"; "sl"; "Ul"; "p"; "ee"; "Q"]
        D1B_SPLIT_IMAGE_FACTS MP_TAC THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> W(fun (asl,w) ->
        MP_TAC(SPEC (rand(rator(rand w))) (last(CONJUNCTS th))))) THEN
      ANTS_TAC THENL
       [USE_THEN "comp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "same" (MP_TAC o SPECL [`Q:B->bool`; `w0:B->bool`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      DISCH_THEN ACCEPT_TAC;
      REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC THEN USE_THEN "mt" ACCEPT_TAC]);;
(* ========================================================================= *)
(* Part 2: D12_D1 from D12_D1_TENSOR (the partners and the level over k).    *)
(* ========================================================================= *)

(* The regular function of exponent 0 is the indicator of the Iwahori group  *)
(* (a subgroup: the double coset of the identity).                           *)

let D1B_REGULAR_IWAHORI_ZERO = prove
 (`!(k:A ring) p.
     cbd_regular_iwahori k p 0 =
     (\x. if x IN cbd_iwahori k p then Cx(&1) else Cx(&0))`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `p:A->bool`] CMPR_IWAHORI_SUBGROUP) THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[cbd_regular_iwahori; hecke_indicator; ring_pow;
              COMPLEX_RING_CLAUSES] THEN
  SUBGOAL_THEN
   `ring_mat2
     (ring_1(fraction_ring
       (adic_completion_ring (ring_of_integers(k:A ring)) p)))
     (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) p)))
     (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) p)))
     (ring_1(fraction_ring(adic_completion_ring (ring_of_integers k) p))) =
    group_id(general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers k) p)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  ASM_SIMP_TAC[RIGHT_COSET_ID; GROUP_SETMUL_SUBGROUP]);;

(* The fibre tensor reads its components at the primes of the fibre only.    *)

let D1B_FIBRE_TENSOR_EQ = prove
 (`!(k:A ring) (l:B ring) h p x y.
     (!Q. Q IN prime_fibre (k,l) h p ==> x Q = y Q)
     ==> cbd_fibre_tensor (k,l) h p x = cbd_fibre_tensor (k,l) h p y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_fibre_tensor; FUN_EQ_THM] THEN
  GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN ASM_SIMP_TAC[]);;

(* At a prime with ONE prime w above it the fibre tensor of a local test     *)
(* function at w is a semi-local test function: GL2 of the fibre ring is     *)
(* GL2 of the completion at w, homeomorphically                              *)
(* (COMPLETION_FIBRE_GL_PRODUCT).                                            *)

let D1B_FIBRE_TENSOR_SINGLE = prove
 (`!(k:A ring) (l:B ring) h p w psl.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     prime_fibre (k,l) h p = {w} /\
     is_local_test_fn l w (psl w)
     ==> is_semilocal_test_fn (k,l) h p (cbd_fibre_tensor (k,l) h p psl)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_local_test_fn; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(D1B_LABELS [""; ""; ""; ""; ""; ""; ""; ""]) THEN
  D1B_SPEC ["k"; "l"; "h"; "p"] COMPLETION_FIBRE_GL_PRODUCT MP_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) ->
      let tops = rand(rand(rand(rator(lhand w)))) in
      let wv = d1b_fv (asl,w) "w" in
      let h2 = BETA_RULE(ISPECL [tops; wv]
                 HOMEOMORPHIC_MAP_PRODUCT_PROJECTION_SING) in
      DISCH_THEN(fun h1 ->
        ASSUME_TAC(MATCH_MP HOMEOMORPHIC_MAP_COMPOSE (CONJ h1 h2)))) THEN
  W(fun (asl,w) ->
      let hc = snd(hd asl) in
      let pr = rand(rator(concl hc)) in
      let pw = mk_comb(d1b_fv (asl,w) "psl",d1b_fv (asl,w) "w") in
      MP_TAC(ISPECL [rand(rator pr); rand pr; rand(concl hc); pw; rand w;
                     `Cx(&0)`]
        LOCALLY_CONSTANT_COMPACT_SUPPORT_HOMEOMORPHIC_MAP)) THEN
  REWRITE_TAC[is_semilocal_test_fn; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; cbd_fibre_tensor; o_THM] THEN
  GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[CPRODUCT_SING; RESTRICTION; IN_SING]);;

(* The designated partner at infinity of an accepted factor, in the two      *)
(* kinds of extensions (LS_K3, CR_ARCH_PARTNER).                             *)

let D1B_ARCH_PARTNER = prove
 (`!(k:A ring) (l:B ring) h sg pa.
     cbd_cyclic_extension (k,l) h sg /\ cbd_arch_kind (k,l) h /\
     pa IN cbd_arch_accepted l
     ==> ?fa. cbd_arch_partner (k,l) h sg (cbd_ktypes k) pa fa /\
              fa IN cbd_arch_algebra k (cbd_ktypes k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC(el 2 (CONJUNCTS th)) THEN MP_TAC th) THEN
  REWRITE_TAC[cbd_arch_kind; cbd_arch_accepted; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
   (fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
              ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))))) THEN
  DISCH_THEN(DISJ_CASES_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))
  THENL
   [EXISTS_TAC `cbd_split_arch_partner (k:A ring,l:B ring) h sg pa` THEN
    D1B_SPEC ["k"; "l"; "h"; "sg"; "pa"] LS_K3 MP_TAC THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    EXISTS_TAC `cbd_real_arch_partner (k:A ring,l:B ring) h sg pa` THEN
    D1B_SPEC ["k"; "l"; "h"; "sg"; "pa"] CR_ARCH_PARTNER MP_TAC THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]]);;

(* At the primes above u the fibre has more than one prime and the regular   *)
(* function of exponent 0 is the indicator of the local group of the level.  *)

let D1B_IWAHORI_COMPONENT = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk0 Ul Q.
     cbd_cyclic_extension (k,l) h sg /\
     cbd_comparison_levels (k,l) h sg u s Uk0 Ul /\
     Q IN prime_fibre (k,l) h u
     ==> ~(?w. prime_fibre (k,l) h u = {w}) /\
         cbd_regular_iwahori l Q 0 =
         (\x. if x IN IMAGE (local_at l Q) Ul then Cx(&1) else Cx(&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_comparison_levels] THEN
  DISCH_THEN(D1B_LABELS
   ["cyc"; "lk"; "ll"; "_"; "us"; "size"; "_"; "iwl"; "_"; ""]) THEN
  USE_THEN "cyc" (STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
  MP_TAC(ISPECL [`prime_fibre (k:A ring,l:B ring) h u`;
                 `extension_degree (k:A ring,l:B ring) h`]
    D1B_HAS_SIZE_PRIME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  D1B_ISPEC ["k"; "s"; "Uk0"; "u"] STF_LEVEL_PRIMES MP_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  D1B_ISPEC ["k"; "l"; "h"; "u"; "Q"] PRIME_FIBRE_NONZERO MP_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "iwl" (MP_TAC o SPEC `Q:B->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[cbd_iwahori_at] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  MATCH_ACCEPT_TAC D1B_REGULAR_IWAHORI_ZERO);;
(* The partner at one prime p of s of the components of a pure tensor over l *)
(* whose components above the primes with more than one prime above are the  *)
(* indicators of the local groups: a local test function fx over k that      *)
(* matches the fibre tensor, and an open subgroup vx of the local group of   *)
(* the level Uk0 under which fx is invariant on both sides. Three cases:     *)
(* p = u (LS_REGULAR_PAIR with exponent 0: the Iwahori unit times the power  *)
(* of the volume, as cbd_class_matching demands); a prime with one prime     *)
(* above (the statement of master for the non-split primes, then             *)
(* IS_LOCAL_TEST_FN_BI_INVARIANT); the other primes (D12_D1_SPLIT_UNIT).     *)

let D1B_LOCAL_PARTNER = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk0 Ul psl.
     cbd_cyclic_extension (k,l) h sg /\
     (extension_degree (k,l) h = 2 \/ extension_degree (k,l) h = 3) /\
     cbd_comparison_levels (k,l) h sg u s Uk0 Ul /\
     (!Q. Q IN cbd_primes_above (k,l) h s ==> is_local_test_fn l Q (psl Q)) /\
     (!p Q. p IN s /\ ~(?w. prime_fibre (k,l) h p = {w}) /\
            Q IN prime_fibre (k,l) h p
            ==> psl Q = (\x. if x IN IMAGE (local_at l Q) Ul
                             then Cx(&1) else Cx(&0)))
     ==> !p. ?fx vx.
           p IN s
           ==> is_local_test_fn k p fx /\
               are_matching_local (k,l) h p sg
                 (cbd_fibre_tensor (k,l) h p psl) fx /\
               vx subgroup_of
               general_linear_group
                 (fraction_ring
                   (adic_completion_ring (ring_of_integers k) p)) /\
               vx SUBSET IMAGE (local_at k p) Uk0 /\
               open_in
                 (general_linear_topology
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers k) p))
                    (adic_completion_field_topology (ring_of_integers k) p))
                 vx /\
               (!x y z.
                    x IN group_carrier
                           (general_linear_group
                             (fraction_ring
                               (adic_completion_ring
                                 (ring_of_integers k) p))) /\
                    y IN vx /\ z IN vx
                    ==> fx(group_mul
                            (general_linear_group
                              (fraction_ring
                                (adic_completion_ring
                                  (ring_of_integers k) p))) y
                            (group_mul
                              (general_linear_group
                                (fraction_ring
                                  (adic_completion_ring
                                    (ring_of_integers k) p))) x z)) =
                        fx x) /\
               (p = u
                ==> fx = (\x. Cx(measure_value (local_haar k u)
                                   (cbd_iwahori k u) pow
                                 (extension_degree (k,l) h - 1)) *
                              cbd_regular_iwahori k u 0 x) /\
                    vx = cbd_iwahori k u)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(D1B_LABELS ["cyc"; ""; "lev"; "ptest"; "pind"]) THEN
  X_GEN_TAC `p:A->bool` THEN
  ASM_CASES_TAC `(p:A->bool) IN s` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "cyc" (STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
  USE_THEN "lev" (D1B_LABELS
    ["lk"; "ll"; "stab"; "us"; "size"; "iwk"; "iwl"; "_"] o
    GEN_REWRITE_RULE I [cbd_comparison_levels]) THEN
  D1B_ISPEC ["k"; "s"; "Uk0"; "p"] STF_LEVEL_PRIMES MP_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC th THEN
    ASSUME_TAC(REWRITE_RULE[RING_OF_INTEGERS] (CONJUNCT2 th))) THEN
  D1B_ISPEC ["k"; "s"; "Uk0"; "p"] STF_LEVEL_LOCAL_IMAGE_SUBGROUP MP_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "gsub")] THEN
  D1B_ISPEC ["k"; "s"; "Uk0"; "p"] STF_LEVEL_LOCAL_IMAGE_COMPACT_OPEN
    MP_TAC THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "gopen" o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`prime_fibre (k:A ring,l:B ring) h u`;
                 `extension_degree (k:A ring,l:B ring) h`]
    D1B_HAS_SIZE_PRIME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `w0:B->bool`)
                             (LABEL_TAC "unsing")) THEN
  ASM_CASES_TAC `p:A->bool = u` THENL
   [(* the prime u *)
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    USE_THEN "iwk" (LABEL_TAC "eiw" o CONJUNCT1 o
      GEN_REWRITE_RULE I [cbd_iwahori_at]) THEN
    USE_THEN "eiw" (fun e ->
      USE_THEN "gsub" (LABEL_TAC "isub" o SUBS [e])) THEN
    USE_THEN "eiw" (fun e ->
      USE_THEN "gopen" (LABEL_TAC "iopen" o SUBS [e])) THEN
    D1B_SPEC ["k"; "l"; "h"; "sg"; "u"; "w0"] LS_REGULAR_PAIR
     (MP_TAC o SPEC `0`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(D1B_LABELS ["rtest"; "_"; "rmatch"]) THEN
    EXISTS_TAC
     `\x:((num->A->bool)#(num->A->bool)->bool)^2^2.
          Cx(measure_value (local_haar (k:A ring) u) (cbd_iwahori k u) pow
             (extension_degree (k,l:B ring) (h:A->B) - 1)) *
          cbd_regular_iwahori k u 0 x` THEN
    EXISTS_TAC `cbd_iwahori (k:A ring) u` THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[SUBSET_REFL] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IS_LOCAL_TEST_FN_CMUL THEN REWRITE_TAC[ETA_AX] THEN
      USE_THEN "rtest" ACCEPT_TAC;
      SUBGOAL_THEN
       `cbd_fibre_tensor (k:A ring,l:B ring) h u psl =
        cbd_fibre_tensor (k,l) h u
          (\Q. if Q = w0 then cbd_regular_iwahori l w0 0
               else cbd_regular_iwahori l Q 0)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC D1B_FIBRE_TENSOR_EQ THEN X_GEN_TAC `Q:B->bool` THEN
        DISCH_TAC THEN REWRITE_TAC[] THEN
        TRANS_TAC EQ_TRANS `cbd_regular_iwahori (l:B ring) Q 0` THEN
        CONJ_TAC THENL
         [D1B_SPEC ["k"; "l"; "h"; "sg"; "u"; "s"; "Uk0"; "Ul"; "Q"]
            D1B_IWAHORI_COMPONENT MP_TAC THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
          DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
          USE_THEN "pind" MATCH_MP_TAC THEN EXISTS_TAC `u:A->bool` THEN
          ASM_REWRITE_TAC[];
          COND_CASES_TAC THEN ASM_REWRITE_TAC[]];
        USE_THEN "rmatch" ACCEPT_TAC];
      REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[ISPECL [`k:A ring`; `u:A->bool`]
        D1B_REGULAR_IWAHORI_ZERO] THEN
      AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC IN_SUBGROUP_DOUBLE_TRANSLATE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `?w:B->bool. prime_fibre (k:A ring,l:B ring) h p = {w}` THENL
   [(* one prime above p *)
    FIRST_X_ASSUM(X_CHOOSE_TAC `w:B->bool`) THEN
    SUBGOAL_THEN `is_local_test_fn (l:B ring) w (psl w)` ASSUME_TAC THENL
     [USE_THEN "ptest" MATCH_MP_TAC THEN REWRITE_TAC[D2_IN_PRIMES_ABOVE] THEN
      EXISTS_TAC `p:A->bool` THEN ASM_REWRITE_TAC[IN_SING];
      ALL_TAC] THEN
    D1B_SPEC ["k"; "l"; "h"; "p"; "w"; "psl"] D1B_FIBRE_TENSOR_SINGLE
      MP_TAC THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    D1B_SPEC ["k"; "l"; "h"; "p"; "w"; "sg"]
      ARE_MATCHING_LOCAL_EXISTS_NONSPLIT_GENERATOR
     (MP_TAC o SPEC `cbd_fibre_tensor (k:A ring,l:B ring) h p psl`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
     `fv:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "fvt") (LABEL_TAC "fvm"))) THEN
    D1B_ISPEC ["k"; "p"; "fv"] IS_LOCAL_TEST_FN_BI_INVARIANT MP_TAC THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
     `vg:((num->A->bool)#(num->A->bool)->bool)^2^2->bool`
     (D1B_LABELS ["vsub"; "_"; "vopen"; "vinv"])) THEN
    EXISTS_TAC `fv:((num->A->bool)#(num->A->bool)->bool)^2^2->complex` THEN
    EXISTS_TAC
     `(vg:((num->A->bool)#(num->A->bool)->bool)^2^2->bool) INTER
      IMAGE (local_at (k:A ring) p) Uk0` THEN
    ASM_REWRITE_TAC[INTER_SUBSET; IN_INTER] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_INTER THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC OPEN_IN_INTER THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN USE_THEN "vinv" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* more than one prime above p, p not u *)
  SUBGOAL_THEN
   `cbd_fibre_tensor (k:A ring,l:B ring) h p psl =
    cbd_fibre_tensor (k,l) h p
      (\Q x. if x IN IMAGE (local_at l Q) Ul then Cx(&1) else Cx(&0))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC D1B_FIBRE_TENSOR_EQ THEN X_GEN_TAC `Q:B->bool` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN USE_THEN "pind" MATCH_MP_TAC THEN
    EXISTS_TAC `p:A->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  D1B_SPEC ["k"; "l"; "h"; "sg"] D12_D1_SPLIT_UNIT (fun th ->
    D1B_SPEC ["Ul"; "p"]
     (SPEC `cbd_primes_above (k:A ring,l:B ring) h s` th) MP_TAC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; D2_IN_PRIMES_ABOVE] THEN
    GEN_TAC THEN DISCH_TAC THEN EXISTS_TAC `p:A->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `uv:((num->A->bool)#(num->A->bool)->bool)^2^2->bool`
   (D1B_LABELS ["usub"; "_"; "uopen"; "utest"; "_"; "umatch"])) THEN
  EXISTS_TAC
   `\x:((num->A->bool)#(num->A->bool)->bool)^2^2.
        Cx(measure_value (local_haar (k:A ring) p) uv pow
           (extension_degree (k,l:B ring) (h:A->B) - 1)) *
        (if x IN uv then Cx(&1) else Cx(&0))` THEN
  EXISTS_TAC
   `(uv:((num->A->bool)#(num->A->bool)->bool)^2^2->bool) INTER
    IMAGE (local_at (k:A ring) p) Uk0` THEN
  ASM_REWRITE_TAC[INTER_SUBSET; IN_INTER] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC IS_LOCAL_TEST_FN_CMUL THEN REWRITE_TAC[ETA_AX] THEN
    USE_THEN "utest" ACCEPT_TAC;
    MATCH_MP_TAC SUBGROUP_OF_INTER THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC OPEN_IN_INTER THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
    AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC IN_SUBGROUP_DOUBLE_TRANSLATE THEN ASM_REWRITE_TAC[]]);;
(* D12_D1, from D12_D1_TENSOR: the pure tensor ph of that statement, the     *)
(* designated partner at infinity of its archimedean factor, the partners of *)
(* D1B_LOCAL_PARTNER at the primes of s, the level over k of                 *)
(* GPS_LEVEL_RESTRICT with the groups of D1B_LOCAL_PARTNER (the Iwahori      *)
(* group at u), and the pure tensor over k of STF_PURE_EXISTS with these     *)
(* components: cbd_class_matching with one term.                             *)

let D12_D1 = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk0 Ul alphal betal s0l xil md tbl.
     cbd_cyclic_extension (k,l) h sg /\
     is_slab_fundamental_domain l alphal betal s0l /\
     hecke_character l xil /\ has_modulus l xil md /\
     (!z. ring_unit (adele_ring l) z
          ==> xil(adele_transport (l,l) sg z) = xil z) /\
     real_infinite_places l = {} /\
     cbd_comparison_levels (k,l) h sg u s Uk0 Ul /\
     ~(cbd_class_space l s0l xil Ul (cbd_primes_above (k,l) h s)
         (cbd_ktypes l) tbl SUBSET {(\g. Cx(&0))}) /\
     cbd_class_simple l (cbd_ktypes l) Ul (cbd_primes_above (k,l) h s)
       (cbd_class_space l s0l xil Ul (cbd_primes_above (k,l) h s)
          (cbd_ktypes l) tbl) /\
     cbd_sigma_stable l (group_inv (galois_group (k,l) h) sg)
       (cbd_class_space l s0l xil Ul (cbd_primes_above (k,l) h s)
          (cbd_ktypes l) tbl) /\
     cbd_table_spherical l (cbd_ktypes l) tbl /\ cbd_arch_kind (k,l) h /\
     (extension_degree (k,l) h = 2 \/ extension_degree (k,l) h = 3)
     ==> ?Uk ph f.
           cbd_comparison_levels (k,l) h sg u s Uk Ul /\
           cbd_class_matching (k,l) h sg Uk Ul u s ph f /\
           ~(twisted_conv_trace_on l (group_inv (galois_group (k,l) h) sg)
               (cbd_class_space l s0l xil Ul (cbd_primes_above (k,l) h s)
                  (cbd_ktypes l) tbl) ph = Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    D1B_LABELS ["cyc"; "_"; "_"; "_"; "_"; "_"; "lev"; "_"; "_"; "_"; "_";
                "kind"; "deg"] th THEN
    MP_TAC(MATCH_MP D12_D1_TENSOR th)) THEN
  DISCH_THEN(D1B_CHOOSE ["ph"; "pa"; "pf"; "psl"]
   (D1B_LABELS ["ppure"; "pfact"; "pacc"; "pind"; "ptr"])) THEN
  USE_THEN "cyc" (STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
  USE_THEN "lev" (D1B_LABELS
    ["lk"; "ll"; "stab"; "us"; "size"; "iwk"; "iwl"; "ram"] o
    GEN_REWRITE_RULE I [cbd_comparison_levels]) THEN
  USE_THEN "lk" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [cbd_level] th) in
    ASSUME_TAC(el 3 cs) THEN LABEL_TAC "sprimes" (el 4 cs)) THEN
  USE_THEN "pfact" (LABEL_TAC "ptest" o el 2 o CONJUNCTS o
    GEN_REWRITE_RULE I [is_unit_factorization]) THEN
  (* the partner at infinity *)
  D1B_SPEC ["k"; "l"; "h"; "sg"; "pa"] D1B_ARCH_PARTNER MP_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `fa:((A->complex)->complex)^2^2->complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "apart") (LABEL_TAC "aalg"))) THEN
  (* the partners at the primes of s *)
  D1B_SPEC ["k"; "l"; "h"; "sg"; "u"; "s"; "Uk0"; "Ul"; "psl"]
    D1B_LOCAL_PARTNER MP_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(D1B_CHOOSE ["fsk"; "vsk"] (LABEL_TAC "loc") o
    REWRITE_RULE[SKOLEM_THM]) THEN
  (* the level over k *)
  D1B_ISPEC ["k"; "s"; "Uk0"; "s"; "vsk"] GPS_LEVEL_RESTRICT MP_TAC THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET_REFL] THEN X_GEN_TAC `p:A->bool` THEN
    DISCH_TAC THEN USE_THEN "loc" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let ukt = rand(concl(CONJUNCT1 th)) in
    MP_TAC th THEN ABBREV_TAC(mk_eq(mk_var("Uk",type_of ukt),ukt))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nlev") (LABEL_TAC "nloc")) THEN
  (* the pure tensor over k *)
  D1B_ISPEC ["k"; "s"; "Uk"; "s"; "fa"; "fsk"] STF_PURE_EXISTS MP_TAC THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET_REFL] THEN X_GEN_TAC `p:A->bool` THEN
    DISCH_TAC THEN USE_THEN "nloc" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    USE_THEN "loc" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[CONJUNCT1 th; el 5 (CONJUNCTS th)]);
    ALL_TAC] THEN
  DISCH_THEN(D1B_CHOOSE ["f"; "ffk"]
   (CONJUNCTS_THEN2 (LABEL_TAC "ffact") (LABEL_TAC "fpure"))) THEN
  D1B_EXISTS ["Uk"; "ph"; "f"] THEN REPEAT CONJ_TAC THENL
   [(* the levels *)
    REWRITE_TAC[cbd_comparison_levels] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[cbd_iwahori_at] THEN
    USE_THEN "loc" (MP_TAC o SPEC `u:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    USE_THEN "nloc" (MP_TAC o SPEC `u:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    (* the matching pair: one term *)
    REWRITE_TAC[cbd_class_matching] THEN
    W(fun gl -> MAP_EVERY EXISTS_TAC
       [`1`; mk_abs(`j:num`,d1b_fv gl "ph");
        mk_abs(`j:num`,d1b_fv gl "f")]) THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `{j:num | j < 1} = {0}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[VSUM_SING; ETA_AX] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    D1B_EXISTS ["pa"; "pf"; "psl"; "fa"; "ffk"; "fsk"] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
      USE_THEN "loc" (MP_TAC o SPEC `p:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
      D1B_SPEC ["k"; "l"; "h"; "sg"; "u"; "s"; "Uk0"; "Ul"; "Q"]
        D1B_IWAHORI_COMPONENT MP_TAC THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
      USE_THEN "pind" MATCH_MP_TAC THEN EXISTS_TAC `u:A->bool` THEN
      ASM_REWRITE_TAC[];
      USE_THEN "loc" (MP_TAC o SPEC `u:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN REWRITE_TAC[] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    USE_THEN "ptr" ACCEPT_TAC]);;

the_interface := cbd_descent_local_saved_interface;;
type_invention_error := cbd_descent_local_saved_tie;;
