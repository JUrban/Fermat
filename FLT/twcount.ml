(* ========================================================================= *)
(* The Taylor-Wiles count over Q, from the Greenberg-Wiles formula           *)
(* (greenbergwiles.ml, under the hypothesis poitou_tate_gw_q) and the tame   *)
(* bound (tamecohomology.ml, under the hypothesis tame_local_structure). The *)
(* data: rb: G -> GL_2(k), G = G_{Q,S u Q}, with k finite of odd             *)
(* characteristic, End_G(k^2) = k, and rb(c) of determinant -1 for the       *)
(* generator c of the real place; Taylor-Wiles primes q in Q, with q = 1 in  *)
(* k, rb unramified at q and rb(frob_q) not scalar. Take M = ad^0 with the   *)
(* strict condition 0 at the places of S and the relaxed one H^1 at Q, and   *)
(* dually H^1 at S and 0 at Q for a discrete module Ms (intended: ad^0*(1)). *)
(*                                                                           *)
(* TAYLOR_WILES_COUNT_Q: dim Sel(ad^0) + 1 + sum_{v in S, v <> vinf}         *)
(* h^0_v(ad^0) <= #Q + dim Sel*(Ms). In the formula h^0(G,ad^0) = 0          *)
(* (MODULE_DIMENSION_TRACE_ZERO_INVARIANTS_SCALAR), -h^0(G,Ms) <= 0, the     *)
(* real place gives 0 - 1 (MODULE_DIMENSION_TRACE_ZERO_INVARIANTS_ODD), each *)
(* other v in S gives -h^0_v, and each q in Q gives h^1_q - h^0_q <= 1       *)
(* (TAME_H1_BOUND_TRACE_ZERO_2).                                             *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 6 theorems of this file are kept.    *)

needs "FLT/greenbergwiles.ml";;
needs "FLT/tamecohomology.ml";;
needs "FLT/detlocal.ml";;

(* ------------------------------------------------------------------------- *)
(* Continuous cohomology depends only on the action on the carrier. Cochains *)
(* take values in M (the Library's GROUP_COCHAINS_VALUE), so the coboundary  *)
(* maps agree (GROUP_COBOUNDARY_ACTION_EQ), and so do the cocycles, the      *)
(* coboundaries and H^n (GROUP_CONTINUOUS_COHOMOLOGY_ACTION_EQ). On a local  *)
(* group the action g |-> ad(rb)(iv g) of H1 agrees with the action ad(rb o  *)
(* iv) of the local theorems (the Library's HOM_MODULE_ACTION_PULLBACK), so  *)
(* their cohomology is the same                                              *)
(* (GROUP_CONTINUOUS_COHOMOLOGY_HOM_MODULE_PULLBACK). These are proposals    *)
(* for contcohomology.ml.                                                    *)
(* ------------------------------------------------------------------------- *)

let GROUP_COBOUNDARY_ACTION_EQ = prove
 (`!G (M:B group#(A->B->B)) (act:K->B->B) act' n f.
        (!g x. g IN group_carrier G /\ x IN group_carrier(FST M)
               ==> act g x = act' g x) /\
        f IN group_carrier(FST(group_cochains G M n))
        ==> group_coboundary G M act n f = group_coboundary G M act' n f`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[group_coboundary; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `(t:num->K) IN group_tuples G (SUC n)` THEN
    REWRITE_TAC[IN_GROUP_TUPLES] THEN DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC;
    MATCH_MP_TAC GROUP_COCHAINS_VALUE THEN
    MAP_EVERY EXISTS_TAC [`G:K group`; `n:num`] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(t:num->K) IN group_tuples G (SUC n)` THEN
    REWRITE_TAC[IN_GROUP_TUPLES; o_THM] THEN
    MESON_TAC[ARITH_RULE `!i n. i < n ==> SUC i < SUC n`]]);;

let GROUP_CONTINUOUS_COHOMOLOGY_ACTION_EQ = prove
 (`!G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) act' n.
        (!g x. g IN group_carrier G /\ x IN group_carrier(FST M)
               ==> act g x = act' g x)
        ==> group_continuous_cocycles G top M act n =
            group_continuous_cocycles G top M act' n /\
            group_continuous_coboundaries G top M act n =
            group_continuous_coboundaries G top M act' n /\
            group_continuous_cohomology G top M act n =
            group_continuous_cohomology G top M act' n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ b /\ (a /\ b ==> c) ==> a /\ b /\ c`) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[group_continuous_cocycles; group_cocycles; group_kernel] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `f:(num->K)->B` THEN
    ASM_CASES_TAC
     `(f:(num->K)->B) IN
      group_carrier(FST(group_cochains G (M:B group#(A->B->B)) n))` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
                   `act':K->B->B`; `n:num`; `f:(num->K)->B`]
      GROUP_COBOUNDARY_ACTION_EQ) THEN
    ASM_SIMP_TAC[];
    STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THEN
    REWRITE_TAC[group_continuous_coboundaries] THEN
    MATCH_MP_TAC IMAGE_EQ THEN X_GEN_TAC `f:(num->K)->B` THEN
    REWRITE_TAC[group_continuous_cochains; IN_ELIM_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC GROUP_COBOUNDARY_ACTION_EQ THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[group_continuous_cohomology]]);;

let GROUP_CONTINUOUS_COHOMOLOGY_HOM_MODULE_PULLBACK = prove
 (`!(G:H group) (Gv:E group) (topv:E topology) (iv:E->H)
    (N:(B->B) group#(K->(B->B)->(B->B))) (M:B group#(K->B->B))
    (act:H->B->B) n.
        group_homomorphism(Gv,G) iv
        ==> group_continuous_cohomology Gv topv N
              (\g. hom_module_action G M act act (iv g)) n =
            group_continuous_cohomology Gv topv N
              (hom_module_action Gv M (\g. act(iv g)) (\g. act(iv g))) n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`Gv:E group`; `topv:E topology`; `N:(B->B) group#(K->(B->B)->(B->B))`;
    `\g. hom_module_action (G:H group) (M:B group#(K->B->B)) act act
           ((iv:E->H) g)`;
    `hom_module_action (Gv:E group) (M:B group#(K->B->B))
       (\g. (act:H->B->B)((iv:E->H) g)) (\g. act(iv g))`; `n:num`]
    GROUP_CONTINUOUS_COHOMOLOGY_ACTION_EQ) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REPEAT STRIP_TAC THEN BETA_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC HOM_MODULE_ACTION_PULLBACK THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Strict and relaxed local conditions: {0} and the carrier are submodules   *)
(* (SUBMODULE_TRIVIAL_CARRIER_GEN), and the trivial submodule has dimension  *)
(* 0 (MODULE_DIMENSION_SUBGROUP_GENERATED_TRIVIAL).                          *)
(* ------------------------------------------------------------------------- *)

let SUBMODULE_TRIVIAL_CARRIER_GEN = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> submodule r M {group_id(FST M)} /\
            submodule r M (group_carrier(FST M))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  SIMP_TAC[SUBMODULE_TRIVIAL; SUBMODULE_CARRIER]);;

let MODULE_DIMENSION_SUBGROUP_GENERATED_TRIVIAL = prove
 (`!r (M:B group#(A->B->B)).
        field r /\ module r M
        ==> module_dimension r
              (subgroup_generated (FST M) {group_id(FST M)},SND M) = 0`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `(subgroup_generated (G:B group) {group_id G},(e:A->B->B))`]
    MODULE_DIMENSION_TRIVIAL) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[FST] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_SIMP_TAC[SUBMODULE_TRIVIAL];
    MATCH_MP_TAC TRIVIAL_GROUP_SUBGROUP_GENERATED_TRIVIAL THEN
    REWRITE_TAC[SUBSET_REFL]]);;
