(* ========================================================================= *)
(* The Tate modules of a trivial group, and what follows for bases and for   *)
(* the rational Hecke algebra.                                               *)
(*                                                                           *)
(* Over a group with one element the Tate module and the rational Tate       *)
(* module have one element, and so has every base change of them; a module   *)
(* whose group is trivial has no basis with two distinct elements, and no    *)
(* submodule of it has one. The rational Hecke algebra of a trivial group is *)
(* the trivial ring, so that it has no ring homomorphism into a field.       *)
(*                                                                           *)
(* Consequently the rank two statement of the rational Tate module           *)
(* (rational_rank_two_cyclotomic_of: a basis {b0,b1} with b0, b1 distinct    *)
(* over the rational Hecke algebra) fails for a trivial group; a family of   *)
(* such statements needs the antecedent ~(trivial_group (jzero k h M)), and  *)
(* the theorems of this file give that antecedent from a plane in a base     *)
(* change of the Tate module (BASE_CHANGE_MODULE_SUBMODULE_BASIS_NONTRIVIAL  *)
(* with TRIVIAL_GROUP_TATE_MODULE) and from a ring homomorphism of the       *)
(* rational Hecke algebra into a field                                       *)
(* (RATIONAL_HECKE_ALGEBRA_POINT_NONTRIVIAL).                                *)
(*                                                                           *)
(* 1. Bases in a module whose group is trivial,                              *)
(*    submodules of a base change.                                           *)
(* 2. The Tate module and the rational Tate module of a trivial group.       *)
(* 3. The rank two statement and the rational Hecke algebra.                 *)
(*                                                                           *)
(* No new definitions. Numeral priority: num, pinned after the needs; the    *)
(* interface is restored at the end.                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 10 theorems of this file are kept.   *)

needs "FLT/jzerohecke.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "FLT/curvebctorsiongen.ml";;
needs "FLT/curvebcdivisible.ml";;
needs "FLT/curvetatepair.ml";;
needs "FLT/ratfuncreduction.ml";;
needs "FLT/curvebcreduction.ml";;
needs "FLT/curvecfext.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
needs "FLT/curvepathintegral.ml";;
needs "FLT/curveperiods.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
needs "100/green.ml";;
needs "FLT/curvetaterank.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
needs "FLT/mg_jzero_tatehecke.ml";;

let mg_trivial_tate_saved_interface = !the_interface;;
let mg_trivial_tate_saved_tie = !type_invention_error;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* 1. A module with a basis that has two distinct elements (or at least two  *)
(* elements) is not carried by a trivial group.                              *)
(* ------------------------------------------------------------------------- *)

let MODULE_BASIS_HAS_SIZE_IMP_NONTRIVIAL_GROUP = prove
 (`!r (G:B group) (e:A->B->B) b n.
        module_basis r (G,e) b /\ b HAS_SIZE n /\ 2 <= n
        ==> ~(trivial_group G)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) MP_TAC) THEN
  REWRITE_TAC[trivial_group; HAS_SIZE] THEN STRIP_TAC THEN
  DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`b:B->bool`; `{group_id G:B}`] CARD_SUBSET) THEN
  ASM_REWRITE_TAC[FINITE_SING; CARD_SING] THEN
  UNDISCH_TAC `2 <= n` THEN ARITH_TAC);;

(* A submodule of a base change of a module M that has a basis of at least   *)
(* two elements: the group of M is not trivial.                              *)

let BASE_CHANGE_MODULE_SUBMODULE_BASIS_NONTRIVIAL = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)) w c n.
        module_basis s
         (subgroup_generated (FST(base_change_module (r,s) h M)) w,
          SND(base_change_module (r,s) h M)) c /\
        c HAS_SIZE n /\ 2 <= n /\
        ring_homomorphism (r,s) h /\ module r M
        ==> ~(trivial_group(FST M))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] MODULE_BASIS_HAS_SIZE_IMP_NONTRIVIAL_GROUP)) THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TRIVIAL_GROUP_SUBGROUP_GENERATED THEN
  MATCH_MP_TAC BASE_CHANGE_MODULE_TRIVIAL THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* 2. The Tate module and the rational Tate module of a trivial group.       *)
(* ------------------------------------------------------------------------- *)

let TRIVIAL_GROUP_TATE_MODULE = prove
 (`!(jg:A group) p. trivial_group jg ==> trivial_group(tate_module jg p)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRIVIAL_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier(tate_module (jg:A group) p) /\
          y IN group_carrier(tate_module jg p)
          ==> x = y`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_TATE_MODULE] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[trivial_group]) THEN
    ASM_REWRITE_TAC[IN_SING; FUN_EQ_THM] THEN MESON_TAC[];
    REWRITE_TAC[TRIVIAL_GROUP_SUBSET; SUBSET; IN_SING] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[GROUP_ID]]);;

let TRIVIAL_GROUP_RATIONAL_TATE_MODULE = prove
 (`!(jg:A group) p.
        trivial_group jg ==> trivial_group(FST(rational_tate_module jg p))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRIVIAL_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier(FST(rational_tate_module (jg:A group) p)) /\
          y IN group_carrier(FST(rational_tate_module jg p))
          ==> x = y`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_RATIONAL_TATE_MODULE] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[trivial_group]) THEN
    ASM_REWRITE_TAC[IN_SING; FUN_EQ_THM] THEN MESON_TAC[];
    REWRITE_TAC[TRIVIAL_GROUP_SUBSET; SUBSET; IN_SING] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[GROUP_ID]]);;

(* The same from the other side: a plane (a submodule with a basis of at     *)
(* least two elements) in a base change of the Tate module of a group shows  *)
(* that the group is not trivial.                                            *)

let TATE_MODULE_BASE_CHANGE_PLANE_NONTRIVIAL = prove
 (`!(jg:A group) p (s:C ring) h w c n.
        module_basis s
         (subgroup_generated
           (FST(base_change_module (padic_integer_ring p,s) h
                 (tate_module jg p,tate_module_smul jg p))) w,
          SND(base_change_module (padic_integer_ring p,s) h
               (tate_module jg p,tate_module_smul jg p))) c /\
        c HAS_SIZE n /\ 2 <= n /\
        ring_homomorphism (padic_integer_ring p,s) h /\
        module (padic_integer_ring p) (tate_module jg p,tate_module_smul jg p)
        ==> ~(trivial_group jg)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP
    BASE_CHANGE_MODULE_SUBMODULE_BASIS_NONTRIVIAL) THEN
  REWRITE_TAC[FST; CONTRAPOS_THM; TRIVIAL_GROUP_TATE_MODULE]);;

(* ------------------------------------------------------------------------- *)
(* 3. The rank two statement and the rational Hecke algebra.                 *)
(* ------------------------------------------------------------------------- *)

(* The rational Hecke algebra of a trivial group is the trivial ring: its    *)
(* zero and its one are the same map of the one-point rational Tate module.  *)

let RATIONAL_HECKE_ALGEBRA_TRIVIAL_GROUP = prove
 (`!(G:A group) p (e:((num->num)->int)->A->A).
        prime p /\ module hecke_alg (G,e) /\ trivial_group G
        ==> trivial_ring(rational_hecke_algebra G p e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(MP_TAC o SPEC `p:num` o
    MATCH_MP TRIVIAL_GROUP_RATIONAL_TATE_MODULE) THEN
  REWRITE_TAC[trivial_group] THEN DISCH_THEN(LABEL_TAC "tv") THEN
  REWRITE_TAC[rational_hecke_algebra] THEN
  GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV o RATOR_CONV o RAND_CONV)
   [GSYM PAIR] THEN
  PURE_REWRITE_TAC[cohcarrier_heckedata_op_subalgebra] THEN
  PURE_REWRITE_TAC[TRIVIAL_RING_SUBRING_GENERATED] THEN
  PURE_REWRITE_TAC[TRIVIAL_RING_10] THEN
  MP_TAC(ISPECL
   [`padic_number_field p`; `FST(rational_tate_module (G:A group) p)`;
    `SND(rational_tate_module (G:A group) p)`;
    `IMAGE (rational_hecke_rep (e:((num->num)->int)->A->A))
           (ring_carrier hecke_alg)`]
   MODULE_BICOMMUTANT_FAMILY) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_RATIONAL_TATE_MODULE] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `t:(num->num)->int` THEN DISCH_TAC THEN
      REWRITE_TAC[rational_hecke_rep] THEN
      MATCH_MP_TAC RATIONAL_TATE_MODULE_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC
       [MATCH_MP MODULE_SMUL th; MATCH_MP MODULE_SMUL_MUL th]);
      X_GEN_TAC `t:(num->num)->int` THEN DISCH_TAC THEN
      X_GEN_TAC `t':(num->num)->int` THEN DISCH_TAC THEN
      X_GEN_TAC `y:num->A` THEN DISCH_TAC THEN
      REWRITE_TAC[rational_hecke_rep; FUN_EQ_THM] THEN
      X_GEN_TAC `n:num` THEN
      SUBGOAL_THEN `(y:num->A) n IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[IN_RATIONAL_TATE_MODULE]; ALL_TAC] THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL th)]) THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "tv" SUBST1_TAC THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    REWRITE_TAC[RESTRICTION; IN_SING] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]]);;

(* So a ring homomorphism of the rational Hecke algebra into a field shows   *)
(* that the group is not trivial.                                            *)

let RATIONAL_HECKE_ALGEBRA_POINT_NONTRIVIAL = prove
 (`!(G:A group) p (e:((num->num)->int)->A->A) (fK:C ring) lam.
        prime p /\ module hecke_alg (G,e) /\ field fK /\
        ring_homomorphism (rational_hecke_algebra G p e,fK) lam
        ==> ~(trivial_group G)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `p:num`; `e:((num->num)->int)->A->A`]
    RATIONAL_HECKE_ALGEBRA_TRIVIAL_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
   [MATCH_MP RING_HOMOMORPHISM_FROM_TRIVIAL_RING th])) THEN
  ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING]);;

the_interface := mg_trivial_tate_saved_interface;;
type_invention_error := mg_trivial_tate_saved_tie;;
