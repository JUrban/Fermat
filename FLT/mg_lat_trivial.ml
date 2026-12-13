(* ========================================================================= *)
(* The rational Tate module of a trivial group.                              *)
(*                                                                           *)
(* A module whose group is trivial has no basis of two distinct elements     *)
(* (MODULE_BASIS_PAIR_TRIVIAL_GROUP); the rational Tate module of a trivial  *)
(* group is trivial (RATIONAL_TATE_MODULE_TRIVIAL_GROUP), so it has no such  *)
(* basis over any ring (RATIONAL_TATE_MODULE_NO_PAIR_BASIS_TRIVIAL, and for  *)
(* J_1(M) with its Hecke algebra RATIONAL_TATE_MODULE_JONE_NO_PAIR_BASIS_    *)
(* TRIVIAL); and the rational Hecke algebra of a trivial group is the zero   *)
(* ring (RATIONAL_HECKE_ALGEBRA_ONE_TRIVIAL), so it has no ring homomorphism *)
(* into a field. Hence a statement "the rational Tate module has a basis of  *)
(* two distinct elements over the Hecke algebra" needs the group to be       *)
(* nontrivial, and a point of the Hecke algebra in a field gives that.       *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 7 theorems of this file are kept.    *)

let mg_lat_trivial_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/jonetatecomm.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/ratfuncreduction.ml";;
needs "FLT/ratfuncordinfty.ml";;
needs "FLT/curvebcreduction.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "Multivariate/lpspaces.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
needs "100/green.ml";;
needs "FLT/curvepathintegral.ml";;
needs "FLT/curveperiods.ml";;
needs "FLT/fieldcomplexembed.ml";;
needs "FLT/tensorfield.ml";;
needs "FLT/curvecfext.ml";;
needs "FLT/curvecfdescent.ml";;
needs "FLT/curvebcprincipal.ml";;
needs "FLT/curveconstext.ml";;
needs "FLT/curveconstaut.ml";;
needs "FLT/curvefrobdivisor.ml";;
needs "FLT/curvebctorsion.ml";;
needs "FLT/curvebcembed.ml";;
needs "FLT/curvebcderiv.ml";;
needs "FLT/curvebctorsiongen.ml";;
needs "FLT/integralfinite.ml";;
needs "FLT/curveintmodel.ml";;
needs "FLT/curveprolong.ml";;
needs "FLT/curveprolongord.ml";;
needs "FLT/curvereduction.ml";;
needs "FLT/curvebcdivisible.ml";;
needs "FLT/curveabelthm.ml";;
needs "FLT/curvetaterank.ml";;
type_invention_error := true;;

let mg_lat_trivial_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

let RATIONAL_TATE_MODULE_TRIVIAL_GROUP = prove
 (`!(gr:A group) p.
        trivial_group gr ==> trivial_group(FST(rational_tate_module gr p))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRIVIAL_IMP_ABELIAN_GROUP) THEN
  REWRITE_TAC[TRIVIAL_GROUP_SUBSET; SUBSET; IN_SING] THEN
  ASM_SIMP_TAC[IN_RATIONAL_TATE_MODULE; RATIONAL_TATE_MODULE_MUL_ID] THEN
  X_GEN_TAC `y:num->A` THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[trivial_group]) THEN
  ASM_REWRITE_TAC[IN_SING; FUN_EQ_THM] THEN MESON_TAC[]);;

let MODULE_HOMOMORPHISM_TRIVIAL_GROUP = prove
 (`!r (G:B group) (e:A->B->B) h.
        module r (G,e) /\ trivial_group G /\ h(group_id G) = group_id G
        ==> module_homomorphism r ((G,e),(G,e)) h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[trivial_group] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL_ID) THEN
  ASM_REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                  FORALL_IN_IMAGE; IN_SING] THEN
  ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ID; GROUP_INV_ID]);;

let MODULE_HOMOMORPHISM_TRIVIAL_GROUP_GEN = prove
 (`!r (M:B group#(A->B->B)) h.
        module r M /\ trivial_group(FST M) /\
        h(group_id(FST M)) = group_id(FST M)
        ==> module_homomorphism r (M,M) h`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; MODULE_HOMOMORPHISM_TRIVIAL_GROUP]);;

let RATIONAL_HECKE_ALGEBRA_ONE_TRIVIAL = prove
 (`!(gr:A group) p (e:(((num+num)->num)->int)->A->A).
        prime p /\ trivial_group gr /\
        (!t. t IN ring_carrier hecke_alg_one
             ==> e t (group_id gr) = group_id gr)
        ==> ring_0(rational_hecke_algebra_one gr p e) =
            ring_1(rational_hecke_algebra_one gr p e)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRIVIAL_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `p:num` o
    MATCH_MP RATIONAL_TATE_MODULE_TRIVIAL_GROUP) THEN
  MP_TAC(ISPECL [`gr:A group`; `p:num`] MODULE_RATIONAL_TATE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier hecke_alg_one
        ==> rational_hecke_rep_one
             (e:(((num+num)->num)->int)->A->A) t
             (group_id(FST(rational_tate_module gr p))) =
            group_id(FST(rational_tate_module gr p))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[rational_hecke_rep_one; RATIONAL_TATE_MODULE_MUL_ID];
    ALL_TAC] THEN
  REWRITE_TAC[rational_hecke_algebra_one] THEN
  GEN_REWRITE_TAC (BINOP_CONV o ONCE_DEPTH_CONV) [GSYM PAIR] THEN
  REWRITE_TAC[cohcarrier_heckedata_op_subalgebra; SUBRING_GENERATED] THEN
  MP_TAC(ISPECL
   [`padic_number_field p`; `FST(rational_tate_module (gr:A group) p)`;
    `SND(rational_tate_module (gr:A group) p)`;
    `IMAGE (rational_hecke_rep_one (e:(((num+num)->num)->int)->A->A))
           (ring_carrier hecke_alg_one)`] MODULE_BICOMMUTANT_FAMILY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_TRIVIAL_GROUP_GEN THEN
      ASM_SIMP_TAC[];
      RULE_ASSUM_TAC(REWRITE_RULE[trivial_group]) THEN
      ASM_REWRITE_TAC[IN_SING] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]];
    DISCH_THEN(fun th -> REWRITE_TAC[REWRITE_RULE[] th]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[trivial_group]) THEN
    ASM_REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_SING] THEN MESON_TAC[]]);;

the_interface := mg_lat_trivial_saved_interface;;
type_invention_error := mg_lat_trivial_saved_tie;;
