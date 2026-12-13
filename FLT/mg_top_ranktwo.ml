(* ========================================================================= *)
(* The rational Tate module of J_1(M) has rank two with nebentypus, where    *)
(* J_1(M) is not the trivial group.                                          *)
(*                                                                           *)
(* Two theorems are used: a basis of two elements of the rational Tate       *)
(* module of J_1(M) over its rational Hecke algebra where J_1(M) is not      *)
(* trivial (RATIONAL_TATE_MODULE_JONE_RANK_TWO_NONTRIVIAL of                 *)
(* FLT/mg_lat_rank.ml), and, for the Jacobian J_H(M) of a subgroup H of      *)
(* the units modulo M, the relation <l> (a d - b c) = l for the matrix of a  *)
(* Frobenius element at l in a basis of two elements                         *)
(* (DIAMOND_MUL_COORD_DET_EQ_OF_BASIS_RATIONAL_TATE_MODULE_JH of             *)
(* FLT/mg_pair_det_end.ml). The second is used at the trivial subgroup       *)
(* and the empty set of excluded primes, where the Jacobian is J_1(M) and    *)
(* the algebra is the rational Hecke algebra of J_1(M)                       *)
(* (RATIONAL_HECKE_ALGEBRA_H_TRIVIAL): JONE_DIAMOND_MUL_COORD_DET. The two   *)
(* together are the rank two statement with nebentypus for a Jacobian that   *)
(* is not trivial: over a group with one element no basis of two distinct    *)
(* elements exists, so the statement has the antecedent that J_1(M) is not   *)
(* trivial (RATIONAL_RANK_TWO_NEBENTYPUS_NONTRIVIAL).                        *)
(* ========================================================================= *)

let mg_top_ranktwo_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_top_algebra.ml";;
type_invention_error := false;;
needs "FLT/mg_g1_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_lat_rank.ml";;
type_invention_error := false;;
needs "FLT/mg_pair_det_end.ml";;

let mg_top_ranktwo_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* A variant of prove without its test on the hypotheses of the result:      *)
(* the theorems proved with it have none.                                    *)

let mg_top_ranktwo_prove(t,tac) =
  let th = TAC_PROOF(([],t),tac) in
  let t' = concl th in
  if t' = t then th else
  try EQ_MP (ALPHA t' t) th
  with Failure _ ->
    failwith "mg_top_ranktwo_prove: justification generated wrong theorem";;

(* ------------------------------------------------------------------------- *)
(* The determinant of a Frobenius element at l, l not dividing M and not p,  *)
(* in a basis of two elements of the rational Tate module of J_1(M) over the *)
(* rational Hecke algebra: <l> (a d - b c) = l.                              *)
(* ------------------------------------------------------------------------- *)

let JONE_DIAMOND_MUL_COORD_DET = mg_top_ranktwo_prove
 (`!(k:B ring) (h:real->B) M p b0 b1 l v m sg a b c d.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(M = 0) /\ prime p /\
     ~(b0 = b1) /\
     module_basis
       (rational_hecke_algebra_one (jone k h M) p
          (hecke_module_one_bar k h M))
       (FST(rational_tate_module (jone k h M) p),(\t y. t y)) {b0,b1} /\
     prime l /\ ~(l divides M) /\ ~(l = p) /\
     valuation_lies_over k (v,m) l /\
     sg IN group_carrier(galois_group (rational_field,k) h) /\
     is_frobenius_at (rational_field,k) h (v,m) l sg /\
     a IN ring_carrier(rational_hecke_algebra_one (jone k h M) p
                         (hecke_module_one_bar k h M)) /\
     b IN ring_carrier(rational_hecke_algebra_one (jone k h M) p
                         (hecke_module_one_bar k h M)) /\
     c IN ring_carrier(rational_hecke_algebra_one (jone k h M) p
                         (hecke_module_one_bar k h M)) /\
     d IN ring_carrier(rational_hecke_algebra_one (jone k h M) p
                         (hecke_module_one_bar k h M)) /\
     rational_galois_rep
       (\s. IMAGE (frag_extend (frag_of o
                     IMAGE (laurent_coeffmap (k,k) s)))) sg b0 =
     group_mul (FST(rational_tate_module (jone k h M) p)) (a b0) (c b1) /\
     rational_galois_rep
       (\s. IMAGE (frag_extend (frag_of o
                     IMAGE (laurent_coeffmap (k,k) s)))) sg b1 =
     group_mul (FST(rational_tate_module (jone k h M) p)) (b b0) (d b1)
     ==> ring_mul (rational_hecke_algebra_one (jone k h M) p
                     (hecke_module_one_bar k h M))
           (rational_diamond_one (jone k h M) p
              (hecke_module_one_bar k h M) l)
           (ring_sub (rational_hecke_algebra_one (jone k h M) p
                        (hecke_module_one_bar k h M))
              (ring_mul (rational_hecke_algebra_one (jone k h M) p
                           (hecke_module_one_bar k h M)) a d)
              (ring_mul (rational_hecke_algebra_one (jone k h M) p
                           (hecke_module_one_bar k h M)) b c)) =
         ring_of_num (rational_hecke_algebra_one (jone k h M) p
                        (hecke_module_one_bar k h M)) l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `zmod_unit_subgroup M {n | &n IN {&1:int}}` ASSUME_TAC THENL
   [SUBGOAL_THEN `{n | &n IN {&1:int}} = {1}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; INT_OF_NUM_EQ];
      REWRITE_TAC[ZMOD_UNIT_SUBGROUP_TRIVIAL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `hecke_diamond_inputs_h_all (k:B ring) (h:real->B) M {&1}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HECKE_DIAMOND_INPUTS_H_ALL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:B ring`; `h:real->B`; `M:num`] JONE_GEN_OP_H_TRIVIAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "c4" o last o CONJUNCTS) THEN
  MP_TAC(ISPECL
   [`jone (k:B ring) (h:real->B) M`; `p:num`;
    `hecke_module_one_bar (k:B ring) (h:real->B) M`]
   RATIONAL_HECKE_REP_ONE_CLAUSES) THEN
  ASM_SIMP_TAC[JONE_HECKE_MODULE] THEN
  DISCH_THEN(LABEL_TAC "yn" o CONJUNCT1) THEN
  MP_TAC(SPEC_ALL(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `{&1:int}`; `p:num`; `{}:num->bool`]
   DIAMOND_MUL_COORD_DET_EQ_OF_BASIS_RATIONAL_TATE_MODULE_JH)) THEN
  REWRITE_TAC[XH_FUNCTION_FIELD_TRIVIAL; GSYM x1_function_field_bar;
              GSYM jone] THEN
  ASM_SIMP_TAC[RATIONAL_HECKE_ALGEBRA_H_TRIVIAL; FINITE_EMPTY;
               NOT_IN_EMPTY] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[rational_diamond_one] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  REWRITE_TAC[rational_hecke_rep_one] THEN
  GEN_TAC THEN DISCH_TAC THEN ABS_TAC THEN
  REMOVE_THEN "c4" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[PRIME_COPRIME_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Rank two with nebentypus where J_1(M) is not trivial.                     *)
(* ------------------------------------------------------------------------- *)

(* The rank two statement with nebentypus, for a Jacobian that is not        *)
(* trivial.                                                                  *)
let RATIONAL_RANK_TWO_NEBENTYPUS_NONTRIVIAL = mg_top_ranktwo_prove
 (`!(k:B ring) (h:real->B) M p.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(M = 0) /\ prime p /\
     ~(trivial_group (jone k h M))
     ==> rational_rank_two_nebentypus k h M p (hecke_module_one_bar k h M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:B ring`; `h:real->B`; `M:num`; `p:num`]
    RATIONAL_TATE_MODULE_JONE_RANK_TWO_NONTRIVIAL) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[rational_rank_two_nebentypus;
              rational_rank_two_nebentypus_of] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`] THEN DISCH_TAC THEN
  X_GEN_TAC `sg:B->B` THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l divides M) /\ ~(l = p)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(l divides M * p)` THEN
    MESON_TAC[DIVIDES_RMUL; DIVIDES_LMUL; DIVIDES_REFL];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL JONE_DIAMOND_MUL_COORD_DET) THEN ASM_REWRITE_TAC[]);;

the_interface := mg_top_ranktwo_saved_interface;;
type_invention_error := mg_top_ranktwo_saved_tie;;
