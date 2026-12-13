(* ========================================================================= *)
(* Ideles of a given norm with finite part 1: for a number field k and a     *)
(* real r > 0 there is an idele z of k whose finite part SND z is 1 and      *)
(* whose idele norm is r, by the continuous section of the idele norm        *)
(* IDELE_NORM_CONTINUOUS_SECTION (FLT/ideles.ml).                            *)
(* ========================================================================= *)

needs "FLT/ideles.ml";;

(* ------------------------------------------------------------------------- *)
(* Every positive real is the idele norm of an idele with finite part 1.     *)
(* ------------------------------------------------------------------------- *)
let EXISTS_IDELE_NORM_EQ_AND_SND_EQ_ONE = prove
 (`!(k:A ring) (r:real).
        number_field k /\ &0 < r
        ==> ?z. ring_unit (adele_ring k) z /\
                SND z = ring_1(finite_adele_ring(ring_of_integers k)) /\
                idele_norm k z = r`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP IDELE_NORM_CONTINUOUS_SECTION) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `r:real`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
                 GEN_REWRITE_RULE I [group_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; UNIT_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `r:real`) THEN ANTS_TAC THENL
   [MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
    ASM_SIMP_TAC[UNIT_GROUP; SUBSET; IN_ELIM_THM; FIELD_UNIT; FIELD_REAL_RING;
                 REAL_RING_CLAUSES; IN_UNIV; REAL_LT_IMP_NZ];
    ASM_MESON_TAC[]]);;
