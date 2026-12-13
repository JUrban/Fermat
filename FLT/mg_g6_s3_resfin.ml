(* ========================================================================= *)
(* The function field of X_1(M) over the residue field of a valuation ring   *)
(* of a field of characteristic zero. Let w be a valuation subring of a      *)
(* field k that contains the rationals, and pr a residue map of w onto a     *)
(* field kf. The field of the q-expansions for Gamma_1(M) over kf holds the  *)
(* modular function j, which is transcendental over kf, and is finite over   *)
(* kf(j), of degree at most the degree of the function field of X_1(M) over  *)
(* k(j).                                                                     *)
(*                                                                           *)
(* G6S3_VALUATION_NONUNITS_NOT_UNIT: the nonunits of a valuation subring are *)
(* its elements that are not units of its ring.                              *)
(* G6S3_X1_FIELD_C_JQ_TRANSCENDENTAL: j is transcendental over the constants *)
(* (over every field).                                                       *)
(* G6S3_X1_FIELD_C_FINITE_OVER_JQ: finiteness over kf(j) and the bound of    *)
(* the degree.                                                               *)
(*                                                                           *)
(* The proofs join the theorems of FLT/qexpresfield_fin.ml (a set that       *)
(* is independent over kf(j) lifts through the Gauss ring to a set that is   *)
(* independent over k(j)) at the group Gamma_1(M), whose finite set of coset *)
(* representatives is GAMMA1_COSET_REPS of FLT/modcurve_x1bar.ml.            *)
(* ========================================================================= *)

let mg_g6_s3_resfin_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_defs.ml";;
type_invention_error := false;;
needs "FLT/modcurve_x1bar.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/qexpresfield_fin.ml";;

let mg_g6_s3_resfin_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The nonunits of a valuation subring.                                      *)
(* ------------------------------------------------------------------------- *)

let G6S3_VALUATION_NONUNITS_NOT_UNIT = prove
 (`!(k:A ring) w a.
        valuation_subring k w /\ a IN w
        ==> (a IN valuation_nonunits k w <=>
             ~ring_unit (subring_generated k w) a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[valuation_subring] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_UNIT_SUBRING_OF_FIELD] THEN
  ASM_REWRITE_TAC[valuation_nonunits; IN_ELIM_THM; DE_MORGAN_THM]);;

(* ------------------------------------------------------------------------- *)
(* The modular function is transcendental over the constants in the field    *)
(* of the q-expansions for Gamma_1(M) over any field.                        *)
(* ------------------------------------------------------------------------- *)

let G6S3_X1_FIELD_C_JQ_TRANSCENDENTAL = prove
 (`!(k:A ring) M.
        field k
        ==> transcendental_over (k,x1_function_field_c k M)
              (laurent_const k) (modular_jq k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x1_function_field_c] THEN
  MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MODULAR_JQ_TRANSCENDENTAL THEN
  ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z]);;

(* ------------------------------------------------------------------------- *)
(* When the residue map is onto kf, the field of the q-expansions for        *)
(* Gamma_1(M) over kf is finite over kf(j), of degree at most the degree of  *)
(* the function field of X_1(M) over k(j).                                   *)
(* ------------------------------------------------------------------------- *)

let G6S3_X1_FIELD_C_FINITE_OVER_JQ = prove
 (`!(k:A ring) (h:real->A) (w:A->bool) (kf:C ring) (pr:A->C) M.
        valuation_subring k w /\ valuation_residue_map (k,w) (kf,pr) /\
        IMAGE pr w = ring_carrier kf /\
        ring_homomorphism (rational_field,k) h /\ ~(M = 0)
        ==> finite_extension
             (subfield_generated (x1_function_field_c kf M)
               (modular_jq kf INSERT
                IMAGE (laurent_const kf) (ring_carrier kf)),
              x1_function_field_c kf M) I /\
            extension_degree
             (subfield_generated (x1_function_field_c kf M)
               (modular_jq kf INSERT
                IMAGE (laurent_const kf) (ring_carrier kf)),
              x1_function_field_c kf M) I <=
            extension_degree
             (subfield_generated (x1_function_field_bar k h M)
               (modular_jq k INSERT
                IMAGE (laurent_const k) (ring_carrier k)),
              x1_function_field_bar k h M) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [valuation_residue_map]) THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  REWRITE_TAC[x1_function_field_bar; x1_function_field;
              x1_function_field_c] THEN
  MATCH_MP_TAC FINITE_EXTENSION_DEGREE_LE_GAUSS_QEXP_FUNCTION_FIELD_C THEN
  MAP_EVERY EXISTS_TAC [`w:A->bool`; `pr:A->C`] THEN
  ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[G6S3_VALUATION_NONUNITS_NOT_UNIT];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `IMAGE (pr:A->C) w = ring_carrier kf` THEN SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_EXTENSION_ADJOIN_MODULAR_JQ_LAURENT_BASE_CHANGE THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; GAMMA1_COSET_REPS;
               SL2_T_IN_CONGRUENCE_SUBGROUP_1]);;

the_interface := mg_g6_s3_resfin_saved_interface;;
type_invention_error := mg_g6_s3_resfin_saved_tie;;
