(* ========================================================================= *)
(* Function field of X_1(M) over a field k of characteristic 0 (the base     *)
(* change x1_function_field_bar k h M of FLT/jonehecke.ml) is a curve over   *)
(* k and finitely generated over k; Gauss-type presentations of a valuation  *)
(* subring of a field of Laurent series: elements of the maximal ideal are   *)
(* p times elements of the ring, and q-expansion q -> q^N preserves the      *)
(* ring and its maximal ideal.                                               *)
(*                                                                           *)
(* The main statements: IS_CURVE_OVER_X1_FUNCTION_FIELD_BAR,                 *)
(* ESS_FINITE_TYPE_X1_FUNCTION_FIELD_BAR,                                    *)
(* EXISTS_EQ_MUL_OF_MEM_NONUNITS_OF_FORALL_MEM_IFF_GAUSS_PRESENTATION and    *)
(* QEXPAND_MEM_AND_MEM_NONUNITS_OF_FORALL_MEM_IFF_EXISTS_POWER_SERIES.       *)
(*                                                                           *)
(* A finitely generated field extension is finitely_generated_extension (as  *)
(* in curvecurve.ml); the DVR residue condition is a coefficient outside the *)
(* maximal ideal (divisibility by the uniformizer p in the Gauss             *)
(* presentation statement, a ring ideal m in the q-expansion statement); the *)
(* nonunits of w are f IN w /\ (f = 0 \/ inv f NOTIN w).                     *)
(* The other theorems are general lemmas; GAMMA1_COSET_REPS is a copy of a   *)
(* local lemma of FLT/jonetorsion.ml.                                        *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 10 theorems of this file are kept.   *)

needs "Multivariate/transcendentals.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/vectorspaces.ml";;
needs "FLT/jonetorsion.ml";;
needs "FLT/curvecurve.ml";;
needs "FLT/modcurve_x1.ml";;

let modcurve_x1bar_saved_interface = !the_interface;;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* GAMMA1_COSET_REPS: Gamma1(M) has a finite set of right coset              *)
(* representatives in SL2(Z) (copy of a local lemma of                       *)
(* FLT/jonetorsion.ml).                                                      *)
(* ------------------------------------------------------------------------- *)

let GAMMA1_COSET_REPS = prove
 (`!M. ~(M = 0)
       ==> ?s. FINITE s /\ s SUBSET group_carrier modular_group /\
               !g. g IN group_carrier modular_group
                   ==> ?x. x IN s /\
                       ring_matrix_mul integer_ring g (mat2_adj x) IN
                           congruence_subgroup_1 M`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `IMAGE (sl2z_coset_rep (congruence_subgroup_1 M))
      (group_cosets modular_group (congruence_subgroup_1 M))` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_GROUP_COSETS] THEN
    MESON_TAC[SL2Z_COSET_REP_COSET; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1];
    ALL_TAC] THEN
  X_GEN_TAC `g:mat2` THEN DISCH_TAC THEN
  EXISTS_TAC
   `sl2z_coset_rep (congruence_subgroup_1 M)
       (right_coset modular_group (congruence_subgroup_1 M) g)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FUN_IN_IMAGE THEN REWRITE_TAC[IN_GROUP_COSETS] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`congruence_subgroup_1 M`; `g:mat2`] SL2Z_COSET_REP_COSET)
  THEN
  ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
  SPEC_TAC(`sl2z_coset_rep (congruence_subgroup_1 M)
           (right_coset modular_group (congruence_subgroup_1 M) g)`,
           `r:mat2`) THEN
  X_GEN_TAC `r:mat2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
   (X_CHOOSE_THEN `k:mat2` STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC; MAT2_MUL_ADJ_RIGHT;
               INTEGER_MATRIX_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION: the q-expansion function field     *)
(* of G over a field k is a field extension of k by the constants.           *)
(* ------------------------------------------------------------------------- *)

let QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION = prove
 (`!(k:A ring) G.
        field k
        ==> field_extension (k,qexp_function_field_c k G) (laurent_const k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(qexp_function_field_c (k:A ring) G)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[QEXP_FUNCTION_FIELD_C; FIELD_SUBFIELD_GENERATED;
                 LAURENT_FIELD];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[field_extension] THEN
  MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
  ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; QEXP_FUNCTION_FIELD_C_CONST_HOM]);;

(* ------------------------------------------------------------------------- *)
(* X1_FUNCTION_FIELD_BAR: the base change of the function field of           *)
(* X_1(M) to a field k over Q is the q-expansion function field of           *)
(* Gamma1(M) over k.                                                         *)
(* ------------------------------------------------------------------------- *)

let X1_FUNCTION_FIELD_BAR = prove
 (`!(k:B ring) (h:real->B) M.
        field k /\ ring_homomorphism(rational_field,k) h
        ==> x1_function_field_bar k h M =
            qexp_function_field_c k (congruence_subgroup_1 M)`,
  SIMP_TAC[x1_function_field_bar; x1_function_field; x1_function_field_c;
           LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C]);;

(* ------------------------------------------------------------------------- *)
(* X1_FUNCTION_FIELD_BAR_TRANSCENDENTAL: it has an element x                 *)
(* transcendental over k and is finite over k(x).                            *)
(* ------------------------------------------------------------------------- *)

let X1_FUNCTION_FIELD_BAR_TRANSCENDENTAL = prove
 (`!(k:B ring) (h:real->B) M.
        field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0)
        ==> ?x. transcendental_over (k,x1_function_field_bar k h M)
                  (laurent_const k) x /\
                finite_extension
                 (subfield_generated (x1_function_field_bar k h M)
                   (x INSERT IMAGE (laurent_const k) (ring_carrier k)),
                  x1_function_field_bar k h M) I`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[x1_function_field_bar; x1_function_field; x1_function_field_c]
      THEN
  MATCH_MP_TAC
      JONE_ES_EXISTS_TRANSCENDENTAL_FINITE_DIMENSIONAL_LAURENT_BASE_CHANGE THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; GAMMA1_COSET_REPS;
               SL2_T_IN_CONGRUENCE_SUBGROUP_1]);;

let IS_CURVE_OVER_X1_FUNCTION_FIELD_BAR = prove
 (`!(k:B ring) (h:real->B) M.
        field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0)
        ==> curve_over (k,x1_function_field_bar k h M) (laurent_const k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    X1_FUNCTION_FIELD_BAR_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:((1->num)->B)#((1->num)->B)->bool`
    STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC CURVE_OVER_TRANSCENDENTAL_PERFECT THEN
  EXISTS_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[X1_FUNCTION_FIELD_BAR; QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION];
    SUBGOAL_THEN `ring_char(k:B ring) = 0` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`rational_field`; `k:B ring`; `h:real->B`]
        RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
      ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                  REAL_OF_NUM_EQ];
      ASM_SIMP_TAC[PERFECT_FIELD_CHAR_0]]]);;

let ESS_FINITE_TYPE_X1_FUNCTION_FIELD_BAR = prove
 (`!(k:B ring) (h:real->B) M.
        field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0)
        ==> finitely_generated_extension (k,x1_function_field_bar k h M)
              (laurent_const k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    X1_FUNCTION_FIELD_BAR_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:((1->num)->B)#((1->num)->B)->bool`
    STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN
  EXISTS_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[X1_FUNCTION_FIELD_BAR; QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION];
    ASM_SMT_TAC[transcendental_over]]);;

(* ------------------------------------------------------------------------- *)
(* LAURENT_EMBED_COMPOSE_QEXPAND: the substitution q -> q^N on power         *)
(* series over a commutes with the Laurent embedding over l.                 *)
(* ------------------------------------------------------------------------- *)

the_interface := modcurve_x1bar_saved_interface;;
