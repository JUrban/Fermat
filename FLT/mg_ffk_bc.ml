(* ========================================================================= *)
(* The q-expansion function field of a subgroup G of SL2(Z) under a          *)
(* homomorphism of the fields of constants.                                  *)
(*                                                                           *)
(*   QEXP_FIELD_FIELD_EXTENSION, QEXP_FIELD_COEFFMAP_HOM   the constants and *)
(*       the coefficient map as homomorphisms of the fields.                 *)
(*   GENUS_QEXP_FIELD_EQ_OF_RINGHOM   the genus over two algebraically       *)
(*       closed fields joined by a homomorphism is the same.                 *)
(* ========================================================================= *)

needs "FLT/mg_ffk_deg.ml";;
needs "FLT/curvebcgenus.ml";;
needs "FLT/curvecurve.ml";;

let mg_ffk_bc_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* The field of constants inside the q-expansion function field.             *)

let QEXP_FIELD_FIELD_EXTENSION = prove
 (`!(k:A ring) G.
        field k
        ==> field_extension (k,qexp_function_field_c k G) (laurent_const k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
  MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
  REWRITE_TAC[SUBSET_UNION; field_extension] THEN
  ASM_SIMP_TAC[LAURENT_FIELD] THEN
  MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
  ASM_SIMP_TAC[LAURENT_CONST] THEN
  ASM_MESON_TAC[LAURENT_FIELD; FIELD_NONTRIVIAL; TRIVIAL_RING_10]);;

(* The coefficient map of a homomorphism of the fields of constants maps the *)
(* q-expansion function field into the one over the larger field.            *)

let QEXP_FIELD_COEFFMAP_HOM = prove
 (`!(k0:A ring) (k:B ring) (f:A->B) G.
        field k0 /\ field k /\ ring_homomorphism(k0,k) f
        ==> ring_homomorphism
             (qexp_function_field_c k0 G,qexp_function_field_c k G)
             (laurent_coeffmap (k0,k) f) /\
            (!x. x IN ring_carrier(qexp_function_field_c k0 G)
                 ==> laurent_coeffmap (k0,k) f x IN
                     ring_carrier(qexp_function_field_c k G))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k0:A ring`; `k:B ring`; `f:A->B`; `G:mat2->bool`]
      QEXP_FUNCTION_FIELD_C_LAURENT_BASE_CHANGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[laurent_base_change] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `laurent_field (k0:A ring)` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_COEFFMAP] THEN
      UNDISCH_TAC
       `x IN ring_carrier(qexp_function_field_c (k0:A ring) G)` THEN
      REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
      MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
      REWRITE_TAC[IN_UNION] THEN DISJ2_TAC THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]];
    DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(qexp_function_field_c k0 G,laurent_field k)
        (laurent_coeffmap (k0:A ring,k:B ring) f)`
    ASSUME_TAC THENL
     [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_COEFFMAP];
      ALL_TAC] THEN
    GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV o RAND_CONV)
     [QEXP_FUNCTION_FIELD_C] THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The genus is the same over two algebraically closed fields joined by a    *)
(* homomorphism: CURVE_BASE_CHANGE_GENUS_EQ (FLT/curvebcgenus.ml) for the    *)
(* coefficient map, with j as the transcendental element on both sides       *)
(* (FUNCTION_FIELD_FINITE_TRANSCENDENTAL, QEXP_FIELD_FINITE_OVER_JQ_ASCENT). *)
(* ------------------------------------------------------------------------- *)

let GENUS_QEXP_FIELD_EQ_OF_RINGHOM = prove
 (`!(k0:A ring) (k:B ring) (f:A->B) G.
       algebraically_closed_field k0 /\ algebraically_closed_field k /\
       ring_homomorphism (k0,k) f /\ G subgroup_of modular_group /\
       (?x. transcendental_over (k0,qexp_function_field_c k0 G)
              (laurent_const k0) x /\
            finite_extension
             (subfield_generated (qexp_function_field_c k0 G)
                (x INSERT IMAGE (laurent_const k0) (ring_carrier k0)),
              qexp_function_field_c k0 G) I)
       ==> curve_genus (k,qexp_function_field_c k G) (laurent_const k) =
           curve_genus (k0,qexp_function_field_c k0 G) (laurent_const k0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `x:((1->num)->A)#((1->num)->A)->bool`
       STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN
   `field (k0:A ring) /\ field (k:B ring) /\
       (G:mat2->bool) SUBSET group_carrier modular_group`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    UNDISCH_TAC `G subgroup_of modular_group` THEN
    SIMP_TAC[subgroup_of; SL2Z_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (k0,qexp_function_field_c k0 G)
      (laurent_const (k0:A ring)) /\
    field_extension (k,qexp_function_field_c k G) (laurent_const (k:B ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[QEXP_FIELD_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension
     (subfield_generated (qexp_function_field_c (k0:A ring) G)
        (modular_jq k0 INSERT IMAGE (laurent_const k0) (ring_carrier k0)),
      qexp_function_field_c k0 G) I`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FUNCTION_FIELD_FINITE_TRANSCENDENTAL THEN
    EXISTS_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN
    ASM_SIMP_TAC[QEXP_FIELD_MODULAR_JQ_TRANSCENDENTAL] THEN
    UNDISCH_TAC
     `transcendental_over (k0,qexp_function_field_c k0 G)
        (laurent_const (k0:A ring)) x` THEN
    SIMP_TAC[transcendental_over];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension
     (subfield_generated (qexp_function_field_c (k:B ring) G)
        (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
      qexp_function_field_c k G) I`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`k0:A ring`; `k:B ring`; `f:A->B`; `G:mat2->bool`]
     QEXP_FIELD_FINITE_OVER_JQ_ASCENT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:A ring`; `k:B ring`; `f:A->B`; `G:mat2->bool`]
    QEXP_FIELD_COEFFMAP_HOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC CURVE_BASE_CHANGE_GENUS_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`f:A->B`; `laurent_coeffmap (k0:A ring,k:B ring) f`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[field_extension] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_REWRITE_TAC[TRIVIAL_RING_10] THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    REWRITE_TAC[field_extension] THEN
    UNDISCH_TAC
     `field_extension (k,qexp_function_field_c k G)
        (laurent_const (k:B ring))` THEN
    UNDISCH_TAC
     `field_extension (k0,qexp_function_field_c k0 G)
        (laurent_const (k0:A ring))` THEN
    REWRITE_TAC[field_extension] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_REWRITE_TAC[TRIVIAL_RING_10] THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST];
    FIRST_ASSUM ACCEPT_TAC;
    EXISTS_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `modular_jq (k:B ring)` THEN
    ASM_SIMP_TAC[QEXP_FIELD_MODULAR_JQ_TRANSCENDENTAL];
    MP_TAC(ISPECL [`k0:A ring`; `k:B ring`; `f:A->B`; `G:mat2->bool`]
      QEXP_FUNCTION_FIELD_C_LAURENT_BASE_CHANGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[laurent_base_change; SUBFIELD_GENERATED_IDEMPOT];
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC CURVE_OVER_TRANSCENDENTAL_PERFECT THEN
    EXISTS_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT];
    MATCH_MP_TAC CURVE_OVER_TRANSCENDENTAL_PERFECT THEN
    EXISTS_TAC `modular_jq (k:B ring)` THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT;
                 QEXP_FIELD_MODULAR_JQ_TRANSCENDENTAL]]);;

the_interface := mg_ffk_bc_saved_interface;;
