(* ========================================================================= *)
(* The function field x0_function_field k n = k(j, j_n) of X_0(n) inside     *)
(* the Laurent series k((q)): its constants are k when k is perfect, and it  *)
(* is a curve over k (so it has principal divisors) when j_n is separable    *)
(* over k(j).                                                                *)
(*                                                                           *)
(* Routes: the q-adic place of k(j, j_n) has degree 1                        *)
(* (LAURENT_QADIC_PLACE_DEGREE, j of order -1), so CURVE_CONSTANTS_BASE      *)
(* with X0_FUNCTION_FIELD_HAS_PRINCIPAL_DIVISORS_PERFECT gives the           *)
(* constants; j is transcendental and k(j, j_n) is finite and separable      *)
(* over k(j) (X0_FUNCTION_FIELD_FINITE_SEPARABLE_OVER_JQ), so                *)
(* CURVE_OVER_TRANSCENDENTAL gives the curve, whose first conjunct is the    *)
(* principal-divisor property.                                               *)
(*                                                                           *)
(* That the constants are the base field is curve_lspace (k,l) h frag_0 =    *)
(* IMAGE h (ring_carrier k), as in FLT/curvecurve.ml; the separability of    *)
(* j_n over k(j) is the separable_element hypothesis of                      *)
(* X0_FUNCTION_FIELD_FINITE_SEPARABLE_OVER_JQ. No new definitions,           *)
(* overloads or infix. Numeral priority: real, pinned after the needs;       *)
(* prioritize_real at the end, then the interface is restored.               *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 3 theorems of this file are kept.    *)

needs "FLT/modcurve_pdperfect.ml";;

let modcurve_x0constants_saved_interface = !the_interface;;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Constants over a perfect field.                                           *)
(* ------------------------------------------------------------------------- *)

(* The functions without poles on X_0(n) are the constants.                  *)

let X0_FUNCTION_FIELD_CONSTANTS_ARE_BASE_PERFECT = prove
 (`!(k:A ring) n.
        field k /\ perfect_field k /\ ~(n = 0)
        ==> curve_lspace (k,x0_function_field k n) (laurent_const k) frag_0 =
            IMAGE (laurent_const k) (ring_carrier k)`,
REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const k) (ring_carrier k) UNION
    {modular_jq k, laurent_qexpand k n (modular_jq (k:A ring))} SUBSET
    ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_UNION; FORALL_IN_INSERT; FORALL_IN_IMAGE;
                NOT_IN_EMPTY] THEN
    ASM_SIMP_TAC[LAURENT_CONST; LAURENT_QEXPAND; MODULAR_JQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `modular_jq (k:A ring) IN ring_carrier(x0_function_field k n)`
  ASSUME_TAC THENL
   [REWRITE_TAC[x0_function_field] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[MODULAR_JQ; IN_UNION; IN_INSERT];
    ALL_TAC] THEN
  MATCH_MP_TAC CURVE_CONSTANTS_BASE THEN
  EXISTS_TAC
   `{x | x IN ring_carrier(x0_function_field (k:A ring) n) /\
         (x = ring_0(laurent_field k) \/ &0 <= laurent_ord k x)}` THEN
  ASM_SIMP_TAC[X0_FUNCTION_FIELD_EXTENSION;
               X0_FUNCTION_FIELD_HAS_PRINCIPAL_DIVISORS_PERFECT] THEN
  MAP_EVERY (fun th ->
    MP_TAC(ISPECL
     [`k:A ring`; `x0_function_field (k:A ring) n`;
      `IMAGE (laurent_const k) (ring_carrier k) UNION
       {modular_jq k, laurent_qexpand k n (modular_jq (k:A ring))}`;
      `modular_jq (k:A ring)`] th) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[LAURENT_ORD_MODULAR_JQ; SUBSET_UNION] THEN
      REWRITE_TAC[x0_function_field];
      STRIP_TAC THEN ASM_REWRITE_TAC[]])
   [LAURENT_QADIC_PLACE; LAURENT_QADIC_PLACE_DEGREE]);;

(* ------------------------------------------------------------------------- *)
(* X_0(n) as a curve when j_n is separable over k(j).                        *)
(* ------------------------------------------------------------------------- *)

(* The curve property and its principal-divisor conjunct.                    *)

let X0_FUNCTION_FIELD_CURVE_OVER_SEPARABLE = prove
 (`!(k:A ring) n.
        field k /\ ~(n = 0) /\
        separable_element
         (subfield_generated (laurent_field k)
           (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
          laurent_field k) I (laurent_qexpand k n (modular_jq k))
        ==> curve_over (k,x0_function_field k n) (laurent_const k)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CURVE_OVER_TRANSCENDENTAL THEN
  EXISTS_TAC `modular_jq (k:A ring)` THEN
  ASM_SIMP_TAC[X0_FUNCTION_FIELD_EXTENSION;
               X0_FUNCTION_FIELD_FINITE_SEPARABLE_OVER_JQ] THEN
  SUBGOAL_THEN
   `ring_carrier(x0_function_field (k:A ring) n) subfield_of laurent_field k`
  ASSUME_TAC THENL
   [REWRITE_TAC[x0_function_field] THEN
    MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN ASM_SIMP_TAC[LAURENT_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x0_function_field (k:A ring) n =
    subring_generated (laurent_field k) (ring_carrier(x0_function_field k n))`
  SUBST1_TAC THENL
   [UNDISCH_TAC
     `ring_carrier(x0_function_field (k:A ring) n) subfield_of
      laurent_field k` THEN
    REWRITE_TAC[subfield_of] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RINGS_EQ; CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[SUBRING_GENERATED; x0_function_field; SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MATCH_MP_TAC TRANSCENDENTAL_OVER_SUBFIELD THEN
  ASM_SIMP_TAC[MODULAR_JQ_TRANSCENDENTAL] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[field_extension] THEN ASM_SIMP_TAC[LAURENT_FIELD] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[LAURENT_CONST; LAURENT_FIELD; TRIVIAL_RING_10;
                 FIELD_NONTRIVIAL];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[x0_function_field] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[LAURENT_CONST; IN_UNION; FUN_IN_IMAGE];
    REWRITE_TAC[x0_function_field] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[MODULAR_JQ; IN_UNION; IN_INSERT]]);;

prioritize_real();;

the_interface := modcurve_x0constants_saved_interface;;
