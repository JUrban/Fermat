(* ========================================================================= *)
(* The Igusa field over an algebraically closed field kf of characteristic   *)
(* q, for the statement (NFq) of the geometry of ML_G6.                      *)
(*                                                                           *)
(* The function field of gamma1 N over kf is the function field of a curve,  *)
(* for every level N <> 0 (X1_FIELD_C_CURVE_CHAR). If the field of level M   *)
(* is finite over the field of level M DIV q and generated over it by a      *)
(* Kummer generator of exponent q - 1, then it is Galois over it             *)
(* (IGUSA_GALOIS_EXTENSION): kf has the roots of unity of order q - 1.       *)
(*                                                                           *)
(* The texts are read under prioritize_num with type_invention_error on;     *)
(* the interface is restored at the end.                                     *)
(* ========================================================================= *)

let mg_g6_nfq_base_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_pic0_normcon.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_fin_base.ml";;

let mg_g6_nfq_base_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

let X1_FIELD_C_CURVE_CHAR = prove
 (`!(kf:C ring) q N.
        algebraically_closed_field kf /\ prime q /\ ring_char kf = q /\
        ~(N = 0)
        ==> field_extension (kf,x1_function_field_c kf N) (laurent_const kf) /\
            curve_over (kf,x1_function_field_c kf N) (laurent_const kf) /\
            finitely_generated_extension
             (kf,x1_function_field_c kf N) (laurent_const kf)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`kf:C ring`; `q:num`; `N:num`]
    X1_FIELD_C_FUNCTION_FIELD_CHAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_OVER_TRANSCENDENTAL_PERFECT THEN
    EXISTS_TAC `modular_jq (kf:C ring)` THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT];
    MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN
    EXISTS_TAC `modular_jq (kf:C ring)` THEN ASM_REWRITE_TAC[]]);;

let IGUSA_GALOIS_EXTENSION = prove
 (`!(kf:C ring) M q a.
        algebraically_closed_field kf /\ prime q /\ ring_char kf = q /\
        ~(M DIV q = 0) /\
        finite_extension
         (x1_function_field_c kf (M DIV q),x1_function_field_c kf M) I /\
        is_kummer_generator (laurent_field kf) (q - 1)
         (x1_function_field_c kf (M DIV q)) a /\
        x1_function_field_c kf M =
        subfield_generated (laurent_field kf)
         (ring_carrier(x1_function_field_c kf (M DIV q)) UNION {a})
        ==> galois_extension
             (x1_function_field_c kf (M DIV q),x1_function_field_c kf M) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_THEN
   `x1_function_field_c (kf:C ring) M =
    subfield_generated (laurent_field kf)
     (ring_carrier(x1_function_field_c kf (M DIV q)) UNION {a})`
   (ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL [`kf:C ring`; `q:num`; `M DIV q`] X1_FIELD_C_CURVE_CHAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `laurent_field (kf:C ring)`; `laurent_const (kf:C ring)`;
    `x1_function_field_c (kf:C ring) (M DIV q)`; `q - 1`;
    `a:((1->num)->C)#((1->num)->C)->bool`]
   KUMMER_GENERATOR_GALOIS_EXTENSION) THEN
  ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION; RING_OF_NUM_EQ_0] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
  MP_TAC(SPEC `q:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

the_interface := mg_g6_nfq_base_saved_interface;;
type_invention_error := mg_g6_nfq_base_saved_tie;;
