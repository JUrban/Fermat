(* ========================================================================= *)
(* The degree of the full function field of X_0(N q) over that of X_0(N).    *)
(*                                                                           *)
(* X0F_DEGREE_FULL_LEVEL_NQ_OVER_N: let k be a field and N, q natural        *)
(* numbers that are not zero, with N q not zero in k. Then the degree of the *)
(* full function field of X_0(N q) over k (the field generated inside the    *)
(* Laurent series over k by the constants and the series j(q^d) for the      *)
(* divisors d of N q) over the full function field of X_0(N), multiplied by  *)
(* psi(N), is psi(N q), where psi is the Dedekind psi function: both for the *)
(* inclusion of the smaller field and for its embedding that sends a series  *)
(* f(q) to f(q^q).                                                           *)
(*                                                                           *)
(* This is the theorem                                                       *)
(* RELFINRANK_MODULAR_FUNCTION_FIELD_FULLC_MUL_DEDEKIND_PSI of               *)
(* FLT/modcurve_relfinpsi.ml with the second degree said along the           *)
(* embedding: that theorem takes the degree of the field of level N q over   *)
(* the image of the field of level N under the embedding, along the          *)
(* inclusion; the two degrees are equal (EXTENSION_DEGREE_EQ_IMAGE: the      *)
(* image of a field under a homomorphism of fields is a subfield).           *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0full_degree_level_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/modcurve_relfinpsi.ml";;
type_invention_error := false;;
needs "FLT/modcurve_x0.ml";;
type_invention_error := false;;
needs "FLT/mf_dedpsi.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phi.ml";;
type_invention_error := true;;

let mg_x0full_degree_level_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The two degrees                                                           *)
(* ------------------------------------------------------------------------- *)

let X0F_DEGREE_FULL_LEVEL_NQ_OVER_N = prove
 (`!(k:A ring) N q.
   field k /\ ~(N = 0) /\ ~(q = 0) /\ ~(ring_of_num k (N * q) = ring_0 k)
   ==> extension_degree
         (x0_function_field_full k N,x0_function_field_full k (N * q)) I *
       dedekind_psi N = dedekind_psi (N * q) /\
       extension_degree
         (x0_function_field_full k N,x0_function_field_full k (N * q))
         (laurent_qexpand k q) *
       dedekind_psi N = dedekind_psi (N * q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `q:num`]
   RELFINRANK_MODULAR_FUNCTION_FIELD_FULLC_MUL_DEDEKIND_PSI) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
  (* the degree along the embedding is the degree over its image *)
  SUBGOAL_THEN
   `extension_degree
     (x0_function_field_full k N,x0_function_field_full k (N * q))
     (laurent_qexpand (k:A ring) q) =
    extension_degree
     (subfield_generated (laurent_field k)
       (IMAGE (laurent_qexpand k q)
              (ring_carrier(x0_function_field_full k N))),
      x0_function_field_full k (N * q)) I`
   (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC EXTENSION_DEGREE_EQ_IMAGE THEN
  REWRITE_TAC[IMAGE_I] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC CARRIER_SUBFIELD_GENERATED_SUBFIELD THEN
  MP_TAC(ISPECL
   [`laurent_qexpand (k:A ring) q`; `x0_function_field_full (k:A ring) N`;
    `laurent_field (k:A ring)`] RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[LAURENT_FIELD; x0_function_field_full;
               FIELD_SUBFIELD_GENERATED;
               RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED;
               RING_HOMOMORPHISM_LAURENT_QEXPAND]);;

the_interface := mg_x0full_degree_level_saved_interface;;
type_invention_error := mg_x0full_degree_level_saved_tie;;
