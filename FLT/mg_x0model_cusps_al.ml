(* ========================================================================= *)
(* The Atkin-Lehner automorphism of X_0(N q) on the reductions and the sides *)
(* of a place, in the setting of a place specialization.                     *)
(*                                                                           *)
(* For a prime q not dividing N, an algebraically closed field k0 that is    *)
(* algebraic over the rationals, a valuation ring v of k0 over q with a      *)
(* residue map red into a field k of characteristic q, and a place           *)
(* specialization (sp,sppic), at every place W of the function field of      *)
(* X_0(N q) over k0:                                                         *)
(*  - the first reduction of the image of W under the Atkin-Lehner           *)
(*    automorphism is the second reduction of W                              *)
(*    (X0NQ_REDUCE_FST_ATKIN_LEHNER);                                        *)
(*  - the image of W is on the infinity side iff W is on the zero side       *)
(*    (X0NQ_INFTY_SIDE_ATKIN_LEHNER_IFF).                                    *)
(* Both are the theorems X0NQ_REDUCE_FST_ATKIN_LEHNER_IMAGE and              *)
(* X0NQ_INFTY_SIDE_ATKIN_LEHNER_IMAGE of FLT/mg_x0model_cusps.ml, which      *)
(* ask for less (a homomorphism of the rationals into k0, a subset v of k0): *)
(* an algebraic extension is a homomorphism and a valuation ring is a        *)
(* subring.                                                                  *)
(* ========================================================================= *)

let mg_x0model_cusps_al_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_cusps.ml";;
type_invention_error := true;;

let mg_x0model_cusps_al_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The first reduction of the image of a place                               *)
(* ------------------------------------------------------------------------- *)

let X0NQ_REDUCE_FST_ATKIN_LEHNER = prove
(`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
    ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
    (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) W.
   field k0 /\ algebraically_closed_field k0 /\
       algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
       valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
       ring_homomorphism(subring_generated k0 v,k) red /\
       hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq N
       q /\ place_specialization k k0 hq N q v m red sp sppic /\ ~(q divides
       N) /\ curve_place (k0,modular_function_field_bar k0 hq (N * q))
       (laurent_const k0) W
   ==> place_spec_reduce_fst k0 hq N q sp (IMAGE (atkin_lehner_bar k0 hq N
       q) W) = place_spec_reduce_snd k0 hq N q sp W`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM o
    CONJUNCT1 o GEN_REWRITE_RULE I [algebraic_extension]) THEN
  MATCH_MP_TAC X0NQ_REDUCE_FST_ATKIN_LEHNER_IMAGE THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The sides of the image of a place                                         *)
(* ------------------------------------------------------------------------- *)

let X0NQ_INFTY_SIDE_ATKIN_LEHNER_IFF = prove
(`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
    ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
    (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) W.
   field k0 /\ algebraically_closed_field k0 /\
       algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
       valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
       ring_homomorphism(subring_generated k0 v,k) red /\
       hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq N
       q /\ place_specialization k k0 hq N q v m red sp sppic /\ ~(q divides
       N) /\ curve_place (k0,modular_function_field_bar k0 hq (N * q))
       (laurent_const k0) W
   ==> (prolong_tuple_is_infty_side k k0 hq N q v red (IMAGE
       (atkin_lehner_bar k0 hq N q) W) <=> prolong_tuple_is_zero_side k k0
       hq N q v red W)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM o
    CONJUNCT1 o GEN_REWRITE_RULE I [algebraic_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET o
    CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I [valuation_subring] o
    CONJUNCT1 o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MATCH_MP_TAC X0NQ_INFTY_SIDE_ATKIN_LEHNER_IMAGE THEN
  ASM_REWRITE_TAC[]);;

the_interface := mg_x0model_cusps_al_saved_interface;;
type_invention_error := mg_x0model_cusps_al_saved_tie;;
