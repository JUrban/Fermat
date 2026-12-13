(* ========================================================================= *)
(* The law d1 of a place map of X_0(N) that reduces divisors.                *)
(*                                                                           *)
(* Notation of FLT/mg_x0model_d2.ml. For every place W of L the images       *)
(* under sp of its restrictions along alpha and along beta are related by    *)
(* the Frobenius map F on the places of FB: sp (W restricted along alpha) =  *)
(* F (sp (W restricted along beta)), or F (sp (W restricted along alpha)) =  *)
(* sp (W restricted along beta): X0NQ_SPPLACE_D1_OF_LEVEL.                   *)
(*                                                                           *)
(* The proof: with u the restriction of W along beta and u2 a place of FB    *)
(* with F u2 = sp u, the first half of X0NQ_FIBRE_PLACE_LAWS says that the   *)
(* image of the restriction along alpha is F (sp u) or u2.                   *)
(* ========================================================================= *)

let mg_x0model_d1_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_d2.ml";;
type_invention_error := true;;

let mg_x0model_d1_saved_interface = !the_interface;;
prioritize_num();;

let X0NQ_SPPLACE_D1_OF_LEVEL = prove
 (`
    !(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) sp. field k0 /\
    algebraically_closed_field k0 /\ algebraic_extension(rational_field,k0) hq
    /\ ~(q divides N) /\ ~(N = 0) /\ valuation_subring k0 v /\ prime q /\
    field k /\ ring_char k = q /\ ring_homomorphism(subring_generated k0 v,k)
    red /\ (!w. curve_place (k0,modular_function_field_bar k0 hq N)
    (laurent_const k0) w ==> curve_place (k,x0_function_field k N)
    (laurent_const k) (sp w)) /\ place_spec_reduces_divisors k k0 hq N v red
    sp /\ hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
    N q /\ IMAGE red v = ring_carrier k ==> place_spec_d1 k k0 hq N q sp
 `,
  let wv = `W:(((1->num)->B)#((1->num)->B)->bool)->bool`
  and u2v = `u2:(((1->num)->A)#((1->num)->A)->bool)->bool`
  in
  let rb =
   `{x | x IN ring_carrier(modular_function_field_bar (k0:B ring) hq N) /\
         hecke_beta_bar k0 N q x IN
         (W:(((1->num)->B)#((1->num)->B)->bool)->bool)}` in
  let spu = mk_comb(x0nqd_spp,rb) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0NQ_HQ_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `v:B->bool`; `q:num`; `red:B->A`]
    X0NQ_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[place_spec_d1] THEN X_GEN_TAC wv THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; wv]
    X0NQ_RESTRICT_PLACES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `
    curve_place (k,x0_function_field (k:A ring) N) (laurent_const k)
    ((sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    {x | x IN ring_carrier(modular_function_field_bar
    k0 hq N) /\ hecke_beta_bar k0 N q x IN
    (W:(((1->num)->B)#((1->num)->B)->bool)->bool)})`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; spu]
    FROB_ON_PLACES_GEOM_LEVEL_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN u2v STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL (x0nqd_ctx_vars @ [rb; u2v]) X0NQ_FIBRE_PLACE_LAWS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC wv o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_OR THEN CONJ_TAC THENL
   [REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

the_interface := mg_x0model_d1_saved_interface;;
type_invention_error := mg_x0model_d1_saved_tie;;
