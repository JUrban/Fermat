(* ========================================================================= *)
(* A supersingular place of X_0(N) in characteristic q is fixed by the       *)
(* square of the Frobenius map on places, in the context of a place          *)
(* specialization at a prime q not dividing N                                *)
(*                                                                           *)
(* The residue field k of a place specialization at a level N prime to q is  *)
(* algebraically closed (PLACE_SPECIALIZATION_ALGEBRAICALLY_CLOSED), hence   *)
(* perfect; over a perfect field the Frobenius map on places is the image    *)
(* under the arithmetic Frobenius (ARITH_FROB_C_SMUL_EQ_FROB_ON_PLACES), at  *)
(* a supersingular place w and at its image, which is again a supersingular  *)
(* place (ARITH_FROB_C_SMUL_MEM_SS_PLACES); the square of the arithmetic     *)
(* Frobenius fixes w (X0_SS_PLACES_FROB_SQ_FIXED of                          *)
(* FLT/mg_x0ss_cards.ml). So no hypothesis on k                              *)
(* beyond those of the specialization is needed                              *)
(* (X0NQ_SS_PLACE_FROBENIUS_SQUARE).                                         *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)
let mg_x0node_frobsq_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0ss_cards.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "100/green.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/ecffield.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_heckefinite.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckeprime.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqnsep.ml";;
type_invention_error := false;;
needs "FLT/ratfuncreduction.ml";;
type_invention_error := false;;
needs "FLT/ratfuncordinfty.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/curvebcreduction.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/curvepathintegral.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/curveperiods.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/fieldcomplexembed.ml";;
type_invention_error := false;;
needs "FLT/tensorfield.ml";;
type_invention_error := false;;
needs "FLT/curvecfext.ml";;
type_invention_error := false;;
needs "FLT/curvecfdescent.ml";;
type_invention_error := false;;
needs "FLT/curvebcprincipal.ml";;
type_invention_error := false;;
needs "FLT/curvefrobdivisor.ml";;
type_invention_error := false;;
needs "FLT/curvebctorsion.ml";;
type_invention_error := false;;
needs "FLT/curvegaloiscover.ml";;
type_invention_error := false;;
needs "FLT/curvekummer.ml";;
type_invention_error := false;;
needs "FLT/curvebcembed.ml";;
type_invention_error := false;;
needs "FLT/curvebcderiv.ml";;
type_invention_error := false;;
needs "FLT/curvebctorsiongen.ml";;
type_invention_error := false;;
needs "FLT/curveprolongord.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/curvereduction.ml";;
type_invention_error := false;;
needs "FLT/curvebcdivisible.ml";;
type_invention_error := false;;
needs "FLT/curveabelthm.ml";;
type_invention_error := false;;
needs "FLT/curvefinitefield.ml";;
type_invention_error := false;;
needs "FLT/curveconstlspace.ml";;
type_invention_error := false;;
needs "FLT/curveconstfibre.ml";;
type_invention_error := false;;
needs "FLT/curveconstgenus.ml";;
type_invention_error := false;;
needs "FLT/curveconstdescent.ml";;
type_invention_error := false;;
needs "FLT/curvefrobfixed.ml";;
type_invention_error := false;;
needs "FLT/curvefrobendo.ml";;
type_invention_error := false;;
needs "FLT/curvepic0finite.ml";;
type_invention_error := false;;
needs "FLT/modcurve_ffbar.ml";;
type_invention_error := false;;
needs "FLT/modcurve_diffqexp.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curvepthpower.ml";;
type_invention_error := false;;
needs "FLT/curvegaloiswild.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_pdperfect.ml";;
type_invention_error := false;;
needs "FLT/modcurve_x0constants.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curveholomorphy.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/ecssjperfect.ml";;
type_invention_error := false;;
needs "FLT/modcurve_frobssplaces.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_x0curveover.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_ssuniformiser.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_placespecalgclosed.ml";;
type_invention_error := true;;

let mg_x0node_frobsq_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The square of the Frobenius map on places at a supersingular place        *)
(* ------------------------------------------------------------------------- *)

(* In the context of a place specialization of level N at a prime q not      *)
(* dividing N, a supersingular place w of X_0(N) over the residue field is   *)
(* fixed by the square of the Frobenius map on places. The residue field is  *)
(* not assumed algebraically closed: the specialization makes it so.         *)
let X0NQ_SS_PLACE_FROBENIUS_SQUARE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
    ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
    (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) w.
   field k0 /\ algebraically_closed_field k0 /\
       algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
       valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
       ring_homomorphism(subring_generated k0 v,k) red /\
       hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
       N q /\ place_specialization k k0 hq N q v m red sp sppic /\ ~(q
       divides N) /\ w IN ss_places q N k
   ==> frob_on_places_geom_level k q N (frob_on_places_geom_level k q N w)
       = w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `algebraically_closed_field (k:A ring)` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
      `v:B->bool`; `m:B->bool`; `red:B->A`;
      `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
          ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
      `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
             (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`]
     PLACE_SPECIALIZATION_ALGEBRAICALLY_CLOSED) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `valuation_lies_over (k0:B ring) (v,m) q` THEN
    SIMP_TAC[valuation_lies_over];
    ALL_TAC] THEN
  SUBGOAL_THEN `perfect_field (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_place ((k:A ring),x0_function_field k N) (laurent_const k) w /\
    curve_place ((k:A ring),x0_function_field k N) (laurent_const k)
      (IMAGE (FST(arith_frob_c (k:A ring) q N)) w)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `q:num`; `N:num`;
      `w:((((1->num)->A)#((1->num)->A)->bool)->bool)`]
     ARITH_FROB_C_SMUL_MEM_SS_PLACES) THEN
    UNDISCH_TAC
     `(w:((((1->num)->A)#((1->num)->A)->bool)->bool)) IN
      ss_places q N (k:A ring)` THEN
    ASM_REWRITE_TAC[SS_PLACES; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `q:num`; `N:num`;
    `w:((((1->num)->A)#((1->num)->A)->bool)->bool)`]
   X0_SS_PLACES_FROB_SQ_FIXED) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `q:num`; `N:num`;
    `IMAGE (FST(arith_frob_c (k:A ring) q N))
       (w:((((1->num)->A)#((1->num)->A)->bool)->bool))`]
   ARITH_FROB_C_SMUL_EQ_FROB_ON_PLACES) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `q:num`; `N:num`;
    `w:((((1->num)->A)#((1->num)->A)->bool)->bool)`]
   ARITH_FROB_C_SMUL_EQ_FROB_ON_PLACES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

the_interface := mg_x0node_frobsq_saved_interface;;
type_invention_error := mg_x0node_frobsq_saved_tie;;
