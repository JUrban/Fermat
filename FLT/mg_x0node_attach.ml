(* ========================================================================= *)
(* The model of X_0(N q) at a prime q not dividing N: the supersingular      *)
(* places of the residue curve under the square of Frobenius on places, and  *)
(* the attachment of an annulus over a supersingular place w to the two      *)
(* charts.                                                                   *)
(*                                                                           *)
(* A prolongation tuple (redbar,iota,(w1,r1),(w2,r2)) over a residue field   *)
(* (kr,res) of the valuation ring v has its two residue maps in              *)
(* x0_function_field_full kr N; iota carries them to x0_function_field k N.  *)
(* As the reduction red is onto k, iota is onto, so (w1, iota o r1) and      *)
(* (w2, iota o r2) are regular prolongations with residue field              *)
(* (x0_function_field k N, laurent_const k o red): the two charts            *)
(* (X0NQ_TUPLE_REGULAR_PROLONGATION). The first and the second reduction of  *)
(* a place of level N q are places of x0_function_field k N                  *)
(* (X0NQ_REDUCE_FST_PLACE, X0NQ_REDUCE_SND_PLACE); these three are theorems  *)
(* of FLT/mg_x0node_base3.ml. A supersingular place is                       *)
(* fixed by the square of Frobenius on places                                *)
(* (X0NQ_FROB_SQ_FIXES_SS_PLACES_GEOM), so a place over it is of neither     *)
(* strict type (X0NQ_NOT_STRICT_OF_REDUCE_FST_SS).                           *)
(*                                                                           *)
(* The attachment: for two regular prolongations (wa,ra), (wb,rb) of v with  *)
(* one residue field and an annulus (dom,t,q) whose parameter t lies in wa   *)
(* with residue of order 1 at a place x of the residue field, the annulus    *)
(* is attached to a chart of (wa,ra) at x as soon as the functions of wa     *)
(* and wb regular on dom have values in v there, and a function of wa and    *)
(* wb regular on dom with rb-residue 0 has ra-residue of positive order at   *)
(* x (CURVE_ANNULUS_ATTACHED_OF_PROLONGATION_PAIR). For a model the first    *)
(* is the value integrality law and the second the regularity law at the     *)
(* node pair (w, Frobenius w); this gives the two attachment statements      *)
(* (X0NQ_ANNULUS_ATTACHED_FST, X0NQ_ANNULUS_ATTACHED_SND).                   *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 12 theorems of this file is kept.    *)

let mg_x0node_attach_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0ss_cards.ml";;
type_invention_error := false;;
(* Priorities and flag as mg_x0node_uvmodel.ml set them at this place. *)
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
needs "Algebra/cohenmacaulay.ml";;
(* Priorities and flag as mg_x0node_uvmodel.ml set them at this place. *)
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
(* Priorities and flag as mg_x0node_uvmodel.ml set them at this place. *)
type_invention_error := false;;
(* Priorities and flag as mg_x0node_uvmodel.ml set them at this place. *)
type_invention_error := false;;
(* Priorities and flag as mg_x0node_uvmodel.ml set them at this place. *)
type_invention_error := false;;
(* Priorities and flag as mg_x0node_uvmodel.ml set them at this place. *)
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/ecssjperfect.ml";;
type_invention_error := false;;
needs "FLT/modcurve_frobssplaces.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_heckefinite.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckeprime.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phigenconj.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phigensum.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phigendesc.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_qcoeffwidth.ml";;
type_invention_error := false;;
needs "FLT/mf_sigmatransport.ml";;
type_invention_error := false;;
needs "FLT/mf_zcyclo.ml";;
type_invention_error := false;;
needs "FLT/mf_ellcurve.ml";;
type_invention_error := false;;
needs "FLT/mf_ecgroup.ml";;
type_invention_error := false;;
needs "FLT/mf_ecclass.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_fricke.ml";;
type_invention_error := false;;
needs "FLT/mf_wpqexp.ml";;
type_invention_error := false;;
needs "FLT/mf_levelnstruct.ml";;
type_invention_error := false;;
needs "FLT/mf_wptorsqn.ml";;
type_invention_error := false;;
needs "FLT/mf_heckemodp.ml";;
type_invention_error := false;;
needs "FLT/mf_heckealgred.ml";;
type_invention_error := false;;
needs "FLT/mf_heckealgeigen.ml";;
type_invention_error := false;;
needs "FLT/mf_heckeintegral.ml";;
type_invention_error := false;;
needs "FLT/mf_wptorspkg.ml";;
type_invention_error := false;;
needs "FLT/mf_frickeint.ml";;
type_invention_error := false;;
needs "FLT/mf_cyclorational.ml";;
type_invention_error := false;;
needs "FLT/mf_esinj.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_jqintegral.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqfield.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_unitseries.ml";;
type_invention_error := false;;
needs "FLT/mf_deltadiag.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_basechangefix.ml";;
type_invention_error := false;;
needs "FLT/modcurve_sharpmonic.ml";;
type_invention_error := false;;
needs "FLT/modcurve_unitseriesfield.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_unitseriesfull.ml";;
type_invention_error := false;;
needs "FLT/mg_x0node_base3.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/curvelocalplaces.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_affinebaseint.ml";;
type_invention_error := false;;
needs "FLT/valuationsuptop.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_jbarchart.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/fibremodelcentre.ml";;
type_invention_error := false;;
needs "FLT/fibremodelspplace.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/placespecredlevel.ml";;
type_invention_error := true;;

let mg_x0node_attach_saved_interface = !the_interface;;
prioritize_num();;
(* ------------------------------------------------------------------------- *)
(* The two reductions of a place of level N q; supersingular places          *)
(* ------------------------------------------------------------------------- *)

(* A supersingular place is fixed by the square of the Frobenius map on      *)
(* places.                                                                   *)
let X0NQ_FROB_SQ_FIXES_SS_PLACES_GEOM = prove
 (`!(k:A ring) N q w.
     field k /\ algebraically_closed_field k /\ ~(N = 0) /\ prime q /\
     ring_char k = q /\ ~(q divides N) /\ w IN ss_places q N k
     ==> frob_on_places_geom_level k q N (frob_on_places_geom_level k q N w) =
         w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `perfect_field (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_place ((k:A ring),x0_function_field k N) (laurent_const
      k) w /\ curve_place ((k:A ring),x0_function_field k N) (laurent_const k)
      (IMAGE (FST(arith_frob_c (k:A ring) q N)) w)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`;
       `w:((((1->num)->A)#((1->num)->A)->bool)->bool)`]
      ARITH_FROB_C_SMUL_MEM_SS_PLACES) THEN
    UNDISCH_TAC `(w:((((1->num)->A)#((1->num)->A)->bool)->bool)) IN ss_places q
        N (k:A ring)` THEN
    ASM_REWRITE_TAC[SS_PLACES; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`;
      `w:((((1->num)->A)#((1->num)->A)->bool)->bool)`]
    X0_SS_PLACES_FROB_SQ_FIXED) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; `IMAGE (FST(arith_frob_c (k:A
      ring) q N)) (w:((((1->num)->A)#((1->num)->A)->bool)->bool))`]
    ARITH_FROB_C_SMUL_EQ_FROB_ON_PLACES) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`;
      `w:((((1->num)->A)#((1->num)->A)->bool)->bool)`]
    ARITH_FROB_C_SMUL_EQ_FROB_ON_PLACES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag as they were.                   *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0node_attach_saved_interface;;
type_invention_error := mg_x0node_attach_saved_tie;;
