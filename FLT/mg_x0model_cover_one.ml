(* ========================================================================= *)
(* GOOD REDUCTION OF X_0(N) AT A PRIME q NOT DIVIDING N: A COVERING WITH     *)
(* ONE CHART.                                                                *)
(*                                                                           *)
(* Let k0 be an algebraically closed field algebraic over the rationals      *)
(* through hq, with a valuation ring v over the prime q, residue field k     *)
(* through red, and an absolute value abv with unit ball v. The function     *)
(* field of X_0(N) over k0 is modular_function_field_bar k0 hq N, and over   *)
(* k it is x0_function_field k N. The chart is the localized modular ring    *)
(* with the reduction of coefficients,                                       *)
(*                                                                           *)
(*   modular_localized (k0,k) v red N,   modular_red_loc_hom (k0,k) v red N, *)
(*                                                                           *)
(* which is a regular prolongation of v (FLT/mg_x0model_gauss.ml).           *)
(*                                                                           *)
(*   X0N_COVERING_ONE: for q not dividing N there is a place specialization  *)
(*   (sp,sppic) of the level N at q for which this chart, on ALL places of   *)
(*   the curve over k0 and with the place map sp, is a covering with one     *)
(*   component (curve_one_component_covering of FLT/mg_cover_one.ml):        *)
(*   X_0(N) has good reduction at q, and the reduction is X_0(N) over k.     *)
(*                                                                           *)
(* X0N_COVERING_ONE_EXISTS is the same with the chart under an existential   *)
(* quantifier. The chart is named in the first form because a regular        *)
(* prolongation of v with this residue field is not unique: a statement on   *)
(* the maps from X_0(N q) to X_0(N) has to speak of the same chart.          *)
(*                                                                           *)
(* How the proof goes. A regular prolongation with a place map is a covering *)
(* with one component as soon as it has the degree law, a coordinate over    *)
(* every place of the residue curve, and equal genera (FLT/                  *)
(* mg_cover_one_laws.ml).                                                    *)
(*  1. X0N_RESIDUE_CURVE of FLT/mg_x0n_reduction.ml: the residue curve       *)
(*     x0_function_field k N over the image of the constants of v, with the  *)
(*     genus and the places it has over k.                                   *)
(*  2. X0N_DEGREE_LAW_OF_REDUCES_DIVISORS: a place map that reduces          *)
(*     principal divisors has the degree law. X0N_COORDINATE_OF_HAS_         *)
(*     COORDINATES: a place map with coordinates has the coordinate.         *)
(*  3. X0N_COVERING_ONE_OF_COORDINATES, X0N_COVERING_ONE_OF_LAWS: the        *)
(*     covering for ANY place map with these two laws, from the degree       *)
(*     dedekind_psi N of x0_function_field k N over k(j) and the equality of *)
(*     the genera. No prime occurs in them.                                  *)
(*  4. X0N_BASE_FACTS of FLT/mg_x0n_reduction.ml: the base (the map          *)
(*     from the rationals is a ring homomorphism, v a valuation ring, k      *)
(*     algebraically closed of characteristic q, N not 0 in k).              *)
(*  5. X0N_COVERING_ONE: there is a place map that reduces divisors          *)
(*     (X0N_PLACE_MAP_EXISTS); every such map is a place specialization      *)
(*     (X0N_PLACE_SPECIALIZATION) and, with the chart, a covering with one   *)
(*     component (X0N_PLACE_MAP_COVERING): FLT/mg_x0n_reduction.ml,          *)
(*     FLT/mg_x0n_laws.ml.                                                   *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 6 theorems of this file are kept.    *)

let mg_x0model_cover_one_saved_tie = !type_invention_error;;
(* The needs lines. The covering vocabulary comes first: its files of        *)
(* glued curves use the name places as a variable and must be read before    *)
(* ANT/number_field_places.ml, which the files of the model bring. After the *)
(* files of the model come the homes of the theorems of the tree that the    *)
(* proofs cite, each file read under the numeral priorities of its own fresh *)
(* load.                                                                     *)
type_invention_error := false;;
needs "FLT/mg_cover_one_laws.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_defs.ml";;
needs "FLT/mg_x0model_chartbase.ml";;
(* Priorities and flag as mg_fibremodel_pifin_coeffred.ml set them here. *)
let mg_x0model_cover_one_saved_tie_1 = !type_invention_error;;
type_invention_error := false;;
needs "FLT/fibremodelpifin_state.ml";;
(* Priorities and flag as mg_fibremodel_pifin_coeffred.ml set them here. *)
type_invention_error := mg_x0model_cover_one_saved_tie_1;;
needs "FLT/modcurve_jbarchart.ml";;
needs "FLT/fibremodelcentre.ml";;
needs "FLT/fibremodelspplace.ml";;
needs "FLT/modcurve_fmbasics.ml";;
needs "FLT/modcurve_cosetslice.ml";;
needs "FLT/modcurve_gaussvaluation.ml";;
needs "FLT/modcurve_affinebaseinfcoeffs_state.ml";;
needs "FLT/fibremodelpiinf_state.ml";;
needs "FLT/modcurve_relfinrankpsi.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_assembly.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_laws.ml";;
needs "FLT/mg_x0inst_charts.ml";;
needs "Library/agm.ml";;
needs "Library/agm.ml";;
needs "Library/agm.ml";;
needs "Library/agm.ml";;
needs "Library/agm.ml";;
type_invention_error := false;;
needs "FLT/mg_genus_level.ml";;
type_invention_error := false;;
needs "FLT/modcurve_relfinrankpsi.ml";;
type_invention_error := false;;
needs "FLT/modcurve_fullcpsi.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mg_modpoly_symmetric.ml";;
type_invention_error := false;;
needs "Library/agm.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_heckefinite.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_charpredval.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_charpredinv.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_relrank.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_degreebc.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_fieldgen.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_unitseries.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_eqfull.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "Library/agm.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modredlockernelinv.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_fmbasics.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_gauss.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curvegoodred.ml";;
type_invention_error := false;;
needs "FLT/curvebcdivisible.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "100/green.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curvefinitefield.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curveconstlspace.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curveconstfibre.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curveconstgenus.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curveconstdescent.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/curvepathintegral.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curvefrobfixed.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curvefrobendo.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/curvefrobdivisor.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curvepic0finite.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/modcurve_ffbar.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_eqfullchar0.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modffbarc.ml";;
type_invention_error := false;;
needs "FLT/modcurve_ssuniformiser.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqnsep.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/curveannulusabv.ml";;
type_invention_error := false;;
needs "FLT/ssplacesfinite.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckeprime.ml";;
type_invention_error := false;;
needs "FLT/fibremodelspplace.ml";;
type_invention_error := false;;
needs "FLT/modcurve_spplacejpole_state.ml";;
type_invention_error := false;;
needs "Library/agm.ml";;
type_invention_error := false;;
needs "FLT/mg_x0n_laws.ml";;
type_invention_error := true;;

let mg_x0model_cover_one_saved_interface = !the_interface;;
prioritize_num();;
(* ------------------------------------------------------------------------- *)
(* Instantiations by the names of the variables of the goal (a string of     *)
(* digits stands for that numeral).                                          *)
(* ------------------------------------------------------------------------- *)

let xc_var ((asl,w):goal) (s:string) =
  if s <> "" && forall (fun c -> mem c (explode "0123456789")) (explode s)
  then mk_small_numeral(int_of_string s) else
  let fvs = freesl (w::map (concl o snd) asl) in
  try find (fun x -> fst(dest_var x) = s) fvs
  with Failure _ -> failwith("xc_var: no variable " ^ s);;

let (XC_SPECL_TAC:string list -> thm -> tactic) =
  fun l th gl -> MP_TAC(ISPECL (map (xc_var gl) l) th) gl;;

(* ========================================================================= *)
(* 1. THE RESIDUE CURVE IN THE PRESENTATION OF A COVERING.                   *)
(* ========================================================================= *)

(* ========================================================================= *)
(* 2. THE LAWS OF A PLACE MAP AS THE DEGREE LAW AND THE COORDINATES.         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A place map that reduces divisors satisfies the degree law of the chart   *)
(* of the localized modular ring: the orders of g at the places over y add   *)
(* up to the order of the reduction of g at y.                               *)
(* ------------------------------------------------------------------------- *)

let X0N_DEGREE_LAW_OF_REDUCES_DIVISORS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N v (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) g y.
        curve_has_principal_divisors
         (k0,modular_function_field_bar k0 hq N) (laurent_const k0) /\
        place_spec_reduces_divisors k k0 hq N v red sp /\
        g IN ring_carrier(modular_function_field_bar k0 hq N) /\
        ~(g = ring_0(modular_function_field_bar k0 hq N)) /\
        g IN modular_localized (k0,k) v red N /\
        modular_red_loc_hom (k0,k) v red N g IN
        ring_carrier(x0_function_field k N) /\
        ~(modular_red_loc_hom (k0,k) v red N g =
          ring_0(x0_function_field k N)) /\
        curve_place (k,x0_function_field k N) (laurent_const k) y
        ==> isum {P | curve_place (k0,modular_function_field_bar k0 hq N)
                                  (laurent_const k0) P /\
                      sp P = y /\
                      ~(curve_ord (modular_function_field_bar k0 hq N) P g =
                        &0)}
                 (\P. curve_ord (modular_function_field_bar k0 hq N) P g) =
            curve_ord (x0_function_field k N) y
                      (modular_red_loc_hom (k0,k) v red N g)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "pd rd gc gz gw rc rz py" THEN
  USE_THEN "pd" (MP_TAC o SPEC `g:((1->num)->B)#((1->num)->B)->bool` o
    GEN_REWRITE_RULE I [curve_has_principal_divisors]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`
   (CONJUNCTS_THEN2 (LABEL_TAC "dg")
     (CONJUNCTS_THEN2 (LABEL_TAC "dc") (K ALL_TAC)))) THEN
  USE_THEN "rd" (MP_TAC o SPECL
   [`g:((1->num)->B)#((1->num)->B)->bool`;
    `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`] o
    GEN_REWRITE_RULE I [PLACE_SPEC_REDUCES_DIVISORS]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[DEST_FRAG_EXTEND_FRAG_OF_O] THEN CONV_TAC SYM_CONV THEN
  SUBGOAL_THEN
   `{x | x IN frag_support
              (D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag) /\
         (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
             ((((1->num)->A)#((1->num)->A)->bool)->bool)) x = y} =
    {P | curve_place (k0,modular_function_field_bar k0 hq N)
                     (laurent_const k0) P /\
         sp P = y /\
         ~(curve_ord (modular_function_field_bar k0 hq N) P g = &0)}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; frag_support] THEN
    X_GEN_TAC `P:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    ASM_CASES_TAC
     `curve_place (k0,modular_function_field_bar k0 hq N)
                  (laurent_const (k0:B ring)) P`
    THENL
     [ASM_SIMP_TAC[] THEN CONV_TAC TAUT;
      ASM_REWRITE_TAC[] THEN
      USE_THEN "dg" MP_TAC THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET; frag_support] THEN
      DISCH_THEN(MP_TAC o SPEC
       `P:(((1->num)->B)#((1->num)->B)->bool)->bool`) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A place map with coordinates has, over every place y, a function of the   *)
(* localized ring that is regular at the places over y and whose reduction   *)
(* has order 1 at y.                                                         *)
(* ------------------------------------------------------------------------- *)

let X0N_COORDINATE_OF_HAS_COORDINATES = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N v (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) y.
        field_extension (k0,modular_function_field_bar k0 hq N)
                        (laurent_const k0) /\
        valuation_subring k0 v /\ IMAGE red v = ring_carrier k /\
        regular_prolongation
         (k0,modular_function_field_bar k0 hq N) (laurent_const k0) v
         (x0_function_field k N,laurent_const k o red)
         (modular_localized (k0,k) v red N,
          modular_red_loc_hom (k0,k) v red N) /\
        place_spec_has_coordinates k k0 hq N v red sp /\
        curve_place (k,x0_function_field k N) (laurent_const k) y
        ==> ?z. z IN modular_localized (k0,k) v red N /\
                curve_ord (x0_function_field k N) y
                          (modular_red_loc_hom (k0,k) v red N z) = &1 /\
                (!P. curve_place (k0,modular_function_field_bar k0 hq N)
                                 (laurent_const k0) P /\
                     sp P = y
                     ==> z IN P)`,
  REPEAT GEN_TAC THEN INTRO_TAC "fe vs im rp hc py" THEN
  USE_THEN "hc" (MP_TAC o
    SPEC `y:(((1->num)->A)#((1->num)->A)->bool)->bool` o
    GEN_REWRITE_RULE I [PLACE_SPEC_HAS_COORDINATES]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:((1->num)->B)#((1->num)->B)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "tc") (CONJUNCTS_THEN2 (LABEL_TAC "tw")
     (CONJUNCTS_THEN2 (LABEL_TAC "tr")
       (CONJUNCTS_THEN2 (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)
         (LABEL_TAC "tu")))))) THEN
  SUBGOAL_THEN `?a0:B. a0 IN v /\ (red:B->A) a0 = c` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(c:A) IN ring_carrier k` THEN
    USE_THEN "im" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
    `laurent_const (k0:B ring)`; `v:B->bool`;
    `x0_function_field (k:A ring) N`; `laurent_const k o (red:B->A)`;
    `modular_localized (k0,k) v (red:B->A) N`;
    `modular_red_loc_hom (k0,k) v (red:B->A) N`]
   CHART_FIBRE_REGPRO_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
    `laurent_const (k0:B ring)`; `v:B->bool`;
    `x0_function_field (k:A ring) N`; `laurent_const k o (red:B->A)`;
    `modular_localized (k0,k) v (red:B->A) N`;
    `modular_red_loc_hom (k0,k) v (red:B->A) N`]
   CHART_FIBRE_REGPRO_CONST) THEN
  ASM_REWRITE_TAC[o_THM] THEN
  DISCH_THEN(LABEL_TAC "cv" o CONJUNCT1) THEN
  USE_THEN "cv" (MP_TAC o SPEC `a0:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  EXISTS_TAC
   `ring_sub (modular_function_field_bar (k0:B ring) hq N) t
             (laurent_const k0 a0)` THEN
  ASM_SIMP_TAC[] THEN
  X_GEN_TAC `P:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN STRIP_TAC THEN
  USE_THEN "tu" (MP_TAC o
    SPEC `P:(((1->num)->B)#((1->num)->B)->bool)->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
    `laurent_const (k0:B ring)`;
    `P:(((1->num)->B)#((1->num)->B)->bool)->bool`] CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `laurent_const (k0:B ring) a IN P /\ laurent_const k0 a0 IN P`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN P
        ==> x IN ring_carrier(modular_function_field_bar (k0:B ring) hq N)`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (modular_function_field_bar (k0:B ring) hq N) t
             (laurent_const k0 a) IN P`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
      `laurent_const (k0:B ring)`;
      `P:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `ring_sub (modular_function_field_bar (k0:B ring) hq N) t
                (laurent_const k0 a)`]
     CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_SIMP_TAC[RING_SUB; INT_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:((1->num)->B)#((1->num)->B)->bool) IN P` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `t = ring_add (modular_function_field_bar (k0:B ring) hq N)
            (ring_sub (modular_function_field_bar k0 hq N) t
                      (laurent_const k0 a))
            (laurent_const k0 a)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL
       [`modular_function_field_bar (k0:B ring) hq N`;
        `t:((1->num)->B)#((1->num)->B)->bool`;
        `laurent_const (k0:B ring) a`]
       (RING_RULE
        `!(L:X ring) x y.
            x IN ring_carrier L /\ y IN ring_carrier L
            ==> x = ring_add L (ring_sub L x y) y`)) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 3. THE COVERING WITH ONE COMPONENT FROM THE LAWS OF A PLACE MAP.          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For ANY map sp of the places of X_0(N) over k0 to the places of X_0(N)    *)
(* over the residue field k that reduces divisors and has a coordinate over  *)
(* every place (a function of the localized ring, regular at the places      *)
(* over it, with reduction of order 1), the localized modular ring with sp   *)
(* on all places is a covering with one component, when x0_function_field    *)
(* k N has degree dedekind_psi N over k(j) and the two genera agree. No      *)
(* prime occurs: both inputs hold when the residue characteristic does not   *)
(* divide N.                                                                 *)
(* ------------------------------------------------------------------------- *)

let X0N_COVERING_ONE_OF_COORDINATES = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N v (red:B->A) abv
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)).
        field k0 /\ algebraically_closed_field k0 /\
        ring_homomorphism(rational_field,k0) hq /\ ~(N = 0) /\
        valuation_subring k0 v /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        IMAGE red v = ring_carrier k /\
        (!a. a IN v ==> (red a = ring_0 k <=>
                         a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        absolute_value k0 abv /\
        (!a. a IN ring_carrier k0 ==> (a IN v <=> abv a <= &1)) /\
        extension_degree
         (subfield_generated (laurent_field k)
           (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
          x0_function_field k N) I = dedekind_psi N /\
        curve_genus (k,x0_function_field k N) (laurent_const k) =
        curve_genus (k0,modular_function_field_bar k0 hq N)
                    (laurent_const k0) /\
        (!w. curve_place (k0,modular_function_field_bar k0 hq N)
                         (laurent_const k0) w
             ==> curve_place (k,x0_function_field k N) (laurent_const k)
                             (sp w)) /\
        place_spec_reduces_divisors k k0 hq N v red sp /\
        (!y. curve_place (k,x0_function_field k N) (laurent_const k) y
             ==> ?z. z IN modular_localized (k0,k) v red N /\
                     curve_ord (x0_function_field k N) y
                       (modular_red_loc_hom (k0,k) v red N z) = &1 /\
                     (!P. curve_place (k0,modular_function_field_bar k0 hq N)
                                      (laurent_const k0) P /\
                          sp P = y
                          ==> z IN P))
        ==> curve_one_component_covering
              (k0,modular_function_field_bar k0 hq N) (laurent_const k0)
              (v,abv) (x0_function_field k N,laurent_const k o red)
              (modular_localized (k0,k) v red N,
               modular_red_loc_hom (k0,k) v red N)
              ({W | curve_place (k0,modular_function_field_bar k0 hq N)
                                (laurent_const k0) W},sp)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 ac hh nz vs fk hr im ker av ub dj ge pl rd hc" THEN
  SUBGOAL_THEN `algebraically_closed_field (k:A ring)` (LABEL_TAC "ack") THENL
   [MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `k:A ring`; `red:B->A`]
      VALUATION_SUBRING_RESIDUE_ALGCLOSED) THEN
    ASM_REWRITE_TAC[SUBFIELD_GENERATED_RING_CARRIER];
    ALL_TAC] THEN
  (* the field of the level over k0 *)
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "fe") THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
    CURVE_OVER_MODULAR_FUNCTION_FIELD_BAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "co") THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
    MODULAR_FUNCTION_FIELD_BAR_TRANSCENDENTAL_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "tr") THEN
  SUBGOAL_THEN
   `finitely_generated_extension
     (k0:B ring,modular_function_field_bar k0 hq N) (laurent_const k0)`
  (LABEL_TAC "fg") THENL
   [USE_THEN "tr" MP_TAC THEN REWRITE_TAC[transcendental_over] THEN
    STRIP_TAC THEN MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN
    EXISTS_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
    MODULAR_FUNCTION_FIELD_BAR_PRINCIPAL_DIVISORS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "pd") THEN
  (* the regular prolongation *)
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `v:B->bool`; `red:B->A`]
   X0N_GAUSS_REGULAR_PROLONGATION_BAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "rp") THEN
  (* the residue curve in the presentation *)
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
    `laurent_const (k0:B ring)`; `N:num`; `v:B->bool`; `red:B->A`;
    `modular_localized (k0,k) v (red:B->A) N`;
    `modular_red_loc_hom (k0,k) v (red:B->A) N`] X0N_RESIDUE_CURVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rc") (CONJUNCTS_THEN2
   (LABEL_TAC "rf") (CONJUNCTS_THEN2 (LABEL_TAC "rg") (LABEL_TAC "rpl")))) THEN
  MATCH_MP_TAC CURVE_ONE_COMPONENT_COVERING_OF_DEGREE_LAW THEN
  ASM_REWRITE_TAC[] THEN
  (* the degree law (the coordinates are an antecedent) *)
  MAP_EVERY X_GEN_TAC
   [`g:((1->num)->B)#((1->num)->B)->bool`;
    `y:(((1->num)->A)#((1->num)->A)->bool)->bool`] THEN
  STRIP_TAC THEN MATCH_MP_TAC X0N_DEGREE_LAW_OF_REDUCES_DIVISORS THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
    `laurent_const (k0:B ring)`; `v:B->bool`;
    `x0_function_field (k:A ring) N`; `laurent_const k o (red:B->A)`;
    `modular_localized (k0,k) v (red:B->A) N`;
    `modular_red_loc_hom (k0,k) v (red:B->A) N`]
   CHART_FIBRE_REGPRO_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `g:((1->num)->B)#((1->num)->B)->bool`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
    `laurent_const (k0:B ring)`; `v:B->bool`;
    `x0_function_field (k:A ring) N`; `laurent_const k o (red:B->A)`;
    `modular_localized (k0,k) v (red:B->A) N`;
    `modular_red_loc_hom (k0,k) v (red:B->A) N`]
   CHART_FIBRE_REGPRO_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* The same from the coordinates of the place map in the form of the model   *)
(* of X_0(N q).                                                              *)
let X0N_COVERING_ONE_OF_LAWS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N v (red:B->A) abv
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)).
        field k0 /\ algebraically_closed_field k0 /\
        ring_homomorphism(rational_field,k0) hq /\ ~(N = 0) /\
        valuation_subring k0 v /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        IMAGE red v = ring_carrier k /\
        (!a. a IN v ==> (red a = ring_0 k <=>
                         a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        absolute_value k0 abv /\
        (!a. a IN ring_carrier k0 ==> (a IN v <=> abv a <= &1)) /\
        extension_degree
         (subfield_generated (laurent_field k)
           (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
          x0_function_field k N) I = dedekind_psi N /\
        curve_genus (k,x0_function_field k N) (laurent_const k) =
        curve_genus (k0,modular_function_field_bar k0 hq N)
                    (laurent_const k0) /\
        (!w. curve_place (k0,modular_function_field_bar k0 hq N)
                         (laurent_const k0) w
             ==> curve_place (k,x0_function_field k N) (laurent_const k)
                             (sp w)) /\
        place_spec_reduces_divisors k k0 hq N v red sp /\
        place_spec_has_coordinates k k0 hq N v red sp
        ==> curve_one_component_covering
              (k0,modular_function_field_bar k0 hq N) (laurent_const k0)
              (v,abv) (x0_function_field k N,laurent_const k o red)
              (modular_localized (k0,k) v red N,
               modular_red_loc_hom (k0,k) v red N)
              ({W | curve_place (k0,modular_function_field_bar k0 hq N)
                                (laurent_const k0) W},sp)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 ac hh nz vs fk hr im ker av ub dj ge pl rd hc" THEN
  MATCH_MP_TAC X0N_COVERING_ONE_OF_COORDINATES THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:(((1->num)->A)#((1->num)->A)->bool)->bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC X0N_COORDINATE_OF_HAS_COORDINATES THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_FUNCTION_FIELD_BAR_EXTENSION THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC X0N_GAUSS_REGULAR_PROLONGATION_BAR THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* 4. THE CURVE X_0(N) AT A PRIME q NOT DIVIDING N.                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The covering with one chart. For a prime q not dividing N the curve       *)
(* X_0(N) has a place specialization at q for which the localized modular    *)
(* ring, with the reduction of coefficients, is a covering with one          *)
(* component on all places: good reduction of X_0(N) at q. The place map     *)
(* is a map of the places of the curve over k0 to the places of the curve    *)
(* over k that reduces divisors: it exists, and every such map is a place    *)
(* specialization and a covering.                                            *)
(* ------------------------------------------------------------------------- *)

let X0N_COVERING_ONE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
        ~(q divides N) /\ valuation_lies_over k0 (v,m) q /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        IMAGE red v = ring_carrier k /\
        (!a. a IN v ==> (red a = ring_0 k <=>
                         a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        absolute_value k0 abv /\
        (!a. a IN ring_carrier k0 ==> (a IN v <=> abv a <= &1))
        ==> ?(sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
                 ((((1->num)->A)#((1->num)->A)->bool)->bool)) sppic.
              place_specialization k k0 hq N q v m red sp sppic /\
              curve_one_component_covering
               (k0,modular_function_field_bar k0 hq N) (laurent_const k0)
               (v,abv) (x0_function_field k N,laurent_const k o red)
               (modular_localized (k0,k) v red N,
                modular_red_loc_hom (k0,k) v red N)
               ({W | curve_place (k0,modular_function_field_bar k0 hq N)
                                 (laurent_const k0) W},sp)`,
  let spv =
   `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
       ((((1->num)->A)#((1->num)->A)->bool)->bool)`
  and scv =
   `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`
  and base =
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `m:B->bool`; `red:B->A`] in
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 ac alg pq nz qn vl fk hr im ker av ab" THEN
  MP_TAC(ISPECL base X0N_BASE_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "hh" o CONJUNCT1)] THEN
  (* the two degeneracy maps are integral *)
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    HECKE_INPUTS_ALL_TRANSPOSE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "ha" (CONJUNCT1 th) THEN
    LABEL_TAC "hb" (CONJUNCT1(CONJUNCT2 th))) THEN
  (* a place map that reduces divisors *)
  MP_TAC(ISPECL base X0N_PLACE_MAP_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN spv
   (CONJUNCTS_THEN2 (LABEL_TAC "ty") (LABEL_TAC "dv"))) THEN
  (* it is a place specialization *)
  MP_TAC(ISPECL (base @ [spv]) X0N_PLACE_SPECIALIZATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN scv (LABEL_TAC "ps")) THEN
  MAP_EVERY EXISTS_TAC [spv; scv] THEN
  CONJ_TAC THENL [USE_THEN "ps" ACCEPT_TAC; ALL_TAC] THEN
  (* and, with the chart, a covering with one component *)
  MP_TAC(ISPECL (base @ [`abv:B->real`; spv]) X0N_PLACE_MAP_COVERING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0model_cover_one_saved_interface;;
type_invention_error := mg_x0model_cover_one_saved_tie;;
