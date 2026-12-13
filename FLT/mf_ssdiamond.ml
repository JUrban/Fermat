(* ========================================================================= *)
(* Supersingular diamond at full level: a maximal ideal of the finite chart  *)
(* algebra over the supersingular places, with general lemmas on chart       *)
(* algebras, lying over and evaluation at rational places.                   *)
(* The library needs come first, then the work files.                        *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 7 theorems of this file are kept.    *)

needs "Multivariate/transcendentals.ml";;
needs "Algebra/flatness.ml";;
needs "Algebra/hopf.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Elliptic/ecdivisor.ml";;
needs "FLT/curveresidue.ml";;
needs "FLT/modcurve_x0.ml";;
needs "FLT/twochart.ml";;

let mf_ssdiamond_saved_interface = !the_interface;;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* General lemmas: rational independence, Laurent coefficient maps, chart    *)
(* algebras, lying over and evaluation at rational places                    *)
(* ------------------------------------------------------------------------- *)

(* Coefficient maps of Laurent series compose: mapping by h and then by h'   *)
(* is mapping by h' o h.                                                     *)
let LAURENT_COEFFMAP_COMPOSE = prove
 (`!(k:A ring) (k':B ring) (k'':C ring) (h:A->B) (h':B->C) z.
        field k /\ field k' /\ field k'' /\
        ring_homomorphism(k,k') h /\ ring_homomorphism(k',k'') h' /\
        z IN ring_carrier(laurent_field k)
        ==> laurent_coeffmap (k',k'') h' (laurent_coeffmap (k,k') h z) =
            laurent_coeffmap (k,k'') (h' o h) z`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[laurent_coeffmap] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `h:A->B`;
                 `z:((1->num)->A)#((1->num)->A)->bool`] LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[laurent_coeffmap; o_THM] THEN SIMP_TAC[]);;

(* The chart algebra of (r,f) h {j} is integral over every subring b of f    *)
(* that contains the image of h and j.                                       *)
let TWO_CHART_CHART_ALG_INTEGRAL_OVER = prove
 (`!r f (h:A->B) j b.
        ring_homomorphism(r,f) h /\ b subring_of f /\
        IMAGE h (ring_carrier r) SUBSET b /\ j IN b
        ==> !x. x IN ring_carrier(two_chart_chart_alg (r,f) h {j})
                ==> integral_element (subring_generated f b,f) I x`,
  let tc_inc = REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION in
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:B` THEN
  ABBREV_TAC `s1 = IMAGE (h:A->B) (ring_carrier r) UNION {j}` THEN
  SUBGOAL_THEN
   `ring_carrier(two_chart_chart_alg (r,f) (h:A->B) {j}) =
    {x | integral_element (subring_generated f s1,f) I x}`
  SUBST1_TAC THENL
   [EXPAND_TAC "s1" THEN REWRITE_TAC[two_chart_chart_alg] THEN
    MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN REWRITE_TAC[tc_inc];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`subring_generated f s1:B ring`;
                 `subring_generated f b:B ring`; `f:B ring`;
                 `I:B->B`; `I:B->B`; `x:B`] INTEGRAL_ELEMENT_INTERMEDIATE) THEN
  ASM_REWRITE_TAC[I_O_ID; tc_inc] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
  REWRITE_TAC[tc_inc; IMAGE_I] THEN
  MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
  EXPAND_TAC "s1" THEN ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A maximal ideal of the chart algebra over the supersingular places        *)
(* ------------------------------------------------------------------------- *)

the_interface := mf_ssdiamond_saved_interface;;
