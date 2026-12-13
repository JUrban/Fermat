(* ======================================================================= *)
(* Algebraic independence of the Weierstrass coefficients after a generic  *)
(* change of variables of the Tate curve over the Laurent field.           *)
(*                                                                         *)
(* MODULAR_ALGEBRAICINDEPENDENT_VARIABLECHANGE_TATELAURENT: for fields k   *)
(* and l and a ring homomorphism h from the Laurent field of k to l, if u, *)
(* r, s and t are four distinct elements of l that are algebraically       *)
(* independent over the Laurent field (via h), then the five coefficients  *)
(* b1, b2, b3, b4 and b6 of the curve obtained from the h-image of the     *)
(* Tate curve modular_tatelaurent k by the change of variables (u,r,s,t)   *)
(* are five distinct elements of l, algebraically independent over k (via  *)
(* h composed with laurent_const k).                                       *)
(*                                                                         *)
(* Route (transcendence count): u, r, s and t lie in the algebraic span    *)
(* over the Laurent field of the new coefficients (EC_COV_ALGEBRAIC_SPAN), *)
(* so four of the new coefficients are algebraically independent over the  *)
(* Laurent field; together with the image of the transcendental modular_jq *)
(* k, which is the j-invariant of the new curve (EC_COV_JINV), they give   *)
(* five elements independent over k inside the algebraic span over k of    *)
(* the five new coefficients, which are therefore independent themselves.  *)
(*                                                                         *)
(* General lemmas proved here: ALGEBRAIC_SPAN_ROOT_NONZERO_COEFF,          *)
(* ALGEBRAIC_SPAN_RING_CLOSED and ALGEBRAIC_SPAN_ROOT_QUARTIC (closure     *)
(* properties of the algebraic span), EC_COV_B6, EC_COV_ALGEBRAIC_SPAN and *)
(* EC_C4_MAP (facts on Weierstrass coefficients),                          *)
(* ALGEBRAICALLY_INDEPENDENT_SPAN_CARD_LE and                              *)
(* ALGEBRAICALLY_INDEPENDENT_OF_SPAN_CARD_GE (short transports of the      *)
(* Library/matroids.ml lemmas MATROID_CHOOSE_SUBSET,                       *)
(* MATROID_DIM_GE_CARD_GEN and MATROID_DIM_SPAN to the algebraic span),    *)
(* and CARD_LE_5 (as CARD_LE_4 of sets.ml).                                *)
(* ======================================================================= *)
(* Pruned for this repository: 1 of the 10 theorems of this file is kept.    *)

needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Multivariate/gamma.ml";;
needs "Library/modules.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/completion.ml";;
needs "Library/vectorspaces.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/kahler.ml";;
needs "Library/group_cohomology.ml";;
needs "Library/pidmodules.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/representations.ml";;
needs "Elliptic/polytop.ml";;
needs "Elliptic/ratheight.ml";;
needs "Elliptic/echeight.ml";;
needs "Elliptic/hasse.ml";;
needs "Elliptic/eccomp.ml";;
needs "Elliptic/ecend.ml";;
needs "Elliptic/qheight.ml";;
needs "Elliptic/ecqheight.ml";;
needs "Elliptic/canheight.ml";;
needs "Elliptic/ectors.ml";;
needs "Elliptic/ecweil.ml";;
needs "Elliptic/ecdivisor.ml";;
needs "Elliptic/diophantine.ml";;
needs "Elliptic/nfdioph.ml";;
needs "Elliptic/nfheight.ml";;
needs "Elliptic/ecisog.ml";;
needs "Elliptic/mordell.ml";;
needs "Elliptic/nagell.ml";;
needs "Elliptic/flt4.ml";;
needs "Elliptic/ecreduce.ml";;
needs "Elliptic/congruent.ml";;
needs "Elliptic/eisenstein.ml";;
needs "Elliptic/flt3.ml";;
needs "Elliptic/euler.ml";;
needs "Elliptic/eds.ml";;
needs "Elliptic/mwheight.ml";;
needs "Elliptic/descent2.ml";;
needs "Elliptic/posdef.ml";;
needs "Elliptic/descent3.ml";;
needs "Elliptic/ecrank.ml";;
needs "Elliptic/ectorsion.ml";;
needs "Elliptic/mordellweil.ml";;
needs "Elliptic/nfmw.ml";;
needs "Elliptic/nfcanheight.ml";;
needs "Elliptic/edsval.ml";;
needs "Elliptic/frey.ml";;
needs "Elliptic/minimal.ml";;
needs "Elliptic/mordell3.ml";;
needs "Elliptic/sylvester.ml";;
needs "Elliptic/kodaira.ml";;
needs "Elliptic/nfreduce.ml";;
needs "Algebra/powseries.ml";;
needs "Elliptic/formalgroup.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Elliptic/ectatepar.ml";;
needs "Elliptic/ecaddlaws.ml";;
needs "Elliptic/ectateseries.ml";;
needs "Library/agm.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "Library/matroids.ml";;
needs "Library/fieldtheory.ml";;
needs "Elliptic/ecmorph.ml";;
needs "FLT/laurentfield.ml";;
needs "FLT/modcurve_laurent.ml";;
needs "FLT/modcurve_eisen4.ml";;
needs "FLT/modcurve_tateformal.ml";;
needs "FLT/modcurve_jq.ml";;
needs "FLT/modcurve_tatej.ml";;

let modcurve_tatealgindep_saved_interface = !the_interface;;
prioritize_real();;

let EC_C4_MAP = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6.
        ring_homomorphism(k,k') h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> ec_c4(k',h a1,h a2,h a3,h a4,h a6) =
            h(ec_c4(k,a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  REWRITE_TAC[ec_c4; ec_b2; ec_b4] THEN
  FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []));;

the_interface := modcurve_tatealgindep_saved_interface;;
