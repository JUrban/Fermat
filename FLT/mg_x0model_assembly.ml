(* ========================================================================= *)
(* The model of X_0(N q) at a prime q not dividing N: the laws of a          *)
(* prolongation tuple over a place specialization that reduces divisors.     *)
(*                                                                           *)
(* k0 is an algebraic closure of the rationals, v a valuation ring of k0     *)
(* over q with residue map red onto a field k of characteristic q, and       *)
(* (kr,res) any presentation of the residue field of v. A prolongation       *)
(* tuple (redbar,iota,(w1,r1),(w2,r2)) (FLT/modcurve_prolongtuple.ml)        *)
(* consists of two regular prolongations of v to the function field of       *)
(* level N q over k0, exchanged by the Atkin-Lehner involution, with residue *)
(* field the function field of level N.                                      *)
(*                                                                           *)
(* The file proves, in this order:                                           *)
(*  - the transport of the divisor law and of the cusp law along the         *)
(*    Atkin-Lehner involution, hence that the first divisor law and the      *)
(*    cusp law at infinity make a tuple a model                              *)
(*    (X0NQ_IS_MODEL_OF_DIVISOR_LAW_FST_OF_CUSP_LAW_INFTY);                  *)
(*  - the tuple itself (X0NQ_TUPLE_EXISTS): the first prolongation is the    *)
(*    ring of the fractions of series with coefficients in v, whose ring is  *)
(*    the localized modular ring, the second its transport;                  *)
(*  - the order law at the places fixed by the square of Frobenius           *)
(*    (X0NQ_ORDER_LAW_FIXED), from the reduction of the norm along the       *)
(*    first map of level N;                                                  *)
(*  - for the regularity law over a place specialization that reduces        *)
(*    divisors (FLT/mg_x0model_laws.ml): the statement on the orders         *)
(*    of the residues at the ordinary places fixed by the square of          *)
(*    Frobenius, written out as a term, and the tactics of the two clauses   *)
(*    of the law.                                                            *)
(* The reduction of divisors under the place map, the sum law of a tuple     *)
(* and the lemmas on the Atkin-Lehner involution are those of                *)
(* FLT/mg_x0model_sumlaw.ml and FLT/mg_x0model_atkinlehner.ml.               *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 16 theorems of this file are kept.  *)

let mg_x0model_assembly_saved_tie = !type_invention_error;;
(* Some of the needs lines below stand only for the order of the load: with  *)
(* the calls of prioritize_ in front of them they make every file be read    *)
(* under an order of the numeral priorities under which it has been read     *)
(* before.                                                                   *)
type_invention_error := false;;
needs "FLT/mg_x0model_normred.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_localized.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_strict_lib.ml";;
needs "FLT/mg_x0model_chartbase.ml";;
(* Priorities and flag as mg_fibremodel_pifin_coeffred.ml set them here. *)
let mg_x0model_assembly_saved_tie_1 = !type_invention_error;;
type_invention_error := false;;
needs "FLT/fibremodelpifin_state.ml";;
(* Priorities and flag as mg_fibremodel_pifin_coeffred.ml set them here. *)
type_invention_error := mg_x0model_assembly_saved_tie_1;;
prioritize_real();;
prioritize_num();;
needs "FLT/modcurve_valltonefin_state.ml";;
(* Priorities and flag as mg_x0bar_value_maximal_inf.ml set them here. *)
let mg_x0model_assembly_saved_tie_2 = !type_invention_error;;
type_invention_error := false;;
needs "FLT/modcurve_valltoneinf.ml";;
(* Priorities and flag as mg_x0bar_value_maximal_inf.ml set them here. *)
type_invention_error := mg_x0model_assembly_saved_tie_2;;
needs "FLT/mg_x0model_galois_state.ml";;
needs "FLT/fibremodelpiinf_state.ml";;
type_invention_error := false;;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
needs "Library/agm.ml";;
needs "FLT/modcurve_spplaceord_state.ml";;
type_invention_error := false;;
(* Priorities and flag as mg_x0model_spdiv.ml set them at this place. *)
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "FLT/modffbarc.ml";;
(* Priorities and flag as mg_x0model_spdiv.ml set them at this place. *)
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
needs "FLT/mg_x0moduli_velured.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
needs "FLT/padics_state.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
needs "FLT/mg_x0ss_cards.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_nodevalue.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_nodejoin.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
needs "FLT/mg_x0model_cuspunit.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "FLT/mg_x0model_cusps.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_cusps_al.ml";;
type_invention_error := false;;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
needs "Library/agm.ml";;
type_invention_error := false;;
needs "Library/agm.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
needs "FLT/mfbarcoeff.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
needs "Library/agm.ml";;
(* Priorities and flag as in mg_x0node_jring_base.ml and 1 more file. *)
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_x0model_d1.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mg_x0model_atkinlehner_legs.ml";;
type_invention_error := false;;
needs "FLT/mg_x0bar_prolongation_exists.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
needs "Library/agm.ml";;
needs "FLT/curvebcliesover.ml";;
needs "FLT/curveconstfieldext.ml";;
needs "Library/agm.ml";;
needs "Library/agm.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_d2.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "Library/dickson.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_nebentypus.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/qbarminkowski.ml";;
type_invention_error := false;;
needs "FLT/qbarclosure.ml";;
type_invention_error := false;;
needs "FLT/ltlift.ml";;
type_invention_error := false;;
needs "FLT/ltgalois.ml";;
type_invention_error := false;;
needs "FLT/galrepmatrix2.ml";;
type_invention_error := false;;
needs "FLT/ltcond.ml";;
type_invention_error := false;;
needs "FLT/eigenchar.ml";;
type_invention_error := false;;
needs "FLT/commoneigen.ml";;
type_invention_error := false;;
needs "FLT/dsreseigen.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_heckefinite.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckeprime.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqnsep.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/ratfuncreduction.ml";;
type_invention_error := false;;
needs "FLT/ratfuncordinfty.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/curvebcreduction.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "100/green.ml";;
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
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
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
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_ffbar.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curveweilrec.ml";;
type_invention_error := false;;
needs "FLT/curvepic0.ml";;
type_invention_error := false;;
needs "FLT/curvekummergcd.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/curveweilpair.ml";;
type_invention_error := false;;
needs "FLT/curvetatepair.ml";;
type_invention_error := false;;
needs "FLT/curvetaterank.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_jzerotate.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "Elliptic/diophantine.ml";;
type_invention_error := false;;
needs "Elliptic/nfdioph.ml";;
type_invention_error := false;;
needs "Elliptic/nfheight.ml";;
type_invention_error := false;;
needs "Elliptic/descent2.ml";;
type_invention_error := false;;
needs "Elliptic/mordellweil.ml";;
type_invention_error := false;;
needs "Elliptic/nfmw.ml";;
type_invention_error := false;;
needs "Elliptic/nfcanheight.ml";;
type_invention_error := false;;
needs "Elliptic/mordell3.ml";;
type_invention_error := false;;
needs "Elliptic/sylvester.ml";;
type_invention_error := false;;
needs "Elliptic/kodaira.ml";;
type_invention_error := false;;
needs "Elliptic/nfreduce.ml";;
type_invention_error := false;;
needs "Elliptic/formalgroup.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "Elliptic/ectatepar.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "Elliptic/ecaddlaws.ml";;
type_invention_error := false;;
needs "Elliptic/ectateseries.ml";;
type_invention_error := false;;
needs "FLT/modcurve_frickefull.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_primcoset.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_cosetsep.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_unitseries.ml";;
type_invention_error := false;;
needs "FLT/mf_qcoeffwidth.ml";;
type_invention_error := false;;
needs "FLT/mf_sigmatransport.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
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
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mf_wptorspkg.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_frickeint.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mf_cyclorational.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_phigensum.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phigenconj.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phigendesc.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_esinj.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_jqintegral.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_cosetqparam.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_tateformal.ml";;
type_invention_error := false;;
needs "FLT/modcurve_eisen4.ml";;
type_invention_error := false;;
needs "FLT/modcurve_tatej.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_jqexp.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqgamma0.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/laurentpowserresidue.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_cosetconjtransfer.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_cosetconjc.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phiroot.ml";;
type_invention_error := false;;
needs "FLT/modcurve_relrank.ml";;
type_invention_error := false;;
needs "FLT/modcurve_degreebc.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_fieldgen.ml";;
type_invention_error := false;;
needs "FLT/modcurve_eqfull.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_eqfulldeg.ml";;
type_invention_error := false;;
needs "FLT/modcurve_frickeexists.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_phigenirred.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_frickefullnz.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckeswap.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_heckeswapgeom.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_jqfield.ml";;
type_invention_error := false;;
needs "FLT/mf_deltadiag.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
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
needs "FLT/polyrange.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_phigenslot.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqprimeadjoin.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_relfinqexp.ml";;
type_invention_error := false;;
needs "FLT/mf_gammahhecke.ml";;
type_invention_error := false;;
needs "FLT/modcurve_hauptmodul.ml";;
type_invention_error := false;;
needs "FLT/modcurve_levelfraction.ml";;
type_invention_error := false;;
needs "FLT/mf_frickeorbit.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/holomorphic_monicrel.ml";;
type_invention_error := false;;
needs "FLT/uhp_monicrel.ml";;
type_invention_error := false;;
needs "FLT/mf_levelfracstable.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_hextheta.ml";;
type_invention_error := false;;
needs "FLT/mf_hextheta2.ml";;
type_invention_error := false;;
needs "FLT/mf_levelonesmall.ml";;
type_invention_error := false;;
needs "FLT/mf_ratslash.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/algclosedautomorphism.ml";;
type_invention_error := false;;
needs "FLT/mf_twistflat.ml";;
type_invention_error := false;;
needs "Library/agm.ml";;
type_invention_error := false;;
needs "Library/agm.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/mf_xhqexpratio.ml";;
type_invention_error := false;;
needs "FLT/jonehecke_comm.ml";;
type_invention_error := false;;
needs "FLT/modcurve_bcconstants.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_heckefibregeom.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/ecffield.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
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
type_invention_error := false;;
needs "FLT/curvebifibre.ml";;
type_invention_error := false;;
needs "FLT/heckebetaram.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_placespecord.ml";;
type_invention_error := false;;
needs "FLT/modcurve_placespeccentre.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curveweightfloor.ml";;
type_invention_error := false;;
needs "FLT/frobplacesfixedsq.ml";;
type_invention_error := false;;
needs "FLT/curvelocalplaces.ml";;
type_invention_error := false;;
needs "FLT/modcurve_affinebaseint.ml";;
type_invention_error := false;;
needs "FLT/valuationsuptop.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_jbarchart.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/fibremodelcentre.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/fibremodelspplace.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/placespecredlevel.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_jqfrob.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/jzerofrobmodl.ml";;
type_invention_error := false;;
needs "FLT/heckefibregeompic0.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curveplacemapcompat.ml";;
type_invention_error := false;;
needs "FLT/curvedivisorfilter.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_slotplace.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/jzerocusp.ml";;
type_invention_error := false;;
needs "FLT/modcurve_placespecreduce.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_frickejline.ml";;
type_invention_error := false;;
needs "FLT/modcurve_frickefullprime.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_frickefullqexp.ml";;
type_invention_error := false;;
needs "FLT/mf_constredgauss.ml";;
type_invention_error := false;;
needs "FLT/frickeunitseriesnz.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_x0gen.ml";;
type_invention_error := false;;
needs "FLT/atkinlehnerunitseries.ml";;
type_invention_error := false;;
needs "FLT/modcurve_fullcpsi.ml";;
type_invention_error := true;;

let mg_x0model_assembly_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Helpers                                                                   *)
(* ------------------------------------------------------------------------- *)

let m4_sp_var = `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
    ((((1->num)->A)#((1->num)->A)->bool)->bool)`;;
let m4_sppic_var =
    `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
    (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`;;
(* the instance of a statement at its own variable names                     *)
let m4_at th = SPEC_ALL th;;
let m4_tup_vars =
  [`redbar:C->A`;
   `iota:(((1->num)->C)#((1->num)->C)->bool) ->
       (((1->num)->A)#((1->num)->A)->bool)`;
   `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`;
   `r1:(((1->num)->B)#((1->num)->B)->bool) ->
       (((1->num)->C)#((1->num)->C)->bool)`;
   `w2:(((1->num)->B)#((1->num)->B)->bool)->bool`;
   `r2:(((1->num)->B)#((1->num)->B)->bool) ->
       (((1->num)->C)#((1->num)->C)->bool)`];;
(* a forward step: the antecedent of th is among the assumptions             *)
let M4_HAVE th =
  MP_TAC th THEN ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* The second divisor law and the cusp law at zero follow from the first     *)
(* divisor law and the cusp law at infinity by the Atkin-Lehner involution.  *)
(* ------------------------------------------------------------------------- *)

(* The common start of the two transports: f and its divisor D are replaced  *)
(* by their images under the involution.                                     *)
let M4_ATKIN_LEHNER_START_TAC =
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0NQ_HQ_HOMOMORPHISM) THEN
  MP_TAC(SPEC_ALL X0NQ_TUPLE_ATKIN_LEHNER_TRANSPORT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL X0NQ_ATKIN_LEHNER_DIVISOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC;;

(* The common end: the two filtered images agree place by place.             *)
let M4_ATKIN_LEHNER_END_TAC th =
  AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC FRAG_EXTEND_FILTER_IMAGE_TRANSPORT THEN
  X_GEN_TAC `W:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
       (laurent_const k0) W`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_DIVISOR_SUPPORT_PLACE THEN
    EXISTS_TAC `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag` THEN
        ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC_ALL th) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPEC_ALL X0NQ_REDUCE_FST_ATKIN_LEHNER) THEN ASM_REWRITE_TAC[]];;

let X0NQ_DIVISOR_LAW_SND_OF_FST = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
     (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
     (res:B->C) redbar iota w1 r1 w2 r2.
        field k0 /\ algebraically_closed_field k0 /\
            algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
            valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
            ring_homomorphism(subring_generated k0 v,k) red /\
            hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
            N q /\ place_specialization k k0 hq N q v m red sp sppic /\ field
            kr /\ ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res
            v = ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a =
            ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq
            q N v red (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\
        ~(q divides N) /\
        prolong_tuple_divisor_law_fst k k0 hq q N sp kr
            (redbar,iota,(w1,r1),(w2,r2))
        ==> prolong_tuple_divisor_law_snd k k0 hq q N sp kr
            (redbar,iota,(w1,r1),(w2,r2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[PROLONG_TUPLE_DIVISOR_LAW_SND] THEN
  MAP_EVERY X_GEN_TAC
   [`f:((1->num)->B)#((1->num)->B)->bool`;
       `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
       `u:(((1->num)->A)#((1->num)->A)->bool)->bool`] THEN
  STRIP_TAC THEN M4_ATKIN_LEHNER_START_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`atkin_lehner_bar k0 hq N q (f:((1->num)->B)#((1->num)->B)->bool)`;
    `frag_extend (frag_of o IMAGE (atkin_lehner_bar k0 hq N q))
        (D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag)`;
    `u:(((1->num)->A)#((1->num)->A)->bool)->bool`] o
   GEN_REWRITE_RULE I [PROLONG_TUPLE_DIVISOR_LAW_FST]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  M4_ATKIN_LEHNER_END_TAC X0NQ_STRICT_FST_ATKIN_LEHNER_IFF);;

let X0NQ_CUSP_LAW_ZERO_OF_INFTY = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
     (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
     (res:B->C) redbar iota w1 r1 w2 r2.
        field k0 /\ algebraically_closed_field k0 /\
            algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
            valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
            ring_homomorphism(subring_generated k0 v,k) red /\
            hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
            N q /\ place_specialization k k0 hq N q v m red sp sppic /\ field
            kr /\ ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res
            v = ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a =
            ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq
            q N v red (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\
        ~(q divides N) /\
        prolong_tuple_cusp_law_infty k k0 hq q N v red sp kr
            (redbar,iota,(w1,r1),(w2,r2))
        ==> prolong_tuple_cusp_law_zero k k0 hq q N v red sp kr
            (redbar,iota,(w1,r1),(w2,r2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[PROLONG_TUPLE_CUSP_LAW_ZERO] THEN
  MAP_EVERY X_GEN_TAC
   [`f:((1->num)->B)#((1->num)->B)->bool`;
       `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
       `W0:(((1->num)->B)#((1->num)->B)->bool)->bool`] THEN
  STRIP_TAC THEN M4_ATKIN_LEHNER_START_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
      `W0:(((1->num)->B)#((1->num)->B)->bool)->bool`]
    ATKIN_LEHNER_BAR_PLACE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(INST
   [`W0:(((1->num)->B)#((1->num)->B)->bool)->bool`,
    `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
   (SPEC_ALL X0NQ_INFTY_SIDE_ATKIN_LEHNER_IFF)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(INST
   [`W0:(((1->num)->B)#((1->num)->B)->bool)->bool`,
    `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
   (SPEC_ALL X0NQ_REDUCE_FST_ATKIN_LEHNER)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`atkin_lehner_bar k0 hq N q (f:((1->num)->B)#((1->num)->B)->bool)`;
    `frag_extend (frag_of o IMAGE (atkin_lehner_bar k0 hq N q))
        (D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag)`;
    `IMAGE (atkin_lehner_bar k0 hq N q)
        (W0:(((1->num)->B)#((1->num)->B)->bool)->bool)`] o
   GEN_REWRITE_RULE I [PROLONG_TUPLE_CUSP_LAW_INFTY]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  M4_ATKIN_LEHNER_END_TAC X0NQ_INFTY_SIDE_ATKIN_LEHNER_IFF);;

let X0NQ_IS_MODEL_OF_DIVISOR_LAW_FST_OF_CUSP_LAW_INFTY = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
     (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
     (res:B->C) redbar iota w1 r1 w2 r2.
        field k0 /\ algebraically_closed_field k0 /\
            algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
            valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
            ring_homomorphism(subring_generated k0 v,k) red /\
            hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
            N q /\ place_specialization k k0 hq N q v m red sp sppic /\ field
            kr /\ ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res
            v = ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a =
            ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq
            q N v red (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\
        ~(q divides N) /\
        prolong_tuple_divisor_law_fst k k0 hq q N sp kr
            (redbar,iota,(w1,r1),(w2,r2)) /\
        prolong_tuple_cusp_law_infty k k0 hq q N v red sp kr
            (redbar,iota,(w1,r1),(w2,r2))
        ==> prolong_tuple_is_model k k0 hq q N v red sp kr
            (redbar,iota,(w1,r1),(w2,r2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[PROLONG_TUPLE_IS_MODEL] THEN CONJ_TAC THENL
   [MP_TAC(SPEC_ALL X0NQ_DIVISOR_LAW_SND_OF_FST) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPEC_ALL X0NQ_CUSP_LAW_ZERO_OF_INFTY) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The prolongation tuple                                                    *)
(* ------------------------------------------------------------------------- *)

(* A homomorphism of a valuation subring onto a field factors through every  *)
(* presentation of its residue field.                                        *)
let X0NQ_RESIDUE_FIELD_FACTOR = prove
 (`!(k0:B ring) v (k:A ring) (red:B->A) (kr:C ring) (res:B->C).
        valuation_subring k0 v /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        IMAGE red v = ring_carrier k /\
        field kr /\ ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE
            res v = ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a
            = ring_0 k0 \/ ~(ring_inv k0 a IN v)))
        ==> ?redbar. ring_homomorphism(kr,k) redbar /\
                     (!a. a IN v ==> redbar(res a) = red a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING) THEN
  MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `k:A ring`; `red:B->A`]
    X0NQ_RESIDUE_MAP_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`subring_generated (k0:B ring) v`; `kr:C ring`; `k:A ring`; `res:B->C`;
    `red:B->A`] RING_HOMOMORPHISM_FACTOR_THROUGH_IMAGE) THEN
  ASM_REWRITE_TAC[SUBRING_GENERATED_RING_CARRIER] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; MESON_TAC[]]);;

(* The image of the generators (a tactic for the theorem below).            *)
let M4_COEFFMAP_FULL_IMAGE_TAC =
  MP_TAC(ISPECL
   [`laurent_field (k:A ring)`; `laurent_field (k':B ring)`;
    `laurent_coeffmap (k:A ring,k':B ring) h`;
    `IMAGE (laurent_const (k:A ring)) (ring_carrier k) UNION {x | ?d. ~(d = 0)
        /\ d divides n /\ x = laurent_qexpand k d (modular_jq k)}`]
        SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[MC_X0_FULL_GENS; FIELD_SUBFIELD_GENERATED] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
  ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNION; IN_ELIM_THM] THEN
  X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN
  DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
   [REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
    ASM_SIMP_TAC[MC_X0_FULL_GENS] THEN REWRITE_TAC[IN_UNION] THEN
    DISJ1_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    ASM_MESON_TAC[ring_homomorphism; SUBSET; IN_IMAGE];
    DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM SUBST1_TAC THEN
    ASM_SIMP_TAC[MODULAR_JQ_COEFFMAP_QEXPAND] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
    ASM_SIMP_TAC[MC_X0_FULL_GENS] THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN DISJ2_TAC THEN
    EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[]];;

(* The coefficient map of a homomorphism of fields maps the full function    *)
(* field of level n to the full function field (the extension form is        *)
(* X0_FULL_COEFFMAP_EXTENSION of FLT/jzerofrobsqfix.ml).                     *)
let X0_FUNCTION_FIELD_FULL_COEFFMAP_HOMOMORPHISM = prove
 (`!(k:A ring) (k':B ring) (h:A->B) n.
        field k /\ field k' /\ ring_homomorphism(k,k') h
        ==> ring_homomorphism
             (x0_function_field_full k n,x0_function_field_full k' n)
             (laurent_coeffmap (k,k') h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field(laurent_field (k:A ring)) /\ field(laurent_field (k':B ring))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `h:A->B`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_monomorphism (laurent_field k,laurent_field k')
      (laurent_coeffmap (k:A ring,k':B ring) h)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`laurent_field (k:A ring)`; `laurent_field (k':B ring)`;
                   `laurent_coeffmap (k:A ring,k':B ring) h`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 (laurent_field (k:A ring))`) THEN
    REWRITE_TAC[RING_1] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  REWRITE_TAC[x0_function_field_full] THEN
  ONCE_REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  M4_COEFFMAP_FULL_IMAGE_TAC);;

(* The reduction of a Laurent series with coefficients in v vanishes iff     *)
(* all its coefficients reduce to 0.                                         *)
let LAURENT_COEFFMAP_INTEGRAL_EQ_0 = prove
 (`!(l:B ring) (k:C ring) v (red:B->C) y.
        field l /\ field k /\ v subring_of l /\
        ring_homomorphism(subring_generated l v,k) red /\
        y IN laurent_integral_coeffs l v
        ==> (laurent_coeffmap (l,k) red y = ring_0(laurent_field k) <=>
             !i. red(laurent_coeff l i y) = ring_0 k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`;
                 `y:((1->num)->B)#((1->num)->B)->bool`]
    LAURENT_COEFFMAP_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [GEN_TAC THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM th]) THEN
    ASM_SIMP_TAC[LRF_COEFF_0];
    MATCH_MP_TAC LAURENT_COEFFMAP_INTEGRAL_UNIQUE THEN
    EXISTS_TAC `v:B->bool` THEN ASM_SIMP_TAC[RING_0; LRF_COEFF_0]]);;

(* Two reductions of v with the same kernel kill the same Laurent series.    *)
let LAURENT_COEFFMAP_INTEGRAL_EQ_0_KERNEL = prove
 (`!(l:B ring) (k:A ring) (k':C ring) v (red:B->A) (res:B->C) y.
        field l /\ field k /\ field k' /\ v subring_of l /\
        ring_homomorphism(subring_generated l v,k) red /\
        ring_homomorphism(subring_generated l v,k') res /\
        (!a. a IN v ==> (red a = ring_0 k <=> res a = ring_0 k')) /\
        y IN laurent_integral_coeffs l v
        ==> (laurent_coeffmap (l,k) red y = ring_0(laurent_field k) <=>
             laurent_coeffmap (l,k') res y = ring_0(laurent_field k'))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`;
                 `y:((1->num)->B)#((1->num)->B)->bool`]
    LAURENT_COEFFMAP_INTEGRAL_EQ_0) THEN
  MP_TAC(ISPECL [`l:B ring`; `k':C ring`; `v:B->bool`; `res:B->C`;
                 `y:((1->num)->B)#((1->num)->B)->bool`]
    LAURENT_COEFFMAP_INTEGRAL_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  SUBGOAL_THEN `!i. laurent_coeff (l:B ring) i y IN v` ASSUME_TAC THENL
   [UNDISCH_TAC `y IN laurent_integral_coeffs (l:B ring) v` THEN
    SIMP_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM];
    ASM_SIMP_TAC[]]);;

(* A ring identity for the next lemma.                                       *)
let M4_RING_ID = RING_RULE
 `!r (f:A) g s y rr x.
      f IN ring_carrier r /\ g IN ring_carrier r /\ s IN ring_carrier r /\
      y IN ring_carrier r /\ rr IN ring_carrier r /\ x IN ring_carrier r /\
      ring_mul r f g = ring_1 r /\ ring_mul r g s = rr /\ ring_mul r f y = x
      ==> ring_mul r s y = ring_mul r rr x /\ ring_mul r f rr = s`;;

(* If f has an inverse g in the localized modular ring and f y = x with      *)
(* integral series x and y, y of non-zero reduction, then f lies in the      *)
(* localized modular ring.                                                   *)
let X0NQ_LOCALIZED_OF_INV_LOCALIZED = prove
 (`!(k0:B ring) v (k:A ring) (red:B->A) M f g x y.
        field k0 /\ field k /\ v subring_of k0 /\
        ring_homomorphism(subring_generated k0 v,k) red /\ ~(M = 0) /\
        f IN ring_carrier(laurent_field k0) /\
        ring_mul (laurent_field k0) f g = ring_1(laurent_field k0) /\
        g IN modular_localized (k0,k) v red M /\
        x IN laurent_integral_coeffs k0 v /\
        y IN laurent_integral_coeffs k0 v /\
        ~(laurent_coeffmap (k0,k) red y = ring_0(laurent_field k)) /\
        ring_mul (laurent_field k0) f y = x
        ==> f IN modular_localized (k0,k) v red M`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MODULAR_LOCALIZED; LAURENT_LOCALIZED_AT_KER; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `field(laurent_field (k0:B ring)) /\ field(laurent_field (k:A ring))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN modular_ring (k0:B ring) v M
        ==> z IN laurent_integral_coeffs k0 v`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN
    MATCH_MP_TAC MODULAR_RING_SUBSET_INTEGRAL_COEFFS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN laurent_integral_coeffs (k0:B ring) v
        ==> z IN ring_carrier(laurent_field k0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN MATCH_MP_TAC SUBRING_OF_IMP_SUBSET THEN
    MATCH_MP_TAC LAURENT_INTEGRAL_COEFFS_SUBRING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN laurent_integral_coeffs (k0:B ring) v
        ==> laurent_coeffmap (k0,k) (red:B->A) z IN
            ring_carrier(laurent_field k)`
  ASSUME_TAC THENL [ASM_SMT_TAC[LAURENT_COEFFMAP_INTEGRAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN laurent_integral_coeffs (k0:B ring) v /\
          b IN laurent_integral_coeffs k0 v
          ==> laurent_coeffmap (k0,k) (red:B->A)
                (ring_mul (laurent_field k0) a b) =
              ring_mul (laurent_field k) (laurent_coeffmap (k0,k) red a)
                                         (laurent_coeffmap (k0,k) red b)`
  ASSUME_TAC THENL [ASM_SMT_TAC[LAURENT_COEFFMAP_INTEGRAL_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_field (k0:B ring)`; `f:((1->num)->B)#((1->num)->B)->bool`;
       `g:((1->num)->B)#((1->num)->B)->bool`;
       `s:((1->num)->B)#((1->num)->B)->bool`;
    `y:((1->num)->B)#((1->num)->B)->bool`;
        `r:((1->num)->B)#((1->num)->B)->bool`;
        `x:((1->num)->B)#((1->num)->B)->bool`] M4_RING_ID) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`s:((1->num)->B)#((1->num)->B)->bool`;
      `r:((1->num)->B)#((1->num)->B)->bool`] THEN ASM_SIMP_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`laurent_field (k:A ring)`; `laurent_coeffmap (k0:B ring,k) (red:B->A) s`;
    `laurent_coeffmap (k0:B ring,k) (red:B->A) y`] FIELD_MUL_EQ_0) THEN
  ASM_SIMP_TAC[] THEN ASM_SMT_TAC[RING_MUL_LZERO]);;

(* The last steps of the proof below: the coefficient map of redbar, and    *)
(* the uniqueness of the reduction of a fraction.                            *)
let M4_GAUSS_RESIDUE_END_TAC =
  MP_TAC(ISPECL [`k0:B ring`; `kr:C ring`; `v:B->bool`; `res:B->C`;
                 `s:((1->num)->B)#((1->num)->B)->bool`]
                     LAURENT_COEFFMAP_INTEGRAL) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`kr:C ring`; `k:A ring`; `redbar:C->A`;
      `(r1:(((1->num)->B)#((1->num)->B)->bool) ->
      (((1->num)->C)#((1->num)->C)->bool)) f`]
    LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`kr:C ring`; `k:A ring`; `redbar:C->A`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`(r1:(((1->num)->B)#((1->num)->B)->bool) ->
       (((1->num)->C)#((1->num)->C)->bool)) f`;
    `laurent_coeffmap (k0:B ring,kr:C ring) res
        (s:((1->num)->B)#((1->num)->B)->bool)`] o
    MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `kr:C ring`; `k:A ring`; `v:B->bool`; `res:B->C`;
    `redbar:C->A`; `red:B->A`; `r:((1->num)->B)#((1->num)->B)->bool`]
   LAURENT_COEFFMAP_INTEGRAL_COMPOSE) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `kr:C ring`; `k:A ring`; `v:B->bool`; `res:B->C`;
    `redbar:C->A`; `red:B->A`; `s:((1->num)->B)#((1->num)->B)->bool`]
   LAURENT_COEFFMAP_INTEGRAL_COMPOSE) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  REWRITE_TAC[MODULAR_RED_LOC_HOM] THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`;
    `modular_ring (k0:B ring) v (N * q)`;
        `f:((1->num)->B)#((1->num)->B)->bool`]
   LAURENT_RED_LOC_UNIQUE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MODULAR_RING; SUBRING_SUBRING_GENERATED];
    ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  MAP_EVERY EXISTS_TAC [`r:((1->num)->B)#((1->num)->B)->bool`;
      `s:((1->num)->B)#((1->num)->B)->bool`] THEN ASM_REWRITE_TAC[];;

(* The end of the proof of the next theorem: the residue map is             *)
(* multiplicative on f s = r, and the reduction of f is unique.              *)
let M4_GAUSS_RESIDUE_TAC =
  SUBGOAL_THEN
   `((s:((1->num)->B)#((1->num)->B)->bool) IN w1 /\ r1 s = laurent_coeffmap
       (k0:B ring,kr:C ring) res (s)) /\
    ((r:((1->num)->B)#((1->num)->B)->bool) IN w1 /\ r1 r = laurent_coeffmap
        (k0:B ring,kr:C ring) res (r))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [regular_prolongation]) THEN
  SUBGOAL_THEN `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool) subring_of
      modular_function_field_bar (k0:B ring) hq (N * q)` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [valuation_subring]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated (modular_function_field_bar (k0:B ring) hq (N * q)) w1`;
       `x0_function_field_full (kr:C ring) N`;
    `r1:(((1->num)->B)#((1->num)->B)->bool) ->
        (((1->num)->C)#((1->num)->C)->bool)`] RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; x0_function_field_full;
              CONJUNCT2 SUBFIELD_GENERATED] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`f:((1->num)->B)#((1->num)->B)->bool`;
      `s:((1->num)->B)#((1->num)->B)->bool`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `(r1:(((1->num)->B)#((1->num)->B)->bool) ->
      (((1->num)->C)#((1->num)->C)->bool)) f IN ring_carrier(laurent_field
      (kr:C ring))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(r1:(((1->num)->B)#((1->num)->B)->bool) ->
         (((1->num)->C)#((1->num)->C)->bool)) f IN
         ring_carrier(x0_function_field_full (kr:C ring) N)`
    MP_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) = "IMAGE"))
            (lhand(concl th)))) THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[x0_function_field_full] THEN
      MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET]];
    ALL_TAC] THEN
  M4_GAUSS_RESIDUE_END_TAC;;

(* The residue of a function of the localized modular ring under a           *)
(* prolongation that reduces the integral series coefficientwise is its      *)
(* reduction, read through the residue field.                                *)
let X0NQ_GAUSS_PROLONGATION_RESIDUE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) (kr:C ring)
    (res:B->C) redbar w1 r1 f.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        ~(N * q = 0) /\ valuation_subring k0 v /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        field kr /\ ring_homomorphism(subring_generated k0 v,kr) res /\
        ring_homomorphism(kr,k) redbar /\
        (!a. a IN v ==> redbar(res a) = red a) /\
        regular_prolongation (k0,modular_function_field_bar k0 hq (N * q))
            (laurent_const k0) v
          (x0_function_field_full kr N,laurent_const kr o res) (w1,r1) /\
        (!y. y IN laurent_integral_coeffs k0 v /\
             y IN ring_carrier(modular_function_field_bar k0 hq (N * q))
             ==> y IN w1 /\ r1 y = laurent_coeffmap (k0,kr) res y) /\
        f IN w1 /\ f IN modular_localized (k0,k) v red (N * q)
        ==> laurent_coeffmap (kr,k) redbar (r1 f) =
            modular_red_loc_hom (k0,k) v red (N * q) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [valuation_subring]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `field(laurent_field (k0:B ring)) /\ field(laurent_field (k:A ring)) /\
    field(laurent_field (kr:C ring))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`] X0NQ_BAR_FIELD_OPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `v:B->bool`; `N * q`]
    X0NQ_MODULAR_RING_SUBSET_BAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[SUBSET] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `N * q`]
    MODULAR_RING_SUBSET_INTEGRAL_COEFFS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  UNDISCH_THEN
   `(f:((1->num)->B)#((1->num)->B)->bool) IN modular_localized (k0,k) v
       (red:B->A) (N * q)`
   (fun th -> ASSUME_TAC(REWRITE_RULE[MODULAR_LOCALIZED] th) THEN
              STRIP_ASSUME_TAC(REWRITE_RULE
               [MODULAR_LOCALIZED; LAURENT_LOCALIZED_AT_KER; IN_ELIM_THM]
               th)) THEN
  M4_GAUSS_RESIDUE_TAC);;

(* A prolongation whose ring is the set of the fractions x / y of integral   *)
(* series, y of non-zero reduction, is the localized modular ring.           *)
let X0NQ_GAUSS_PROLONGATION_MEM = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) (kr:C ring)
    (res:B->C) w1.
        field k0 /\ algebraically_closed_field k0 /\
            algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
            ~(q divides N) /\
        valuation_subring k0 v /\ field k /\ ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        IMAGE red v = ring_carrier k /\
        field kr /\ ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE
            res v = ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a
            = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        (!f. f IN ring_carrier(modular_function_field_bar k0 hq (N * q))
             ==> (f IN w1 <=>
                  ?x y. x IN laurent_integral_coeffs k0 v /\
                        y IN laurent_integral_coeffs k0 v /\
                        ~(laurent_coeffmap (k0,kr) res y =
                          ring_0(laurent_field kr)) /\
                        ring_mul (laurent_field k0) f y = x))
        ==> !f. f IN ring_carrier(modular_function_field_bar k0 hq (N * q))
                ==> (f IN w1 <=>
                     f IN modular_localized (k0,k) v red (N * q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `f:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `f:((1->num)->B)#((1->num)->B)->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `~(N * q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_EQ_0; PRIME_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `k:A ring`; `red:B->A`]
    X0NQ_RESIDUE_MAP_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!y. y IN laurent_integral_coeffs (k0:B ring) v
        ==> (laurent_coeffmap (k0:B ring,kr:C ring) res (y) =
            ring_0(laurent_field kr) <=>
             laurent_coeffmap (k0:B ring,k:A ring) red (y) =
                 ring_0(laurent_field k))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC LAURENT_COEFFMAP_INTEGRAL_EQ_0_KERNEL THEN
    EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`] X0NQ_BAR_FIELD_OPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `N * q`]
    MODULAR_RING_SUBSET_INTEGRAL_COEFFS) THEN
  ASM_REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`;
    `modular_ring (k0:B ring) v (N * q)`]
   LAURENT_LOCALIZED_AT_KER_SUBRING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET] THEN
    REWRITE_TAC[MODULAR_RING; SUBRING_SUBRING_GENERATED];
    REWRITE_TAC[GSYM MODULAR_LOCALIZED] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `(f:((1->num)->B)#((1->num)->B)->bool) IN
      ring_carrier(laurent_field (k0:B ring))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:((1->num)->B)#((1->num)->B)->bool`
       (X_CHOOSE_THEN `y:((1->num)->B)#((1->num)->B)->bool`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
      `red:B->A`; `f:((1->num)->B)#((1->num)->B)->bool`]
          X0NQ_MEM_OR_INV_MEM_MODULAR_LOCALIZED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC ASSUME_TAC) THEN
    ASM_CASES_TAC `(f:((1->num)->B)#((1->num)->B)->bool) = ring_0(laurent_field
        (k0:B ring))` THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_0 THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `v:B->bool`; `k:A ring`; `red:B->A`; `N * q`;
      `f:((1->num)->B)#((1->num)->B)->bool`; `ring_inv
          (modular_function_field_bar (k0:B ring) hq (N * q))
          (f:((1->num)->B)#((1->num)->B)->bool)`;
          `x:((1->num)->B)#((1->num)->B)->bool`;
          `y:((1->num)->B)#((1->num)->B)->bool`]
     X0NQ_LOCALIZED_OF_INV_LOCALIZED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`modular_function_field_bar (k0:B ring) hq (N * q)`;
         `f:((1->num)->B)#((1->num)->B)->bool`] FIELD_MUL_RINV) THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC
       `~(laurent_coeffmap (k0:B ring,kr:C ring) res
           (y:((1->num)->B)#((1->num)->B)->bool) =
          ring_0(laurent_field kr))` THEN
      ASM_SIMP_TAC[]];
    REWRITE_TAC[MODULAR_LOCALIZED; LAURENT_LOCALIZED_AT_KER; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    DISCH_THEN(X_CHOOSE_THEN `r:((1->num)->B)#((1->num)->B)->bool`
        (X_CHOOSE_THEN `s:((1->num)->B)#((1->num)->B)->bool`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`r:((1->num)->B)#((1->num)->B)->bool`;
        `s:((1->num)->B)#((1->num)->B)->bool`] THEN ASM_SIMP_TAC[]]);;

(* The tuple: the first prolongation reduces the integral series             *)
(* coefficientwise, the second one is its transport along the involution.   *)
let X0NQ_TUPLE_EXISTS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) (kr:C ring)
    (res:B->C).
        field k0 /\ algebraically_closed_field k0 /\
            algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
            ~(q divides N) /\
        valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        IMAGE red v = ring_carrier k /\
        field kr /\ ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE
            res v = ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a
            = ring_0 k0 \/ ~(ring_inv k0 a IN v)))
        ==> ?redbar iota w1 r1 w2 r2.
              prolongation_tuple k k0 hq q N v red (kr,res)
                  (redbar,iota,(w1,r1),(w2,r2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0NQ_HQ_HOMOMORPHISM) THEN
  SUBGOAL_THEN `~(N * q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_EQ_0; PRIME_0]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `v:B->bool`; `k:A ring`; `red:B->A`; `kr:C ring`;
    `res:B->C`] X0NQ_RESIDUE_FIELD_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `redbar:C->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL X0F_REGULAR_PROLONGATION_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`
   (X_CHOOSE_THEN `r1:(((1->num)->B)#((1->num)->B)->bool) ->
       (((1->num)->C)#((1->num)->C)->bool)`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)))) THEN
  DISCH_THEN(fun th ->
    MP_TAC(ISPECL
     [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
      `red:B->A`; `kr:C ring`; `res:B->C`;
          `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`]
     X0NQ_GAUSS_PROLONGATION_MEM) THEN
    ASM_REWRITE_TAC[th]) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP] o
    CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
       `laurent_const (k0:B ring)`; `v:B->bool`;
    `x0_function_field_full (kr:C ring) N`;
    `laurent_const (kr:C ring) o (res:B->C)`;
        `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `r1:(((1->num)->B)#((1->num)->B)->bool) ->
        (((1->num)->C)#((1->num)->C)->bool)`; `atkin_lehner_bar (k0:B ring) hq
        N q`]
   REGULAR_PROLONGATION_COMAP_AUTOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULAR_FUNCTION_FIELD_BAR_EXTENSION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w2:(((1->num)->B)#((1->num)->B)->bool)->bool`
   (X_CHOOSE_THEN `r2:(((1->num)->B)#((1->num)->B)->bool) ->
       (((1->num)->C)#((1->num)->C)->bool)` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`redbar:C->A`; `laurent_coeffmap (kr:C ring,k:A ring) redbar`;
    `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`;
        `r1:(((1->num)->B)#((1->num)->B)->bool) ->
        (((1->num)->C)#((1->num)->C)->bool)`;
        `w2:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `r2:(((1->num)->B)#((1->num)->B)->bool) ->
        (((1->num)->C)#((1->num)->C)->bool)`] THEN
  REWRITE_TAC[PROLONGATION_TUPLE] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`]
      X0_FUNCTION_FIELD_EQ_FULL_RING_CHAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC X0_FUNCTION_FIELD_FULL_COEFFMAP_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `f:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ATKIN_LEHNER_BAR_IN_CARRIER) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `f:((1->num)->B)#((1->num)->B)->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
      `red:B->A`; `kr:C ring`; `res:B->C`; `redbar:C->A`;
          `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `r1:(((1->num)->B)#((1->num)->B)->bool) ->
          (((1->num)->C)#((1->num)->C)->bool)`;
          `f:((1->num)->B)#((1->num)->B)->bool`]
     X0NQ_GAUSS_PROLONGATION_RESIDUE) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The order law at the places fixed by the square of Frobenius              *)
(* ------------------------------------------------------------------------- *)

(* The order law at the places fixed by the square of Frobenius.             *)
let X0NQ_ORDER_LAW_FIXED = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
     (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
     (res:B->C) redbar iota w1 r1 w2 r2.
        field k0 /\ algebraically_closed_field k0 /\
            algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
            valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
            ring_homomorphism(subring_generated k0 v,k) red /\
            hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
            N q /\ place_specialization k k0 hq N q v m red sp sppic /\ field
            kr /\ ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res
            v = ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a =
            ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq
            q N v red (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\
        algebraically_closed_field k /\ ~(q divides N) /\
        IMAGE red v = ring_carrier k /\
        place_spec_reduces_divisors k k0 hq N v red sp
        ==> prolong_tuple_order_law_fixed k k0 hq q N sp kr
            (redbar,iota,(w1,r1),(w2,r2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[PROLONG_TUPLE_ORDER_LAW_FIXED] THEN
  MAP_EVERY X_GEN_TAC [`f:((1->num)->B)#((1->num)->B)->bool`;
      `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
      `u:(((1->num)->A)#((1->num)->A)->bool)->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(INST
   [`frob_on_places_geom_level (k:A ring) q N
       (u:(((1->num)->A)#((1->num)->A)->bool)->bool)`,
    `u:(((1->num)->A)#((1->num)->A)->bool)->bool`] (SPEC_ALL
        X0NQ_REDUCE_FST_DIVISOR)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC CURVE_PLACE_FROB_ON_PLACES_GEOM_LEVEL THEN
  ASM_REWRITE_TAC[]);;

(* A homomorphism of fields does not kill a non-zero element.                *)
let FIELD_HOMOMORPHISM_IMAGE_NONZERO = prove
 (`!(k:A ring) (l:B ring) (h:A->B) x.
        field k /\ field l /\ ring_homomorphism(k,l) h /\
        x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> h x IN ring_carrier l /\ ~(h x = ring_0 l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
  ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:A`]
    RING_MONOMORPHISM_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `k:A ring` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The statement that the regularity law rests on                            *)
(* ------------------------------------------------------------------------- *)

(* The orders of the two residues of a common integer f at an ordinary       *)
(* affine place u fixed by the square of Frobenius are not negative when f   *)
(* is regular at the places over u (the statement, as a term).               *)
let x0nq_fixed_ord_statement =
 `!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
     (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
     (res:B->C) redbar iota w1 r1 w2 r2 f u.
        field k0 /\ algebraically_closed_field k0 /\
            algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
            valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
            ring_homomorphism(subring_generated k0 v,k) red /\
            hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
            N q /\ place_specialization k k0 hq N q v m red sp sppic /\ field
            kr /\ ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res
            v = ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a =
            ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq
            q N v red (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\
        ~(q divides N) /\
        IMAGE red v = ring_carrier k /\
        place_spec_reduces_divisors k k0 hq N v red sp /\
        f IN w1 /\ f IN w2 /\
        curve_place (k,x0_function_field k N) (laurent_const k) (u) /\
        frob_on_places_geom_level k q N
         (frob_on_places_geom_level k q N u) = u /\
        is_affine_geom_place k N u /\ ~(u IN ss_places q N k) /\
        (!U. curve_place (k0,modular_function_field_bar k0 hq (N * q))
            (laurent_const k0) (U) /\ place_spec_reduce_fst k0 hq N q sp (U) =
            u
             ==> &0 <= curve_ord (modular_function_field_bar k0 hq (N * q)) U
                 f)
        ==> (~(iota(r1 f) = ring_0(x0_function_field k N))
             ==> &0 <= curve_ord (x0_function_field k N) u (iota(r1 f))) /\
            (~(iota(r2 f) = ring_0(x0_function_field k N))
             ==> &0 <= curve_ord (x0_function_field k N)
                 (frob_on_places_geom_level k q N (u)) (iota(r2 f)))`;;

(* ------------------------------------------------------------------------- *)
(* The regularity law                                                        *)
(* ------------------------------------------------------------------------- *)

(* A function regular at a rational place has a value there.                 *)
let CURVE_PLACE_HAS_VALUE = prove
 (`!k l (h:A->B) w x.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\ x IN w
        ==> ?c. c IN ring_carrier k /\
                (x = h c \/ &0 < curve_ord l w (ring_sub l x (h c)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  ABBREV_TAC
   `mw = {y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}` THEN
  SUBGOAL_THEN `maximal_ideal (subring_generated l w) (mw:B->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `mw:B->bool`] CURVE_PLACE_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `c = curve_eval (k:A ring,l:B ring) h w x` THEN
  EXISTS_TAC `c:A` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l /\ (x:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `mw:B->bool`; `x:B`] CURVE_EVAL_IN_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `mw:B->bool`; `ring_sub l ((h:A->B) c) x`]
    CURVE_PLACE_IDEAL_ORD) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC `ring_sub l ((h:A->B) c) x IN mw` THEN EXPAND_TAC "mw" THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_sub l ((h:A->B) c) x`] CURVE_ORD_NEG) THEN
  ASM_SIMP_TAC[RING_SUB; RING_NEG_SUB] THEN MESON_TAC[]);;

(* The two clauses of the regularity law (tactics for its proof).            *)
(* At a supersingular place w: a place V over w, the value b of f at V, and  *)
(* the values of the two residues of the node integer f.                     *)
let M4_NODE_CLAUSE_TAC =
  MP_TAC(INST
   [`w:(((1->num)->A)#((1->num)->A)->bool)->bool`,
    `w':(((1->num)->A)#((1->num)->A)->bool)->bool`]
    (m4_at PLACE_SPECIALIZATION_REDUCE_FST_SURJECTIVE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `V:(((1->num)->B)#((1->num)->B)->bool)->bool`
      STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(f:((1->num)->B)#((1->num)->B)->bool) IN
    prolong_tuple_node_integers k0 hq q N
        (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
            ((((1->num)->A)#((1->num)->A)->bool)->bool)) w1 w2
        (w:(((1->num)->A)#((1->num)->A)->bool)->bool)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[PROLONG_TUPLE_NODE_INTEGERS; IN_ELIM_THM] THEN
    X_GEN_TAC `U:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN STRIP_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:((1->num)->B)#((1->num)->B)->bool) IN V` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`;
      `V:(((1->num)->B)#((1->num)->B)->bool)->bool`]
    MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_const (k0:B ring)`; `V:(((1->num)->B)#((1->num)->B)->bool)->bool`;
        `f:((1->num)->B)#((1->num)->B)->bool`]
   CURVE_PLACE_HAS_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC(m4_at X0NQ_NODE_RESIDUE_VALUES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN
   (MP_TAC o SPECL [`V:(((1->num)->B)#((1->num)->B)->bool)->bool`;
       `f:((1->num)->B)#((1->num)->B)->bool`; `b:B`])) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  EXISTS_TAC `(red:B->A) b` THEN ASM_SIMP_TAC[];;

(* At a fixed affine place u: supersingular by the node clause, else by the  *)
(* statement on the ordinary places (the theorem fo).                        *)
let M4_FIXED_CLAUSE_TAC fo =
  ASM_CASES_TAC `(u:(((1->num)->A)#((1->num)->A)->bool)->bool) IN ss_places q N
      (k:A ring)` THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`f:((1->num)->B)#((1->num)->B)->bool`;
       `u:(((1->num)->A)#((1->num)->A)->bool)->bool`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `cc:A` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (ASSUME_TAC o CONJUNCT1)
                      (ASSUME_TAC o CONJUNCT1)))) THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`;
        `u:(((1->num)->A)#((1->num)->A)->bool)->bool`]
      ARITH_FROB_C_SMUL_EQ_FROB_ON_PLACES) THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    CONJ_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`k:A ring`; `x0_function_field (k:A ring) N`;
      `laurent_const (k:A ring)`] CURVE_PLACE_ORD_NONNEG) THEN
    ASM_SIMP_TAC[CURVE_PLACE_FROB_ON_PLACES_GEOM_LEVEL];
    MP_TAC(m4_at fo) THEN ASM_REWRITE_TAC[]];;

the_interface := mg_x0model_assembly_saved_interface;;
type_invention_error := mg_x0model_assembly_saved_tie;;
