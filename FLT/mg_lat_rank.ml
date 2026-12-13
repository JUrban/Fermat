(* ========================================================================= *)
(* The rational Tate module of J_1(M) has rank two over the rational Hecke   *)
(* algebra, from the period lattice.                                         *)
(*                                                                           *)
(* Let k be algebraically closed and algebraic over the rationals. J_1(M)    *)
(* over k embeds into J_1(M) over the complex numbers, onto the elements of  *)
(* finite order and compatibly with the Hecke algebra                        *)
(* (JONE_COMPLEX_COMPARISON_HECKE_EQUIVARIANT). The complex group is a real  *)
(* torus on which the Hecke algebra acts by integer matrices                 *)
(* (JONE_COMPLEX_HECKE_REAL_TORUS); in a basis of the regular differentials  *)
(* with real q-expansions the matrices of the Hecke algebra on the           *)
(* differentials are real and the row of first q-coefficients is cyclic.     *)
(* The elements killed by m are m EXP (2 * n) in number, n the genus         *)
(* (X1_COMPLEX_PIC0_TORSION_SIZE). So RATIONAL_TATE_MODULE_RANK_TWO_OF_REAL_ *)
(* TORUS applies: RATIONAL_TATE_MODULE_JONE_RANK_TWO_NONTRIVIAL.             *)
(* ========================================================================= *)

let mg_lat_rank_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_lat_module.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ffk_joins.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "100/perfect.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_phigen.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jfibres.ml";;
type_invention_error := false;;
needs "FLT/modcurve_x0degree.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_fieldgen.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/mg_ffk_deg.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ffk_bc.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/powserspansat.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ffk_alg.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ffk_red.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ffk_finrank.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/freebasischarpoly_state.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/dvrclosure.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/valuationsuptop.ml";;
type_invention_error := false;;
needs "FLT/valuationroots_state.ml";;
type_invention_error := false;;
needs "FLT/dvrcharpolyslope.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jinvadjoin.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ffk_index.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_qexpdiff.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqcoeff.ml";;
type_invention_error := false;;
needs "FLT/mf_heckeproj.ml";;
type_invention_error := false;;
needs "FLT/modcurve_eisannihil.ml";;
type_invention_error := false;;
needs "FLT/modcurve_eigenideal.ml";;
type_invention_error := false;;
needs "FLT/jzerohecke.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_basechangegal.ml";;
type_invention_error := false;;
needs "FLT/modcurve_mazurff.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckefinite.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_laurentsep.ml";;
type_invention_error := false;;
needs "FLT/mg_diff_basic.ml";;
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
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "Algebra/powseries.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "Elliptic/formalgroup.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "Elliptic/ectatepar.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "Elliptic/ecaddlaws.ml";;
type_invention_error := false;;
needs "Elliptic/ectateseries.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_thetaqexpand.ml";;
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
needs "FLT/polyrange.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_phigenconj.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phigendesc.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckeprime.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqnsep.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phigenslot.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqprimeadjoin.ml";;
type_invention_error := false;;
needs "FLT/modcurve_sharpmonic.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_slotplace.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_frickefull.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_primcoset.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_cosetsep.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phigensum.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_esinj.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_jqintegral.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_cosetqparam.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_tateformal.ml";;
type_invention_error := false;;
needs "FLT/modcurve_eisen4.ml";;
type_invention_error := false;;
needs "FLT/modcurve_tatej.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_jqexp.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqgamma0.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/laurentpowserresidue.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_cosetconjtransfer.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_cosetconjc.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_fibremodel.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_phiroot.ml";;
type_invention_error := false;;
needs "FLT/modcurve_eqfulldeg.ml";;
type_invention_error := false;;
needs "FLT/modcurve_frickeexists.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_phigenirred.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_frickefullnz.ml";;
type_invention_error := false;;
needs "FLT/modcurve_charpred.ml";;
type_invention_error := false;;
needs "FLT/modcurve_prolongtuple.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckeswap.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_heckeswapgeom.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_jqfield.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_deltadiag.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_basechangefix.ml";;
type_invention_error := false;;
needs "FLT/modcurve_unitseriesfield.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_unitseriesfull.ml";;
type_invention_error := false;;
needs "FLT/modcurve_relfinqexp.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_bcconstants.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/modcurve_lambdasplit.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckediffbar.ml";;
type_invention_error := false;;
needs "FLT/mg_ops_inputs_h.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ops_degree.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_fullmulprime.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/xhbasechange.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ffk_x0full.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ops_degree_beta.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_diff_trace.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_eisgn.ml";;
type_invention_error := false;;
needs "FLT/mf_gamma1eisint.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_gamma0unitsfaith.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/finflat.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/integralextend.ml";;
type_invention_error := false;;
needs "FLT/hopfpointcount.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/qbarclosure.ml";;
type_invention_error := false;;
needs "FLT/mf_frickeconj.ml";;
type_invention_error := false;;
needs "FLT/mf_frickeconj2.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/mf_frickesum.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_dazlevel.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ops_posdet.ml";;
prioritize_num();; prioritize_real();;
prioritize_complex();; prioritize_int();;
type_invention_error := false;;
needs "FLT/modcurve_starbank.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/mf_zetaeven.ml";;
type_invention_error := false;;
needs "FLT/cyclotomicembed.ml";;
type_invention_error := false;;
needs "FLT/mf_cyclofixed.ml";;
type_invention_error := false;;
needs "FLT/mf_qcoeffadjoin.ml";;
type_invention_error := false;;
needs "FLT/mf_qcoeffdvd.ml";;
type_invention_error := false;;
needs "FLT/modcurve_alintegral.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ops_exchange.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_diff_hecke.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_diff_diamond.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_jintegral.ml";;
type_invention_error := false;;
needs "FLT/mf_eisint.ml";;
type_invention_error := false;;
needs "FLT/modcurve_thetaj.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_thetajint.ml";;
type_invention_error := false;;
needs "FLT/modcurve_thetajinvint.ml";;
type_invention_error := false;;
needs "FLT/mg_diff_cjint.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_integraldescent.ml";;
type_invention_error := false;;
needs "FLT/curveconstfibre.ml";;
type_invention_error := false;;
needs "FLT/curveconstdescent.ml";;
type_invention_error := false;;
needs "FLT/curvefrobfixed.ml";;
type_invention_error := false;;
needs "FLT/curvefrobendo.ml";;
type_invention_error := false;;
needs "FLT/curvepic0finite.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_ffbar.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "Library/agm.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_diff_regular.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_coeffdescent.ml";;
type_invention_error := false;;
needs "FLT/mg_diff_exist.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_cpx_ring.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_cpx_galois.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_cpx_qexp.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_j0places.ml";;
type_invention_error := false;;
needs "FLT/modcurve_j1728places.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/complexaux.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/zerologderiv.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_jorderstab.ml";;
prioritize_num();; prioritize_int();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
prioritize_num();; prioritize_int();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "Library/agm.ml";;
prioritize_num();; prioritize_int();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/cohperiodlattice.ml";;
prioritize_num();; prioritize_int();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_periodalong.ml";;
type_invention_error := false;;
needs "FLT/modcurve_periodparabolic.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_cpx_places.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_cpx_forms.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_cpx_ram.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_diff_regint.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_diff_tensor.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_lat_diff_basis.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_lat_diff_coeff.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_lat_diff_cyclic.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/cohcarrier.ml";;
type_invention_error := false;;
needs "FLT/cohlevelmaps.ml";;
type_invention_error := false;;
needs "FLT/cohlower.ml";;
type_invention_error := false;;
needs "FLT/heckeinst.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ops_galois.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_lat_diff_real.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_lat_compare.ml";;
type_invention_error := true;;

let mg_lat_rank_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

new_type_abbrev("mgrk_lc",`:((1->num)->complex)#((1->num)->complex)->bool`);;
new_type_abbrev("mgrk_lb",`:((1->num)->B)#((1->num)->B)->bool`);;

(* A variant of prove without its test on the hypotheses of the result:      *)
(* the theorem proved with it has none.                                      *)

let mg_lat_rank_prove(t,tac) =
  let th = TAC_PROOF(([],t),tac) in
  let t' = concl th in
  if t' = t then th else
  try EQ_MP (ALPHA t' t) th
  with Failure _ ->
    failwith "mg_lat_rank_prove: justification generated wrong theorem";;

(* ------------------------------------------------------------------------- *)
(* The dimension of a module with a basis of n elements over a field, for a  *)
(* module that is not written as a pair.                                     *)
(* ------------------------------------------------------------------------- *)

let MODULE_DIMENSION_UNIQUE_ALT = prove
 (`!r (M:B group#(A->B->B)) b n.
        field r /\ module r M /\ module_basis r M b /\ b HAS_SIZE n
        ==> module_dimension r M = n`,
  REWRITE_TAC[FORALL_PAIR_THM; MODULE_DIMENSION_UNIQUE]);;

(* ------------------------------------------------------------------------- *)
(* An injective homomorphism that is onto the elements killed by m carries   *)
(* the number of such elements back.                                         *)
(* ------------------------------------------------------------------------- *)

let GROUP_TORSION_SIZE_TRANSFER = prove
 (`!(G:A group) (H:B group) (f:A->B) m c.
        group_homomorphism (G,H) f /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G /\ f x = f y
               ==> x = y) /\
        (!z. z IN group_carrier H /\ group_pow H z m = group_id H
             ==> ?x. x IN group_carrier G /\ f x = z) /\
        {z | z IN group_carrier H /\ group_pow H z m = group_id H} HAS_SIZE c
        ==> {x | x IN group_carrier G /\ group_pow G x m = group_id G}
            HAS_SIZE c`,
  REPEAT GEN_TAC THEN INTRO_TAC "hom inj sur size" THEN
  USE_THEN "hom" (STRIP_ASSUME_TAC o
    REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  USE_THEN "hom" (LABEL_TAC "pow" o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  MP_TAC(ISPECL
   [`f:A->B`;
    `{x:A | x IN group_carrier G /\ group_pow G x m = group_id G}`;
    `c:num`] HAS_SIZE_IMAGE_INJ_EQ) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    REMOVE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN
   `IMAGE (f:A->B)
     {x | x IN group_carrier G /\ group_pow G x m = group_id G} =
    {z | z IN group_carrier H /\ group_pow H z m = group_id H}`
  SUBST1_TAC THENL [ALL_TAC; USE_THEN "size" ACCEPT_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "pow" (fun th -> ASM_SIMP_TAC[GSYM th]);
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN X_GEN_TAC `z:B` THEN
    STRIP_TAC THEN REMOVE_THEN "sur" (MP_TAC o SPEC `z:B`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "inj" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_POW; GROUP_ID] THEN
    USE_THEN "pow" (fun th -> ASM_SIMP_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* The number of elements of J_1(M) over the complex numbers that are killed *)
(* by m, for a basis of n regular differentials: n is the genus.             *)
(* ------------------------------------------------------------------------- *)

let X1_COMPLEX_PIC0_TORSION_SIZE = prove
 (`!M n (b:num->(mgrk_lc->mgrk_lc)->bool) m.
        ~(M = 0) /\
        (!i j. i < n /\ j < n /\ b i = b j ==> i = j) /\
        module_basis complex_ring
         (submodule_generated complex_ring
           (FST(kahler_module
                (complex_ring,x1_function_field_bar complex_ring Cx M)
                (laurent_const complex_ring)),
            \c y. SND(kahler_module
                (complex_ring,x1_function_field_bar complex_ring Cx M)
                (laurent_const complex_ring))
                    (laurent_const complex_ring c) y)
           (curve_regular_differentials
             (complex_ring,x1_function_field_bar complex_ring Cx M)
             (laurent_const complex_ring)))
         (IMAGE b {i | i < n}) /\
        ~(m = 0)
        ==> {z | z IN group_carrier (jone complex_ring Cx M) /\
                 group_pow (jone complex_ring Cx M) z m =
                 group_id (jone complex_ring Cx M)} HAS_SIZE
            m EXP (2 * n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_regular_differentials; jone] THEN
  DISCH_THEN(fun th ->
  let mnz,t0 = CONJ_PAIR th in
  let inj,t1 = CONJ_PAIR t0 in
  let bas,mz = CONJ_PAIR t1 in
  let st = MATCH_MP X1_COMPLEX_FUNCTION_FIELD_CURVE mnz in
  let fe,s1 = CONJ_PAIR st in
  let ex,s2 = CONJ_PAIR s1 in
  let co,can = CONJ_PAIR s2 in
  X_CHOOSE_THEN `x:mgrk_lc` (fun xth ->
  let tr,fin = CONJ_PAIR xth in
  let fg = MATCH_MP FUNCTION_FIELD_FINITELY_GENERATED
   (end_itlist CONJ [fe; MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER tr; fin]) in
  let dim = CONJUNCT2(MATCH_MP CURVE_REGULAR_DIFFERENTIALS_DIMENSION
   (end_itlist CONJ
     [ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING; fg; co; can])) in
  let md = MATCH_MP MODULE_SUBMODULE_GENERATED
   (MATCH_MP KAHLER_MODULE_RESTRICT_SCALARS fe) in
  let inj' = TAC_PROOF
   (([],`!x y. x IN {i | i < n} /\ y IN {i | i < n} /\
               (b:num->(mgrk_lc->mgrk_lc)->bool) x = b y
               ==> x = y`),
    REWRITE_TAC[IN_ELIM_THM; inj]) in
  let hsz = prove
   (`{i:num | i < n} HAS_SIZE n`, REWRITE_TAC[HAS_SIZE_NUMSEG_LT]) in
  let hs = MATCH_MP HAS_SIZE_IMAGE_INJ (CONJ inj' hsz) in
  let du = MATCH_MP MODULE_DIMENSION_UNIQUE_ALT
   (end_itlist CONJ
     [FIELD_COMPLEX_RING; SPEC (rand(rand(rator(concl bas)))) md; bas;
      hs]) in
  let gen = REWRITE_RULE[du] dim in
  ACCEPT_TAC(REWRITE_RULE[GSYM gen] (MATCH_MP CURVE_PIC0_TORSION_CARD
   (end_itlist CONJ
     [ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING; RING_CHAR_COMPLEX_RING; fe;
      tr; fin; co; can; mz])))) ex));;

(* ------------------------------------------------------------------------- *)
(* The rational Tate module of J_1(M) has a basis of two elements over the   *)
(* rational Hecke algebra, where J_1(M) is not trivial.                      *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_TATE_MODULE_JONE_RANK_TWO_NONTRIVIAL = mg_lat_rank_prove
 (`!(k:B ring) (h:real->B) M p.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ ~(M = 0) /\ prime p /\
        ~(trivial_group (jone k h M))
        ==> ?b0 b1.
              ~(b0 = b1) /\
              module_basis
               (rational_hecke_algebra_one (jone k h M) p
                  (hecke_module_one_bar k h M))
               (FST(rational_tate_module (jone k h M) p),(\t y. t y)) {b0,b1}`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
  let ac,t1 = CONJ_PAIR th in
  let alg,t2 = CONJ_PAIR t1 in
  let mnz,t3 = CONJ_PAIR t2 in
  let pp,ntr = CONJ_PAIR t3 in
  let pnz = MATCH_MP PRIME_IMP_NZ pp in
  let fk = MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD ac in
  let rhk = MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM
   (MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION alg) in
  let rules = CONJUNCTS(MATCH_MP JONE_HECKE_MODULE_RULES
   (end_itlist CONJ [fk; rhk; mnz])) in
  let r0 = el 0 rules and rmul = el 2 rules and rhom = el 5 rules in
  let fek = SPECL [`h:real->B`; `M:num`]
   (MATCH_MP X1_FUNCTION_FIELD_BAR_FIELD_EXTENSION fk) in
  let flk = CONJUNCT1(CONJUNCT2(GEN_REWRITE_RULE I [field_extension] fek)) in
  let abk = REWRITE_RULE[GSYM jone]
   (ISPECL [`k:B ring`; `laurent_const (k:B ring)`]
     (MATCH_MP ABELIAN_CURVE_PIC0 flk)) in
  let fe = CONJUNCT1(MATCH_MP X1_COMPLEX_FUNCTION_FIELD_CURVE mnz) in
  let fl = CONJUNCT1(CONJUNCT2(GEN_REWRITE_RULE I [field_extension] fe)) in
  let abj = REWRITE_RULE[GSYM jone]
   (ISPECL [`complex_ring`; `laurent_const complex_ring`]
     (MATCH_MP ABELIAN_CURVE_PIC0 fl)) in
  let hrep = prove
   (`rational_hecke_rep_one (e:(((num+num)->num)->int)->A->A) =
     (\t y n. e t (y n))`,
    REWRITE_TAC[FUN_EQ_THM; rational_hecke_rep_one]) in
  X_CHOOSE_THEN `n:num`
   (X_CHOOSE_THEN `b:num->(mgrk_lc->mgrk_lc)->bool` (fun s5a ->
  let inj,s1 = CONJ_PAIR s5a in
  let mb,rq = CONJ_PAIR s1 in
  X_CHOOSE_THEN `lb:num->num->complex`
   (X_CHOOSE_THEN `ee:(num->real)->(mgrk_lc->bool)frag->bool`
   (X_CHOOSE_THEN `Sm:(((num+num)->num)->int)->num->num->complex`
   (X_CHOOSE_THEN `N:(((num+num)->num)->int)->num->num->int` (fun cx ->
  let cs = CONJUNCTS cx in
  let c1 = el 0 cs and c2 = el 1 cs and e1j = el 2 cs and e2j = el 3 cs
  and e3j = el 4 cs and ontoj = el 5 cs and opT = el 6 cs
  and hT = el 7 cs in
  let rep = end_itlist CONJ (map (fun i -> el i cs) [8;9;10;11;12]) in
  let realS = MATCH_MP REGULAR_DIFFERENTIALS_X1_HECKE_MATRICES_REAL
   (end_itlist CONJ [mnz; inj; mb; rq; rep]) in
  let cyc = MATCH_MP REGULAR_DIFFERENTIALS_X1_FIRST_COEFFICIENT_CYCLIC
   (end_itlist CONJ [mnz; inj; mb; rep]) in
  let powj = MATCH_MP REAL_TORUS_POW
   (end_itlist CONJ [abj; e1j; e2j; e3j]) in
  X_CHOOSE_THEN
   `io:((mgrk_lb->bool)frag->bool)->(mgrk_lc->bool)frag->bool`
   (fun m136 ->
  let hom,m1 = CONJ_PAIR m136 in
  let inj_io,m2 = CONJ_PAIR m1 in
  let tors,equiv = CONJ_PAIR m2 in
  let homc = REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE] hom in
  let iocar = CONJUNCT1 homc and ioid = CONJUNCT1(CONJUNCT2 homc) in
  MP_TAC(ISPECL
   [`jone (k:B ring) (h:real->B) M`; `jone complex_ring Cx M`;
    `io:((mgrk_lb->bool)frag->bool)->(mgrk_lc->bool)frag->bool`;
    `p:num`; `n:num`; `ring_carrier hecke_alg_one`;
    `hecke_module_one_bar (k:B ring) (h:real->B) M`;
    `hecke_module_one_bar complex_ring Cx M`; `{k:num | k < 2 * n}`;
    `ee:(num->real)->(mgrk_lc->bool)frag->bool`;
    `N:(((num+num)->num)->int)->num->num->int`; `lb:num->num->complex`;
    `\(t:((num+num)->num)->int) (a:num) (j:num).
        Re((Sm:(((num+num)->num)->int)->num->num->complex) t a j)`;
    `\a:num. laurent_coeff complex_ring (&1)
              (modular_diff_qexp complex_ring
                (x1_function_field_bar complex_ring Cx M)
                ((b:num->(mgrk_lc->mgrk_lc)->bool) a))`]
   RATIONAL_TATE_MODULE_RANK_TWO_OF_REAL_TORUS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_CASES_TAC `n = 0` THENL [ALL_TAC; ASM_ARITH_TAC] THEN
      MP_TAC ntr THEN MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      REWRITE_TAC[trivial_group] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
      REWRITE_TAC[SING_SUBSET; GROUP_ID] THEN
      REWRITE_TAC[SUBSET; IN_SING] THEN
      X_GEN_TAC `x:(mgrk_lb->bool)frag->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC inj_io THEN ASM_REWRITE_TAC[GROUP_ID; ioid] THEN
      MP_TAC(SPEC
       `(io:((mgrk_lb->bool)frag->bool)->(mgrk_lc->bool)frag->bool) x`
       ontoj) THEN
      ASM_SIMP_TAC[iocar] THEN
      DISCH_THEN(X_CHOOSE_THEN `r:num->real` SUBST1_TAC) THEN
      REWRITE_TAC[e3j; IN_ELIM_THM] THEN ASM_REWRITE_TAC[MULT_CLAUSES; LT];
      REWRITE_TAC[HAS_SIZE_NUMSEG_LT];
      MAP_EVERY X_GEN_TAC [`m:num`; `r:num->real`] THEN DISCH_TAC THEN
      MATCH_MP_TAC tors THEN EXISTS_TAC `p EXP m` THEN
      REWRITE_TAC[e1j; EXP_EQ_0; pnz] THEN
      REWRITE_TAC[GSYM powj; e3j] THEN
      ASM_REWRITE_TAC[GSYM REAL_OF_NUM_POW];
      X_GEN_TAC `n':num` THEN
      MP_TAC(ISPECL
       [`jone (k:B ring) (h:real->B) M`; `jone complex_ring Cx M`;
        `io:((mgrk_lb->bool)frag->bool)->(mgrk_lc->bool)frag->bool`;
        `p EXP n'`; `p EXP (n' * 2 * n)`]
       GROUP_TORSION_SIZE_TRANSFER) THEN
      REWRITE_TAC[hom; inj_io] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THENL
       [X_GEN_TAC `z:(mgrk_lc->bool)frag->bool` THEN STRIP_TAC THEN
        MATCH_MP_TAC tors THEN EXISTS_TAC `p EXP n'` THEN
        ASM_REWRITE_TAC[EXP_EQ_0; pnz];
        REWRITE_TAC[REWRITE_RULE[EXP_EXP]
         (MATCH_MP X1_COMPLEX_PIC0_TORSION_SIZE
           (end_itlist CONJ
             [mnz; inj; mb;
              TAC_PROOF(([],`~(p EXP n' = 0)`),
                        REWRITE_TAC[EXP_EQ_0; pnz])]))]];
      ACCEPT_TAC rhom;
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM rmul] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
      ASM_REWRITE_TAC[];
      EXISTS_TAC `poly_const integer_ring (&1):((num+num)->num)->int` THEN
      SIMP_TAC[r0; GROUP_ZPOW_1] THEN
      REWRITE_TAC[hecke_alg_one; POLY_CONST; INTEGER_RING; IN_UNIV];
      ACCEPT_TAC equiv;
      ACCEPT_TAC opT;
      MAP_EVERY X_GEN_TAC
       [`i:((num+num)->num)->int`; `i':((num+num)->num)->int`] THEN
      STRIP_TAC THEN
      EXISTS_TAC `ring_mul hecke_alg_one (i:((num+num)->num)->int) i'` THEN
      ASM_SIMP_TAC[RING_MUL; rmul];
      ACCEPT_TAC c1;
      REWRITE_TAC[IN_ELIM_THM] THEN ACCEPT_TAC c2;
      REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC
       [`t:((num+num)->num)->int`; `x:num`; `j:num`] THEN
      STRIP_TAC THEN
      MP_TAC(SPECL [`t:((num+num)->num)->int`; `x:num`; `j:num`] hT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[SYM th]) THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `a:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[GSYM REAL] THEN MATCH_MP_TAC realS THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `c:num->complex` THEN DISCH_TAC THEN MATCH_MP_TAC cyc THEN
      X_GEN_TAC `t:((num+num)->num)->int` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `t:((num+num)->num)->int`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `a:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN AP_TERM_TAC THEN
      CONV_TAC SYM_CONV THEN REWRITE_TAC[GSYM REAL] THEN
      MATCH_MP_TAC realS THEN ASM_REWRITE_TAC[];
      ACCEPT_TAC pp; ACCEPT_TAC abk; ACCEPT_TAC hom; ACCEPT_TAC inj_io;
      ACCEPT_TAC abj; ACCEPT_TAC e1j; ACCEPT_TAC e2j; ACCEPT_TAC e3j];
    REWRITE_TAC[rational_hecke_algebra_one; hrep] THEN
    DISCH_THEN ACCEPT_TAC])
  (MATCH_MP JONE_COMPLEX_COMPARISON_HECKE_EQUIVARIANT
    (end_itlist CONJ [ac; alg; mnz]))))))
  (MATCH_MP JONE_COMPLEX_HECKE_REAL_TORUS
    (end_itlist CONJ [mnz; inj; mb]))))
  (MATCH_MP REGULAR_DIFFERENTIALS_X1_REAL_BASIS mnz)));;

remove_type_abbrev "mgrk_lb";;
remove_type_abbrev "mgrk_lc";;
the_interface := mg_lat_rank_saved_interface;;
type_invention_error := mg_lat_rank_saved_tie;;
