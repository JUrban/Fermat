(* ========================================================================= *)
(* The trace of differentials along q -> q^p on q-expansions, for subfields  *)
(* l0 and l1 of the Laurent series over a field k of characteristic zero     *)
(* with a p-th root of unity z of order p (p prime), when q -> q^p carries   *)
(* l0 into l1 as an extension of degree p: the q^p-expansion of the trace    *)
(* of x is the sum of the p twists q -> z^b q of x                           *)
(* (LAURENT_QEXPAND_TRACE_SUM_QTWIST), and the correspondence of             *)
(* differentials "trace along q -> q^p of the pullback along the inclusion"  *)
(* acts on q-expansions by a_i |-> a_(i p)                                   *)
(* (COEFF_DIFF_QEXP_CORRESPONDENCE_QEXPAND_INCLUSION). The instance: the     *)
(* Hecke correspondence U_l of X_1(M) at a prime l dividing M                *)
(* (COEFF_DIFF_QEXP_CORRESPONDENCE_HECKE_ONE_BAR_OF_DVD).                    *)
(*                                                                           *)
(* The proofs follow those of FLT/modcurve_heckediffbar.ml for X_0(n)        *)
(* over the complex numbers (ALGEBRA_TRACE_HECKE_BETA_BAR_QEXPAND,           *)
(* COEFF_DIFF_QEXP_BAR_HECKE_DIFF_BAR_OF_DVD), with the two function fields  *)
(* as parameters. A subfield l of the Laurent series is given by             *)
(* subfield_generated (laurent_field k) (ring_carrier l) = l.                *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 11 theorems of this file are kept.   *)

let mg_diff_trace_saved_tie = !type_invention_error;;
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
needs "Elliptic/ecisog.ml";;
type_invention_error := false;;
needs "Elliptic/mordell.ml";;
type_invention_error := false;;
needs "Elliptic/nagell.ml";;
type_invention_error := false;;
needs "Elliptic/flt4.ml";;
type_invention_error := false;;
needs "Elliptic/ecreduce.ml";;
type_invention_error := false;;
needs "Elliptic/congruent.ml";;
type_invention_error := false;;
needs "Elliptic/eisenstein.ml";;
type_invention_error := false;;
needs "Elliptic/flt3.ml";;
type_invention_error := false;;
needs "Elliptic/euler.ml";;
type_invention_error := false;;
needs "Elliptic/eds.ml";;
type_invention_error := false;;
needs "Elliptic/mwheight.ml";;
type_invention_error := false;;
needs "Elliptic/descent2.ml";;
type_invention_error := false;;
needs "Elliptic/posdef.ml";;
type_invention_error := false;;
needs "Elliptic/descent3.ml";;
type_invention_error := false;;
needs "Elliptic/ecrank.ml";;
type_invention_error := false;;
needs "Elliptic/ectorsion.ml";;
type_invention_error := false;;
needs "Elliptic/mordellweil.ml";;
type_invention_error := false;;
needs "Elliptic/nfmw.ml";;
type_invention_error := false;;
needs "Elliptic/nfcanheight.ml";;
type_invention_error := false;;
needs "Elliptic/edsval.ml";;
type_invention_error := false;;
needs "Elliptic/frey.ml";;
type_invention_error := false;;
needs "Elliptic/minimal.ml";;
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
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "Library/sl2z.ml";;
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
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_qcoeffwidth.ml";;
type_invention_error := false;;
needs "FLT/mf_sigmatransport.ml";;
type_invention_error := false;;
needs "FLT/mf_zcyclo.ml";;
type_invention_error := false;;
needs "FLT/mf_wpqexp.ml";;
type_invention_error := false;;
needs "FLT/mf_levelnstruct.ml";;
type_invention_error := false;;
needs "FLT/mf_wptorsqn.ml";;
type_invention_error := false;;
needs "FLT/mf_heckeintegral.ml";;
type_invention_error := false;;
needs "FLT/mf_wptorspkg.ml";;
type_invention_error := false;;
needs "FLT/mf_frickeint.ml";;
type_invention_error := false;;
needs "FLT/mf_cyclorational.ml";;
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
needs "FLT/mf_gamma0counts.ml";;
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
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_levelaut.ml";;
type_invention_error := false;;
needs "FLT/cohlevel.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_levelhgauss.ml";;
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
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/mf_xhqexpratio.ml";;
type_invention_error := false;;
needs "FLT/jonehecke_comm.ml";;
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
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "Elliptic/ecjinv.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/jonediamondaut.ml";;
type_invention_error := false;;
needs "FLT/ecdivpoly.ml";;
type_invention_error := false;;
needs "FLT/ecedsnet.ml";;
type_invention_error := false;;
needs "FLT/ecdivmul.ml";;
type_invention_error := false;;
needs "FLT/ecdivtors.ml";;
type_invention_error := false;;
needs "FLT/ecdivdeg.ml";;
type_invention_error := false;;
needs "FLT/ecsupersingj.ml";;
type_invention_error := false;;
needs "FLT/mf_fldefs.ml";;
type_invention_error := false;;
needs "FLT/curvebifibre.ml";;
type_invention_error := false;;
needs "FLT/curvecorrdegree.ml";;
type_invention_error := false;;
needs "FLT/curvebcdegree.ml";;
type_invention_error := false;;
needs "FLT/jonehecke_opcomm.ml";;
type_invention_error := false;;
needs "FLT/xhhecke.ml";;
type_invention_error := false;;
needs "FLT/xhoperators.ml";;
type_invention_error := false;;
needs "FLT/xhdiamondcomm.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ops_inputs.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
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
prioritize_int();; prioritize_real();;
prioritize_num();; prioritize_complex();;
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
type_invention_error := true;;

let mg_diff_trace_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

new_type_abbrev("mgd_la",`:((1->num)->A)#((1->num)->A)->bool`);;
new_type_abbrev("mgd_lb",`:((1->num)->B)#((1->num)->B)->bool`);;

(* ------------------------------------------------------------------------- *)
(* Subfields of the Laurent series.                                          *)
(* ------------------------------------------------------------------------- *)

let LAURENT_FIELD_CHAR_EQ = prove
 (`!k:A ring. field k ==> ring_char(laurent_field k) = ring_char k`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[field_extension] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE o CONJUNCT2) THEN
  MESON_TAC[]);;

let LAURENT_SUBFIELD_BASICS = prove
 (`!(k:A ring) (l:mgd_la ring).
        field k /\
        subfield_generated (laurent_field k) (ring_carrier l) = l
        ==> field l /\
            ring_homomorphism(l,laurent_field k) (\x. x) /\
            ring_homomorphism(l,laurent_field k) I /\
            ring_carrier l SUBSET ring_carrier(laurent_field k) /\
            (!x. x IN ring_carrier l
                 ==> x IN ring_carrier(laurent_field k)) /\
            ring_char l = ring_char k /\
            ring_0 l = ring_0(laurent_field k) /\
            ring_1 l = ring_1(laurent_field k) /\
            ring_neg l = ring_neg(laurent_field k) /\
            ring_add l = ring_add(laurent_field k) /\
            ring_mul l = ring_mul(laurent_field k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; LAURENT_FIELD;
               RING_CHAR_SUBFIELD_GENERATED; LAURENT_FIELD_CHAR_EQ] THEN
  REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED; I_DEF; GSYM SUBSET;
              RING_CARRIER_SUBFIELD_GENERATED_SUBSET] THEN
  MP_TAC(ISPECL
   [`laurent_field (k:A ring)`;
    `ring_carrier(subfield_generated (laurent_field (k:A ring))
                    (ring_carrier (l:mgd_la ring)))`]
   RING_HOMOMORPHISM_INCLUSION) THEN
  REWRITE_TAC[SUBRING_GENERATED_BY_SUBFIELD_GENERATED]);;

let RING_HOMOMORPHISM_INCLUSION_COMPOSE = prove
 (`!(r:A ring) (s:A ring) (t:B ring) (f:A->A) (e:A->B).
        ring_homomorphism(r,s) (\x. x) /\ ring_homomorphism(s,s) f /\
        ring_homomorphism(s,t) e
        ==> ring_homomorphism(r,t) (\y. e (f y))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A ring`; `s:A ring`; `\x:A. x`; `f:A->A`]
    RING_HOMOMORPHISM_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o C CONJ
    (ASSUME `ring_homomorphism(s:A ring,t:B ring) e`)) THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_COMPOSE) THEN
  REWRITE_TAC[o_DEF]);;

(* ------------------------------------------------------------------------- *)
(* The q^p-expansion of the trace along q -> q^p is the sum of the twists.   *)
(* ------------------------------------------------------------------------- *)

let LAURENT_QEXPAND_TRACE_SUM_QTWIST = prove
 (`!(k:A ring) (l0:mgd_la ring) (l1:mgd_la ring) p z x.
     field k /\ ring_char k = 0 /\ prime p /\
     subfield_generated (laurent_field k) (ring_carrier l0) = l0 /\
     subfield_generated (laurent_field k) (ring_carrier l1) = l1 /\
     finite_extension (l0,l1) (laurent_qexpand k p) /\
     extension_degree (l0,l1) (laurent_qexpand k p) = p /\
     modular_jq k IN ring_carrier l1 /\
     z IN ring_carrier k /\ ring_order k z = p /\
     x IN ring_carrier l1
     ==> laurent_qexpand k p
          (algebra_trace (l0,l1) (laurent_qexpand k p) x) =
         ring_sum (laurent_field k) {b | b < p}
          (\b. laurent_qtwist k (ring_pow k z b) x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `field(laurent_field (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l0:mgd_la ring`] LAURENT_SUBFIELD_BASICS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l1:mgd_la ring`] LAURENT_SUBFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `separable_extension (l0:mgd_la ring,l1:mgd_la ring)
      (laurent_qexpand (k:A ring) p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z = ring_0 (k:A ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_order (k:A ring) (ring_0 k) = p` THEN
    REWRITE_TAC[RING_ORDER_0] THEN COND_CASES_TAC THEN
    ASM_SMT_TAC[PRIME_0; PRIME_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow (k:A ring) z p = ring_1 k` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`] RING_ORDER_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `p:num`) THEN
    REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. ring_pow (k:A ring) z i IN ring_carrier k /\
        ~(ring_pow k z i = ring_0 k) /\
        ring_pow k (ring_pow k z i) p = ring_1 k`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; RING_POW_POW] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE];
    ALL_TAC] THEN
  MP_TAC(ISPEC `laurent_field (k:A ring)`
    ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`mc:(mgd_la#num)ring`; `e:mgd_la->mgd_la#num`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  REWRITE_TAC[field_extension; ring_monomorphism] THEN STRIP_TAC THEN
  POP_ASSUM(LABEL_TAC "einj") THEN
  SUBGOAL_THEN
   `!gq. ring_homomorphism(laurent_field (k:A ring),laurent_field k) gq
         ==> ring_homomorphism(l0,mc)
               (\y. (e:mgd_la->mgd_la#num) (gq y)) /\
             ring_homomorphism(l1,mc) (\y. e (gq y))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_INCLUSION_COMPOSE THEN
    EXISTS_TAC `laurent_field (k:A ring)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_qexpand (k:A ring) p`;
    `\y. (e:mgd_la->mgd_la#num) (laurent_qexpand (k:A ring) p y)`;
    `l0:mgd_la ring`; `l1:mgd_la ring`; `mc:(mgd_la#num)ring`;
    `\i y. (e:mgd_la->mgd_la#num)
             (laurent_qtwist (k:A ring) (ring_pow k z i) y)`;
    `{b:num | b < p}`; `x:mgd_la`]
   ALGEBRA_TRACE_SUM_DISTINCT_EMBEDDINGS) THEN
  ASM_REWRITE_TAC[HAS_SIZE_NUMSEG_LT; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `laurent_qexpand (k:A ring) p`) THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o SPEC
          `laurent_qtwist (k:A ring) (ring_pow k z i)`) THEN
        ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QTWIST];
        X_GEN_TAC `y:mgd_la` THEN DISCH_TAC THEN AP_TERM_TAC THEN
        MATCH_MP_TAC LAURENT_QTWIST_QEXPAND_ROOT_OF_UNITY THEN
        ASM_SIMP_TAC[]];
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `modular_jq (k:A ring)`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `modular_jq (k:A ring) IN ring_carrier(laurent_field k)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[MODULAR_JQ]; ALL_TAC] THEN
      SUBGOAL_THEN
       `!u. u IN ring_carrier (k:A ring) /\ ~(u = ring_0 k)
            ==> laurent_qtwist k u (modular_jq k) IN
                ring_carrier(laurent_field k)`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `laurent_field (k:A ring)` THEN
        ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QTWIST];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `laurent_qtwist (k:A ring) (ring_pow k z i) (modular_jq k) =
        laurent_qtwist k (ring_pow k z j) (modular_jq k)`
      MP_TAC THENL
       [USE_THEN "einj" MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o AP_TERM `laurent_coeff (k:A ring) (--(&1))`) THEN
      ASM_SIMP_TAC[LAURENT_COEFF_NEG1_QTWIST_MODULAR_JQ] THEN
      DISCH_THEN(MP_TAC o AP_TERM `ring_inv (k:A ring)`) THEN
      ASM_SIMP_TAC[RING_INV_INV; FIELD_UNIT] THEN
      ASM_SIMP_TAC[RING_POW_EQ_LT_EQ]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  USE_THEN "einj" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `laurent_field (k:A ring)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND] THEN
    ASM_SMT_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER; SUBSET];
    REWRITE_TAC[RING_SUM];
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`\b. laurent_qtwist (k:A ring) (ring_pow k z b) (x:mgd_la)`;
      `{b:num | b < p}`]
     (MATCH_MP RING_HOMOMORPHISM_SUM
       (ASSUME `ring_homomorphism(laurent_field (k:A ring),
                                  mc:(mgd_la#num)ring)
                 (e:mgd_la->mgd_la#num)`))) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; o_DEF] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `laurent_field (k:A ring)` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QTWIST];
      DISCH_THEN SUBST1_TAC THEN REFL_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* A subfield of the Laurent series over a perfect field that contains the   *)
(* constants and j and is finite over k(j) satisfies the hypotheses of the   *)
(* rules of FLT/mg_diff_basic.ml.                                            *)
(* ------------------------------------------------------------------------- *)

let LAURENT_SUBFIELD_DIFF_QEXP_SETTING = prove
 (`!(k:A ring) (l:mgd_la ring).
        perfect_field k /\
        subfield_generated (laurent_field k) (ring_carrier l) = l /\
        IMAGE (laurent_const k) (ring_carrier k) SUBSET ring_carrier l /\
        modular_jq k IN ring_carrier l /\
        finite_extension
         (subfield_generated l
            (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
          l) I
        ==> field_extension (k,l) (laurent_const k) /\
            ring_homomorphism (l,laurent_field k) I /\
            transcendental_over (k,l) (laurent_const k) (modular_jq k) /\
            separable_extension
             (subfield_generated l
                (modular_jq k INSERT
                 IMAGE (laurent_const k) (ring_carrier k)),
              l) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PERFECT_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:mgd_la ring`] LAURENT_SUBFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_carrier (l:mgd_la ring)`]
    LAURENT_SUBFIELD_SEPARABLE_OVER_JQ) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `laurent_field (k:A ring)`; `laurent_const (k:A ring)`;
    `ring_carrier (l:mgd_la ring)`; `modular_jq (k:A ring)`]
   TRANSCENDENTAL_OVER_SUBFIELD_GENERATED) THEN
  MP_TAC(ISPECL
   [`laurent_const (k:A ring)`; `k:A ring`; `laurent_field (k:A ring)`;
    `ring_carrier (l:mgd_la ring)`]
   FIELD_EXTENSION_INTO_SUBFIELD_GENERATED) THEN
  ASM_SIMP_TAC[LAURENT_CONST_FIELD_EXTENSION; MODULAR_JQ_TRANSCENDENTAL;
               FINITE_IMP_ALGEBRAIC_EXTENSION]);;

(* ------------------------------------------------------------------------- *)
(* The correspondence "trace along q -> q^p of the pullback along the        *)
(* inclusion" of om = f dj: with dj(q^p) = w dj and f = u w its q-expansion  *)
(* is trace(u) * theta(j), and w * theta(j) = p * theta(j)(q^p).             *)
(* ------------------------------------------------------------------------- *)

let COEFF_DIFF_QEXP_CORRESPONDENCE_QEXPAND_CORE = prove
 (`!(k:A ring) (l0:mgd_la ring) (l1:mgd_la ring) p om.
     field k /\ ring_char k = 0 /\ ~(p = 0) /\
     subfield_generated (laurent_field k) (ring_carrier l0) = l0 /\
     subfield_generated (laurent_field k) (ring_carrier l1) = l1 /\
     ring_carrier l0 SUBSET ring_carrier l1 /\
     IMAGE (laurent_const k) (ring_carrier k) SUBSET ring_carrier l0 /\
     modular_jq k IN ring_carrier l0 /\
     finite_extension
      (subfield_generated l0
         (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
       l0) I /\
     finite_extension
      (subfield_generated l1
         (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
       l1) I /\
     finite_extension (l0,l1) (laurent_qexpand k p) /\
     om IN group_carrier(FST(kahler_module (k,l0) (laurent_const k)))
     ==> ?u1 w1.
           u1 IN ring_carrier l1 /\ w1 IN ring_carrier l1 /\
           ~(w1 = ring_0 (laurent_field k)) /\
           ring_mul (laurent_field k) u1 w1 =
           curve_kahler_coeff (k,l0) (laurent_const k) (modular_jq k) om /\
           ring_mul (laurent_field k) w1 (laurent_theta k (modular_jq k)) =
           ring_mul (laurent_field k) (ring_of_num (laurent_field k) p)
            (laurent_qexpand k p (laurent_theta k (modular_jq k))) /\
           SND(kahler_module (k,l1) (laurent_const k)) w1
            (kahler_d (k,l1) (laurent_const k) (modular_jq k)) =
           kahler_d (k,l1) (laurent_const k)
            (laurent_qexpand k p (modular_jq k)) /\
           modular_diff_qexp k l0
            (curve_differential_correspondence (k,l0,l1)
               (laurent_const k) (laurent_const k)
               (laurent_qexpand k p) I om) =
           ring_mul (laurent_field k)
            (algebra_trace (l0,l1) (laurent_qexpand k p) u1)
            (laurent_theta k (modular_jq k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[modular_diff_qexp; curve_differential_correspondence;
              restrict_scalars; I_THM; ETA_AX; PAIR] THEN
  SUBGOAL_THEN `perfect_field (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PERFECT_FIELD_CHAR_0]; ALL_TAC] THEN
  SUBGOAL_THEN `field(laurent_field (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const k) (ring_carrier (k:A ring)) SUBSET
    ring_carrier (l1:mgd_la ring) /\
    modular_jq k IN ring_carrier l1`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET_TRANS; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l0:mgd_la ring`]
    LAURENT_SUBFIELD_DIFF_QEXP_SETTING) THEN
  MP_TAC(ISPECL [`k:A ring`; `l1:mgd_la ring`]
    LAURENT_SUBFIELD_DIFF_QEXP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l0:mgd_la ring`] LAURENT_SUBFIELD_BASICS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l1:mgd_la ring`] LAURENT_SUBFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier (l1:mgd_la ring) /\ y IN ring_carrier l1
          ==> ring_mul (laurent_field (k:A ring)) x y IN ring_carrier l1`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `l1:mgd_la ring` RING_MUL) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (l0:mgd_la ring,l1:mgd_la ring) I`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`laurent_field (k:A ring)`; `ring_carrier (l0:mgd_la ring)`;
      `ring_carrier (l1:mgd_la ring)`]
     FIELD_EXTENSION_SUBFIELD_GENERATED_SUBSET) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `separable_extension (l0:mgd_la ring,l1:mgd_la ring)
      (laurent_qexpand (k:A ring) p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (l0:mgd_la ring,l1:mgd_la ring)
      (laurent_qexpand (k:A ring) p)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                 FINITE_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `kahler_module (k:A ring,l1:mgd_la ring)
      (laurent_qexpand k p o laurent_const k) =
    kahler_module (k,l1) (laurent_const k) /\
    kahler_d (k,l1) (laurent_qexpand k p o laurent_const k) =
    kahler_d (k,l1) (laurent_const k)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC KAHLER_MODULE_BASE_IMAGE THEN
    MATCH_MP_TAC(SET_RULE
     `(!x:A. x IN s ==> (f:A->B) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
    ASM_SIMP_TAC[o_THM; LAURENT_QEXPAND_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t w. curve_kahler_coeff (k:A ring,l1:mgd_la ring)
            (laurent_qexpand k p o laurent_const k) t w =
          curve_kahler_coeff (k,l1) (laurent_const k) t w`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[curve_kahler_coeff]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l0:mgd_la ring`; `laurent_const (k:A ring)`;
                 `modular_jq (k:A ring)`] CURVE_KAHLER_COEFF_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cks0") THEN
  MP_TAC(ISPECL [`k:A ring`; `l1:mgd_la ring`; `laurent_const (k:A ring)`;
                 `modular_jq (k:A ring)`] CURVE_KAHLER_COEFF_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cks1") THEN
  ABBREV_TAC
   `f = curve_kahler_coeff (k:A ring,l0:mgd_la ring) (laurent_const k)
          (modular_jq k) om` THEN
  SUBGOAL_THEN
   `f IN ring_carrier (l0:mgd_la ring) /\
    om = SND(kahler_module (k:A ring,l0) (laurent_const k)) f
          (kahler_d (k,l0) (laurent_const k) (modular_jq k))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN
    USE_THEN "cks0"
     (MP_TAC o SPEC `om:(mgd_la->mgd_la)->bool` o CONJUNCT1) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl)) THEN
  SUBGOAL_THEN
   `kahler_lift (k:A ring,l0:mgd_la ring) (laurent_const k)
     (kahler_module (k,l1:mgd_la ring) (laurent_const k))
     (kahler_d (k,l1) (laurent_const k))
     (SND(kahler_module (k,l0) (laurent_const k)) f
       (kahler_d (k,l0) (laurent_const k) (modular_jq k))) =
    SND(kahler_module (k,l1) (laurent_const k)) f
     (kahler_d (k,l1) (laurent_const k) (modular_jq k))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l0:mgd_la ring`; `l1:mgd_la ring`;
      `laurent_const (k:A ring)`; `laurent_const (k:A ring)`;
      `I:mgd_la->mgd_la`; `f:mgd_la`; `modular_jq (k:A ring)`]
     KAHLER_PULLBACK_SMUL_D_GEN) THEN
    ASM_REWRITE_TAC[I_THM; ETA_AX; PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand (k:A ring) p (modular_jq k) IN
    ring_carrier (l1:mgd_la ring)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `l0:mgd_la ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:mgd_la) IN ring_carrier (l1:mgd_la ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `SND(kahler_module (k:A ring,l1:mgd_la ring) (laurent_const k)) f
     (kahler_d (k,l1) (laurent_const k) (modular_jq k)) IN
    group_carrier(FST(kahler_module (k,l1) (laurent_const k)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC KAHLER_MODULE_SMUL THEN ASM_SIMP_TAC[KAHLER_D_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l0:mgd_la ring`; `l1:mgd_la ring`;
    `laurent_const (k:A ring)`; `laurent_qexpand (k:A ring) p`;
    `modular_jq (k:A ring)`;
    `SND(kahler_module (k:A ring,l1:mgd_la ring) (laurent_const k)) f
      (kahler_d (k,l1) (laurent_const k) (modular_jq k))`]
   CURVE_DIFFERENTIAL_TRACE_SEPARATING) THEN
  ASM_SIMP_TAC[] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN EXISTS_TAC `l0:mgd_la ring` THEN
    ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION];
    DISCH_THEN SUBST1_TAC] THEN
  ABBREV_TAC
   `u = curve_kahler_coeff (k:A ring,l1:mgd_la ring) (laurent_const k)
         (laurent_qexpand k p (modular_jq k))
         (SND(kahler_module (k,l1) (laurent_const k)) f
           (kahler_d (k,l1) (laurent_const k) (modular_jq k)))` THEN
  ABBREV_TAC
   `w = curve_kahler_coeff (k:A ring,l1:mgd_la ring) (laurent_const k)
         (modular_jq k)
         (kahler_d (k,l1) (laurent_const k)
           (laurent_qexpand k p (modular_jq k)))` THEN
  SUBGOAL_THEN
   `w IN ring_carrier (l1:mgd_la ring) /\
    SND(kahler_module (k:A ring,l1) (laurent_const k)) w
     (kahler_d (k,l1) (laurent_const k) (modular_jq k)) =
    kahler_d (k,l1) (laurent_const k) (laurent_qexpand k p (modular_jq k))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN USE_THEN "cks1" (MP_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[KAHLER_D_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field (k:A ring)) w (laurent_theta k (modular_jq k)) =
    laurent_theta k (laurent_qexpand k p (modular_jq k))`
  ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l1:mgd_la ring`;
      `laurent_qexpand (k:A ring) p (modular_jq k)`]
     MODULAR_DIFF_QEXP_D) THEN
    ASM_REWRITE_TAC[modular_diff_qexp];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_theta (k:A ring) (laurent_qexpand k p (modular_jq k)) =
    ring_mul (laurent_field k) (ring_of_num (laurent_field k) p)
     (laurent_qexpand k p (laurent_theta k (modular_jq k)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LAURENT_THETA_QEXPAND THEN ASM_SIMP_TAC[MODULAR_JQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_theta (k:A ring) (modular_jq k) IN ring_carrier(laurent_field k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_THETA; MODULAR_JQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(laurent_field (k:A ring),laurent_field k)
     (laurent_qexpand k p)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand (k:A ring) p (laurent_theta k (modular_jq k)) IN
    ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `laurent_field (k:A ring)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(laurent_field (k:A ring)) = 0` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD_CHAR_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(laurent_theta (k:A ring) (laurent_qexpand k p (modular_jq k)) =
      ring_0(laurent_field k))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_OF_NUM; DE_MORGAN_THM] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_CHAR_EQ_0];
      DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `p:num`; `laurent_theta (k:A ring) (modular_jq k)`;
        `ring_0(laurent_field (k:A ring))`] LAURENT_QEXPAND_INJECTIVE) THEN
      ASM_SIMP_TAC[RING_0; LAURENT_THETA_MODULAR_JQ] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(w = ring_0(laurent_field (k:A ring)))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(laurent_theta (k:A ring) (laurent_qexpand k p (modular_jq k)) =
        ring_0(laurent_field k))` THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM((fun th ->
      GEN_REWRITE_TAC (LAND_CONV) [SYM th]) o
      check (fun th -> rand(concl th) =
        `laurent_theta (k:A ring) (laurent_qexpand k p (modular_jq k))`)) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b x. a IN ring_carrier (l1:mgd_la ring) /\ b IN ring_carrier l1 /\
            x IN group_carrier
                  (FST(kahler_module (k:A ring,l1) (laurent_const k)))
            ==> SND(kahler_module (k,l1) (laurent_const k)) a
                 (SND(kahler_module (k,l1) (laurent_const k)) b x) =
                SND(kahler_module (k,l1) (laurent_const k))
                 (ring_mul (laurent_field k) a b) x`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`l1:mgd_la ring`;
      `FST(kahler_module (k:A ring,l1:mgd_la ring) (laurent_const k))`;
      `SND(kahler_module (k:A ring,l1:mgd_la ring) (laurent_const k))`]
     MODULE_MUL_SMUL) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `u IN ring_carrier (l1:mgd_la ring) /\
    SND(kahler_module (k:A ring,l1) (laurent_const k)) f
     (kahler_d (k,l1) (laurent_const k) (modular_jq k)) =
    SND(kahler_module (k,l1) (laurent_const k)) u
     (kahler_d (k,l1) (laurent_const k)
        (laurent_qexpand k p (modular_jq k)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[curve_kahler_coeff] THEN
    SUBGOAL_THEN
     `?g. g IN ring_carrier (l1:mgd_la ring) /\
          SND(kahler_module (k:A ring,l1) (laurent_const k)) f
           (kahler_d (k,l1) (laurent_const k) (modular_jq k)) =
          SND(kahler_module (k,l1) (laurent_const k)) g
           (kahler_d (k,l1) (laurent_const k)
              (laurent_qexpand k p (modular_jq k)))`
    ASSUME_TAC THENL
     [EXISTS_TAC
       `ring_mul (laurent_field (k:A ring)) f
          (ring_inv (l1:mgd_la ring) w)` THEN
      SUBGOAL_THEN `ring_unit (l1:mgd_la ring) w` ASSUME_TAC THENL
       [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_inv (l1:mgd_la ring) w IN ring_carrier l1 /\
        ring_mul (laurent_field (k:A ring)) (ring_inv l1 w) w =
        ring_1(laurent_field k)`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPECL [`l1:mgd_la ring`; `w:mgd_la`] RING_MUL_LINV) THEN
        ASM_SIMP_TAC[RING_INV];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul (laurent_field (k:A ring)) f
          (ring_inv (l1:mgd_la ring) w) IN ring_carrier l1`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM((fun th -> REWRITE_TAC[SYM th]) o
        check (fun th -> is_eq(concl th) &&
          rand(concl th) =
          `kahler_d (k:A ring,l1:mgd_la ring) (laurent_const k)
             (laurent_qexpand k p (modular_jq k))`)) THEN
      ASM_SIMP_TAC[KAHLER_D_IN_CARRIER] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      SUBGOAL_THEN
       `(f:mgd_la) IN ring_carrier(laurent_field (k:A ring)) /\
        ring_inv (l1:mgd_la ring) w IN ring_carrier(laurent_field k) /\
        (w:mgd_la) IN ring_carrier(laurent_field k)`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL_RID];
      ASM_REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul (laurent_field (k:A ring)) u w = f` ASSUME_TAC THENL
   [REMOVE_THEN "cks1" (MP_TAC o CONJUNCT2) THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPEC `f:mgd_la` th) THEN
      MP_TAC(SPEC `ring_mul (laurent_field (k:A ring)) u w` th)) THEN
    SUBGOAL_THEN
     `ring_mul (laurent_field (k:A ring)) u w IN
      ring_carrier (l1:mgd_la ring)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[SYM th]) o
      check (fun th -> is_eq(concl th) &&
        rand(concl th) =
        `kahler_d (k:A ring,l1:mgd_la ring) (laurent_const k)
           (laurent_qexpand k p (modular_jq k))`)) THEN
    ASM_SIMP_TAC[KAHLER_D_IN_CARRIER] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(u:mgd_la) IN ring_carrier(laurent_field (k:A ring)) /\
    (w:mgd_la) IN ring_carrier(laurent_field k) /\
    (f:mgd_la) IN ring_carrier(laurent_field k)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_kahler_coeff (k:A ring,l0:mgd_la ring) (laurent_const k)
     (modular_jq k)
     (SND(kahler_module (k,l0) (laurent_const k))
       (algebra_trace (l0,l1:mgd_la ring) (laurent_qexpand k p) u)
       (kahler_d (k,l0) (laurent_const k) (modular_jq k))) =
    algebra_trace (l0,l1) (laurent_qexpand k p) u`
  SUBST1_TAC THENL
   [USE_THEN "cks0" (MP_TAC o CONJUNCT2) THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`u:mgd_la`; `w:mgd_la`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients at the multiples of p of the sum of the twists of u      *)
(* times a series in q^p.                                                    *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFF_SUM_QTWIST_MUL_QEXPAND = prove
 (`!(k:A ring) p z u x i.
     field k /\ prime p /\ z IN ring_carrier k /\ ring_order k z = p /\
     u IN ring_carrier(laurent_field k) /\
     x IN ring_carrier(laurent_field k)
     ==> laurent_coeff k (&p * i)
          (ring_mul (laurent_field k)
            (ring_sum (laurent_field k) {b | b < p}
              (\b. laurent_qtwist k (ring_pow k z b) u))
            (laurent_qexpand k p x)) =
         ring_mul k (ring_of_num k p)
          (laurent_coeff k (&p * i)
            (ring_mul (laurent_field k) u (laurent_qexpand k p x)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `field(laurent_field (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand (k:A ring) p x IN ring_carrier(laurent_field k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_QEXPAND]; ALL_TAC] THEN
  SUBGOAL_THEN `~(z = ring_0 (k:A ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_order (k:A ring) (ring_0 k) = p` THEN
    REWRITE_TAC[RING_ORDER_0] THEN COND_CASES_TAC THEN
    ASM_MESON_TAC[PRIME_0; PRIME_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow (k:A ring) z p = ring_1 k` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`] RING_ORDER_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `p:num`) THEN
    REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. ring_pow (k:A ring) z b IN ring_carrier k /\
        ~(ring_pow k z b = ring_0 k) /\
        ring_pow k (ring_pow k z b) p = ring_1 k`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; RING_POW_POW] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field (k:A ring))
      (ring_sum (laurent_field k) {b | b < p}
        (\b. laurent_qtwist k (ring_pow k z b) u))
      (laurent_qexpand k p x) =
    ring_sum (laurent_field k) {b | b < p}
     (\b. laurent_qtwist k (ring_pow k z b)
           (ring_mul (laurent_field k) u (laurent_qexpand k p x)))`
  SUBST1_TAC THENL
   [W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `laurent_field (k:A ring)` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QTWIST];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_pow (k:A ring) z b`]
      RING_HOMOMORPHISM_LAURENT_QTWIST) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
    AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC LAURENT_QTWIST_QEXPAND_ROOT_OF_UNITY THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `p:num`; `z:A`;
    `ring_mul (laurent_field (k:A ring)) u (laurent_qexpand k p x)`;
    `&p * i:int`] LAURENT_COEFF_SUM_QTWIST) THEN
  ASM_SIMP_TAC[RING_MUL; INTEGER_RULE `(a:int) divides a * b`]);;

(* ------------------------------------------------------------------------- *)
(* The correspondence "trace along q -> q^p of the pullback along the        *)
(* inclusion" on q-expansions of differentials, degree p: a_i |-> a_(i p).   *)
(* ------------------------------------------------------------------------- *)

let COEFF_DIFF_QEXP_CORRESPONDENCE_QEXPAND_INCLUSION = prove
 (`!(k:A ring) (l0:mgd_la ring) (l1:mgd_la ring) p om i.
     field k /\ ring_char k = 0 /\ prime p /\
     (?z. z IN ring_carrier k /\ ring_order k z = p) /\
     subfield_generated (laurent_field k) (ring_carrier l0) = l0 /\
     subfield_generated (laurent_field k) (ring_carrier l1) = l1 /\
     ring_carrier l0 SUBSET ring_carrier l1 /\
     IMAGE (laurent_const k) (ring_carrier k) SUBSET ring_carrier l0 /\
     modular_jq k IN ring_carrier l0 /\
     finite_extension
      (subfield_generated l0
         (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
       l0) I /\
     finite_extension
      (subfield_generated l1
         (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
       l1) I /\
     finite_extension (l0,l1) (laurent_qexpand k p) /\
     extension_degree (l0,l1) (laurent_qexpand k p) = p /\
     om IN group_carrier(FST(kahler_module (k,l0) (laurent_const k)))
     ==> laurent_coeff k i
          (modular_diff_qexp k l0
            (curve_differential_correspondence (k,l0,l1)
               (laurent_const k) (laurent_const k)
               (laurent_qexpand k p) I om)) =
         laurent_coeff k (i * &p) (modular_diff_qexp k l0 om)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l0:mgd_la ring`; `l1:mgd_la ring`; `p:num`;
    `om:(mgd_la->mgd_la)->bool`]
   COEFF_DIFF_QEXP_CORRESPONDENCE_QEXPAND_CORE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:mgd_la`
   (X_CHOOSE_THEN `w:mgd_la` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[modular_diff_qexp] THEN
  ABBREV_TAC
   `f = curve_kahler_coeff (k:A ring,l0:mgd_la ring) (laurent_const k)
          (modular_jq k) om` THEN
  SUBGOAL_THEN `field(laurent_field (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l0:mgd_la ring`] LAURENT_SUBFIELD_BASICS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l1:mgd_la ring`] LAURENT_SUBFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `modular_jq (k:A ring) IN ring_carrier (l1:mgd_la ring)`
  ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_theta (k:A ring) (modular_jq k) IN
    ring_carrier(laurent_field k) /\
    laurent_qexpand k p (laurent_theta k (modular_jq k)) IN
    ring_carrier(laurent_field k) /\
    (u:mgd_la) IN ring_carrier(laurent_field k) /\
    (w:mgd_la) IN ring_carrier(laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_THETA; MODULAR_JQ; LAURENT_QEXPAND]; ALL_TAC] THEN
  ABBREV_TAC
   `tr = algebra_trace (l0:mgd_la ring,l1:mgd_la ring)
           (laurent_qexpand (k:A ring) p) u` THEN
  SUBGOAL_THEN `(tr:mgd_la) IN ring_carrier(laurent_field (k:A ring))`
  ASSUME_TAC THENL
   [EXPAND_TAC "tr" THEN ASM_SMT_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l0:mgd_la ring`; `l1:mgd_la ring`; `p:num`; `z:A`;
    `u:mgd_la`] LAURENT_QEXPAND_TRACE_SUM_QTWIST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [INT_MUL_SYM] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `p:num`;
    `ring_mul (laurent_field (k:A ring)) tr (laurent_theta k (modular_jq k))`;
    `i:int`] LAURENT_COEFF_QEXPAND_MUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN
   `laurent_qexpand (k:A ring) p
     (ring_mul (laurent_field k) tr (laurent_theta k (modular_jq k))) =
    ring_mul (laurent_field k)
     (ring_sum (laurent_field k) {b | b < p}
       (\b. laurent_qtwist k (ring_pow k z b) u))
     (laurent_qexpand k p (laurent_theta k (modular_jq k)))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:num`] RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field (k:A ring)) f (laurent_theta k (modular_jq k)) =
    ring_mul (laurent_field k) (laurent_const k (ring_of_num k p))
     (ring_mul (laurent_field k) u
       (laurent_qexpand k p (laurent_theta k (modular_jq k))))`
  SUBST1_TAC THENL
   [UNDISCH_THEN `ring_mul (laurent_field (k:A ring)) u w = f`
     (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC] THEN
    MP_TAC(SPEC `p:num` (MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
      (CONJUNCT1(MATCH_MP LAURENT_CONST (ASSUME `field (k:A ring)`))))) THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_OF_NUM] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[RING_MUL_SYM; RING_OF_NUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LAURENT_COEFF_SUM_QTWIST_MUL_QEXPAND;
               LAURENT_COEFF_CONST_MUL_FIELD; RING_OF_NUM; RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion function field of a subgroup of finite index with the     *)
(* translation, over an algebraically closed field, as a subfield of the     *)
(* Laurent series; the two fields of the Hecke correspondence of X_1(M) at   *)
(* a prime l.                                                                *)
(* ------------------------------------------------------------------------- *)

let QEXP_FIELD_LAURENT_SUBFIELD = prove
 (`!(k:A ring) G.
        algebraically_closed_field k /\
        G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
            sl2_t IN G
        ==> subfield_generated (laurent_field k)
              (ring_carrier (qexp_function_field_c k G)) =
            qexp_function_field_c k G /\
            IMAGE (laurent_const k) (ring_carrier k) SUBSET
            ring_carrier (qexp_function_field_c k G) /\
            modular_jq k IN ring_carrier (qexp_function_field_c k G) /\
            finite_extension
             (subfield_generated (qexp_function_field_c k G)
                (modular_jq k INSERT
                 IMAGE (laurent_const k) (ring_carrier k)),
              qexp_function_field_c k G) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:mat2->bool`]
    EXISTS_TRANSCENDENTAL_FINITE_QEXP_FIELD_OF_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C;
                SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:mat2->bool`] QEXP_FIELD_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[field_extension; ring_monomorphism; ring_homomorphism] THEN
  SIMP_TAC[]);;

remove_type_abbrev "mgd_la";;
remove_type_abbrev "mgd_lb";;
the_interface := mg_diff_trace_saved_interface;;
type_invention_error := mg_diff_trace_saved_tie;;
