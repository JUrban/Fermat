(* ========================================================================= *)
(* The Atkin-Lehner involution of the function field of level N q over a     *)
(* field k0 of characteristic 0 (q a prime): it is an involution in the      *)
(* Galois group over k0, it acts on the places and on the divisors, and it   *)
(* exchanges the two prolongations of a prolongation tuple. Where it         *)
(* exchanges the two maps of the level N (the identity of the legs, an       *)
(* antecedent here) it exchanges the two reductions of a place and the two   *)
(* strict kinds, and the one-sided divisor law of one side of a tuple gives  *)
(* that of the other side.                                                   *)
(*                                                                           *)
(* Contents:                                                                 *)
(* - FRAG_EXTEND_EXTEND, FRAG_EXTEND_FILTER_IMAGE_TRANSPORT;                 *)
(* - ATKIN_LEHNER_INVOLUTION_FULL_INVOLUTION, X0NQ_ATKIN_LEHNER_BAR_GALOIS,  *)
(*   ATKIN_LEHNER_BAR_INVOLUTION, ATKIN_LEHNER_BAR_IN_CARRIER: the           *)
(*   involution over the rationals and over k0;                              *)
(* - ATKIN_LEHNER_BAR_PLACE_IMAGE, ATKIN_LEHNER_BAR_IMAGE_MEM,               *)
(*   X0NQ_ATKIN_LEHNER_DIVISOR: places, orders, divisors;                    *)
(* - REGULAR_PROLONGATION_SUBSET, X0NQ_TUPLE_ATKIN_LEHNER_TRANSPORT,         *)
(*   X0NQ_TUPLE_ATKIN_LEHNER_ONE_SIDED: w2 is the preimage of w1, and the    *)
(*   residue maps correspond;                                                *)
(* - X0NQ_ATKIN_LEHNER_REDUCE_SWAP: the reductions and the strict kinds of   *)
(*   the image of a place;                                                   *)
(* - X0NQ_DIVISOR_LAW_FST_ONE_SIDED_OF_SND,                                  *)
(*   X0NQ_DIVISOR_LAW_SND_ONE_SIDED_OF_FST: the one-sided divisor law of a   *)
(*   tuple at the places that are not fixed by the square of Frobenius,      *)
(*   carried from one side to the other.                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 15 theorems of this file are kept.  *)

let mg_x0model_atkinlehner_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_defs.ml";;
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
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_frickefull.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_frickejline.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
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
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_heckefinite.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_relrank.ml";;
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
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_eqfulldeg.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_heckeprime.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_frickeexists.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_phigenirred.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_frickefullprime.ml";;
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
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_primcoset.ml";;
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
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_frickefullqexp.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_deltadiag.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/mf_constredgauss.ml";;
type_invention_error := false;;
needs "FLT/modcurve_basechangefix.ml";;
type_invention_error := false;;
needs "FLT/modcurve_unitseriesfield.ml";;
type_invention_error := false;;
needs "FLT/modcurve_cosetsep.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqnsep.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_phiroot.ml";;
type_invention_error := false;;
needs "FLT/modcurve_frickefullnz.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckeswap.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_heckeswapgeom.ml";;
type_invention_error := false;;
needs "FLT/modcurve_sharpmonic.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_unitseriesfull.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/polyrange.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_phigenslot.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqprimeadjoin.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_relfinqexp.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_nebentypus.ml";;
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
type_invention_error := false;;
needs "FLT/frickeunitseriesnz.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_x0gen.ml";;
type_invention_error := false;;
needs "FLT/atkinlehnerunitseries.ml";;
type_invention_error := true;;

let mg_x0model_atkinlehner_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* General lemmas                                                            *)
(* ------------------------------------------------------------------------- *)
(* The composition law of frag_extend (beside FRAG_EXTEND_COMPOSE of         *)
(* Library/frag.ml).                                                         *)
let FRAG_EXTEND_EXTEND = prove
 (`!(f:B->C frag) (g:A->B frag) c.
        frag_extend f (frag_extend g c) = frag_extend (frag_extend f o g) c`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC(MESON[SUBSET_UNIV]
   `(!c:A frag. frag_support c SUBSET (:A) ==> P c) ==> (!c. P c)`) THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN
  SIMP_TAC[FRAG_EXTEND_0; FRAG_EXTEND_SUB; FRAG_EXTEND_OF; o_THM]);;

(* The Atkin-Lehner involution of the full function field of level N q over  *)
(* the rationals is an involution.                                           *)
let ATKIN_LEHNER_INVOLUTION_FULL_INVOLUTION = prove
 (`!N q (x:((1->num)->real)#((1->num)->real)->bool).
        prime q
        ==> atkin_lehner_involution_full N q
              (atkin_lehner_involution_full N q x) = x`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC
   `?s. s IN group_carrier(galois_group (rational_field, x0_function_field_full
       rational_field (N * q)) (laurent_const rational_field)) /\
        is_atkin_lehner_aut_full N q s` THENL
   [ALL_TAC; ASM_REWRITE_TAC[ATKIN_LEHNER_INVOLUTION_FULL; I_THM]] THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP IS_ATKIN_LEHNER_AUT_FULL_ATKIN_LEHNER_INVOLUTION_FULL) THEN
  ASSUME_TAC(SPECL [`N:num`; `q:num`] ATKIN_LEHNER_INVOLUTION_FULL_GALOIS) THEN
  ABBREV_TAC `s0 = atkin_lehner_involution_full N q` THEN
  SUBGOAL_THEN `(s0:(((1->num)->real)#((1->num)->real)->bool) ->
      (((1->num)->real)#((1->num)->real)->bool)) o s0 = I`
   (fun th -> MP_TAC(AP_THM th `x:((1->num)->real)#((1->num)->real)->bool`)
       THEN REWRITE_TAC[o_THM; I_THM]) THEN
  MATCH_MP_TAC(ISPECL
   [`laurent_const rational_field`;
       `(s0:(((1->num)->real)#((1->num)->real)->bool) ->
       (((1->num)->real)#((1->num)->real)->bool)) o s0`;
    `I:(((1->num)->real)#((1->num)->real)->bool) ->
        (((1->num)->real)#((1->num)->real)->bool)`; `rational_field`;
    `x0_function_field_full rational_field (N * q)`;
    `{x | ?d. ~(d = 0) /\ d divides (N * q) /\ x = laurent_qexpand
        rational_field d (modular_jq rational_field)}`]
   GALOIS_GROUP_EQ_ON_GENERATORS) THEN
  ASM_SIMP_TAC[GALOIS_GROUP_COMPOSE] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[x0_function_field_full] THEN
    MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN
    SIMP_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD];
    REWRITE_TAC[x0_function_field_full; SUBFIELD_GENERATED_IDEMPOT];
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; PERMUTES_I; RING_AUTOMORPHISM_I;
                I_THM];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM; o_THM; I_THM] THEN X_GEN_TAC
      `y:((1->num)->real)#((1->num)->real)->bool` THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IS_ATKIN_LEHNER_AUT_FULL]) THEN
  ASM_CASES_TAC `q divides d` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `e:num` SUBST_ALL_TAC o
      GEN_REWRITE_RULE I [divides]) THEN
    DISCH_THEN(MP_TAC o SPEC `e:num`) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
    SUBGOAL_THEN `~(e = 0) /\ e divides N` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
      UNDISCH_TAC `(q * e) divides (N * q)` THEN
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [MULT_SYM] THEN
      ASM_SIMP_TAC[DIVIDES_RMUL2_EQ];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [MULT_SYM] THEN
    SIMP_TAC[];
    DISCH_THEN(MP_TAC o SPEC `d:num`) THEN
    SUBGOAL_THEN `d divides N` ASSUME_TAC THENL
     [MATCH_MP_TAC COPRIME_DIVPROD THEN EXISTS_TAC `q:num` THEN
      CONJ_TAC THENL
       [ASM_MESON_TAC[MULT_SYM]; ASM_MESON_TAC[PRIME_COPRIME_EQ; COPRIME_SYM]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[]]);;

(* The Atkin-Lehner involution over k0 is an automorphism of the function    *)
(* field of level N q over k0 that extends the involution over the           *)
(* rationals (the statement of ATKIN_LEHNER_BAR_IN_GALOIS_GROUP of           *)
(* FLT/drlevelgeomautplace.ml, in the notation of the field of level N q).   *)
let X0NQ_ATKIN_LEHNER_BAR_GALOIS = prove
 (`!(k0:B ring) (hq:real->B) N q.
        field k0 /\ ring_homomorphism(rational_field,k0) hq
        ==> atkin_lehner_bar k0 hq N q IN
            group_carrier(galois_group (k0,modular_function_field_bar k0 hq (N
                * q)) (laurent_const k0)) /\
            is_base_change_aut_of k0 hq (x0_function_field_full rational_field
                (N * q))
              (atkin_lehner_involution_full N q) (atkin_lehner_bar k0 hq N q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ATKIN_LEHNER_BAR; modular_function_field_bar] THEN
  MATCH_MP_TAC BASE_CHANGE_AUT_IN_GALOIS_GROUP THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[x0_function_field_full] THEN
    MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN
    SIMP_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `q:num`] ATKIN_LEHNER_INVOLUTION_FULL_GALOIS) THEN
  DISCH_THEN(MP_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM) THEN
  REWRITE_TAC[x0_function_field_full;
              SUBRING_GENERATED_BY_SUBFIELD_GENERATED]);;

(* The Atkin-Lehner involution of the function field of level N q over k0    *)
(* is an involution.                                                         *)
let ATKIN_LEHNER_BAR_INVOLUTION = prove
 (`!(k0:B ring) (hq:real->B) N q (x:((1->num)->B)#((1->num)->B)->bool).
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q
        ==> atkin_lehner_bar k0 hq N q (atkin_lehner_bar k0 hq N q x) = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    (REWRITE_RULE[modular_function_field_bar]
       X0NQ_ATKIN_LEHNER_BAR_GALOIS)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (ASSUME_TAC o GEN_REWRITE_RULE I [is_base_change_aut_of])) THEN
  ABBREV_TAC `al = atkin_lehner_bar (k0:B ring) hq N q` THEN
  SUBGOAL_THEN `(al:(((1->num)->B)#((1->num)->B)->bool) ->
      (((1->num)->B)#((1->num)->B)->bool)) o al = I`
   (fun th -> MP_TAC(AP_THM th `x:((1->num)->B)#((1->num)->B)->bool`) THEN
       REWRITE_TAC[o_THM; I_THM]) THEN
  MATCH_MP_TAC(ISPECL
   [`laurent_const (k0:B ring)`; `(al:(((1->num)->B)#((1->num)->B)->bool) ->
       (((1->num)->B)#((1->num)->B)->bool)) o al`;
    `I:(((1->num)->B)#((1->num)->B)->bool) ->
        (((1->num)->B)#((1->num)->B)->bool)`; `k0:B ring`;
    `laurent_base_change (rational_field,k0) (hq:real->B)
        (x0_function_field_full rational_field (N * q))`;
    `IMAGE (laurent_coeffmap (rational_field,k0) (hq:real->B))
           (ring_carrier(x0_function_field_full rational_field (N * q)))`]
   GALOIS_GROUP_EQ_ON_GENERATORS) THEN
  ASM_SIMP_TAC[GALOIS_GROUP_COMPOSE] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[laurent_base_change] THEN
    MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN ASM_SIMP_TAC[LAURENT_FIELD];
    REWRITE_TAC[laurent_base_change; SUBFIELD_GENERATED_IDEMPOT];
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; PERMUTES_I; RING_AUTOMORPHISM_I;
                I_THM];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_IMAGE; o_THM; I_THM] THEN X_GEN_TAC
      `y:((1->num)->real)#((1->num)->real)->bool` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`laurent_const rational_field`; `atkin_lehner_involution_full N q`;
    `rational_field`; `x0_function_field_full rational_field (N * q)`;
        `y:((1->num)->real)#((1->num)->real)->bool`]
   GALOIS_GROUP_IN_CARRIER) THEN
  ASM_REWRITE_TAC[ATKIN_LEHNER_INVOLUTION_FULL_GALOIS] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ATKIN_LEHNER_INVOLUTION_FULL_INVOLUTION]);;

(* The action of the Atkin-Lehner involution on the places of level N q.     *)
let ATKIN_LEHNER_BAR_PLACE_IMAGE = prove
 (`!(k0:B ring) (hq:real->B) N q W.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
            (laurent_const k0) (W)
        ==> curve_place (k0,modular_function_field_bar k0 hq (N * q))
            (laurent_const k0) (IMAGE (atkin_lehner_bar k0 hq N q) W) /\
            IMAGE (atkin_lehner_bar k0 hq N q) (IMAGE (atkin_lehner_bar k0 hq N
                q) W) = W /\
            (!x. x IN ring_carrier(modular_function_field_bar k0 hq (N * q))
                 ==> curve_ord (modular_function_field_bar k0 hq (N * q))
                     (IMAGE (atkin_lehner_bar k0 hq N q) W) (atkin_lehner_bar
                     k0 hq N q x) =
                     curve_ord (modular_function_field_bar k0 hq (N * q)) W
                         x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_IMAGE THEN EXISTS_TAC `I:B->B` THEN
    ASM_REWRITE_TAC[RING_AUTOMORPHISM_I; I_THM] THEN
    ASM_SMT_TAC[GALOIS_GROUP_FIXES];
    REWRITE_TAC[GSYM IMAGE_o] THEN
    MATCH_MP_TAC(SET_RULE `(!x:A. f x = x) ==> IMAGE f s = s`) THEN
    ASM_SIMP_TAC[o_THM; ATKIN_LEHNER_BAR_INVOLUTION];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
      `laurent_const (k0:B ring)`] CURVE_ORD_IMAGE) THEN
    ASM_REWRITE_TAC[]]);;

(* A filtered image of the image of a divisor under tau is the filtered      *)
(* image of the divisor, when the filters and the maps correspond under tau. *)
let FRAG_EXTEND_FILTER_IMAGE_TRANSPORT = prove
 (`!(tau:A->A) (p:A->bool) (p':A->bool) (r:A->B) (r':A->B) d.
        (!x. x IN frag_support d ==> (p(tau x) <=> p' x) /\ r(tau x) = r' x)
        ==> frag_extend (frag_of o r)
             (frag_extend (\x. if p x then frag_of x else frag_0)
               (frag_extend (frag_of o tau) d)) =
            frag_extend (frag_of o r')
             (frag_extend (\x. if p' x then frag_of x else frag_0) d)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[FRAG_EXTEND_COMPOSE; FRAG_EXTEND_EXTEND] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[o_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[FRAG_EXTEND_OF; FRAG_EXTEND_0; o_THM]);;

(* The ring of integers of a regular prolongation lies in the field.         *)
let REGULAR_PROLONGATION_SUBSET = prove
 (`!k l (h:A->B) v (fb:C ring) s w r.
        regular_prolongation (k,l) h v (fb,s) (w,r)
        ==> w SUBSET ring_carrier l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[regular_prolongation; valuation_subring] THEN
  SIMP_TAC[SUBRING_OF_IMP_SUBSET]);;

(* The Atkin-Lehner involution maps the function field into itself.          *)
let ATKIN_LEHNER_BAR_IN_CARRIER = prove
 (`!(k0:B ring) (hq:real->B) N q x.
        x IN ring_carrier(modular_function_field_bar k0 hq (N * q))
        ==> atkin_lehner_bar k0 hq N q x IN
            ring_carrier(modular_function_field_bar k0 hq (N * q))`,
  REWRITE_TAC[modular_function_field_bar; ATKIN_LEHNER_BAR;
              BASE_CHANGE_AUT_IN_CARRIER]);;

(* The involution exchanges the two prolongations of a tuple and their       *)
(* residue maps.                                                             *)
let X0NQ_TUPLE_ATKIN_LEHNER_TRANSPORT = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 f.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
        prolongation_tuple k k0 hq q N v red (kr,res)
            (redbar,iota,(w1,r1),(w2,r2)) /\
        f IN w1 /\ f IN w2
        ==> f IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            atkin_lehner_bar k0 hq N q f IN w1 /\ atkin_lehner_bar k0 hq N q f
                IN w2 /\
            r1(atkin_lehner_bar k0 hq N q f) = r2 f /\ r2(atkin_lehner_bar k0
                hq N q f) = r1 f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PROLONGATION_TUPLE] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET] o
    MATCH_MP REGULAR_PROLONGATION_SUBSET) THEN
  SUBGOAL_THEN `(f:((1->num)->B)#((1->num)->B)->bool) IN
      ring_carrier(modular_function_field_bar k0 hq (N * q))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ATKIN_LEHNER_BAR_IN_CARRIER) THEN
  SUBGOAL_THEN `atkin_lehner_bar k0 hq N q (atkin_lehner_bar k0 hq N q
      (f:((1->num)->B)#((1->num)->B)->bool)) = f` ASSUME_TAC THENL
   [MATCH_MP_TAC ATKIN_LEHNER_BAR_INVOLUTION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `atkin_lehner_bar k0 hq N q
      (f:((1->num)->B)#((1->num)->B)->bool) IN w1 /\ atkin_lehner_bar k0 hq N q
      f IN w2` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]);;

(* The image under the involution of the divisor of f is the divisor of the  *)
(* image of f.                                                               *)
let X0NQ_ATKIN_LEHNER_DIVISOR = prove
 (`!(k0:B ring) (hq:real->B) N q f D.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
        f IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
        D IN group_carrier(free_abelian_group {W | curve_place
            (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0)
            W}) /\
        (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
            (laurent_const k0) (W)
             ==> dest_frag D W = curve_ord (modular_function_field_bar k0 hq (N
                 * q)) W f)
        ==> frag_extend (frag_of o IMAGE (atkin_lehner_bar k0 hq N q)) D IN
            group_carrier(free_abelian_group {W | curve_place
            (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0)
            W}) /\
            (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                (laurent_const k0) (W)
                 ==> dest_frag (frag_extend (frag_of o IMAGE (atkin_lehner_bar
                     k0 hq N q)) D) W =
                     curve_ord (modular_function_field_bar k0 hq (N * q)) W
                         (atkin_lehner_bar k0 hq N q f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_DIVISOR_IMAGE THEN EXISTS_TAC `I:B->B` THEN
    ASM_REWRITE_TAC[RING_AUTOMORPHISM_I; I_THM] THEN
    ASM_SMT_TAC[GALOIS_GROUP_FIXES];
    ALL_TAC] THEN
  X_GEN_TAC `W:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
      `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
    ATKIN_LEHNER_BAR_PLACE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                 `IMAGE (atkin_lehner_bar k0 hq N q)
                     (W:(((1->num)->B)#((1->num)->B)->bool)->bool)`]
    ATKIN_LEHNER_BAR_PLACE_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `f:((1->num)->B)#((1->num)->B)->bool` o CONJUNCT2 o
      CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_const (k0:B ring)`; `atkin_lehner_bar (k0:B ring) hq N q`;
    `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`; `IMAGE
        (atkin_lehner_bar k0 hq N q)
        (W:(((1->num)->B)#((1->num)->B)->bool)->bool)`]
   CURVE_DIVISOR_IMAGE_APPLY) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* One side of a tuple                                                       *)
(* ------------------------------------------------------------------------- *)

(* The involution carries the integers of each prolongation of a tuple into  *)
(* those of the other, and the residue maps correspond.                      *)
let X0NQ_TUPLE_ATKIN_LEHNER_ONE_SIDED = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) (kr:C ring) (res:B->C)
     redbar iota w1 r1 w2 r2 f.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
        prolongation_tuple k k0 hq q N v red (kr,res)
            (redbar,iota,(w1,r1),(w2,r2))
        ==> (f IN w1
             ==> f IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
                 atkin_lehner_bar k0 hq N q f IN w2 /\ r2(atkin_lehner_bar k0
                     hq N q f) = r1 f) /\
            (f IN w2
             ==> f IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
                 atkin_lehner_bar k0 hq N q f IN w1 /\ r1(atkin_lehner_bar k0
                     hq N q f) = r2 f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PROLONGATION_TUPLE] THEN STRIP_TAC THEN
  EVERY_ASSUM(fun th ->
    try ASSUME_TAC(GEN_REWRITE_RULE I [SUBSET]
          (MATCH_MP REGULAR_PROLONGATION_SUBSET th))
    with Failure _ -> ALL_TAC) THEN
  CONJ_TAC THEN DISCH_TAC THEN
  (SUBGOAL_THEN `(f:((1->num)->B)#((1->num)->B)->bool) IN
      ring_carrier(modular_function_field_bar k0 hq (N * q))` ASSUME_TAC THENL
    [ASM_SIMP_TAC[]; ALL_TAC] THEN
   FIRST_ASSUM(ASSUME_TAC o MATCH_MP ATKIN_LEHNER_BAR_IN_CARRIER) THEN
   SUBGOAL_THEN `atkin_lehner_bar (k0:B ring) hq N q (atkin_lehner_bar (k0:B
       ring) hq N q (f:((1->num)->B)#((1->num)->B)->bool)) = f` ASSUME_TAC
       THENL
    [MATCH_MP_TAC ATKIN_LEHNER_BAR_INVOLUTION THEN ASM_REWRITE_TAC[];
     ALL_TAC] THEN
   ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]));;

(* ------------------------------------------------------------------------- *)
(* The image of a place: membership, reductions, strict kinds                *)
(* ------------------------------------------------------------------------- *)

(* A function lies in the image of a set under the involution iff its image  *)
(* lies in the set.                                                          *)
let ATKIN_LEHNER_BAR_IMAGE_MEM = prove
 (`!(k0:B ring) (hq:real->B) N q (W:(((1->num)->B)#((1->num)->B)->bool)->bool)
     x.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q
        ==> (x IN IMAGE (atkin_lehner_bar k0 hq N q) W <=> atkin_lehner_bar k0
            hq N q x IN W)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:((1->num)->B)#((1->num)->B)->bool`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    ASM_SIMP_TAC[ATKIN_LEHNER_BAR_INVOLUTION];
    DISCH_TAC THEN EXISTS_TAC `atkin_lehner_bar (k0:B ring) hq N q
        (x:((1->num)->B)#((1->num)->B)->bool)` THEN
    ASM_SIMP_TAC[ATKIN_LEHNER_BAR_INVOLUTION]]);;

(* Where the involution exchanges the two maps of the level N, the image of  *)
(* a place has the two reductions of the place exchanged, and is of strict   *)
(* first kind iff the place is of strict second kind, and conversely.        *)
let X0NQ_ATKIN_LEHNER_REDUCE_SWAP = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (W:(((1->num)->B)#((1->num)->B)->bool)->bool).
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
        (!x. x IN ring_carrier(modular_function_field_bar k0 hq N) ==>
            atkin_lehner_bar k0 hq N q (hecke_alpha_bar k0 N q x) =
            hecke_beta_bar k0 N q x) /\ (!x. x IN
            ring_carrier(modular_function_field_bar k0 hq N) ==>
            atkin_lehner_bar k0 hq N q (hecke_beta_bar k0 N q x) =
            hecke_alpha_bar k0 N q x)
        ==> place_spec_reduce_fst k0 hq N q sp (IMAGE (atkin_lehner_bar k0 hq N
            q) W) = place_spec_reduce_snd k0 hq N q sp W /\
            place_spec_reduce_snd k0 hq N q sp (IMAGE (atkin_lehner_bar k0 hq N
                q) W) = place_spec_reduce_fst k0 hq N q sp W /\
            (place_spec_strict_fst k k0 hq N q sp (IMAGE (atkin_lehner_bar k0
                hq N q) W) <=> place_spec_strict_snd k k0 hq N q sp W) /\
            (place_spec_strict_snd k k0 hq N q sp (IMAGE (atkin_lehner_bar k0
                hq N q) W) <=> place_spec_strict_fst k k0 hq N q sp W)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT
   `(a /\ b) /\ (a /\ b ==> c /\ d) ==> a /\ b /\ c /\ d`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[place_spec_reduce_fst; place_spec_reduce_snd] THEN
    CONJ_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC
        `x:((1->num)->B)#((1->num)->B)->bool` THEN
    ASM_SIMP_TAC[ATKIN_LEHNER_BAR_IMAGE_MEM] THEN
    ASM_CASES_TAC `(x:((1->num)->B)#((1->num)->B)->bool) IN
        ring_carrier(modular_function_field_bar k0 hq N)` THEN ASM_SIMP_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    ASM_REWRITE_TAC[place_spec_strict_fst; place_spec_strict_snd] THEN
    CONJ_TAC THEN
    MATCH_MP_TAC(TAUT `(a <=> a') ==> (a /\ b <=> a' /\ b)`) THEN
    MATCH_ACCEPT_TAC EQ_SYM_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The one-sided divisor laws carried from one side to the other             *)
(* ------------------------------------------------------------------------- *)

(* Where the involution exchanges the two maps of the level N: if the        *)
(* divisor of every unit f of w2, filtered to the places of strict second    *)
(* kind and pushed forward by the second reduction, has at every place u     *)
(* not fixed by the square of Frobenius the order of the second residue of   *)
(* f, then the same holds for the units of w1, the places of strict first    *)
(* kind, the first reduction and the first residue. (The law for f in w1 is  *)
(* the law for its image under the involution, a unit of w2 with the same    *)
(* residue, whose divisor is the image of the divisor of f.)                 *)
let X0NQ_DIVISOR_LAW_FST_ONE_SIDED_OF_SND = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
        prolongation_tuple k k0 hq q N v red (kr,res)
            (redbar,iota,(w1,r1),(w2,r2)) /\
        (!x. x IN ring_carrier(modular_function_field_bar k0 hq N) ==>
            atkin_lehner_bar k0 hq N q (hecke_alpha_bar k0 N q x) =
            hecke_beta_bar k0 N q x) /\ (!x. x IN
            ring_carrier(modular_function_field_bar k0 hq N) ==>
            atkin_lehner_bar k0 hq N q (hecke_beta_bar k0 N q x) =
            hecke_alpha_bar k0 N q x) /\
        (!f D u. f IN w2 /\ ~(r2 f = ring_0(x0_function_field_full kr N)) /\ D
            IN group_carrier(free_abelian_group {W | curve_place
            (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0)
            W}) /\ (!W. curve_place (k0,modular_function_field_bar k0 hq (N *
            q)) (laurent_const k0) W ==> dest_frag D W = curve_ord
            (modular_function_field_bar k0 hq (N * q)) W f) /\ curve_place
            (k,x0_function_field k N) (laurent_const k) u /\
            ~(frob_on_places_geom_level k q N (frob_on_places_geom_level k q N
            u) = u) ==> dest_frag (frag_extend (frag_of o place_spec_reduce_snd
            k0 hq N q sp) (frag_extend (\W. if place_spec_strict_snd k k0 hq N
            q sp W then frag_of W else frag_0) D)) u = curve_ord
            (x0_function_field k N) u (iota(r2 f)))
        ==> (!f D u. f IN w1 /\ ~(r1 f = ring_0(x0_function_field_full kr N))
            /\ D IN group_carrier(free_abelian_group {W | curve_place
            (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0)
            W}) /\ (!W. curve_place (k0,modular_function_field_bar k0 hq (N *
            q)) (laurent_const k0) W ==> dest_frag D W = curve_ord
            (modular_function_field_bar k0 hq (N * q)) W f) /\ curve_place
            (k,x0_function_field k N) (laurent_const k) u /\
            ~(frob_on_places_geom_level k q N (frob_on_places_geom_level k q N
            u) = u) ==> dest_frag (frag_extend (frag_of o place_spec_reduce_fst
            k0 hq N q sp) (frag_extend (\W. if place_spec_strict_fst k k0 hq N
            q sp W then frag_of W else frag_0) D)) u = curve_ord
            (x0_function_field k N) u (iota(r1 f)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`f:((1->num)->B)#((1->num)->B)->bool`;
      `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
      `u:(((1->num)->A)#((1->num)->A)->bool)->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL X0NQ_TUPLE_ATKIN_LEHNER_ONE_SIDED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPEC_ALL X0NQ_ATKIN_LEHNER_DIVISOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`atkin_lehner_bar (k0:B ring) hq N q
       (f:((1->num)->B)#((1->num)->B)->bool)`;
    `frag_extend (frag_of o IMAGE (atkin_lehner_bar (k0:B ring) hq N q))
        (D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag)`;
    `(u:(((1->num)->A)#((1->num)->A)->bool)->bool)`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC FRAG_EXTEND_FILTER_IMAGE_TRANSPORT THEN
  X_GEN_TAC `W:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
       `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
       ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
    `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
        X0NQ_ATKIN_LEHNER_REDUCE_SWAP) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

type_invention_error := mg_x0model_atkinlehner_saved_tie;;
the_interface := mg_x0model_atkinlehner_saved_interface;;
