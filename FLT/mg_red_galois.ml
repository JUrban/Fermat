(* ========================================================================= *)
(* The Galois action after the reduction of q-expansions.                    *)
(*                                                                           *)
(* k an algebraic closure of the rationals, v a valuation ring of k with     *)
(* maximal ideal m over a prime l, G of finite index in SL2(Z) with the      *)
(* translation, and the reduction of the degree-zero divisor classes of the  *)
(* q-expansion field of G over k to those of the field over the residue      *)
(* field (reduction_qexp_mod_l). Under the reduction inputs:                 *)
(*   an element of the inertia group at m acts trivially after reduction;    *)
(*   a Frobenius element at m acts after reduction as the pushforward along  *)
(*   the q-expansion Frobenius f(q) -> f(q^l).                               *)
(*                                                                           *)
(* Both come from one statement on a place reduction rr and semilinear       *)
(* automorphisms s of the field over k and ph of the field over the residue  *)
(* field: if the reduction of s y is ph of the reduction of y for the        *)
(* integral series y, then the maps of places IMAGE ph o rr and              *)
(* rr o IMAGE s agree on the divisors of the integral series                 *)
(* (LAURENT_PLACE_REDUCTION_SEMILINEAR_AGREE), so on every divisor of        *)
(* degree 0 (CURVE_PLACE_MAP_SEMILINEAR_INTERTWINE, by                       *)
(* CURVE_PLACE_MAPS_EQ_OR_CONST), and the reduction of classes intertwines   *)
(* the two actions (CURVE_PIC0_MAP_SEMILINEAR_INTERTWINE). For the inertia   *)
(* group ph is the identity; for a Frobenius element ph is the Frobenius of  *)
(* the coefficients, whose action on the classes is the pushforward          *)
(* (QEXP_FROBENIUS_PUSHFORWARD_MOD_L_EQ_QEXP_ARITH_FROB_C_SMUL of            *)
(* FLT/modcurve_qexpfrobpushsmul.ml).                                        *)
(* ========================================================================= *)

let mg_red_galois_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_red_base.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "Library/sl2z.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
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
needs "Elliptic/posdef.ml";;
type_invention_error := false;;
needs "Elliptic/descent3.ml";;
type_invention_error := false;;
needs "Elliptic/ecrank.ml";;
type_invention_error := false;;
needs "Elliptic/ectorsion.ml";;
type_invention_error := false;;
needs "Elliptic/edsval.ml";;
type_invention_error := false;;
needs "Elliptic/frey.ml";;
type_invention_error := false;;
needs "Elliptic/minimal.ml";;
type_invention_error := false;;
needs "Elliptic/ecjinv.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/mf_levelaut.ml";;
type_invention_error := false;;
needs "FLT/cohlevel.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_gamma0counts.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_levelhgauss.ml";;
type_invention_error := false;;
needs "FLT/mf_gammahhecke.ml";;
type_invention_error := false;;
needs "FLT/modcurve_hauptmodul.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_zcyclo.ml";;
type_invention_error := false;;
needs "FLT/mf_wpqexp.ml";;
type_invention_error := false;;
needs "FLT/mf_levelnstruct.ml";;
type_invention_error := false;;
needs "FLT/mf_wptorsqn.ml";;
type_invention_error := false;;
needs "FLT/mf_frickeint.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_levelfraction.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_heckeintegral.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/mf_wptorspkg.ml";;
type_invention_error := false;;
needs "FLT/mf_frickeorbit.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_qcoeffwidth.ml";;
type_invention_error := false;;
needs "FLT/holomorphic_monicrel.ml";;
type_invention_error := false;;
needs "FLT/uhp_monicrel.ml";;
type_invention_error := false;;
needs "FLT/mf_levelfracstable.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_sigmatransport.ml";;
type_invention_error := false;;
needs "FLT/mf_cyclorational.ml";;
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
type_invention_error := false;;
needs "FLT/mf_xhqexpratio.ml";;
type_invention_error := false;;
needs "FLT/jonehecke_comm.ml";;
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
needs "FLT/modcurve_qexpfrobsmul.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_qexpfrobpushsmul.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/integralextend.ml";;
type_invention_error := false;;
needs "FLT/valuationtr14.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/valuationtr23.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_charpred.ml";;
type_invention_error := true;;

let mg_red_galois_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* General lemmas.                                                           *)
(* ------------------------------------------------------------------------- *)

(* A constant map of places, all places of degree 1: a divisor of degree 0   *)
(* goes to 0.                                                                *)

let CURVE_PLACE_MAP_CONST_DIVISOR_DEGREE_0 = prove
 (`!k1 l1 (h1:A->B) (r:(B->bool)->C) d.
        (!w w'. curve_place (k1,l1) h1 w /\ curve_place (k1,l1) h1 w'
                ==> r w = r w') /\
        (!w. curve_place (k1,l1) h1 w
             ==> curve_place_degree (k1,l1) h1 w = 1) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k1,l1) h1 w})
            /\
        curve_divisor_degree (k1,l1) h1 d = &0
        ==> frag_extend (frag_of o r) d = frag_0`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `d:(B->bool)frag = frag_0` THEN
  ASM_REWRITE_TAC[FRAG_EXTEND_0] THEN
  SUBGOAL_THEN `?p:B->bool. p IN frag_support d` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MEMBER_NOT_EMPTY; FRAG_SUPPORT_EQ_EMPTY]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k1:A ring`; `l1:B ring`; `h1:A->B`; `r:(B->bool)->C`; `p:B->bool`;
    `d:(B->bool)frag`] CURVE_PLACE_MAP_CONST_DIVISOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `d IN group_carrier
            (free_abelian_group {w | curve_place (k1,l1) (h1:A->B) w})` THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
    ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC FRAG_MODULE]);;

(* The image of the divisor of y under a semilinear automorphism s is the    *)
(* divisor of s y.                                                           *)

let CURVE_DIVISOR_IMAGE_PRINCIPAL_ORD = prove
 (`!k l (h:A->B) s t d y.
        ring_automorphism l s /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> s(h c) = h(t c)) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        y IN ring_carrier l /\
        (!w. curve_place (k,l) h w ==> dest_frag d w = curve_ord l w y)
        ==> !w. curve_place (k,l) h w
                ==> dest_frag (frag_extend (frag_of o IMAGE s) d) w =
                    curve_ord l w (s y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?s':B->B. ring_isomorphisms (l,l) (s,s')`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; ring_isomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `(w:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[CURVE_PLACE_IMP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `s:B->B`; `s':B->B`; `w:B->bool`]
    RING_ISOMORPHISMS_IMAGE_INVERSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) (IMAGE (s':B->B) w)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `s':B->B`; `t:A->A`]
     CURVE_PLACE_IMAGE_INVERSE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `d:(B->bool)frag`;
    `IMAGE (s':B->B) w`] CURVE_DIVISOR_IMAGE_APPLY) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `IMAGE (s':B->B) w`;
    `y:B`] CURVE_ORD_IMAGE) THEN
  ASM_SIMP_TAC[] THEN MESON_TAC[]);;

(* The residue field of a valuation ring of an algebraically closed field,   *)
(* as a quotient ring, is algebraically closed.                              *)

let VALUATION_SUBRING_QUOTIENT_ALGCLOSED = prove
 (`!(k:A ring) v m.
        algebraically_closed_field k /\ valuation_subring k v /\
        maximal_ideal (subring_generated k v) m
        ==> algebraically_closed_field
             (quotient_ring (subring_generated k v) m)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(v:A->bool) subring_of k` ASSUME_TAC THENL
   [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`;
    `quotient_ring (subring_generated (k:A ring) v) m`;
    `ring_coset (subring_generated (k:A ring) v) m`]
   VALUATION_SUBRING_RESIDUE_ALGCLOSED) THEN
  ASM_SIMP_TAC[FIELD_QUOTIENT_RING; RING_HOMOMORPHISM_RING_COSET] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL;
                 CARRIER_SUBRING_GENERATED_SUBRING] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_REFL THEN
  ASM_SIMP_TAC[QUOTIENT_RING; CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_IMAGE] THEN MESON_TAC[]);;

(* Semilinear automorphisms s of (k,l) and ph of (k',l') and a map rr of     *)
(* places: if IMAGE ph o rr and rr o IMAGE s agree on a set of divisors      *)
(* that generates the principal ones, they agree on every divisor of degree  *)
(* 0 (the degree-zero classes divisible, the places of degree 1).            *)

let CURVE_PLACE_MAP_SEMILINEAR_INTERTWINE = prove
 (`!k l (h:A->B) k' l' (h':C->D) (rr:(B->bool)->(D->bool)) s t ph gens.
        field_extension (k,l) h /\
        ring_automorphism l s /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> s(h c) = h(t c)) /\
        ring_automorphism l' ph /\
        (!w. curve_place (k,l) h w ==> curve_place (k',l') h' (rr w)) /\
        curve_principal_divisors (k,l) h SUBSET
        group_carrier
         (subgroup_generated
           (free_abelian_group {w | curve_place (k,l) h w}) gens) /\
        (!d. d IN group_carrier
                   (free_abelian_group {w | curve_place (k,l) h w}) /\
             d IN gens
             ==> frag_extend (frag_of o (IMAGE ph o rr)) d =
                 frag_extend (frag_of o (rr o IMAGE s)) d) /\
        (!w. curve_place (k,l) h w ==> curve_place_degree (k,l) h w = 1) /\
        (!n x. ~(n = 0) /\ x IN group_carrier(curve_pic0 (k,l) h)
               ==> ?y. y IN group_carrier(curve_pic0 (k,l) h) /\
                       group_pow (curve_pic0 (k,l) h) y n = x)
        ==> !d. d IN group_carrier
                      (free_abelian_group {w | curve_place (k,l) h w}) /\
                curve_divisor_degree (k,l) h d = &0
                ==> frag_extend (frag_of o (IMAGE ph o rr)) d =
                    frag_extend (frag_of o (rr o IMAGE s)) d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `IMAGE (ph:D->D) o (rr:(B->bool)->(D->bool))`;
    `(rr:(B->bool)->(D->bool)) o IMAGE (s:B->B)`;
    `gens:(B->bool)frag->bool`] CURVE_PLACE_MAPS_EQ_OR_CONST) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  STRIP_TAC THEN X_GEN_TAC `d:(B->bool)frag` THEN STRIP_TAC THENL
   [MATCH_MP_TAC FRAG_EXTEND_EQ THEN X_GEN_TAC `w:B->bool` THEN
    DISCH_TAC THEN REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`) THEN REWRITE_TAC[o_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC
     `d IN group_carrier
            (free_abelian_group {w | curve_place (k,l) (h:A->B) w})` THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?ph':D->D. ring_isomorphisms (l',l') (ph,ph')`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; ring_isomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w w'. curve_place (k,l) (h:A->B) w /\ curve_place (k,l) h w'
           ==> (rr:(B->bool)->(D->bool)) w = rr w'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`l':D ring`; `ph:D->D`; `ph':D->D`;
      `(rr:(B->bool)->(D->bool)) w`; `(rr:(B->bool)->(D->bool)) w'`]
     RING_ISOMORPHISMS_IMAGE_INJ) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[CURVE_PLACE_IMP]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`w:B->bool`; `w':B->bool`]) THEN
    ASM_REWRITE_TAC[o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_extend (frag_of o (IMAGE (ph:D->D) o (rr:(B->bool)->(D->bool)))) d =
    frag_0 /\
    frag_extend (frag_of o (rr o IMAGE (s:B->B))) d = frag_0`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_PLACE_MAP_CONST_DIVISOR_DEGREE_0) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`frag_of o (rr:(B->bool)->(D->bool))`; `IMAGE (s:B->B)`;
      `d:(B->bool)frag`] FRAG_EXTEND_COMPOSE) THEN
    REWRITE_TAC[o_ASSOC] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_PLACE_MAP_CONST_DIVISOR_DEGREE_0) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_DIVISOR_IMAGE THEN EXISTS_TAC `t:A->A` THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `t:A->A`;
        `d:(B->bool)frag`] CURVE_DIVISOR_DEGREE_IMAGE) THEN
      ASM_SIMP_TAC[]]]);;

(* On the classes: a map red of degree-zero classes given by the map rr of   *)
(* places intertwines the action of s with the action of ph.                 *)

let CURVE_PIC0_MAP_SEMILINEAR_INTERTWINE = prove
 (`!k l (h:A->B) k' l' (h':C->D) (rr:(B->bool)->(D->bool)) red s t ph tb.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        ring_automorphism l s /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> s(h c) = h(t c)) /\
        ring_automorphism l' ph /\ ring_automorphism k' tb /\
        (!c. c IN ring_carrier k' ==> ph(h' c) = h'(tb c)) /\
        (!w. curve_place (k,l) h w
             ==> curve_place (k',l') h' (rr w) /\
                 curve_place_degree (k',l') h' (rr w) =
                 curve_place_degree (k,l) h w) /\
        (!d. d IN group_carrier
                   (free_abelian_group {w | curve_place (k,l) h w}) /\
             curve_divisor_degree (k,l) h d = &0
             ==> red (right_coset
                       (free_abelian_group {w | curve_place (k,l) h w})
                       (curve_principal_divisors (k,l) h INTER
                        {e | curve_divisor_degree (k,l) h e = &0}) d) =
                 right_coset
                  (free_abelian_group {w | curve_place (k',l') h' w})
                  (curve_principal_divisors (k',l') h' INTER
                   {e | curve_divisor_degree (k',l') h' e = &0})
                  (frag_extend (frag_of o rr) d)) /\
        (!d. d IN group_carrier
                   (free_abelian_group {w | curve_place (k,l) h w}) /\
             curve_divisor_degree (k,l) h d = &0
             ==> frag_extend (frag_of o (IMAGE ph o rr)) d =
                 frag_extend (frag_of o (rr o IMAGE s)) d)
        ==> !x. x IN group_carrier(curve_pic0 (k,l) h)
                ==> red (IMAGE (frag_extend (frag_of o IMAGE s)) x) =
                    IMAGE (frag_extend (frag_of o IMAGE ph)) (red x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (l:B ring) /\ field (l':D ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  ASM_SIMP_TAC[CURVE_PIC0; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `d:(B->bool)frag` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `t:A->A`;
    `d:(B->bool)frag`] CURVE_PIC0_IMAGE_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `frag_extend (frag_of o IMAGE (s:B->B)) d IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    curve_divisor_degree (k,l) h (frag_extend (frag_of o IMAGE s) d) = &0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_DIVISOR_IMAGE THEN EXISTS_TAC `t:A->A` THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `t:A->A`;
        `d:(B->bool)frag`] CURVE_DIVISOR_DEGREE_IMAGE) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `frag_extend (frag_of o (rr:(B->bool)->(D->bool))) d IN
    group_carrier(free_abelian_group {w | curve_place (k',l') (h':C->D) w}) /\
    curve_divisor_degree (k',l') h' (frag_extend (frag_of o rr) d) = &0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        CURVE_PLACE_MAP_DIVISOR) THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `k':C ring`; `l':D ring`;
        `h':C->D`; `rr:(B->bool)->(D->bool)`; `d:(B->bool)frag`]
       CURVE_PLACE_MAP_DIVISOR_DEGREE) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k':C ring`; `l':D ring`; `h':C->D`; `ph:D->D`; `tb:C->C`;
    `frag_extend (frag_of o (rr:(B->bool)->(D->bool))) d`]
   CURVE_PIC0_IMAGE_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`frag_of o (rr:(B->bool)->(D->bool))`; `IMAGE (s:B->B)`;
    `d:(B->bool)frag`] FRAG_EXTEND_COMPOSE) THEN
  MP_TAC(ISPECL
   [`frag_of o IMAGE (ph:D->D)`; `rr:(B->bool)->(D->bool)`;
    `d:(B->bool)frag`] FRAG_EXTEND_COMPOSE) THEN
  REWRITE_TAC[GSYM o_ASSOC] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A place reduction rr of q-expansions and semilinear automorphisms s, ph   *)
(* with: the reduction of s y is ph of the reduction of y for the integral   *)
(* series y. Then IMAGE ph o rr and rr o IMAGE s agree on the divisors of    *)
(* the integral series.                                                      *)
(* ------------------------------------------------------------------------- *)

let LAURENT_PLACE_REDUCTION_SEMILINEAR_AGREE = prove
 (`!(L:B ring) (h:real->B) v (kb:C ring) pr f0 fb rr s t ph tb.
        field_extension (L,laurent_base_change (rational_field,L) h f0)
            (laurent_const L) /\
        field_extension (kb,fb) (laurent_const kb) /\
        ring_0 fb = ring_0 (laurent_field kb) /\
        is_laurent_place_reduction L h v kb pr f0 fb rr /\
        ring_automorphism (laurent_base_change (rational_field,L) h f0) s /\
            ring_automorphism L t /\
        (!c. c IN ring_carrier L
             ==> s (laurent_const L c) = laurent_const L (t c)) /\
        ring_automorphism fb ph /\ ring_automorphism kb tb /\
        (!c. c IN ring_carrier kb
             ==> ph (laurent_const kb c) = laurent_const kb (tb c)) /\
        (!y. y IN ring_carrier (laurent_base_change (rational_field,L) h f0) /\
             (!i. laurent_coeff L i y IN v) /\
             laurent_coeffmap (L,kb) pr y IN ring_carrier fb
             ==> (!i. laurent_coeff L i (s y) IN v) /\
                 laurent_coeffmap (L,kb) pr (s y) =
                 ph (laurent_coeffmap (L,kb) pr y))
        ==> !d. d IN group_carrier
                      (free_abelian_group
                        {w | curve_place (L,laurent_base_change
                            (rational_field,L) h f0) (laurent_const L) w}) /\
                d IN laurent_integral_principal_divisors L h v kb pr f0 fb
                ==> frag_extend (frag_of o (IMAGE ph o rr)) d =
                    frag_extend (frag_of o (rr o IMAGE s)) d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(LABEL_TAC "tw") THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [is_laurent_place_reduction]) THEN
  FIRST_X_ASSUM(LABEL_TAC "ord") THEN
  X_GEN_TAC `d:((((1->num)->B)#((1->num)->B)->bool)->bool)frag` THEN
  REWRITE_TAC[laurent_integral_principal_divisors; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC)
     (X_CHOOSE_THEN `y:((1->num)->B)#((1->num)->B)->bool` STRIP_ASSUME_TAC)))
         THEN
  USE_THEN "tw" (MP_TAC o SPEC `y:((1->num)->B)#((1->num)->B)->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
      `?s':(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->B)#((1->num)->B)->
      bool). ring_isomorphisms (laurent_base_change (rational_field,L:B ring)
      (h:real->B) f0,laurent_base_change (rational_field,L:B ring) (h:real->B)
      f0) (s,s')`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; ring_isomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN
      `?ph':(((1->num)->C)#((1->num)->C)->bool)->(((1->num)->C)#((1->num)->C)->
      bool). ring_isomorphisms (fb,fb) (ph,ph')`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; ring_isomorphism]; ALL_TAC] THEN
  ABBREV_TAC `yb = laurent_coeffmap (L:B ring,kb:C ring) pr y` THEN
  SUBGOAL_THEN
   `(s:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->B)#((1->num)->B)->
       bool)) y IN ring_carrier (laurent_base_change (rational_field,L:B ring)
       (h:real->B) f0) /\
    (ph:(((1->num)->C)#((1->num)->C)->bool)->(((1->num)->C)#((1->num)->C)->
        bool)) yb IN ring_carrier fb /\
    ~(ph yb = ring_0 (laurent_field kb))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`laurent_base_change (rational_field,L:B ring) (h:real->B)
       f0`;
       `s:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->B)#((1->num)->B)->
       bool)`;
       `s':(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->B)#((1->num)->B)->
       bool)`]
      RING_ISOMORPHISMS_SELF_IMP) THEN
    MP_TAC(ISPECL [`fb:(((1->num)->C)#((1->num)->C)->bool)ring`;
        `ph:(((1->num)->C)#((1->num)->C)->bool)->(((1->num)->C)#((1->num)->C)->
        bool)`;
                   `ph':(((1->num)->C)#((1->num)->C)->bool)->(((1->num)->
                       C)#((1->num)->C)->bool)`] RING_ISOMORPHISMS_SELF_IMP)
                       THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_extend (frag_of o
       (rr:((((1->num)->B)#((1->num)->B)->bool)->bool)->((((1->num)->C)#((1->
       num)->C)->bool)->bool))) d IN
    group_carrier
     (free_abelian_group {w | curve_place (kb,fb) (laurent_const kb) w}) /\
    (!q. curve_place (kb,fb) (laurent_const kb) q
         ==> dest_frag (frag_extend (frag_of o rr) d) q = curve_ord fb q yb)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL [`L:B ring`; `laurent_base_change (rational_field,L:B
         ring) (h:real->B) f0`; `laurent_const (L:B ring)`]
        CURVE_PLACE_MAP_DIVISOR) THEN
      ASM_SIMP_TAC[];
      EXPAND_TAC "yb" THEN USE_THEN "ord" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_extend (frag_of o IMAGE
       (s:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->B)#((1->num)->B)->
       bool))) d IN
    group_carrier
     (free_abelian_group {w | curve_place (L,laurent_base_change
         (rational_field,L:B ring) (h:real->B) f0) (laurent_const L) w}) /\
    (!p. curve_place (L,laurent_base_change (rational_field,L:B ring)
        (h:real->B) f0) (laurent_const L) p
         ==> dest_frag (frag_extend (frag_of o IMAGE s) d) p =
             curve_ord (laurent_base_change (rational_field,L:B ring)
                 (h:real->B) f0) p (s y))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_DIVISOR_IMAGE THEN EXISTS_TAC `t:B->B` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC CURVE_DIVISOR_IMAGE_PRINCIPAL_ORD THEN EXISTS_TAC `t:B->B`
          THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_extend (frag_of o
       (rr:((((1->num)->B)#((1->num)->B)->bool)->bool)->((((1->num)->C)#((1->
       num)->C)->bool)->bool)))
     (frag_extend (frag_of o IMAGE
         (s:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->B)#((1->num)->B)->
         bool))) d) IN
    group_carrier
     (free_abelian_group {w | curve_place (kb,fb) (laurent_const kb) w}) /\
    (!q. curve_place (kb,fb) (laurent_const kb) q
         ==> dest_frag
              (frag_extend (frag_of o rr)
                (frag_extend (frag_of o IMAGE s) d)) q =
             curve_ord fb q
                 ((ph:(((1->num)->C)#((1->num)->C)->bool)->(((1->num)->C)#((1->
                 num)->C)->bool)) yb))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL [`L:B ring`; `laurent_base_change (rational_field,L:B
         ring) (h:real->B) f0`; `laurent_const (L:B ring)`]
        CURVE_PLACE_MAP_DIVISOR) THEN
      ASM_SIMP_TAC[];
      USE_THEN "ord" (MP_TAC o SPECL
       [`(s:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->B)#((1->num)->
           B)->bool)) y`;
        `frag_extend (frag_of o IMAGE
            (s:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->B)#((1->num)->
            B)->bool))) d`]) THEN
      ANTS_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_extend (frag_of o IMAGE
       (ph:(((1->num)->C)#((1->num)->C)->bool)->(((1->num)->C)#((1->num)->C)->
       bool)))
     (frag_extend (frag_of o
         (rr:((((1->num)->B)#((1->num)->B)->bool)->bool)->((((1->num)->C)#((1->
         num)->C)->bool)->bool))) d) IN
    group_carrier
     (free_abelian_group {w | curve_place (kb,fb) (laurent_const kb) w}) /\
    (!q. curve_place (kb,fb) (laurent_const kb) q
         ==> dest_frag
              (frag_extend (frag_of o IMAGE ph)
                (frag_extend (frag_of o rr) d)) q =
             curve_ord fb q (ph yb))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_DIVISOR_IMAGE THEN EXISTS_TAC `tb:C->C` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC CURVE_DIVISOR_IMAGE_PRINCIPAL_ORD THEN EXISTS_TAC `tb:C->C`
          THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`frag_of o
       (rr:((((1->num)->B)#((1->num)->B)->bool)->bool)->((((1->num)->C)#((1->
       num)->C)->bool)->bool))`;
    `IMAGE
        (s:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->B)#((1->num)->B)->
        bool))`; `d:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]
   FRAG_EXTEND_COMPOSE) THEN
  MP_TAC(ISPECL
   [`frag_of o IMAGE
       (ph:(((1->num)->C)#((1->num)->C)->bool)->(((1->num)->C)#((1->num)->C)->
       bool))`;
    `rr:((((1->num)->B)#((1->num)->B)->bool)->bool)->((((1->num)->C)#((1->
        num)->C)->bool)->bool)`;
        `d:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]
   FRAG_EXTEND_COMPOSE) THEN
  REWRITE_TAC[GSYM o_ASSOC] THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC(ISPECL
   [`kb:C ring`; `fb:(((1->num)->C)#((1->num)->C)->bool)ring`; `laurent_const
       (kb:C ring)`]
   CURVE_DIVISOR_EQ) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Three small facts.                                                        *)
(* ------------------------------------------------------------------------- *)

let QEXP_FUNCTION_FIELD_C_SUBSET_LAURENT = prove
 (`!(k:A ring) G x.
        x IN ring_carrier (qexp_function_field_c k G)
        ==> x IN ring_carrier (laurent_field k)`,
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
  MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET]);;

(* The reduction of the image of an integral series y under an automorphism  *)
(* sg of the constants that keeps v is the series with the coefficients      *)
(* pr (sg a).                                                                *)

let LAURENT_COEFFMAP_INTEGRAL_COMPOSE_UNIQUE = prove
 (`!(k:B ring) v (kb:C ring) pr sg y w.
        field k /\ field kb /\ v subring_of k /\
        ring_homomorphism (subring_generated k v,kb) pr /\
        ring_homomorphism (k,k) sg /\ (!a. a IN v ==> sg a IN v) /\
        y IN ring_carrier (laurent_field k) /\
        (!i. laurent_coeff k i y IN v) /\
        w IN ring_carrier (laurent_field kb) /\
        (!i. laurent_coeff kb i w = pr (sg (laurent_coeff k i y)))
        ==> laurent_coeffmap (k,kb) pr (laurent_coeffmap (k,k) sg y) = w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `k:B ring`; `sg:B->B`;
      `y:((1->num)->B)#((1->num)->B)->bool`]
    LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC LAURENT_COEFFMAP_INTEGRAL_UNIQUE THEN
  EXISTS_TAC `v:B->bool` THEN
  ASM_REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[]);;

let GAMMAH_FINITE_INDEX_T = prove
 (`!M H. ~(M = 0) /\ zmod_unit_subgroup M H
         ==> gammaH M H subgroup_of modular_group /\
             FINITE(group_cosets modular_group (gammaH M H)) /\
                 sl2_t IN gammaH M H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `H:num->bool`] GAMMAH_SL2Z_ARITHMETIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])
      THEN
  REWRITE_TAC[GSYM MAT2_TPOW_1] THEN MATCH_MP_TAC MAT2_TPOW_IN_GAMMAH THEN
  ASM_MESON_TAC[zmod_unit_subgroup]);;

(* ------------------------------------------------------------------------- *)
(* The reduction of q-expansions intertwines the action of an automorphism   *)
(* sg of k that keeps v with the action of a semilinear automorphism ph of   *)
(* the field over the residue field, when the reduction of the series        *)
(* sg(y) is ph of the reduction of y for the integral series y.              *)
(* ------------------------------------------------------------------------- *)

let REDUCTION_QEXP_MOD_L_SEMILINEAR = prove
 (`!(k:B ring) (h:real->B) v m G sg ph tb.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
            sl2_t IN G /\
        reduction_inputs_qexp_mod_l k h (v,m) G /\
        ring_automorphism k sg /\ (!a. a IN v ==> sg a IN v) /\
        ring_automorphism (qexp_function_field_c (quotient_ring
            (subring_generated k v) m) G) ph /\ ring_automorphism
            (quotient_ring (subring_generated k v) m) tb /\
        (!c. c IN ring_carrier (quotient_ring (subring_generated k v) m) ==> ph
            (laurent_const (quotient_ring (subring_generated k v) m) c) =
            laurent_const (quotient_ring (subring_generated k v) m) (tb c)) /\
        (!y. y IN ring_carrier (laurent_base_change (rational_field,k) h
            (qexp_function_field_c rational_field G)) /\ (!i. laurent_coeff k i
            y IN v) /\
             laurent_coeffmap (k,quotient_ring (subring_generated k v) m)
                 (ring_coset (subring_generated k v) m) y IN ring_carrier
                 (qexp_function_field_c (quotient_ring (subring_generated k v)
                 m) G)
             ==> laurent_coeffmap (k,quotient_ring (subring_generated k v) m)
                 (ring_coset (subring_generated k v) m) (laurent_coeffmap (k,k)
                 sg y) =
                 ph (laurent_coeffmap (k,quotient_ring (subring_generated k v)
                     m) (ring_coset (subring_generated k v) m) y))
        ==> !x. x IN group_carrier (curve_pic0 (k,laurent_base_change
            (rational_field,k) h (qexp_function_field_c rational_field G))
            (laurent_const k))
                ==> reduction_qexp_mod_l k h (v,m) G (IMAGE (frag_extend
                    (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) x) =
                    IMAGE (frag_extend (frag_of o IMAGE ph))
                        (reduction_qexp_mod_l k h (v,m) G x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(LABEL_TAC "tw") THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `G:mat2->bool`]
    QEXP_FIELD_BAR_CURVE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (k,k) (sg:B->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `G:mat2->bool`; `sg:B->B`]
    QEXP_FUNCTION_FIELD_C_BAR_COEFFMAP_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k
        ==> laurent_coeffmap (k:B ring,k) sg (laurent_const k c) =
            laurent_const k (sg c)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST]; ALL_TAC] THEN
  REMOVE_THEN "tw" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `kb = quotient_ring (subring_generated (k:B ring) v) m` THEN
      ABBREV_TAC `pr = ring_coset (subring_generated (k:B ring) v) m` THEN
  DISCH_THEN(LABEL_TAC "tw2") THEN
  SUBGOAL_THEN `field (kb:(B->bool)ring)` ASSUME_TAC THENL
   [EXPAND_TAC "kb" THEN
    ASM_SIMP_TAC[FIELD_QUOTIENT_RING; MAXIMAL_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (kb,qexp_function_field_c (kb:(B->bool)ring) G)
      (laurent_const (kb:(B->bool)ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `v:B->bool`; `m:B->bool`;
                 `G:mat2->bool`] REDUCTION_QEXP_MOD_L) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "plr")
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "cls"))) THEN
  USE_THEN "plr" (MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [is_laurent_place_reduction]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "pl") THEN
  SUBGOAL_THEN
   `!w. curve_place (k,qexp_function_field_c (k:B ring) G) (laurent_const k) w
        ==> curve_place (kb,qexp_function_field_c (kb:(B->bool)ring) G)
            (laurent_const (kb:(B->bool)ring)) (place_reduction_qexp_mod_l (k:B
            ring) h (v,m) G w)`
  ASSUME_TAC THENL [USE_THEN "pl" (fun th -> MESON_TAC[th]); ALL_TAC] THEN
  UNDISCH_TAC `reduction_inputs_qexp_mod_l (k:B ring) h (v,m) G` THEN
  REWRITE_TAC[reduction_inputs_qexp_mod_l; laurent_reduction_inputs;
              laurent_principal_generated_by_integral] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "gen" o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `v:B->bool`; `kb:(B->bool)ring`;
    `pr:B->B->bool`; `qexp_function_field_c rational_field G`;
        `qexp_function_field_c (kb:(B->bool)ring) G`;
    `place_reduction_qexp_mod_l (k:B ring) h (v,m) G`; `laurent_coeffmap (k:B
        ring,k) sg`; `sg:B->B`;
        `ph:(((1->num)->(B->bool))#((1->num)->(B->bool))->bool)->(((1->num)->
        (B->bool))#((1->num)->(B->bool))->bool)`;
    `tb:(B->bool)->(B->bool)`]
   LAURENT_PLACE_REDUCTION_SEMILINEAR_AGREE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[QEXP_FUNCTION_FIELD_C; CONJUNCT2 SUBFIELD_GENERATED];
      ALL_TAC] THEN
    X_GEN_TAC `y:((1->num)->B)#((1->num)->B)->bool` THEN STRIP_TAC THEN
        CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:B ring`; `k:B ring`; `sg:B->B`;
         `y:((1->num)->B)#((1->num)->B)->bool`]
        LAURENT_COEFFMAP) THEN
      ASM_SIMP_TAC[QEXP_FUNCTION_FIELD_C_SUBSET_LAURENT];
      USE_THEN "tw2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(LABEL_TAC "agr")] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `qexp_function_field_c (k:B ring) G`; `laurent_const (k:B
       ring)`; `kb:(B->bool)ring`;
    `qexp_function_field_c (kb:(B->bool)ring) G`; `laurent_const
        (kb:(B->bool)ring)`; `place_reduction_qexp_mod_l (k:B ring) h (v,m) G`;
        `laurent_coeffmap (k:B ring,k) sg`; `sg:B->B`;
        `ph:(((1->num)->(B->bool))#((1->num)->(B->bool))->bool)->(((1->num)->
        (B->bool))#((1->num)->(B->bool))->bool)`;
    `laurent_integral_principal_divisors (k:B ring) h v (kb:(B->bool)ring) pr
        (qexp_function_field_c rational_field G) (qexp_function_field_c
        (kb:(B->bool)ring) G)`]
   CURVE_PLACE_MAP_SEMILINEAR_INTERTWINE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "d0") THEN
  MP_TAC(ISPECL
   [`k:B ring`; `qexp_function_field_c (k:B ring) G`; `laurent_const (k:B
       ring)`; `kb:(B->bool)ring`;
    `qexp_function_field_c (kb:(B->bool)ring) G`; `laurent_const
        (kb:(B->bool)ring)`; `place_reduction_qexp_mod_l (k:B ring) h (v,m) G`;
        `reduction_qexp_mod_l (k:B ring) h (v,m) G`;
    `laurent_coeffmap (k:B ring,k) sg`; `sg:B->B`;
        `ph:(((1->num)->(B->bool))#((1->num)->(B->bool))->bool)->(((1->num)->
        (B->bool))#((1->num)->(B->bool))->bool)`; `tb:(B->bool)->(B->bool)`]
   CURVE_PIC0_MAP_SEMILINEAR_INTERTWINE) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Inertia acts trivially after reduction.                                   *)
(* ------------------------------------------------------------------------- *)

let REDUCTION_QEXP_MOD_L_SMUL_EQ_SELF_OF_MEM_INERTIA = prove
 (`!(k:B ring) (h:real->B) v m G sg x.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
            sl2_t IN G /\
        reduction_inputs_qexp_mod_l k h (v,m) G /\
        sg IN group_carrier
               (inertia_group (rational_field,k) h (subring_generated k v) m)
                   /\
        x IN group_carrier (curve_pic0 (k,laurent_base_change
            (rational_field,k) h (qexp_function_field_c rational_field G))
            (laurent_const k))
        ==> reduction_qexp_mod_l k h (v,m) G (IMAGE (frag_extend (frag_of o
            IMAGE (laurent_coeffmap (k,k) sg))) x) =
            reduction_qexp_mod_l k h (v,m) G x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `G:mat2->bool`]
    QEXP_FIELD_BAR_CURVE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier (subring_generated (k:B ring) v) = v`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (subring_generated (k:B ring) v) m` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `field (quotient_ring (subring_generated (k:B ring) v) m)`
      ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`h:real->B`; `rational_field`; `k:B ring`; `v:B->bool`; `m:B->bool`;
    `sg:B->B`] VALUATION_SUBRING_INERTIA_GROUP_CLAUSES) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_automorphism k (sg:B->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_RING_AUTOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (k,k) (sg:B->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN v ==> (sg:B->B) a IN v` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated (k:B ring) v`; `m:B->bool`]
    RING_HOMOMORPHISM_RING_COSET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN v ==> ring_coset (subring_generated (k:B ring) v) m ((sg:B->B) a)
       = ring_coset (subring_generated (k:B ring) v) m a`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`subring_generated (k:B ring) v`; `m:B->bool`; `(sg:B->B) a`; `a:B`]
     RING_COSET_EQ) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[ring_sub; CONJUNCT2 SUBRING_GENERATED] THEN
    REWRITE_TAC[GSYM ring_sub] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `v:B->bool`; `m:B->bool`; `G:mat2->bool`;
    `sg:B->B`;
        `I:(((1->num)->(B->bool))#((1->num)->(B->bool))->bool)->(((1->num)->
        (B->bool))#((1->num)->(B->bool))->bool)`; `I:(B->bool)->(B->bool)`]
   REDUCTION_QEXP_MOD_L_SEMILINEAR) THEN
  ASM_REWRITE_TAC[RING_AUTOMORPHISM_I; I_THM; FRAG_EXTEND_IMAGE_I;
                  IMAGE_I] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `y:((1->num)->B)#((1->num)->B)->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC LAURENT_COEFFMAP_INTEGRAL_COMPOSE_UNIQUE THEN
    EXISTS_TAC `v:B->bool` THEN
    SUBGOAL_THEN `y IN ring_carrier (laurent_field (k:B ring))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_SUBSET_LAURENT THEN
      EXISTS_TAC `G:mat2->bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:B ring`; `quotient_ring (subring_generated (k:B ring) v)
        m`; `v:B->bool`; `ring_coset (subring_generated (k:B ring) v) m`;
        `y:((1->num)->B)#((1->num)->B)->bool`]
      LAURENT_COEFFMAP_INTEGRAL) THEN
    ASM_REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC
     `x IN group_carrier (curve_pic0 (k:B ring,laurent_base_change
         (rational_field,k) h (qexp_function_field_c rational_field G))
         (laurent_const k))` THEN
    ASM_REWRITE_TAC[]]);;

let REDUCTION_QEXP_MOD_L_GAMMAH_SMUL_EQ_SELF_OF_MEM_INERTIA = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) v m sg z.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        reduction_inputs_qexp_mod_l k h (v,m) (gammaH M {n | &n IN H}) /\
        sg IN group_carrier
               (inertia_group (rational_field,k) h (subring_generated k v) m)
                   /\
        z IN group_carrier
              (curve_pic0
                (k,laurent_base_change (rational_field,k) h
                     (xh_function_field M H))
                (laurent_const k))
        ==> reduction_qexp_mod_l k h (v,m) (gammaH M {n | &n IN H})
             (IMAGE (frag_extend
                      (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) z) =
            reduction_qexp_mod_l k h (v,m) (gammaH M {n | &n IN H}) z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[xh_function_field; xh_function_field_c] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC REDUCTION_QEXP_MOD_L_SMUL_EQ_SELF_OF_MEM_INERTIA THEN
  ASM_SIMP_TAC[GAMMAH_FINITE_INDEX_T]);;

(* ------------------------------------------------------------------------- *)
(* A Frobenius element acts after reduction as the pushforward along the     *)
(* q-expansion Frobenius.                                                    *)
(* ------------------------------------------------------------------------- *)

let REDUCTION_QEXP_MOD_L_SMUL_OF_IS_FROBENIUS_AT = prove
 (`!(k:B ring) (h:real->B) v m G l sg x.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        prime l /\ valuation_lies_over k (v,m) l /\
        G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
            sl2_t IN G /\
        reduction_inputs_qexp_mod_l k h (v,m) G /\
        is_frobenius_at (rational_field,k) h (v,m) l sg /\
        x IN group_carrier (curve_pic0 (k,laurent_base_change
            (rational_field,k) h (qexp_function_field_c rational_field G))
            (laurent_const k))
        ==> reduction_qexp_mod_l k h (v,m) G (IMAGE (frag_extend (frag_of o
            IMAGE (laurent_coeffmap (k,k) sg))) x) =
            qexp_frobenius_pushforward_mod_l (quotient_ring (subring_generated
                k v) m) G l (reduction_qexp_mod_l k h (v,m) G x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `v:B->bool`; `m:B->bool`; `l:num`]
    VALUATION_LIES_OVER_RESIDUE_CHAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over])
      THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [is_frobenius_at]) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `G:mat2->bool`]
    QEXP_FIELD_BAR_CURVE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier (subring_generated (k:B ring) v) = v`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (subring_generated (k:B ring) v) m` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `v:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_QUOTIENT_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `perfect_field (quotient_ring (subring_generated (k:B ring) v)
      m) /\ field (quotient_ring (subring_generated (k:B ring) v) m)`
      STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT;
                 ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`h:real->B`; `rational_field`; `k:B ring`; `v:B->bool`; `m:B->bool`]
   VALUATION_SUBRING_DECOMPOSITION_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC
   `sg IN group_carrier
           (decomposition_group (rational_field,k) (h:real->B) m)` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!a. a IN v ==> (sg:B->B) a IN v` ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (sg:B->B) v = v` THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_automorphism k (sg:B->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_RING_AUTOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (k,k) (sg:B->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated (k:B ring) v`; `m:B->bool`]
    RING_HOMOMORPHISM_RING_COSET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `!a n. a IN v ==> ring_pow k (a:B) n IN v` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`subring_generated (k:B ring) v`; `a:B`; `n:num`]
      RING_POW) THEN
    ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN v
        ==> ring_coset (subring_generated (k:B ring) v) m ((sg:B->B) a) =
            ring_pow (quotient_ring (subring_generated (k:B ring) v) m)
            (ring_coset (subring_generated (k:B ring) v) m a) l`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_coset (subring_generated (k:B ring) v) m (ring_pow k (a:B)
        l)` THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`subring_generated (k:B ring) v`; `m:B->bool`; `(sg:B->B) a`;
        `ring_pow k (a:B) l`] RING_COSET_EQ) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[ring_sub; CONJUNCT2 SUBRING_GENERATED] THEN
      REWRITE_TAC[GSYM ring_sub] THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`subring_generated (k:B ring) v`; `quotient_ring
          (subring_generated (k:B ring) v) m`; `ring_coset (subring_generated
          (k:B ring) v) m`]
        RING_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (quotient_ring (subring_generated (k:B ring) v)
       m,quotient_ring (subring_generated (k:B ring) v) m) (\c. ring_pow
       (quotient_ring (subring_generated (k:B ring) v) m) c l)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `quotient_ring (subring_generated (k:B ring) v) m`
       RING_MONOMORPHISM_FROBENIUS) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`quotient_ring (subring_generated (k:B ring) v) m`;
      `G:mat2->bool`]
    EXISTS_TRANSCENDENTAL_FINITE_QEXP_FIELD_OF_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`quotient_ring (subring_generated (k:B ring) v) m`;
      `G:mat2->bool`; `l:num`]
    QEXP_ARITH_FROB_C_SEMILINEAR) THEN
  ASM_REWRITE_TAC[IN_CURVE_SEMILINEAR_GROUP] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `v:B->bool`; `m:B->bool`; `G:mat2->bool`;
    `sg:B->B`; `FST (qexp_arith_frob_c (quotient_ring (subring_generated (k:B
        ring) v) m) l G)`;
    `SND (qexp_arith_frob_c (quotient_ring (subring_generated (k:B ring) v) m)
        l G)`]
   REDUCTION_QEXP_MOD_L_SEMILINEAR) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `y:((1->num)->B)#((1->num)->B)->bool` THEN STRIP_TAC THEN
    REWRITE_TAC[qexp_arith_frob_c] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `y IN ring_carrier (laurent_field (k:B ring))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_SUBSET_LAURENT THEN
      EXISTS_TAC `G:mat2->bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:B ring`; `quotient_ring (subring_generated (k:B ring) v)
        m`; `v:B->bool`; `ring_coset (subring_generated (k:B ring) v) m`;
        `y:((1->num)->B)#((1->num)->B)->bool`]
      LAURENT_COEFFMAP_INTEGRAL) THEN
    ASM_REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`quotient_ring (subring_generated (k:B ring) v) m`; `quotient_ring
         (subring_generated (k:B ring) v) m`; `\c:B->bool. ring_pow
         (quotient_ring (subring_generated (k:B ring) v) m) c l`;
      `laurent_coeffmap (k:B ring,quotient_ring (subring_generated (k:B ring)
          v) m) (ring_coset (subring_generated (k:B ring) v) m) y`]
          LAURENT_COEFFMAP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC LAURENT_COEFFMAP_INTEGRAL_COMPOSE_UNIQUE THEN
    EXISTS_TAC `v:B->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
      `x:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool`) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC
     `x IN group_carrier (curve_pic0 (k:B ring,laurent_base_change
         (rational_field,k) h (qexp_function_field_c rational_field G))
         (laurent_const k))` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC QEXP_FROBENIUS_PUSHFORWARD_MOD_L_EQ_QEXP_ARITH_FROB_C_SMUL THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXISTS_TAC `modular_jq (quotient_ring (subring_generated (k:B ring) v) m)`
       THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `v:B->bool`; `m:B->bool`;
                 `G:mat2->bool`] REDUCTION_QEXP_MOD_L) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
  UNDISCH_TAC
   `x IN group_carrier (curve_pic0 (k:B ring,laurent_base_change
       (rational_field,k) h (qexp_function_field_c rational_field G))
       (laurent_const k))` THEN
  ASM_REWRITE_TAC[]);;

let REDUCTION_QEXP_MOD_L_GAMMAH_SMUL_OF_IS_FROBENIUS_AT = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) l v m sg z.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\
        prime l /\ ~(l divides M) /\ valuation_lies_over k (v,m) l /\
        reduction_inputs_qexp_mod_l k h (v,m) (gammaH M {n | &n IN H}) /\
        is_frobenius_at (rational_field,k) h (v,m) l sg /\
        z IN group_carrier
              (curve_pic0
                (k,laurent_base_change (rational_field,k) h
                     (xh_function_field M H))
                (laurent_const k))
        ==> reduction_qexp_mod_l k h (v,m) (gammaH M {n | &n IN H})
             (IMAGE (frag_extend
                      (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) z) =
            qexp_frobenius_pushforward_mod_l
             (quotient_ring (subring_generated k v) m)
             (gammaH M {n | &n IN H}) l
             (reduction_qexp_mod_l k h (v,m) (gammaH M {n | &n IN H}) z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[xh_function_field; xh_function_field_c] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC REDUCTION_QEXP_MOD_L_SMUL_OF_IS_FROBENIUS_AT THEN
  ASM_SIMP_TAC[GAMMAH_FINITE_INDEX_T]);;

the_interface := mg_red_galois_saved_interface;;
type_invention_error := mg_red_galois_saved_tie;;
