(* ========================================================================= *)
(* Places of a function field of one variable and the weight floor divisor   *)
(* of the modular curve X_1(M); small theorems on the function field of      *)
(* level M over the complex numbers.                                         *)
(*                                                                           *)
(* For a function field l over k, an element t of l and a constant c, the    *)
(* weight floor divisor of weight m at a place w is                          *)
(*                                                                           *)
(*   [ord_w t > 0] floor(2 m ord_w t / 3)                                    *)
(*     + [ord_w (t - c) > 0] floor(m ord_w (t - c) / 2)                      *)
(*     + [ord_w t < 0] m ord_w t                                             *)
(*                                                                           *)
(* (for t = j and c = 1728 the divisor of the modular forms of weight 2 m in *)
(* terms of functions). If d is a divisor with these values and g lies in    *)
(* L(d), then g^6 t^(4 m) (t - c)^(3 m) is integral over k[t] and            *)
(* g^2 t^m (t - c)^m is integral over k[1/t]                                 *)
(* (CURVE_LSPACE_WEIGHT_FLOOR_INTEGRAL: the orders are counted place by      *)
(* place, CURVE_WEIGHT_FLOOR_INTEGRAL_AT_FINITE_PLACE and                    *)
(* CURVE_WEIGHT_FLOOR_INTEGRAL_AT_INFINITE_PLACE, and an element that lies   *)
(* in every place containing t is integral over k[t]). The theorem           *)
(* INTEGRAL_OF_MEM_RIEMANN_ROCH_SPACE_WEIGHT_FLOOR is this statement for a   *)
(* subfield of the field of Laurent series that contains j, with the         *)
(* integrality read in the field of Laurent series.                          *)
(*                                                                           *)
(* The other theorems:                                                       *)
(*   CURVE_PLACE_EXISTS_OF_VALUATION_SUBRING_OF_SEPARABLE                    *)
(*       a proper valuation subring containing the constants is a place,     *)
(*       for l finite over k(x) (CURVE_PLACE_FUNCTION_FIELD; separability    *)
(*       is not used);                                                       *)
(*   FINITE_DIMENSIONAL_RIEMANN_ROCH_SPACE_LBC_GAMMA1                        *)
(*       every L(d) of the function field of X_1(M) over an algebraically    *)
(*       closed field of characteristic 0 is finite dimensional;             *)
(*   CARD_FIBRES_JQ_X1_LE_CARD_DOUBLE_COSET_GAMMA1                           *)
(*       the numbers of places of X_1(M) in characteristic l over j = 0,     *)
(*       j = 1728 and j = infinity are at most the numbers of double cosets  *)
(*       (the statement for Gamma_H(M) at the trivial subgroup H);           *)
(*   LEVEL_N_ISDOMAIN_RING                                                   *)
(*       the ring of modular functions of level N is a domain;               *)
(*   EXISTS_MODULAR_FORM_MUL_QEXPANSION_EQ_OF_MEM_LBC_QEXP_FIELD_OF_T_MEM    *)
(*       an element of the complex function field of a group G containing T  *)
(*       is a quotient of the q-expansions of two modular forms of one       *)
(*       weight on G (no finiteness of the index is needed).                 *)
(* ========================================================================= *)
(* Pruned for this repository: 11 of the 14 theorems of this file are kept.  *)

let mg_ig_floor_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ram_fibres.ml";;
type_invention_error := false;;
needs "FLT/mg_ig_index.ml";;
type_invention_error := false;;
needs "FLT/mg_ig_cusps.ml";;
type_invention_error := false;;
needs "FLT/mg_ig_ord32.ml";;
type_invention_error := false;;
needs "FLT/mf_gammah.ml";;
type_invention_error := false;;
needs "FLT/mg_g1_defs.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "100/green.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_g0ptrace.ml";;
type_invention_error := false;;
needs "FLT/jonefinite_alg.ml";;
type_invention_error := false;;
needs "FLT/jonefinite.ml";;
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
needs "FLT/curveconstext.ml";;
type_invention_error := false;;
needs "FLT/curveconstaut.ml";;
type_invention_error := false;;
needs "FLT/curvefrobdivisor.ml";;
type_invention_error := false;;
needs "FLT/curvebctorsion.ml";;
type_invention_error := false;;
needs "FLT/curvebcembed.ml";;
type_invention_error := false;;
needs "FLT/curvebcderiv.ml";;
type_invention_error := false;;
needs "FLT/curvebctorsiongen.ml";;
type_invention_error := false;;
needs "FLT/integralfinite.ml";;
type_invention_error := false;;
needs "FLT/curveintmodel.ml";;
type_invention_error := false;;
needs "FLT/curveprolong.ml";;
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
needs "FLT/curvetaterank.ml";;
type_invention_error := false;;
needs "FLT/jonetorsion.ml";;
type_invention_error := false;;
needs "FLT/modcurve_x1curve.ml";;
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
type_invention_error := false;;
needs "FLT/mg_cpx_ring.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_hauptmodul.ml";;
type_invention_error := false;;
needs "FLT/mf_gamma0counts.ml";;
type_invention_error := false;;
needs "FLT/mg_cpx_galois.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_phigen.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_phigensum.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_unitseries.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_cosetqparam.ml";;
prioritize_complex();; prioritize_int();;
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
type_invention_error := false;;
needs "Algebra/powseries.ml";;
type_invention_error := false;;
needs "Elliptic/formalgroup.ml";;
type_invention_error := false;;
needs "Elliptic/ectatepar.ml";;
type_invention_error := false;;
needs "Elliptic/ecaddlaws.ml";;
type_invention_error := false;;
needs "Elliptic/ectateseries.ml";;
type_invention_error := false;;
needs "FLT/modcurve_tateformal.ml";;
type_invention_error := false;;
needs "FLT/modcurve_eisen4.ml";;
type_invention_error := false;;
needs "FLT/modcurve_tatej.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqexp.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_cusps.ml";;
type_invention_error := false;;
needs "FLT/mg_cpx_qexp.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_heckeintegral.ml";;
prioritize_num();; prioritize_int();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_wptorspkg.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/mf_frickeorbit.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_gamma0funfield.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/mf_levelfracstable.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_cpx_forms.ml";;

let mg_ig_floor_saved_interface = !the_interface;;
prioritize_num();;
prioritize_int();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The order of t - c for a constant c, and the order of a product of        *)
(* three powers.                                                             *)
(* ------------------------------------------------------------------------- *)

let CURVE_ORD_SUB_CONST_CASES = prove
 (`!k l (h:A->B) w t c.
     field_extension (k,l) h /\ curve_place (k,l) h w /\
     t IN ring_carrier l /\ c IN ring_carrier k
     ==> (curve_ord l w t < &0
          ==> curve_ord l w (ring_sub l t (h c)) = curve_ord l w t) /\
         (&0 <= curve_ord l w t
          ==> &0 <= curve_ord l w (ring_sub l t (h c)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_ord l w ((h:A->B) c) = &0` ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_ORD_CONST THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [ASM_CASES_TAC `(h:A->B) c = ring_0 l` THENL
     [ASM_SIMP_TAC[RING_SUB_RZERO]; ALL_TAC] THEN
    SUBGOAL_THEN `~(t:B = ring_0 l)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `curve_ord l w (ring_0 l:B) < &0` THEN
      REWRITE_TAC[curve_ord; INT_LT_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `curve_ord l w (ring_neg l ((h:A->B) c)) = &0`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[CURVE_ORD_NEG]; ALL_TAC] THEN
    REWRITE_TAC[ring_sub] THEN MATCH_MP_TAC CURVE_ORD_ADD_STRICT THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
    ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0];
    SUBGOAL_THEN `ring_sub l t ((h:A->B) c) IN w` ASSUME_TAC THENL
     [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_place]) THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
        [valuation_subring]) THEN
      MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `ring_sub l t ((h:A->B) c) = ring_0 l` THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[curve_ord; INT_LE_REFL];
      ASM_MESON_TAC[CURVE_PLACE_MEM_ORD; RING_SUB]]]);;

let CURVE_ORD_MUL_POW3 = prove
 (`!k l (h:A->B) w x y z p q r.
     curve_place (k,l) h w /\
     x IN ring_carrier l /\ y IN ring_carrier l /\ z IN ring_carrier l /\
     ~(ring_mul l (ring_pow l x p)
         (ring_mul l (ring_pow l y q) (ring_pow l z r)) = ring_0 l)
     ==> curve_ord l w
          (ring_mul l (ring_pow l x p)
             (ring_mul l (ring_pow l y q) (ring_pow l z r))) =
         &p * curve_ord l w x + &q * curve_ord l w y + &r * curve_ord l w z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_ORD_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`x:B`; `p:num`] th) THEN
    MP_TAC(SPECL [`y:B`; `q:num`] th) THEN
    MP_TAC(SPECL [`z:B`; `r:num`] th)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  ABBREV_TAC `a:B = ring_pow l x p` THEN
  ABBREV_TAC `b:B = ring_pow l y q` THEN
  ABBREV_TAC `c:B = ring_pow l z r` THEN
  SUBGOAL_THEN
   `(a:B) IN ring_carrier l /\ b IN ring_carrier l /\ c IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a"; "b"; "c"] THEN ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(a:B = ring_0 l) /\ ~(ring_mul l b c:B = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `~(b:B = ring_0 l) /\ ~(c:B = ring_0 l)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MUL_LZERO; RING_MUL_RZERO]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_ORD_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_MUL]));;

(* ------------------------------------------------------------------------- *)
(* The integer arithmetic of the weight floor.                               *)
(* ------------------------------------------------------------------------- *)

let WEIGHT_FLOOR_ARITH_FINITE = prove
 (`!m a b g:int.
     &0 <= m /\ &0 <= a /\ &0 <= b /\
     &0 <= g + ((if &0 < a then (&2 * m * a) div &3 else &0) +
                (if &0 < b then (m * b) div &2 else &0) +
                (if a < &0 then m * a else &0))
     ==> &0 <= &6 * g + (&4 * m) * a + (&3 * m) * b`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`&2 * m * a:int`; `&3:int`] INT_DIVISION) THEN
  MP_TAC(SPECL [`m * b:int`; `&2:int`] INT_DIVISION) THEN
  REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ] THEN
  ASM_CASES_TAC `a:int = &0` THEN ASM_CASES_TAC `b:int = &0` THEN
  ASM_REWRITE_TAC[INT_MUL_RZERO; INT_LT_REFL; INT_ADD_RID; INT_ADD_LID] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM_INT_ARITH_TAC);;

let WEIGHT_FLOOR_ARITH_INFINITE = prove
 (`!m a b g:int.
     &0 <= m /\ a <= &0 /\ (a < &0 ==> b = a) /\ (&0 <= a ==> &0 <= b) /\
     &0 <= g + ((if &0 < a then (&2 * m * a) div &3 else &0) +
                (if &0 < b then (m * b) div &2 else &0) +
                (if a < &0 then m * a else &0))
     ==> &0 <= &2 * g + m * a + m * b`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`m * b:int`; `&2:int`] INT_DIVISION) THEN
  REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ] THEN
  ASM_CASES_TAC `a:int < &0` THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `b:int = a` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(&0:int < a)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `a:int = &0` THENL
   [ALL_TAC; ASM_INT_ARITH_TAC] THEN
  ASM_REWRITE_TAC[INT_LT_REFL; INT_LE_REFL; INT_MUL_RZERO; INT_ADD_LID] THEN
  ASM_CASES_TAC `b:int = &0` THEN
  ASM_REWRITE_TAC[INT_LT_REFL; INT_MUL_RZERO; INT_ADD_LID; INT_ADD_RID] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM_INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The two place lemmas.                                                     *)
(* ------------------------------------------------------------------------- *)

let CURVE_WEIGHT_FLOOR_INTEGRAL_AT_FINITE_PLACE = prove
 (`!k l (h:A->B) w t c g m.
     field_extension (k,l) h /\ curve_place (k,l) h w /\
     t IN ring_carrier l /\ c IN ring_carrier k /\ g IN ring_carrier l /\
     t IN w /\
     (~(g = ring_0 l)
      ==> &0 <= curve_ord l w g +
                ((if &0 < curve_ord l w t
                  then (&2 * &m * curve_ord l w t) div &3 else &0) +
                 (if &0 < curve_ord l w (ring_sub l t (h c))
                  then (&m * curve_ord l w (ring_sub l t (h c))) div &2
                  else &0) +
                 (if curve_ord l w t < &0 then &m * curve_ord l w t
                  else &0)))
     ==> ring_mul l (ring_pow l g 6)
           (ring_mul l (ring_pow l t (4 * m))
                       (ring_pow l (ring_sub l t (h c)) (3 * m))) IN w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                 `c:A`] CURVE_ORD_SUB_CONST_CASES) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `u:B = ring_sub l t (h(c:A))` THEN
  SUBGOAL_THEN `(u:B) IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= curve_ord l w (t:B)` ASSUME_TAC THENL
   [ASM_CASES_TAC `t:B = ring_0 l` THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[curve_ord; INT_LE_REFL];
      ASM_SMT_TAC[CURVE_PLACE_MEM_ORD]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
  ASM_CASES_TAC `g:B = ring_0 l` THENL
   [ASM_SIMP_TAC[RING_POW_ZERO; ARITH_EQ; RING_MUL_LZERO; RING_MUL;
                 RING_POW] THEN
    REWRITE_TAC[curve_ord; INT_LE_REFL];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `ring_mul l (ring_pow l g 6)
      (ring_mul l (ring_pow l t (4 * m)) (ring_pow l u (3 * m))):B =
    ring_0 l`
  THENL [ASM_REWRITE_TAC[] THEN REWRITE_TAC[curve_ord; INT_LE_REFL];
         ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `g:B`;
                 `t:B`; `u:B`; `6`; `4 * m`; `3 * m`]
    CURVE_ORD_MUL_POW3) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
  MATCH_MP_TAC WEIGHT_FLOOR_ARITH_FINITE THEN
  ASM_REWRITE_TAC[INT_POS] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[]);;

let CURVE_WEIGHT_FLOOR_INTEGRAL_AT_INFINITE_PLACE = prove
 (`!k l (h:A->B) w t c g m.
     field_extension (k,l) h /\ curve_place (k,l) h w /\
     t IN ring_carrier l /\ c IN ring_carrier k /\ g IN ring_carrier l /\
     ring_inv l t IN w /\
     (~(g = ring_0 l)
      ==> &0 <= curve_ord l w g +
                ((if &0 < curve_ord l w t
                  then (&2 * &m * curve_ord l w t) div &3 else &0) +
                 (if &0 < curve_ord l w (ring_sub l t (h c))
                  then (&m * curve_ord l w (ring_sub l t (h c))) div &2
                  else &0) +
                 (if curve_ord l w t < &0 then &m * curve_ord l w t
                  else &0)))
     ==> ring_mul l (ring_pow l g 2)
           (ring_mul l (ring_pow l t m)
                       (ring_pow l (ring_sub l t (h c)) m)) IN w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_ord l w (t:B) <= &0` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= curve_ord l w (ring_inv l (t:B))` MP_TAC THENL
     [ASM_CASES_TAC `ring_inv l (t:B) = ring_0 l` THENL
       [ASM_REWRITE_TAC[] THEN REWRITE_TAC[curve_ord; INT_LE_REFL];
        ASM_SMT_TAC[CURVE_PLACE_MEM_ORD; RING_INV]];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`]
        CURVE_ORD_INV) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                 `c:A`] CURVE_ORD_SUB_CONST_CASES) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `u:B = ring_sub l t (h(c:A))` THEN
  SUBGOAL_THEN `(u:B) IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
  ASM_CASES_TAC `g:B = ring_0 l` THENL
   [ASM_SIMP_TAC[RING_POW_ZERO; ARITH_EQ; RING_MUL_LZERO; RING_MUL;
                 RING_POW] THEN
    REWRITE_TAC[curve_ord; INT_LE_REFL];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `ring_mul l (ring_pow l g 2)
      (ring_mul l (ring_pow l t m) (ring_pow l u m)):B = ring_0 l`
  THENL [ASM_REWRITE_TAC[] THEN REWRITE_TAC[curve_ord; INT_LE_REFL];
         ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `g:B`;
                 `t:B`; `u:B`; `2`; `m:num`; `m:num`]
    CURVE_ORD_MUL_POW3) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC WEIGHT_FLOOR_ARITH_INFINITE THEN
  ASM_REWRITE_TAC[INT_POS] THEN
  UNDISCH_TAC
   `~(g:B = ring_0 l)
    ==> &0 <= curve_ord l w g +
              ((if &0 < curve_ord l w t
                then (&2 * &m * curve_ord l w t) div &3 else &0) +
               (if &0 < curve_ord l w (u:B)
                then (&m * curve_ord l w u) div &2 else &0) +
               (if curve_ord l w t < &0 then &m * curve_ord l w t
                else &0))` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The elements of L(d) for the weight floor divisor d of weight m.          *)
(* ------------------------------------------------------------------------- *)

let CURVE_LSPACE_WEIGHT_FLOOR_INTEGRAL = prove
 (`!k l (h:A->B) t c m d gz.
     field_extension (k,l) h /\ t IN ring_carrier l /\ c IN ring_carrier k /\
     finite_extension
      (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
     (!w. curve_place (k,l) h w
          ==> dest_frag d w =
              (if &0 < curve_ord l w t
               then (&2 * &m * curve_ord l w t) div &3 else &0) +
              (if &0 < curve_ord l w (ring_sub l t (h c))
               then (&m * curve_ord l w (ring_sub l t (h c))) div &2
               else &0) +
              (if curve_ord l w t < &0 then &m * curve_ord l w t
               else &0)) /\
     gz IN curve_lspace (k,l) h d
     ==> integral_element
          (subring_generated l (t INSERT IMAGE h (ring_carrier k)),l) I
          (ring_mul l (ring_pow l gz 6)
             (ring_mul l (ring_pow l t (4 * m))
                         (ring_pow l (ring_sub l t (h c)) (3 * m)))) /\
         integral_element
          (subring_generated l
             (ring_inv l t INSERT IMAGE h (ring_carrier k)),l) I
          (ring_mul l (ring_pow l gz 2)
             (ring_mul l (ring_pow l t m)
                         (ring_pow l (ring_sub l t (h c)) m)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w
        ==> ~(gz = ring_0 l)
            ==> &0 <= curve_ord l w gz +
                      ((if &0 < curve_ord l w t
                        then (&2 * &m * curve_ord l w t) div &3 else &0) +
                       (if &0 < curve_ord l w (ring_sub l t (h c))
                        then (&m * curve_ord l w (ring_sub l t (h c))) div &2
                        else &0) +
                       (if curve_ord l w t < &0 then &m * curve_ord l w t
                        else &0))`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
     [ASM_MESON_TAC[]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub l t ((h:A->B) c) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC CURVE_INTEGRAL_ADJOIN_OF_PLACES THEN
  EXISTS_TAC `t:B` THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW; RING_SUB; RING_INV] THEN
  X_GEN_TAC `w:B->bool` THEN STRIP_TAC THENL
   [MATCH_MP_TAC(ISPEC `k:A ring`
      CURVE_WEIGHT_FLOOR_INTEGRAL_AT_FINITE_PLACE);
    MATCH_MP_TAC(ISPEC `k:A ring`
      CURVE_WEIGHT_FLOOR_INTEGRAL_AT_INFINITE_PLACE)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[]);;

(* Integrality over a ring k[a] inside a subfield is integrality in the      *)
(* whole field.                                                              *)
let INTEGRAL_ELEMENT_ADJOIN_SUBFIELD_GENERATED_IMP = prove
 (`!k (l:B ring) (h:A->B) s a x.
     ring_homomorphism (k,subfield_generated l s) h /\
     a IN ring_carrier(subfield_generated l s) /\
     integral_element
      (subring_generated (subfield_generated l s)
         (a INSERT IMAGE h (ring_carrier k)),
       subfield_generated l s) I x
     ==> integral_element
          (subring_generated l (a INSERT IMAGE h (ring_carrier k)),l) I x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `subfield_generated (l:B ring) s`; `l:B ring`; `h:A->B`;
    `h:A->B`; `I:B->B`; `a:B`; `x:B`] INTEGRAL_ELEMENT_ADJOIN_IMAGE) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION; I_THM]);;

(* ------------------------------------------------------------------------- *)
(* The theorem: a subfield of the field of Laurent series that contains j.   *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_OF_MEM_RIEMANN_ROCH_SPACE_WEIGHT_FLOOR = prove
 (`!(k:A ring) s m d gz.
     field k /\ s SUBSET ring_carrier(laurent_field k)
     ==> let lf = laurent_field k and jq = modular_jq k in
         let fn = subfield_generated lf
                   (IMAGE (laurent_const k) (ring_carrier k) UNION s)
         and j1 = ring_sub lf jq (ring_of_num lf 1728) in
         let fj = subfield_generated fn
                   (jq INSERT IMAGE (laurent_const k) (ring_carrier k)) in
         jq IN ring_carrier fn /\
         finite_extension (fj,fn) I /\ separable_extension (fj,fn) I /\
         d IN group_carrier
               (free_abelian_group
                 {w | curve_place (k,fn) (laurent_const k) w}) /\
         (!w. curve_place (k,fn) (laurent_const k) w
              ==> dest_frag d w =
                  (if &0 < curve_ord fn w jq
                   then (&2 * &m * curve_ord fn w jq) div &3 else &0) +
                  (if &0 < curve_ord fn w j1
                   then (&m * curve_ord fn w j1) div &2 else &0) +
                  (if curve_ord fn w jq < &0
                   then &m * curve_ord fn w jq else &0)) /\
         gz IN curve_lspace (k,fn) (laurent_const k) d
         ==> integral_element
              (subring_generated lf
                 (jq INSERT IMAGE (laurent_const k) (ring_carrier k)),lf) I
              (ring_mul lf (ring_pow lf gz 6)
                (ring_mul lf (ring_pow lf jq (4 * m))
                             (ring_pow lf j1 (3 * m)))) /\
             integral_element
              (subring_generated lf
                 (ring_inv lf jq INSERT
                  IMAGE (laurent_const k) (ring_carrier k)),lf) I
              (ring_mul lf (ring_pow lf gz 2)
                (ring_mul lf (ring_pow lf jq m) (ring_pow lf j1 m)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k
        ==> laurent_const (k:A ring) c IN
            ring_carrier
             (subfield_generated (laurent_field k)
                (IMAGE (laurent_const k) (ring_carrier k) UNION s))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
    ASM_SIMP_TAC[UNION_SUBSET; IN_UNION; FUN_IN_IMAGE] THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(subfield_generated (laurent_field (k:A ring))
            (IMAGE (laurent_const k) (ring_carrier k) UNION s))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (k:A ring,
      subfield_generated (laurent_field k)
        (IMAGE (laurent_const k) (ring_carrier k) UNION s))
     (laurent_const k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ] THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension
     (k:A ring,
      subfield_generated (laurent_field k)
        (IMAGE (laurent_const k) (ring_carrier k) UNION s))
     (laurent_const k)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv (subfield_generated (laurent_field (k:A ring))
               (IMAGE (laurent_const k) (ring_carrier k) UNION s))
             (modular_jq k) =
    ring_inv (laurent_field k) (modular_jq k)`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `modular_jq (k:A ring) = ring_0 (laurent_field k)` THENL
     [ASM_REWRITE_TAC[RING_INV_0] THEN
      MP_TAC(ISPEC
       `subfield_generated (laurent_field (k:A ring))
          (IMAGE (laurent_const k) (ring_carrier k) UNION s)`
       RING_INV_0) THEN
      REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED];
      MATCH_MP_TAC RING_INV_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv (laurent_field (k:A ring)) (modular_jq k) IN
    ring_carrier
     (subfield_generated (laurent_field k)
        (IMAGE (laurent_const k) (ring_carrier k) UNION s))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[RING_INV];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL(ISPECL
   [`k:A ring`;
    `subfield_generated (laurent_field (k:A ring))
       (IMAGE (laurent_const k) (ring_carrier k) UNION s)`;
    `laurent_const (k:A ring)`; `modular_jq (k:A ring)`;
    `ring_of_num (k:A ring) 1728`; `m:num`]
   CURVE_LSPACE_WEIGHT_FLOOR_INTEGRAL)) THEN
  REWRITE_TAC[RING_SUB_SUBFIELD_GENERATED; RING_POW_SUBFIELD_GENERATED;
              CONJUNCT2 SUBFIELD_GENERATED] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
  REWRITE_TAC[RING_OF_NUM_SUBFIELD_GENERATED] THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN STRIP_TAC THEN
  CONJ_TAC THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_ADJOIN_SUBFIELD_GENERATED_IMP THEN
  EXISTS_TAC `IMAGE (laurent_const (k:A ring)) (ring_carrier k) UNION s` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Riemann-Roch spaces of X_1(M) are finite dimensional.                 *)
(* ------------------------------------------------------------------------- *)

let FINITE_DIMENSIONAL_RIEMANN_ROCH_SPACE_LBC_GAMMA1 = prove
 (`!(k:B ring) (h:real->B) M d.
     algebraically_closed_field k /\
     ring_homomorphism (rational_field,k) h /\ ~(M = 0)
     ==> let fb = laurent_base_change (rational_field,k) h
                   (qexp_function_field_c rational_field
                    (congruence_subgroup_1 M)) in
         d IN group_carrier
               (free_abelian_group
                 {w | curve_place (k,fb) (laurent_const k) w})
         ==> finitely_generated_module k
               (submodule_generated k
                 (algebra_module (k,fb) (laurent_const k))
                 (curve_lspace (k,fb) (laurent_const k) d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    CURVE_OVER_LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C_GAMMA1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `sl2_t IN congruence_subgroup_1 M` ASSUME_TAC THENL
   [REWRITE_TAC[sl2_t; IN_GAMMA1] THEN CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `congruence_subgroup_1 M`]
    JONE_ES_EXISTS_TRANSCENDENTAL_FINITE_DIMENSIONAL_LAURENT_BASE_CHANGE) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; GAMMA1_SL2Z_COSET_REPS] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:((1->num)->B)#((1->num)->B)->bool`
    STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER) THEN
  SUBGOAL_THEN
   `field_extension
     (k,laurent_base_change (rational_field,k) h
          (qexp_function_field_c rational_field (congruence_subgroup_1 M)))
     (laurent_const (k:B ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C] THEN
    SUBGOAL_THEN
    `field(qexp_function_field_c (k:B ring) (congruence_subgroup_1 M))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[QEXP_FUNCTION_FIELD_C; FIELD_SUBFIELD_GENERATED;
                   LAURENT_FIELD];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[field_extension] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; QEXP_FUNCTION_FIELD_C_CONST_HOM];
    ALL_TAC] THEN
  MATCH_MP_TAC CURVE_OVER_LSPACE_FINITE THEN
  EXISTS_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The fibres of j on X_1(M) in characteristic l.                            *)
(* ------------------------------------------------------------------------- *)

let CARD_FIBRES_JQ_X1_LE_CARD_DOUBLE_COSET_GAMMA1 = prove
 (`!M l (k:A ring) s0 s1 sinf.
     ~(M = 0) /\ prime l /\ ~(l divides M) /\
     algebraically_closed_field k /\ ring_char k = l /\
     modular_jq k IN ring_carrier(x1_function_field_c k M) /\
     FINITE s0 /\ FINITE s1 /\ FINITE sinf /\
     (!w. w IN s0 <=>
          curve_place (k,x1_function_field_c k M) (laurent_const k) w /\
          &0 < curve_ord (x1_function_field_c k M) w (modular_jq k)) /\
     (!w. w IN s1 <=>
          curve_place (k,x1_function_field_c k M) (laurent_const k) w /\
          &0 < curve_ord (x1_function_field_c k M) w
                 (ring_sub (laurent_field k) (modular_jq k)
                           (ring_of_num (laurent_field k) 1728))) /\
     (!w. w IN sinf <=>
          curve_place (k,x1_function_field_c k M) (laurent_const k) w /\
          curve_ord (x1_function_field_c k M) w (modular_jq k) < &0)
     ==> CARD s0 <=
         CARD {group_setmul modular_group
                 (right_coset modular_group (congruence_subgroup_1 M) x)
                 {group_zpow modular_group
                  (ring_matrix_mul integer_ring sl2_s sl2_t) n | n IN (:int)} |
               x IN group_carrier modular_group} /\
         CARD s1 <=
         CARD {group_setmul modular_group
                 (right_coset modular_group (congruence_subgroup_1 M) x)
                 {group_zpow modular_group sl2_s n | n IN (:int)} |
               x IN group_carrier modular_group} /\
         CARD sinf <=
         CARD {group_setmul modular_group
                 (right_coset modular_group (congruence_subgroup_1 M) x)
                 {y | ?n. y = ring_mat2 (&1) n (&0) (&1) \/
                  y = mat2_neg (ring_mat2 (&1) n (&0) (&1))} |
               x IN group_carrier modular_group}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x1_function_field_c] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`M:num`; `{1}:num->bool`; `l:num`; `k:A ring`]
    CARD_FIBRES_JQ_QEXP_FIELD_GAMMAH_LE_CARD_DOUBLE_COSET) THEN
  REWRITE_TAC[GAMMAH_TRIVIAL; ZMOD_UNIT_SUBGROUP_TRIVIAL] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two theorems on the functions of level N over the complex numbers.        *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_ig_floor_saved_interface;;
type_invention_error := mg_ig_floor_saved_tie;;
