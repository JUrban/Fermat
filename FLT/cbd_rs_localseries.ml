(* ========================================================================= *)
(* The local series of the Rankin-Selberg method (Langlands-Tunnell).        *)
(*                                                                           *)
(*   RS_LOCAL_SERIES   for unitary parameters and norm y < 1 the series of   *)
(*                     hs1 m * cnj(hs2 m) * y^m is (1 - b1 cnj b2 y^2) times *)
(*                     the local factor cbd_rs_factor a1 b1 a2 b2 y, for two *)
(*                     sequences hs1, hs2 with the Hecke recurrences of the  *)
(*                     parameters (a1,b1), (a2,b2).                          *)
(*                                                                           *)
(* It is EULER_FACTOR_4_SERIES (FLT/cbd_rs_euler.ml) at (al1,be1) and        *)
(* the conjugates of (al2,be2), and the quartic denominator of cbd_rs_factor *)
(* is the product of the four linear factors (EULER_FACTOR_4_POLYNOMIAL).    *)
(*                                                                           *)
(* The statement stands in a file of its own because                         *)
(* FLT/cbd_rs_torusintegrals.ml uses it and                                  *)
(* FLT/cbd_rs_factorization.ml (the Euler factorization RS_ZETA_EULER)       *)
(* uses that file.                                                           *)
(*                                                                           *)
(* The file uses EULER_FACTOR_4_POLYNOMIAL (Multivariate/euler_factors.ml).  *)
(* Numeral priorities are pinned for the text and the interface is restored  *)
(* at the end; type_invention_error is on for the text.                      *)
(* ========================================================================= *)

let cbd_rs_localseries_saved_tie = !type_invention_error;;
(* The needs lines of the family in their order (FLT/thetasum.ml first;      *)
(* FLT/cbd_defs.ml has the definition of cbd_rs_factor).                     *)
type_invention_error := false;;
needs "FLT/thetasum.ml";;
type_invention_error := false;;
needs "FLT/idelefundomain.ml";;
type_invention_error := false;;
needs "FLT/spectralcarrier.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_defs.ml";;
type_invention_error := false;;
needs "FLT/cuspspectral.ml";;
type_invention_error := false;;
needs "FLT/adelic_height_compact.ml";;
type_invention_error := false;;
needs "FLT/siegelvolume.ml";;
type_invention_error := false;;
needs "FLT/cuspunfold.ml";;
type_invention_error := false;;
needs "FLT/adele_glhaar.ml";;
type_invention_error := false;;
needs "FLT/measurelp2.ml";;
type_invention_error := false;;
needs "Multivariate/lpspaces.ml";;
type_invention_error := false;;
needs "FLT/idelespart3.ml";;
type_invention_error := false;;
needs "Multivariate/zeta.ml";;
type_invention_error := false;;
needs "FLT/archgl2.ml";;
type_invention_error := false;;
needs "Modular/hecke_mean_square.ml";;
type_invention_error := false;;
needs "ANT/frobenius_density.ml";;
type_invention_error := false;;
needs "FLT/cfunspectral.ml";;
type_invention_error := false;;
needs "FLT/thetawhittaker.ml";;
type_invention_error := false;;
needs "FLT/mf_newform_level.ml";;
type_invention_error := false;;
needs "FLT/archcomplex.ml";;
type_invention_error := false;;
needs "FLT/archcasimir.ml";;
type_invention_error := false;;
needs "FLT/adeliclevelhecke.ml";;
type_invention_error := false;;
needs "FLT/heckecharartin.ml";;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "Multivariate/family_sums.ml";;
(* EULER_FACTOR_4_SERIES.                                                    *)
type_invention_error := false;;
needs "FLT/cbd_rs_euler.ml";;
(* EULER_FACTOR_4_POLYNOMIAL.                                                *)
type_invention_error := false;;
needs "Multivariate/euler_factors.ml";;
type_invention_error := true;;

let cbd_rs_localseries_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* RS_LOCAL_SERIES: the generating series of the products of two sequences   *)
(* with a Hecke recurrence, for unitary parameters. EULER_FACTOR_4_SERIES    *)
(* (FLT/cbd_rs_euler.ml) at (al1,be1) and the conjugates of (al2,be2):       *)
(* the sequence of the conjugates of hs2 has the recurrence with the         *)
(* conjugate parameters; the denominator is the quartic of cbd_rs_factor     *)
(* (EULER_FACTOR_4_POLYNOMIAL).                                              *)
(* ------------------------------------------------------------------------- *)

let RS_LOCAL_SERIES = prove
 (`!a1 b1 a2 b2 (hs1:num->complex) (hs2:num->complex) y.
   (?al be. norm al = &1 /\ norm be = &1 /\ a1 = al + be /\ b1 = al * be) /\
   (?al be. norm al = &1 /\ norm be = &1 /\ a2 = al + be /\ b2 = al * be) /\
   hs1 0 = Cx(&1) /\ hs1 1 = a1 /\ (!n. hs1(n + 2) = a1 * hs1(n + 1) - b1 * hs1
       n) /\ hs2 0 = Cx(&1) /\ hs2 1 = a2 /\ (!n. hs2(n + 2) = a2 * hs2(n + 1)
       - b2 * hs2 n) /\ norm y < &1
   ==> ((\m. hs1 m * cnj(hs2 m) * y pow m) sums
        (Cx(&1) - b1 * cnj b2 * y pow 2) * cbd_rs_factor a1 b1 a2 b2 y) (from
            0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `al1:complex` (X_CHOOSE_THEN `be1:complex`
     STRIP_ASSUME_TAC)) MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `al2:complex` (X_CHOOSE_THEN `be2:complex`
     STRIP_ASSUME_TAC)) STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`hs1:num->complex`; `\m:num. cnj(hs2 m)`; `al1:complex`; `be1:complex`;
    `cnj al2`; `cnj be2`; `y:complex`] EULER_FACTOR_4_SERIES) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_CNJ; REAL_LE_REFL; CNJ_CX; CNJ_ADD] THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `r:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(r - 1) + 2 = r + 1 /\ (r - 1) + 1 = r`
    STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC; ASM_ARITH_TAC; ALL_TAC] THENL
     [MP_TAC(SPEC `r - 1` (ASSUME
       `!n. (hs1:num->complex)(n + 2) = a1 * hs1(n + 1) - b1 * hs1 n`));
      MP_TAC(SPEC `r - 1` (ASSUME
       `!n. (hs2:num->complex)(n + 2) = a2 * hs2(n + 1) - b2 * hs2 n`))] THEN
    REWRITE_TAC[ASSUME `(r - 1) + 2 = r + 1`; ASSUME `(r - 1) + 1 = r`] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[CNJ_SUB; CNJ_MUL; CNJ_ADD];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[cbd_rs_factor; complex_div; CNJ_ADD; CNJ_MUL] THEN
  BINOP_TAC THENL
   [CONV_TAC COMPLEX_RING;
    AP_TERM_TAC THEN
    MP_TAC(ISPECL
     [`al1:complex`; `be1:complex`; `cnj al2`; `cnj be2`; `y:complex`]
     EULER_FACTOR_4_POLYNOMIAL) THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := cbd_rs_localseries_saved_interface;;
type_invention_error := cbd_rs_localseries_saved_tie;;
