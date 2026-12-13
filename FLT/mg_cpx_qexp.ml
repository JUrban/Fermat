(* ========================================================================= *)
(* The q-expansion at infinity of the modular functions of level N: a        *)
(* monomorphism from the ring of level N into the Laurent series over the    *)
(* complex numbers in the variable q_N = exp(2 pi i z / N).                  *)
(*                                                                           *)
(* A Laurent series s represents a function fn at width h when the series    *)
(* sum_m s_m q_h(z)^m converges unconditionally to fn(z) at every point of   *)
(* the upper half plane (laurent_qsums h s fn). Such a series is unique      *)
(* (LAURENT_QSUMS_UNIQUE, from LAURENT_QPARAM_COEFF_UNIQUE of work/modcurve  *)
(* _qparam.ml); sums, negatives, products, powers and constants are          *)
(* represented by the sums, negatives, products, powers and constants        *)
(* (LAURENT_QSUMS_ADD, _NEG, _MUL, _POW, _CONST); a holomorphic function of  *)
(* period h that is bounded at infinity is represented by its q-expansion    *)
(* (LAURENT_QSUMS_QCOEFF, from QCOEFF_LAURENT_USUMS of                       *)
(* FLT/modcurve_cosetqparam.ml); a series for width 1 gives the series for   *)
(* width N by q -> q^N (LAURENT_QSUMS_QEXPAND); a real translation of the    *)
(* argument multiplies the coefficients by roots of unity and keeps the      *)
(* order (LAURENT_QSUMS_TRANSLATE, LAURENT_ORD_TWIST).                       *)
(*                                                                           *)
(* Every element of the ring of level N has such a series at width N         *)
(* (LEVEL_N_QSUMS_EXISTS: it is a holomorphic function of period N with a    *)
(* pole of finite order at infinity, and 1 / Delta^m is represented);        *)
(* level_n_qexp N x is that series. It is a ring monomorphism                *)
(* (LEVEL_N_QEXP_MONOMORPHISM) that sends j to the series of j in q^N        *)
(* (LEVEL_N_QEXP_JGEN, with MODULAR_JQ_EQ_QEXP_E4_CUBE_DIV_DELTA of          *)
(* FLT/modcurve_jqexp.ml).                                                   *)
(*                                                                           *)
(* The theorem is LEVEL_N_EXISTS_ALGHOM_LAURENT_SERIES_QEXPANSION (the       *)
(* algebra homomorphism is a ring homomorphism that sends the constants to   *)
(* the constant series; the power series of a q-expansion at width N is      *)
(* laurent_embed complex_ring (\i. qcoefficient (&N) fn (i one)) as in       *)
(* FLT/modcurve_cosetqparam.ml).                                             *)
(*                                                                           *)
(* General lemmas: USUMS_INT_DELTA; the lemmas on laurent_qsums.             *)
(* ========================================================================= *)
(* Pruned for this repository: 28 of the 30 theorems of this file are kept.  *)

let mg_cpx_qexp_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cpx_galois.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/modcurve_phigen.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
needs "FLT/modcurve_phigensum.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/modcurve_unitseries.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
needs "FLT/modcurve_cosetqparam.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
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
needs "Elliptic/ectatepar.ml";;
needs "Elliptic/ecaddlaws.ml";;
needs "Elliptic/ectateseries.ml";;
needs "FLT/modcurve_tateformal.ml";;
needs "FLT/modcurve_eisen4.ml";;
needs "FLT/modcurve_tatej.ml";;
needs "FLT/modcurve_jqexp.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/modcurve_cusps.ml";;

let mg_cpx_qexp_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Laurent series that represent functions on the upper half plane.          *)
(* ------------------------------------------------------------------------- *)

let laurent_qsums = new_definition
 `laurent_qsums (h:real)
    (s:((1->num)->complex)#((1->num)->complex)->bool)
    (fn:complex->complex) <=>
        s IN ring_carrier(laurent_field complex_ring) /\
        !z. z IN upper_halfplane
            ==> ((\m:int. laurent_coeff complex_ring m s *
                          nome h (Cx(real_of_int m) * z)) family_sums (fn z))
                 (:int)`;;

let LAURENT_QSUMS_UNIQUE = prove
 (`!h s s' fn.
        &0 < h /\ laurent_qsums h s fn /\ laurent_qsums h s' fn ==> s = s'`,
  REWRITE_TAC[laurent_qsums] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LAURENT_QPARAM_COEFF_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`h:real`; `fn:complex->complex`] THEN
  ASM_REWRITE_TAC[]);;

let LAURENT_QSUMS_EQ = prove
 (`!h s fn fn'.
        (!z. z IN upper_halfplane ==> fn z = fn' z) /\ laurent_qsums h s fn
        ==> laurent_qsums h s fn'`,
  REWRITE_TAC[laurent_qsums] THEN MESON_TAC[]);;

let LAURENT_QSUMS_MUL = prove
 (`!h s s' fn fn'.
        &0 < h /\ laurent_qsums h s fn /\ laurent_qsums h s' fn'
        ==> laurent_qsums h (ring_mul (laurent_field complex_ring) s s')
                            (\z. fn z * fn' z)`,
  REWRITE_TAC[laurent_qsums] THEN REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`;
                 `s:((1->num)->complex)#((1->num)->complex)->bool`;
                 `s':((1->num)->complex)#((1->num)->complex)->bool`;
                 `fn:complex->complex`; `fn':complex->complex`]
    HASSUM_QPARAM_MUL_LAURENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let LAURENT_QSUMS_ADD = prove
 (`!h s s' fn fn'.
        laurent_qsums h s fn /\ laurent_qsums h s' fn'
        ==> laurent_qsums h (ring_add (laurent_field complex_ring) s s')
                            (\z. fn z + fn' z)`,
  REWRITE_TAC[laurent_qsums] THEN REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
  ASM_SIMP_TAC[LAURENT_COEFF_ADD; FIELD_COMPLEX_RING;
               COMPLEX_RING_CLAUSES] THEN
  REWRITE_TAC[COMPLEX_ADD_RDISTRIB] THEN
  MATCH_MP_TAC FAMILY_SUMS_ADD THEN ASM_SIMP_TAC[]);;

let LAURENT_QSUMS_NEG = prove
 (`!h s fn.
        laurent_qsums h s fn
        ==> laurent_qsums h (ring_neg (laurent_field complex_ring) s)
                            (\z. --(fn z))`,
  REWRITE_TAC[laurent_qsums] THEN REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[RING_NEG]; ALL_TAC] THEN
  ASM_SIMP_TAC[LAURENT_COEFF_NEG; FIELD_COMPLEX_RING;
               COMPLEX_RING_CLAUSES] THEN
  REWRITE_TAC[COMPLEX_MUL_LNEG] THEN
  MATCH_MP_TAC FAMILY_SUMS_NEG THEN ASM_SIMP_TAC[]);;

let LAURENT_EMBED_COMPLEX_IN_CARRIER = prove
 (`!p. laurent_embed complex_ring p IN
       ring_carrier(laurent_field complex_ring)`,
  GEN_TAC THEN
  MATCH_MP_TAC(CONJUNCT1(MATCH_MP LRF_EMBED FIELD_COMPLEX_RING)) THEN
  REWRITE_TAC[LRW_POWSER1_CARRIER; COMPLEX_RING_CLAUSES; IN_UNIV]);;

let LAURENT_QSUMS_QCOEFF = prove
 (`!h fn.
        &0 < h /\ fn holomorphic_on upper_halfplane /\
        (!z. z IN upper_halfplane ==> fn (z + Cx h) = fn z) /\
        bounded_at_infinity fn
        ==> laurent_qsums h
             (laurent_embed complex_ring
              (\m:1->num. qcoefficient h fn (m one)))
             fn`,
  REWRITE_TAC[laurent_qsums; LAURENT_EMBED_COMPLEX_IN_CARRIER] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_LAURENT_USUMS THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Series with one coefficient: constants and negative powers of t.          *)
(* ------------------------------------------------------------------------- *)

let USUMS_INT_DELTA = prove
 (`!k c (u:int->complex).
        ((\m. (if m = k then c else Cx(&0)) * u m) family_sums (c * u k))
         (:int)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`(:int)`; `{k:int}`;
    `\m:int. (if m = k then c else Cx(&0)) * (u:int->complex) m`;
    `c * (u:int->complex) k`] FAMILY_SUMS_SUPERSET) THEN
  REWRITE_TAC[SUBSET_UNIV; IN_UNIV; IN_SING] THEN ANTS_TAC THENL
   [SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`{k:int}`;
    `\m:int. (if m = k then c else Cx(&0)) * (u:int->complex) m`]
   FAMILY_SUMS_FINITE) THEN
  REWRITE_TAC[FINITE_SING; VSUM_SING]);;

let LAURENT_QSUMS_CONST = prove
 (`!h c. laurent_qsums h (laurent_const complex_ring c) (\z. c)`,
  REPEAT GEN_TAC THEN MP_TAC(ISPEC `complex_ring` LAURENT_CONST) THEN
  REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[laurent_qsums] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`&0:int`; `c:complex`;
                 `\m:int. nome h (Cx(real_of_int m) * z)`]
    USUMS_INT_DELTA) THEN
  REWRITE_TAC[nome; int_of_num_th; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
              complex_div; CEXP_0; COMPLEX_MUL_RID]);;

let LAURENT_QSUMS_T_NEG_POW = prove
 (`!h k. laurent_qsums h
          (ring_inv (laurent_field complex_ring)
            (ring_pow (laurent_field complex_ring)
                      (laurent_t complex_ring) k))
          (\z. nome h (Cx(real_of_int(-- &k)) * z))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[laurent_qsums] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_INV THEN MATCH_MP_TAC RING_POW THEN
    SIMP_TAC[LRF_BASICS; FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SIMP_TAC[LAURENT_COEFF_T_POW; FIELD_COMPLEX_RING;
           COMPLEX_RING_CLAUSES] THEN
  MP_TAC(ISPECL [`-- &k:int`; `Cx(&1)`;
                 `\m:int. nome h (Cx(real_of_int m) * z)`]
    USUMS_INT_DELTA) THEN
  REWRITE_TAC[COMPLEX_MUL_LID]);;

let LAURENT_QSUMS_ZERO = prove
 (`!h fn. laurent_qsums h (ring_0 (laurent_field complex_ring)) fn
          ==> !z. z IN upper_halfplane ==> fn z = Cx(&0)`,
  REWRITE_TAC[laurent_qsums] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[LRF_COEFF_0; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES;
           COMPLEX_MUL_LZERO] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL [`(:int)`; `\m:int. Cx(&0)`] FAMILY_SUMS_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`&0:int`; `Cx(&0)`; `\m:int. Cx(&0)`] USUMS_INT_DELTA) THEN
  REWRITE_TAC[COND_ID; COMPLEX_MUL_LZERO]);;

let LAURENT_QSUMS_POW = prove
 (`!h s fn m.
        &0 < h /\ laurent_qsums h s fn
        ==> laurent_qsums h (ring_pow (laurent_field complex_ring) s m)
                            (\z. fn z pow m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`m:num`,`m:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ring_pow; complex_pow] THENL
   [MP_TAC(ISPECL [`h:real`; `Cx(&1)`] LAURENT_QSUMS_CONST) THEN
    MP_TAC(ISPEC `complex_ring` LAURENT_CONST_1) THEN
    SIMP_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES];
    MP_TAC(ISPECL
     [`h:real`; `s:((1->num)->complex)#((1->num)->complex)->bool`;
      `ring_pow (laurent_field complex_ring)
         (s:((1->num)->complex)#((1->num)->complex)->bool) m`;
      `fn:complex->complex`; `\z:complex. (fn:complex->complex) z pow m`]
     LAURENT_QSUMS_MUL) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* From width 1 to width N, and real translations.                           *)
(* ------------------------------------------------------------------------- *)

let LAURENT_QSUMS_QEXPAND = prove
 (`!N s fn. ~(N = 0) /\ laurent_qsums (&1) s fn
            ==> laurent_qsums (&N) (laurent_qexpand complex_ring N s) fn`,
  REPEAT GEN_TAC THEN REWRITE_TAC[laurent_qsums] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `N:num`;
    `s:((1->num)->complex)#((1->num)->complex)->bool`] LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`(:int)`; `IMAGE (\m:int. &N * m) (:int)`;
    `\i:int. (if &N divides i
              then laurent_coeff complex_ring (i div &N)
                    (s:((1->num)->complex)#((1->num)->complex)->bool)
              else Cx(&0)) *
             nome (&N) (Cx(real_of_int i) * z)`;
    `(fn:complex->complex) z`] FAMILY_SUMS_SUPERSET) THEN
  REWRITE_TAC[SUBSET_UNIV; IN_UNIV; IN_IMAGE] THEN ANTS_TAC THENL
   [X_GEN_TAC `i:int` THEN REWRITE_TAC[int_divides] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`\m:int. &N * m`; `(:int)`;
    `\i:int. (if &N divides i
              then laurent_coeff complex_ring (i div &N)
                    (s:((1->num)->complex)#((1->num)->complex)->bool)
              else Cx(&0)) *
             nome (&N) (Cx(real_of_int i) * z)`;
    `(fn:complex->complex) z`] FAMILY_SUMS_REINDEX) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_UNIV; INT_EQ_MUL_LCANCEL; INT_OF_NUM_EQ] THEN
    ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC FAMILY_SUMS_EQ THEN
  EXISTS_TAC
   `\m:int. laurent_coeff complex_ring m
              (s:((1->num)->complex)#((1->num)->complex)->bool) *
            nome (&1) (Cx(real_of_int m) * z)` THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[IN_UNIV; o_THM] THEN
  X_GEN_TAC `m:int` THEN ASM_SIMP_TAC[MC_INT_DIV_LMUL] THEN
  SUBGOAL_THEN `(&N:int) divides &N * m` (fun th -> REWRITE_TAC[th]) THENL
   [CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  AP_TERM_TAC THEN REWRITE_TAC[nome; int_mul_th; int_of_num_th; CX_MUL] THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN `~(Cx(&N) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD]);;

let LAURENT_QSUMS_TRANSLATE = prove
 (`!h s fn c.
        laurent_qsums h s fn
        ==> laurent_qsums h
              (laurent_of complex_ring
                (\m. laurent_coeff complex_ring m s *
                     nome h (Cx(real_of_int m) * Cx c)))
              (\z. fn (z + Cx c))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[laurent_qsums] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `s:((1->num)->complex)#((1->num)->complex)->bool`]
   LAURENT_COEFF_BOUNDED) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN
  MP_TAC(ISPECL
   [`complex_ring`;
    `\m:int. laurent_coeff complex_ring m
               (s:((1->num)->complex)#((1->num)->complex)->bool) *
             nome h (Cx(real_of_int m) * Cx c)`;
    `b:int`] LAURENT_OF) THEN
  REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[COMPLEX_MUL_LZERO]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `z + Cx c IN upper_halfplane` ASSUME_TAC THENL
   [UNDISCH_TAC `z IN upper_halfplane` THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX; REAL_ADD_RID];
    ALL_TAC] THEN
  MATCH_MP_TAC FAMILY_SUMS_EQ THEN
  EXISTS_TAC
   `\m:int. laurent_coeff complex_ring m
              (s:((1->num)->complex)#((1->num)->complex)->bool) *
            nome h (Cx(real_of_int m) * (z + Cx c))` THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[IN_UNIV] THEN X_GEN_TAC `m:int` THEN
  REWRITE_TAC[COMPLEX_ADD_LDISTRIB; NOME_ADD] THEN
  CONV_TAC COMPLEX_RING);;

let LAURENT_ORD_TWIST = prove
 (`!s (u:int->complex).
        s IN ring_carrier(laurent_field complex_ring) /\
        ~(s = ring_0(laurent_field complex_ring)) /\
        (!m. ~(u m = Cx(&0)))
        ==> laurent_ord complex_ring
             (laurent_of complex_ring
               (\m. laurent_coeff complex_ring m s * u m)) =
            laurent_ord complex_ring s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `s:((1->num)->complex)#((1->num)->complex)->bool`]
   LAURENT_COEFF_BOUNDED) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN
  MP_TAC(ISPECL
   [`complex_ring`;
    `\m:int. laurent_coeff complex_ring m
               (s:((1->num)->complex)#((1->num)->complex)->bool) *
             (u:int->complex) m`;
    `b:int`] LAURENT_OF) THEN
  REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[COMPLEX_MUL_LZERO]; STRIP_TAC] THEN
  MATCH_MP_TAC LRF_ORD_UNIQUE THEN
  MP_TAC(ISPECL
   [`complex_ring`; `s:((1->num)->complex)#((1->num)->complex)->bool`]
   LAURENT_ORD) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES;
                  COMPLEX_ENTIRE] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Every element of the ring of level N has a series at width N.             *)
(* ------------------------------------------------------------------------- *)

let QNOME_1_ADD_NUM = prove
 (`!N z. nome (&1) (z + Cx(&N)) = nome (&1) z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nome; CEXP_EQ] THEN
  EXISTS_TAC `&N:real` THEN REWRITE_TAC[INTEGER_CLOSED] THEN
  REWRITE_TAC[CX_MUL; COMPLEX_DIV_1] THEN CONV_TAC COMPLEX_RING);;

let MF_DELTA_ADD_NUM = prove
 (`!N z. modular_discriminant (z + Cx(&N)) = modular_discriminant z`,
  REWRITE_TAC[MODULAR_DISCRIMINANT_LDELTA; QNOME_1_ADD_NUM]);;

let LEVEL_N_RING_PERIODIC = prove
 (`!N x z. x IN ring_carrier(level_n_ring N) /\ z IN upper_halfplane
           ==> x (z + Cx(&N)) = x z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `x:complex->complex`]
    LEVEL_N_RING_GAMMAN_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
             [`(ring_mat2 (&1) (&N) (&0) (&1):int^2^2)`; `z:complex`]) THEN
  ASM_REWRITE_TAC[FRACTIONAL_LINEAR_TRANSLATION; int_of_num_th] THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_GAMMAN] THEN
  REWRITE_TAC[INT_MUL_LID; INT_MUL_RZERO; INT_SUB_RZERO] THEN
  REPEAT CONJ_TAC THEN CONV_TAC INTEGER_RULE);;

let LAURENT_QSUMS_INV_DELTA_POW = prove
 (`!N m. ~(N = 0)
         ==> ?s. laurent_qsums (&N) s (\z. inv(modular_discriminant z pow m))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &N` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`&N:real`; `\z. (nome (&1) z / modular_discriminant z) pow m`]
    LAURENT_QSUMS_QCOEFF) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[QNOME_1_ADD_NUM; MF_DELTA_ADD_NUM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
      REWRITE_TAC[HOLOMORPHIC_ON_QNOME; REWRITE_RULE[ETA_AX]
                   HOLOMORPHIC_ON_QNOME; HOLOMORPHIC_ON_MODULAR_DISCRIMINANT;
                   MODULAR_DISCRIMINANT_NONZERO;
                  ETA_AX];
      MATCH_MP_TAC BOUNDED_AT_INFINITY_POW THEN
      REWRITE_TAC[BOUNDED_AT_INFINITY_QNOME_DIV_DELTA]];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`&N:real`; `N * m:num`] LAURENT_QSUMS_T_NEG_POW) THEN
  DISCH_TAC THEN
  EXISTS_TAC
   `ring_mul (laurent_field complex_ring)
     (laurent_embed complex_ring
       (\i:1->num. qcoefficient (&N)
                    (\z. (nome (&1) z / modular_discriminant z) pow m)
                        (i one)))
     (ring_inv (laurent_field complex_ring)
       (ring_pow (laurent_field complex_ring)
                 (laurent_t complex_ring) (N * m)))` THEN
  MATCH_MP_TAC LAURENT_QSUMS_EQ THEN
  EXISTS_TAC
   `\z. (\z. (nome (&1) z / modular_discriminant z) pow m) z *
        (\z. nome (&N) (Cx(real_of_int(-- &(N * m))) * z)) z` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `nome (&N) (Cx(real_of_int(-- &(N * m))) * z) =
      inv(nome (&1) z pow m)`
    SUBST1_TAC THENL
     [REWRITE_TAC[nome; GSYM CEXP_N; GSYM CEXP_NEG] THEN AP_TERM_TAC THEN
      REWRITE_TAC[int_neg_th; int_of_num_th; GSYM REAL_OF_NUM_MUL; CX_NEG;
                  CX_MUL; COMPLEX_DIV_1] THEN
      SUBGOAL_THEN `~(Cx(&N) = Cx(&0))` MP_TAC THENL
       [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD];
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_POW_DIV] THEN
    SUBGOAL_THEN
     `~(nome (&1) z pow m = Cx(&0)) /\
         ~(modular_discriminant z pow m = Cx(&0))`
    MP_TAC THENL
     [REWRITE_TAC[COMPLEX_POW_EQ_0; NOME_NZ; MODULAR_DISCRIMINANT_NONZERO];
      CONV_TAC COMPLEX_FIELD];
    MATCH_MP_TAC LAURENT_QSUMS_MUL THEN ASM_REWRITE_TAC[]]);;

let LEVEL_N_QSUMS_EXISTS = prove
 (`!N x. ~(N = 0) /\ x IN ring_carrier(level_n_ring N)
         ==> ?s. laurent_qsums (&N) s x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &N` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `x:complex->complex`]
    LEVEL_N_RING_POLE_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
  MP_TAC(ISPECL
         [`&N:real`; `\z. (x:complex->complex) z *
          modular_discriminant z pow m`]
    LAURENT_QSUMS_QCOEFF) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MF_DELTA_ADD_NUM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
       [ASM_MESON_TAC[LEVEL_N_RING_HOLOMORPHIC];
        MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
        REWRITE_TAC[ETA_AX; HOLOMORPHIC_ON_MODULAR_DISCRIMINANT]];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC LEVEL_N_RING_PERIODIC THEN ASM_REWRITE_TAC[]];
    DISCH_TAC] THEN
  MP_TAC(SPECL [`N:num`; `m:num`] LAURENT_QSUMS_INV_DELTA_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC
   `sd:((1->num)->complex)#((1->num)->complex)->bool`) THEN
  EXISTS_TAC
   `ring_mul (laurent_field complex_ring)
     (laurent_embed complex_ring
       (\i:1->num. qcoefficient (&N)
                    (\z. (x:complex->complex) z * modular_discriminant z pow m)
                        (i one)))
     sd` THEN
  MATCH_MP_TAC LAURENT_QSUMS_EQ THEN
  EXISTS_TAC
   `\z. (\z. (x:complex->complex) z * modular_discriminant z pow m) z *
        (\z. inv(modular_discriminant z pow m)) z` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(modular_discriminant z pow m = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[COMPLEX_POW_EQ_0; MODULAR_DISCRIMINANT_NONZERO]; CONV_TAC
      COMPLEX_FIELD];
    MATCH_MP_TAC LAURENT_QSUMS_MUL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion of the elements of the ring of level N.                   *)
(* ------------------------------------------------------------------------- *)

let level_n_qexp = new_definition
 `level_n_qexp (N:num) (x:complex->complex) =
        @s. laurent_qsums (&N) s x`;;

let LEVEL_N_QEXP = prove
 (`!N x. ~(N = 0) /\ x IN ring_carrier(level_n_ring N)
         ==> laurent_qsums (&N) (level_n_qexp N x) x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SELECT_RULE o MATCH_MP LEVEL_N_QSUMS_EXISTS) THEN
  REWRITE_TAC[level_n_qexp]);;

let LEVEL_N_QEXP_UNIQUE = prove
 (`!N x s. ~(N = 0) /\ x IN ring_carrier(level_n_ring N) /\
           laurent_qsums (&N) s x
           ==> level_n_qexp N x = s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LAURENT_QSUMS_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`&N:real`; `x:complex->complex`] THEN
  ASM_SIMP_TAC[LEVEL_N_QEXP; REAL_OF_NUM_LT; LT_NZ]);;

let LEVEL_N_QEXP_CONST = prove
 (`!N c. ~(N = 0)
         ==> level_n_qexp N (level_n_const c) = laurent_const complex_ring c`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LEVEL_N_QEXP_UNIQUE THEN
  ASM_REWRITE_TAC[LEVEL_N_CONST_IN_RING] THEN
  MATCH_MP_TAC LAURENT_QSUMS_EQ THEN EXISTS_TAC `\z:complex. c:complex` THEN
  REWRITE_TAC[LAURENT_QSUMS_CONST] THEN SIMP_TAC[level_n_const; RESTRICTION]);;

let LEVEL_N_QEXP_MONOMORPHISM = prove
 (`!N. ~(N = 0)
       ==> ring_monomorphism (level_n_ring N,laurent_field complex_ring)
                             (level_n_qexp N)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &N` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                LEVEL_N_RING_CLAUSES] THEN
    ASM_SIMP_TAC[LEVEL_N_QEXP_CONST] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:complex->complex` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`N:num`; `x:complex->complex`] LEVEL_N_QEXP) THEN
      ASM_SIMP_TAC[laurent_qsums];
      MP_TAC(ISPEC `complex_ring` LAURENT_CONST_1) THEN
      SIMP_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES];
      MAP_EVERY X_GEN_TAC [`x:complex->complex`; `y:complex->complex`] THEN
      STRIP_TAC THEN MATCH_MP_TAC LEVEL_N_QEXP_UNIQUE THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`level_n_ring N`; `x:complex->complex`;
                       `y:complex->complex`] RING_ADD) THEN
        ASM_REWRITE_TAC[LEVEL_N_RING_CLAUSES];
        MATCH_MP_TAC LAURENT_QSUMS_EQ THEN
        EXISTS_TAC `\z. (x:complex->complex) z + y z` THEN CONJ_TAC THENL
         [SIMP_TAC[RESTRICTION];
          MATCH_MP_TAC LAURENT_QSUMS_ADD THEN ASM_SIMP_TAC[LEVEL_N_QEXP]]];
      MAP_EVERY X_GEN_TAC [`x:complex->complex`; `y:complex->complex`] THEN
      STRIP_TAC THEN MATCH_MP_TAC LEVEL_N_QEXP_UNIQUE THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`level_n_ring N`; `x:complex->complex`;
                       `y:complex->complex`] RING_MUL) THEN
        ASM_REWRITE_TAC[LEVEL_N_RING_CLAUSES];
        MATCH_MP_TAC LAURENT_QSUMS_EQ THEN
        EXISTS_TAC `\z. (x:complex->complex) z * y z` THEN CONJ_TAC THENL
         [SIMP_TAC[RESTRICTION];
          MATCH_MP_TAC LAURENT_QSUMS_MUL THEN ASM_SIMP_TAC[LEVEL_N_QEXP]]]];
    X_GEN_TAC `x:complex->complex` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `x:complex->complex`] LEVEL_N_QEXP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP LAURENT_QSUMS_ZERO) THEN
    ASM_SIMP_TAC[LEVEL_N_RING_EQ_0]]);;

(* The series of j: at width 1 it is modular_jq, at width N its expansion.   *)

let LEVEL_ONE_FORM_QSUMS = prove
 (`!k fn. modular_form k (group_carrier modular_group) fn
          ==> laurent_qsums (&1)
               (laurent_embed complex_ring
                 (\m:1->num. qcoefficient (&1) fn (m one))) fn`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LAURENT_QSUMS_QCOEFF THEN
  REWRITE_TAC[REAL_LT_01] THEN
  ASM_MESON_TAC[MODULAR_FORM_HOLOMORPHIC; LEVEL_ONE_PERIODIC_1;
                MODULAR_FORM_BOUNDED_AT_INFINITY]);;

let MODULAR_JQ_QSUMS = prove
 (`laurent_qsums (&1) (modular_jq complex_ring) klein_j`,
  MP_TAC(SPECL [`1`; `level_n_jgen`] LEVEL_N_QSUMS_EXISTS) THEN
  REWRITE_TAC[ARITH_EQ; LEVEL_N_JGEN_IN_RING] THEN
  DISCH_THEN(X_CHOOSE_TAC
   `zj:((1->num)->complex)#((1->num)->complex)->bool`) THEN
  SUBGOAL_THEN `laurent_qsums (&1) zj klein_j` ASSUME_TAC THENL
   [MATCH_MP_TAC LAURENT_QSUMS_EQ THEN EXISTS_TAC `level_n_jgen` THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[level_n_jgen; RESTRICTION];
    ALL_TAC] THEN
  ABBREV_TAC
   `e4s = laurent_embed complex_ring
            (\m:1->num. qcoefficient (&1) (eisenstein_e 4) (m one))` THEN
  ABBREV_TAC
   `ds = laurent_embed complex_ring
           (\m:1->num. qcoefficient (&1) modular_discriminant (m one))` THEN
  SUBGOAL_THEN `laurent_qsums (&1) e4s (eisenstein_e 4)` ASSUME_TAC THENL
   [EXPAND_TAC "e4s" THEN MATCH_MP_TAC LEVEL_ONE_FORM_QSUMS THEN
    EXISTS_TAC `4` THEN MATCH_MP_TAC EISNORM_MODULAR_FORM THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `laurent_qsums (&1) ds modular_discriminant` ASSUME_TAC THENL
   [EXPAND_TAC "ds" THEN MATCH_MP_TAC LAURENT_QSUMS_QCOEFF THEN
    REWRITE_TAC[REAL_LT_01; HOLOMORPHIC_ON_MODULAR_DISCRIMINANT;
                MF_DELTA_ADD_NUM] THEN
    MP_TAC(SPEC `1` BOUNDED_AT_INFINITY_DELTA_POW) THEN
    REWRITE_TAC[COMPLEX_POW_1; ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`&1:real`; `e4s:((1->num)->complex)#((1->num)->complex)->bool`;
    `eisenstein_e 4`; `3`] LAURENT_QSUMS_POW) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`&1:real`; `zj:((1->num)->complex)#((1->num)->complex)->bool`;
    `ds:((1->num)->complex)#((1->num)->complex)->bool`;
    `klein_j`; `modular_discriminant`] LAURENT_QSUMS_MUL) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field complex_ring) zj ds =
    ring_pow (laurent_field complex_ring) e4s 3`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LAURENT_QSUMS_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`&1:real`; `\z. eisenstein_e 4 z pow 3`] THEN
    ASM_REWRITE_TAC[REAL_LT_01] THEN
    MATCH_MP_TAC LAURENT_QSUMS_EQ THEN
    EXISTS_TAC `\z. klein_j z * modular_discriminant z` THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[klein_j] THEN
    MP_TAC(SPEC `z:complex` MODULAR_DISCRIMINANT_NONZERO) THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `e4s IN ring_carrier(laurent_field complex_ring) /\
    ds IN ring_carrier(laurent_field complex_ring) /\
    zj IN ring_carrier(laurent_field complex_ring)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[laurent_qsums]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ds = ring_0(laurent_field complex_ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`&1:real`; `modular_discriminant`] LAURENT_QSUMS_ZERO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `ii`) THEN
    REWRITE_TAC[MODULAR_DISCRIMINANT_NONZERO; IN_UPPER_HALFPLANE; IM_II;
                REAL_LT_01];
    ALL_TAC] THEN
  REWRITE_TAC[MODULAR_JQ_EQ_QEXP_E4_CUBE_DIV_DELTA] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_div (laurent_field complex_ring)
      (ring_pow (laurent_field complex_ring) e4s 3) ds = zj`
  SUBST1_TAC THENL
   [UNDISCH_THEN
     `ring_mul (laurent_field complex_ring) zj ds =
      ring_pow (laurent_field complex_ring) e4s 3` (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ring_div] THEN MATCH_MP_TAC FIELD_MUL_DIV_CANCEL THEN
    ASM_SIMP_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING];
    ASM_REWRITE_TAC[]]);;

let LEVEL_N_QEXP_JGEN = prove
 (`!N. ~(N = 0)
       ==> level_n_qexp N level_n_jgen =
           laurent_qexpand complex_ring N (modular_jq complex_ring)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LEVEL_N_QEXP_UNIQUE THEN
  ASM_REWRITE_TAC[LEVEL_N_JGEN_IN_RING] THEN
  MATCH_MP_TAC LAURENT_QSUMS_EQ THEN EXISTS_TAC `klein_j` THEN CONJ_TAC THENL
   [SIMP_TAC[level_n_jgen; RESTRICTION]; ALL_TAC] THEN
  MATCH_MP_TAC LAURENT_QSUMS_QEXPAND THEN
  ASM_REWRITE_TAC[MODULAR_JQ_QSUMS]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion of the field of level N, and the theorem.                 *)
(* ------------------------------------------------------------------------- *)

let level_n_qemb = new_definition
 `level_n_qemb (N:num) (kn:B ring) (f:(complex->complex)->B) =
        fraction_field_map (level_n_ring N,kn) f
          (laurent_field complex_ring) (level_n_qexp N)`;;

let LEVEL_N_QEMB = prove
 (`!N (kn:B ring) f.
        ~(N = 0) /\ field_of_fractions (level_n_ring N,kn) f
        ==> ring_monomorphism (kn,laurent_field complex_ring)
                              (level_n_qemb N kn f) /\
            (!a. a IN ring_carrier(level_n_ring N)
                 ==> level_n_qemb N kn f (f a) = level_n_qexp N a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[level_n_qemb] THEN
  MATCH_MP_TAC FRACTION_FIELD_MAP THEN
  ASM_SIMP_TAC[LEVEL_N_QEXP_MONOMORPHISM; LAURENT_FIELD;
               FIELD_COMPLEX_RING]);;

the_interface := mg_cpx_qexp_saved_interface;;
type_invention_error := mg_cpx_qexp_saved_tie;;
