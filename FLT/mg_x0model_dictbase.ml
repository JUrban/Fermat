(* ========================================================================= *)
(* Tools for the dictionary at zero of the place map of a fibre model of     *)
(* X_0(N): the quotient j / j_N^N, j_N = j(q^N), at the places of the        *)
(* function field of level N over a field k of characteristic zero.          *)
(*                                                                           *)
(* General lemmas: ISUM_POS_LT (a sum of non-negative integers with a        *)
(* positive term is positive); DEST_FRAG_EXTEND_FRAG_OF_O_POS (the image of  *)
(* a chain under a map of generators has a positive coefficient at r x when  *)
(* the coefficients over r x are non-negative and the one at x is            *)
(* positive); FIELD_DIV_SUB_MUL ((a / p - c) p = a - c p in a field);        *)
(* LAURENT_COEFFMAP_INTEGRAL_SUB (the reduction of a difference of integral  *)
(* series); LAURENT_QEXPAND_MODULAR_JQ_NONZERO (j(q^N) is not 0);            *)
(* CURVE_PLACE_DIV_POW_MEM (x / y^n lies in a place that holds x             *)
(* when y has order at most 0); LAURENT_ORD_HOMOMORPHISM_MUL_POW (the order  *)
(* of the image of z under a homomorphism of a field into k((q)) when        *)
(* z y^n = x); ZMOD_UNIT_SUBGROUP_ALL_COPRIME and GAMMAH_ALL_COPRIME (the    *)
(* residues prime to N are a subgroup of units, and its group Gamma_H(N) is  *)
(* Gamma_0(N)).                                                              *)
(*                                                                           *)
(* The function field of level N lies in the q-expansion function field of   *)
(* Gamma_0(N), which is finite over it (QEXP_FIELD_GAMMA0_FINITE_OVER_X0_    *)
(* FUNCTION_FIELD: it is finite over k(j) by QEXP_FIELD_FINITE_OVER_JQ_      *)
(* ASCENT), so every place of the function field of level N lies under a     *)
(* place of the q-expansion function field (X0_FUNCTION_FIELD_PLACE_         *)
(* EXTENDS_QEXP_FIELD_GAMMA0, by CURVE_PLACE_RESTRICT_EXISTS).               *)
(*                                                                           *)
(* X0N_MODULAR_EQUATION_PLACE_MEM: at a place, j_N is integral when j is     *)
(* (the modular equation is monic in its second variable) and, for           *)
(* symmetric data, j is integral when j_N is. X0N_DICT_ZERO_QUOTIENT_MEM_    *)
(* OF_EMBEDDING: at a place w where j_N has a pole and which lies under the  *)
(* place of an embedding ps of the q-expansion function field into k((q))    *)
(* with ps j = j(q^N), the quotient j / j_N^N lies in w: its image has       *)
(* order -N - N ord (ps j_N) >= 0.                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 16 theorems of this file are kept.   *)

let mg_x0model_dictbase_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_kronecker.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_ffk_finrank.ml";;
type_invention_error := false;;
needs "FLT/modcurve_extscalarsfull.ml";;
type_invention_error := false;;
needs "FLT/modcurve_unitseriesfull.ml";;
type_invention_error := false;;
needs "FLT/mg_ffk_x0full.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "Elliptic/ecgalq.ml";;
type_invention_error := false;;
needs "FLT/modcurve_eqfull.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/modffbarc.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

let mg_x0model_dictbase_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* j(q^N) is not 0.                                                          *)
(* ------------------------------------------------------------------------- *)

let LAURENT_QEXPAND_MODULAR_JQ_NONZERO = prove
 (`!(k:A ring) N.
        field k /\ ~(N = 0)
        ==> ~(laurent_qexpand k N (modular_jq k) = ring_0 (laurent_field k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N:num`; `modular_jq (k:A ring)`;
    `ring_0 (laurent_field (k:A ring))`] LAURENT_QEXPAND_INJECTIVE) THEN
  ASM_SIMP_TAC[MODULAR_JQ; RING_0; LAURENT_ORD_MODULAR_JQ]);;

(* ------------------------------------------------------------------------- *)
(* The residues prime to N are a subgroup of the units modulo N, and its     *)
(* group Gamma_H(N) is Gamma_0(N).                                           *)
(* ------------------------------------------------------------------------- *)

let ZMOD_UNIT_SUBGROUP_ALL_COPRIME = prove
 (`!N. zmod_unit_subgroup N {h | coprime(h,N)}`,
  GEN_TAC THEN REWRITE_TAC[zmod_unit_subgroup; IN_ELIM_THM; COPRIME_1] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
    EXISTS_TAC `a * b:num` THEN
    ASM_REWRITE_TAC[COPRIME_LMUL; GSYM INT_OF_NUM_MUL] THEN
    CONV_TAC INTEGER_RULE;
    X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`a:num`; `1`; `N:num`] CONG_SOLVE) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `b:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC `(a * b == 1) (mod N)` THEN CONV_TAC NUMBER_RULE;
      UNDISCH_TAC `(a * b == 1) (mod N)` THEN
      REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_MUL]]]);;

let GAMMAH_ALL_COPRIME = prove
 (`!N. ~(N = 0) ==> gammaH N {h | coprime(h,N)} = congruence_subgroup_0 N`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; FORALL_MAT2; IN_GAMMAH; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  EQ_TAC THENL [SIMP_TAC[]; STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(SPECL [`N:num`; `d:int`] INT_CONG_RNUM_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `h:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[num_coprime] THEN
  UNDISCH_TAC `(d:int == &h) (mod &N)` THEN
  UNDISCH_TAC `(&N:int) divides c` THEN
  UNDISCH_TAC `a * d - b * c:int = &1` THEN
  SPEC_TAC(`&h:int`,`e:int`) THEN SPEC_TAC(`&N:int`,`n:int`) THEN
  REPEAT GEN_TAC THEN CONV_TAC INTEGER_RULE);;


(* ------------------------------------------------------------------------- *)
(* The quotient j / j_N^N at a set w of elements of the function field of    *)
(* level N that does not hold j_N and is cut out by the place of an          *)
(* embedding ps of the q-expansion function field of Gamma_0(N) into k((q))  *)
(* with ps j = j(q^N): the image of the quotient has order                   *)
(* -N - N ord (ps j_N) >= 0, so the quotient lies in w.                      *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0model_dictbase_saved_interface;;
type_invention_error := mg_x0model_dictbase_saved_tie;;
