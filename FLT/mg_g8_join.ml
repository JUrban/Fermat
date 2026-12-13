(* ========================================================================= *)
(* Level lowering, Mazur's principle at a prime q other than p: lemmas of    *)
(* the proof. The theorems (MG_TORIC, MG_G8_LEVEL, MG_G8: Mazur's principle  *)
(* in the form that the lifting work uses) stand in                          *)
(* FLT/mg_g8_close.ml, behind the statements on the Jacobians J_0(n)         *)
(* that they use; how the proof goes is said there.                          *)
(*                                                                           *)
(* Here: two steps of the proof of MG_G8_LEVEL as tactics (mgg_minus_tac,    *)
(* mgg_det_tac), and the action of the automorphisms of k on J_0(n) through  *)
(* mg_jzero_act (FLT/mg_ribet_jzero.ml), a group action by                   *)
(* homomorphisms (MG_JZERO_ACT_ACTION, MG_JZERO_ACT_HOMOMORPHISM).           *)
(*                                                                           *)
(* The general lemmas of the proof (MG_MODULE_TORSION_ANNIHILATOR,           *)
(* MG_COPRIME_NOT_IN_PROPER_IDEAL, MG_EC_GALOIS_REP_POW_SCALAR,              *)
(* MG_FROBENIUS_NORMALIZES_INERTIA and others) are in                        *)
(* FLT/mg_ribet_lib.ml.                                                      *)
(*                                                                           *)
(* The needs lines, with a name that needs each, here or in the proofs of    *)
(* FLT/mg_g8_close.ml, which reads these files through this one:             *)
(*   FLT/jzeromtorsionlevel.ml    JZERO_GALOIS_ACTION                        *)
(*   FLT/eisquotient.ml           GALOIS_GROUP_JZERO_HOMOMORPHISM            *)
(*   FLT/mg_ribet_lib.ml          MG_EC_QBAR_FACTS, mg_asm_mp_then and       *)
(*                                     the other shared lemmas; through it   *)
(*                                     FLT/mg_ribet_jzero.ml                 *)
(*                                     (mg_jzero_act), FLT/                  *)
(*                                     toricdichotomy.ml (the dichotomy),    *)
(*                                     FLT/galrep.ml (IS_FROBENIUS_AT_       *)
(*                                     EXISTS)                               *)
(*   FLT/ml_inputs.ml             (the files of its load lines)              *)
(*   FLT/eventuallyeisenstein.ml  NOT_IS_EVENTUALLY_EISENSTEIN_OF_MOD_       *)
(*                                     REP_IS_IRREDUCIBLE                    *)
(*   FLT/mf_heckeqcoeffap.ml      VALUATION_LIES_OVER_EXISTS                 *)
(*   Elliptic/ecgalq2.ml               EC_GALOIS_REP_DET_FROBENIUS_RATIONAL  *)
(* The first two load lines read the libraries in front of                   *)
(* FLT/jzeromtorsionlevel.ml, which restores the interface of the            *)
(* parser as it found it. The lines marked "for the order" behind them bring *)
(* files of a closure under the numeral priorities of a fresh load of the    *)
(* cited line that needs them (they do not pin their own); every other line  *)
(* behind the third has a pin for the same reason. The file pins the         *)
(* priorities for its own text and restores the interface and the type       *)
(* invention flag at its end.                                                *)
(* ========================================================================= *)

let mg_g8_join_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* for the order: the libraries first *)
needs "Multivariate/realanalysis.ml";;
type_invention_error := false;;
needs "Permutation/morelist.ml";;
type_invention_error := false;;
needs "FLT/jzeromtorsionlevel.ml";;
(* for the order *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
(* for the order *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/localfield_units.ml";;
(* for the order *)
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/jzerocuspdiv.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/eisquotient.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ribet_lib.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/ml_inputs.ml";;
(* for the order *)
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "Algebra/powseries.ml";;
(* for the order *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/complexconj.ml";;
(* for the order *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_specialization.ml";;
(* for the order *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/blrfrobenius.ml";;
(* for the order *)
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/frobpowerdense.ml";;
(* for the order *)
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_cayleydense.ml";;
(* for the order *)
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/blrdiagonal.ml";;
(* for the order *)
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/blrembedding.ml";;
(* for the order *)
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_blrblock.ml";;
(* for the order *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/dedekind_zeta.ml";;
(* for the order *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/frobdensity.ml";;
(* for the order *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/galrepfrob.ml";;
(* for the order *)
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/frobpowerdenseker.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/eventuallyeisenstein.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_heckeqcoeffap.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "Elliptic/ecgalq2.ml";;
type_invention_error := mg_g8_join_saved_tie;;

let mg_g8_join_saved_interface = !the_interface;;
prioritize_complex();;
prioritize_real();;
prioritize_int();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Two steps of the proof of MG_G8_LEVEL below, as tactics: mgg_minus_tac    *)
(* (if tq + q lies in m, then tq - q (p - 1) lies in m, since q p does) and  *)
(* mgg_det_tac (q = 1 modulo p from the determinant of Frobenius).           *)
(* ------------------------------------------------------------------------- *)

let mgg_minus_tac : tactic =
  SUBGOAL_THEN
   `ring_sub hecke_alg tq (ring_of_num hecke_alg (q * (p - 1))) =
    ring_sub hecke_alg (ring_add hecke_alg tq q')
                       (ring_mul hecke_alg q' (ring_of_num hecke_alg p))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `ring_mul hecke_alg q' (ring_of_num hecke_alg p) =
      ring_add hecke_alg (ring_of_num hecke_alg (q * (p - 1))) q'`
    SUBST1_TAC THENL
     [EXPAND_TAC "q'" THEN
      REWRITE_TAC[GSYM RING_OF_NUM_MUL; GSYM RING_OF_NUM_ADD] THEN
      AP_TERM_TAC THEN UNDISCH_TAC `~(p = 0)` THEN
      SPEC_TAC(`p:num`,`n:num`) THEN INDUCT_TAC THEN
      REWRITE_TAC[NOT_SUC; SUC_SUB1; MULT_CLAUSES] THEN
      REWRITE_TAC[ADD_AC];
      MATCH_MP_TAC MG_RING_SUB_ADD_CANCEL THEN
      ASM_REWRITE_TAC[RING_OF_NUM]];
    MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_REWRITE_TAC[]];;

let mgg_det_tac : tactic =
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`]
    RATIONAL_FIELD_HOMOMORPHISM_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1))) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k a1:A`; `ring_of_int k a2:A`;
      `ring_of_int k a3:A`; `ring_of_int k a4:A`; `ring_of_int k a6:A`;
      `p:num`] EC_TORSION_BASIS_EXISTS) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option`
    (X_CHOOSE_TAC `Q:(A#A)option`)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_of_int k a1:A`; `ring_of_int k a2:A`;
    `ring_of_int k a3:A`; `ring_of_int k a4:A`; `ring_of_int k a6:A`;
    `p:num`; `P:(A#A)option`; `Q:(A#A)option`; `fb:A->A`; `c:num`]
   MG_EC_GALOIS_REP_POW_SCALAR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN USE_THEN "pow" MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ec_torsion_basis]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM
   `ring_matrix_det (integer_mod_ring p):int^2^2->int`) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `real_of_int a1`; `real_of_int a2`;
    `real_of_int a3`; `real_of_int a4`; `real_of_int a6`; `q:num`;
    `p:num`; `P:(A#A)option`; `Q:(A#A)option`; `v:A->bool`; `mm:A->bool`;
    `fb:A->A`] EC_GALOIS_REP_DET_FROBENIUS_RATIONAL) THEN
  ASM_REWRITE_TAC[RATIONAL_REAL_OF_INT; QGF_DISC_INT] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq] THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[DIVIDES_PRIME_PRIME]];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `(&(c MOD p):int) IN ring_carrier(integer_mod_ring p)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; INT_OF_NUM_LE;
                    INT_OF_NUM_LT; INT_OF_NUM_EQ; LE_0; MOD_LT_EQ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_SCALAR; DIMINDEX_2; INTEGER_MOD_RING_POW] THEN
  SUBGOAL_THEN `(&(p - 1):int) = &p - &1` ASSUME_TAC THENL
   [MATCH_MP_TAC(GSYM INT_OF_NUM_SUB) THEN
    UNDISCH_TAC `~(p = 0)` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[INT_REM_EQ; GSYM INT_OF_NUM_REM; num_congruent] THEN
  MP_TAC(SPECL [`&c:int`; `&p:int`] INT_DIVISION_SIMP) THEN
  UNDISCH_TAC `coprime(p:num,q)` THEN REWRITE_TAC[num_coprime] THEN
  USE_THEN "cval" (DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL;
              ASSUME `(&(p - 1):int) = &p - &1`] THEN
  CONV_TAC INTEGER_RULE;;

(* ========================================================================= *)
(* The automorphisms of k on the classes of J_0(n).                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The automorphisms of k act on J_0(n) through mg_jzero_act, by             *)
(* homomorphisms (JZERO_GALOIS_ACTION of FLT/jzeromtorsionlevel.ml and       *)
(* GALOIS_GROUP_JZERO_HOMOMORPHISM of FLT/eisquotient.ml, for the            *)
(* Galois group of k over its prime field).                                  *)
(* ------------------------------------------------------------------------- *)

let MG_JZERO_ACT_ACTION = prove
 (`!(k:A ring) (h:real->A) n.
      field k /\ ring_homomorphism (rational_field,k) h
      ==> group_action (galois_group (subfield_generated k {},k) I)
            (group_carrier (jzero k h n)) (mg_jzero_act k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `n:num`] JZERO_GALOIS_ACTION) THEN
  ASM_SIMP_TAC[GALOIS_GROUP_RATIONAL] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; mg_jzero_act]);;

let MG_JZERO_ACT_HOMOMORPHISM = prove
 (`!(k:A ring) (h:real->A) n sg.
      field k /\ ring_homomorphism (rational_field,k) h /\
      sg IN group_carrier (galois_group (subfield_generated k {},k) I)
      ==> group_homomorphism (jzero k h n,jzero k h n) (mg_jzero_act k sg)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[mg_jzero_act] THEN
  MATCH_MP_TAC GALOIS_GROUP_JZERO_HOMOMORPHISM THEN
  ASM_SIMP_TAC[GALOIS_GROUP_RATIONAL]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_g8_join_saved_interface;;
type_invention_error := mg_g8_join_saved_tie;;
