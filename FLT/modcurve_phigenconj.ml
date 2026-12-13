(* ========================================================================= *)
(* The generic Phi layer: injectivity and integral coefficients.             *)
(*                                                                           *)
(* On top of FLT/modcurve_phigen.ml (the conjugates modular_phiconj k l c    *)
(* i of the q-expansion modular_jq k, the product polynomial                 *)
(* laurent_phiprod and the descent condition modular_phigen_descends) and    *)
(* FLT/modcurve_jq.ml.                                                       *)
(*                                                                           *)
(* Statements: MODULAR_PHICONJ_INJECTIVE (the l + 1 conjugates are pairwise  *)
(* distinct), MODULAR_JQ_EVAL_INJECTIVE (evaluation of an integer polynomial *)
(* at j(q) in Q((q)) is injective, from the transcendence of j(q) over Q)    *)
(* and MODULAR_PHIGEN_DESCENDS_INTCOEFFS (if the coefficients of the product *)
(* polynomial descend to rational Laurent series cf n, these have integer    *)
(* coefficients).                                                            *)
(*                                                                           *)
(* General lemmas: LAURENT_COEFFS_SUBRING (the Laurent series with all       *)
(* coefficients in a subring form a subring),                                *)
(* LAURENT_QTWIST_COEFFS_IN_SUBRING and LAURENT_QEXPAND_COEFFS_IN_SUBRING    *)
(* (q-twists by a unit u with u and its inverse in the subring, and          *)
(* q-expansions, keep the coefficients in it) and                            *)
(* INTEGRAL_ELEMENT_RATIONAL_FIELD (a rational number is integral over Z iff *)
(* it is an integer). The third statement has a local lemma (an n-th root of *)
(* unity is integral over Z; adapted from INTEGRAL_ELEMENT_ROOT_OF_UNITY of  *)
(* FLT/localfield_cyclo.ml, which is not in this closure).                   *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 7 theorems of this file are kept.    *)

needs "FLT/modcurve_phigen.ml";;
needs "FLT/modcurve_jq.ml";;

let modcurve_phigenconj_saved_interface = !the_interface;;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The conjugates are pairwise distinct                                      *)
(* ------------------------------------------------------------------------- *)

(* For an element c of order l (l prime) in a field k, the conjugates        *)
(* modular_phiconj k l c i, i <= l, are pairwise distinct.                   *)
let MODULAR_PHICONJ_INJECTIVE = prove
 (`!(k:A ring) l c i j.
        field k /\ prime l /\ c IN ring_carrier k /\ ring_order k c = l /\
        i <= l /\ j <= l /\ modular_phiconj k l c i = modular_phiconj k l c j
        ==> i = j`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~((l:num) = 0) /\ ~(l = 1)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; PRIME_1]; ALL_TAC] THEN
  SUBGOAL_THEN `~((c:A) = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `c:A`; `l:num`] RING_ORDER_DIVIDES) THEN
    ASM_REWRITE_TAC[DIVIDES_REFL; RING_POW_ZERO; RING_0] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!b. ring_pow k (c:A) b IN group_carrier(unit_group k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT; RING_POW;
                 INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. laurent_coeff k (--(&1)) (modular_phiconj k l (c:A) a) =
        if a = 0 then ring_0 k
        else group_inv (unit_group k) (ring_pow k c (a - 1))`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:num` THEN ASM_CASES_TAC `(a:num) = 0` THEN
    ASM_REWRITE_TAC[] THENL
     [ASM_SIMP_TAC[MODULAR_PHICONJ_0; LAURENT_QEXPAND; MULT_EQ_0; MODULAR_JQ;
                   INT_DIVIDES_RNEG; GSYM num_divides; DIVIDES_ONE;
                   MULT_EQ_1];
      FIRST_X_ASSUM(SUBST1_TAC o
        MATCH_MP (ARITH_RULE `~((a:num) = 0) ==> a = SUC(a - 1)`)) THEN
      ASM_SIMP_TAC[MODULAR_PHICONJ_SUC; SUC_SUB1] THEN
      MP_TAC(ISPECL [`k:A ring`; `ring_pow k (c:A) (a - 1)`;
                     `modular_jq(k:A ring)`]
               LAURENT_COEFF_QTWIST) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[MODULAR_JQ; RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                     FIELD_IMP_INTEGRAL_DOMAIN];
        ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
      ASM_SIMP_TAC[MODULAR_JQ_COEFF_NEG1; GROUP_ZPOW_NEG; GROUP_ZPOW_1] THEN
      MATCH_MP_TAC RING_MUL_RID THEN MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN
      MP_TAC(ISPECL [`unit_group(k:A ring)`; `ring_pow k (c:A) (a - 1)`]
        GROUP_INV)
      THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `laurent_coeff (k:A ring) (--(&1))`) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!b. ~(group_inv (unit_group k) (ring_pow k (c:A) b) = ring_0 k)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`unit_group(k:A ring)`; `ring_pow k (c:A) b`] GROUP_INV)
    THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  ASM_CASES_TAC `(i:num) = 0` THEN ASM_CASES_TAC `(j:num) = 0` THEN
  ASM_REWRITE_TAC[] THEN
  TRY(ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  (ASM_SIMP_TAC[GROUP_INV_EQ] THEN DISCH_TAC THEN
    MATCH_MP_TAC(ARITH_RULE
     `~((i:num) = 0) /\ ~(j = 0) /\ i - 1 = j - 1 ==> i = j`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_POW_EQ_LT THEN
    EXISTS_TAC `k:A ring` THEN EXISTS_TAC `c:A` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC));;

(* ------------------------------------------------------------------------- *)
(* General lemmas: coefficients in a subring, integral rationals             *)
(* ------------------------------------------------------------------------- *)

(* The Laurent series over a field k with all coefficients in a subring s of *)
(* k form a subring of laurent_field k.                                      *)
let LAURENT_COEFFS_SUBRING = prove
 (`!(k:A ring) s.
        field k /\ s subring_of k
        ==> {z | z IN ring_carrier(laurent_field k) /\
                 !i. laurent_coeff k i z IN s} subring_of laurent_field k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_CONST) THEN
  SUBGOAL_THEN
   `ring_0 (laurent_field k) = laurent_const k (ring_0 (k:A ring)) /\
    ring_1 (laurent_field k) = laurent_const k (ring_1 (k:A ring))`
  STRIP_ASSUME_TAC THENL
  [ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1]; ALL_TAC] THEN
  REWRITE_TAC[subring_of; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
  [REWRITE_TAC[RING_0];
   ASM_SIMP_TAC[RING_0; COND_ID; IN_SUBRING_0];
   REWRITE_TAC[RING_1];
   ASM_SIMP_TAC[RING_1] THEN GEN_TAC THEN COND_CASES_TAC THEN
   ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1];
   X_GEN_TAC `z:((1->num)->A)#((1->num)->A)->bool` THEN STRIP_TAC THEN
   ASM_SIMP_TAC[RING_NEG; LAURENT_COEFF_NEG] THEN GEN_TAC THEN
   MATCH_MP_TAC IN_SUBRING_NEG THEN ASM_REWRITE_TAC[];
   MAP_EVERY X_GEN_TAC [`z:((1->num)->A)#((1->num)->A)->bool`;
                        `w:((1->num)->A)#((1->num)->A)->bool`] THEN
   STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD; LAURENT_COEFF_ADD] THEN GEN_TAC THEN
   MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[];
   MAP_EVERY X_GEN_TAC [`z:((1->num)->A)#((1->num)->A)->bool`;
                        `w:((1->num)->A)#((1->num)->A)->bool`] THEN
   STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN X_GEN_TAC `i:int` THEN
   MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`]
     LAURENT_COEFF_BOUNDED) THEN
   MP_TAC(ISPECL [`k:A ring`; `w:((1->num)->A)#((1->num)->A)->bool`]
     LAURENT_COEFF_BOUNDED) THEN
   ASM_REWRITE_TAC[] THEN
   DISCH_THEN(X_CHOOSE_TAC `b2:int`) THEN DISCH_THEN(X_CHOOSE_TAC `b1:int`) THEN
   MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`;
     `w:((1->num)->A)#((1->num)->A)->bool`;
     `num_of_int(abs b1 + abs b2)`; `i:int`] LAURENT_COEFF_MUL) THEN
   ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ARITH `&0 <= abs(x:int) + abs y`] THEN
    CONJ_TAC THEN X_GEN_TAC `j:int` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_INT_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
   MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[] THEN
   X_GEN_TAC `j:int` THEN DISCH_TAC THEN
   MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]]);;

(* A q-twist by a unit u with u and its inverse in s keeps the coefficients  *)
(* in s.                                                                     *)
let LAURENT_QTWIST_COEFFS_IN_SUBRING = prove
 (`!(k:A ring) s u (z:((1->num)->A)#((1->num)->A)->bool).
        field k /\ s subring_of k /\ u IN s /\ ~(u = ring_0 k) /\
        ring_inv k u IN s /\ z IN ring_carrier(laurent_field k) /\
        (!i. laurent_coeff k i z IN s)
        ==> !i. laurent_coeff k i (laurent_qtwist k u z) IN s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k` ASSUME_TAC THENL
  [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[LAURENT_COEFF_QTWIST] THEN
  MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[group_zpow; UNIT_GROUP_POW; UNIT_GROUP] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[IN_SUBRING_POW; RING_INV_POW]);;

(* A q-expansion keeps the coefficients in s.                                *)
let LAURENT_QEXPAND_COEFFS_IN_SUBRING = prove
 (`!(k:A ring) s n (z:((1->num)->A)#((1->num)->A)->bool).
        field k /\ s subring_of k /\ ~(n = 0) /\
        z IN ring_carrier(laurent_field k) /\
        (!i. laurent_coeff k i z IN s)
        ==> !i. laurent_coeff k i (laurent_qexpand k n z) IN s`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LAURENT_QEXPAND] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[IN_SUBRING_0]);;

(* A rational number is integral over the integers iff it is an integer.     *)
let INTEGRAL_ELEMENT_RATIONAL_FIELD = prove
 (`!x. integral_element (integer_ring,rational_field)
                        (ring_of_int rational_field) x <=> integer x`,
  GEN_TAC THEN REWRITE_TAC[GSYM RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT] THEN
  REWRITE_TAC[ring_of_integers] THEN
  SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; INTEGRAL_CLOSURE_SUBRING;
           RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
  REWRITE_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The descended coefficients have integer coefficients                      *)
(* ------------------------------------------------------------------------- *)

the_interface := modcurve_phigenconj_saved_interface;;
