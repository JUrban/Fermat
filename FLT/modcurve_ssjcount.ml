(* ========================================================================= *)
(* Supersingular j-invariants: for a prime q >= 5 and an algebraically       *)
(* closed field k of characteristic q, 0 is a supersingular j-invariant iff  *)
(* q MOD 3 = 2 and 1728 is one iff q MOD 4 = 3, so for q = 11; for every     *)
(* prime q there is one; for q >= 5 their number (ec_ssjset q k,             *)
(* FLT/ecsupersingj.ml) is q DIV 12 + [q MOD 3 = 2] + [q MOD 4 = 3], so for  *)
(* q = 11 they are exactly 0 and 1728, the sum of their inverse widths is (q *)
(* - 1) / 12, and a Legendre parameter 16 l whose j-invariant is             *)
(* supersingular is a root of the Deuring polynomial.                        *)
(* All come from the Hasse-invariant description of                          *)
(* FLT/modcurve_ssjbridge.ml (EC_SSJSET_EQ_SS_JSET_HASSE), the values and    *)
(* counts of FLT/modcurve_ssjhasse.ml and FLT/modcurve_ssjlegendre.ml and,   *)
(* in characteristic 2 and 3, FLT/modcurve_ssjsmall.ml.                      *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 8 theorems of this file are kept.    *)

needs "FLT/modcurve_ssjbridge.ml";;
needs "FLT/modcurve_ssjlegendre.ml";;
needs "FLT/modcurve_ssjsmall.ml";;

(* ------------------------------------------------------------------------- *)
(* EC_SSJSET_ZERO: for a prime q >= 5 and an algebraically closed field k    *)
(* of characteristic q, 0 is a supersingular j-invariant iff q MOD 3 = 2.    *)
(* Proof:                                                                    *)
(* EC_SSJSET_EQ_SS_JSET_HASSE and SS_JSET_HASSE_0.                           *)
(* ------------------------------------------------------------------------- *)

let EC_SSJSET_ZERO = prove
 (`!q (k:A ring).
     prime q /\ 5 <= q /\ algebraically_closed_field k /\ ring_char k = q
     ==> (ring_0 k IN ec_ssjset q k <=> q MOD 3 = 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 2)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[EC_SSJSET_EQ_SS_JSET_HASSE] THEN
  MATCH_MP_TAC SS_JSET_HASSE_0 THEN
  ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* EC_SSJSET_1728: for a prime q >= 5 and an algebraically closed field      *)
(* k of characteristic q, 1728 is a supersingular j-invariant iff q MOD      *)
(* 4 = 3. Proof:                                                             *)
(* EC_SSJSET_EQ_SS_JSET_HASSE and SS_JSET_HASSE_1728.                        *)
(* ------------------------------------------------------------------------- *)

let EC_SSJSET_1728 = prove
 (`!q (k:A ring).
     prime q /\ 5 <= q /\ algebraically_closed_field k /\ ring_char k = q
     ==> (ring_of_num k 1728 IN ec_ssjset q k <=> q MOD 4 = 3)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 2)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[EC_SSJSET_EQ_SS_JSET_HASSE] THEN
  MATCH_MP_TAC SS_JSET_HASSE_1728 THEN
  ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* EC_SSJSET_CARD: for a prime q >= 5 and an algebraically closed field k of *)
(* characteristic q there are q DIV 12 + [q MOD 3 = 2] + [q MOD 4 = 3]       *)
(* supersingular j-invariants. Proof: ec_ssjset q k = ss_jset_hasse q k      *)
(* (EC_SSJSET_EQ_SS_JSET_HASSE) and SS_JSET_HASSE_CARD.                      *)
(* ------------------------------------------------------------------------- *)

let EC_SSJSET_CARD = prove
 (`!q (k:A ring).
     algebraically_closed_field k /\ prime q /\ 5 <= q /\ ring_char k = q
     ==> CARD(ec_ssjset q k) =
         q DIV 12 + (if q MOD 3 = 2 then 1 else 0) +
         (if q MOD 4 = 3 then 1 else 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ec_ssjset q (k:A ring) = ss_jset_hasse q k` SUBST1_TAC THENL
   [MATCH_MP_TAC EC_SSJSET_EQ_SS_JSET_HASSE THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    MATCH_MP_TAC SS_JSET_HASSE_CARD THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* EC_SSJSET_NONEMPTY: for a prime q and an algebraically closed field k of  *)
(* characteristic q there is a supersingular j-invariant. Proof: for q < 5,  *)
(* 0 is one (EC_SSJSET_ZERO_SMALL_CHAR); for q >= 5, q is prime to 6 and     *)
(* the count q DIV 12 + [q MOD 3 = 2] + [q MOD 4 = 3] of SS_JSET_HASSE_CARD  *)
(* (with EC_SSJSET_EQ_SS_JSET_HASSE) is positive: q DIV 12 > 0 for q >= 12,  *)
(* and the cases q < 12 by EXPAND_CASES_CONV.                                *)
(* ------------------------------------------------------------------------- *)

let EC_SSJSET_NONEMPTY = prove
 (`!q (k:A ring).
     prime q /\ algebraically_closed_field k /\ ring_char k = q
     ==> ~(ec_ssjset q k = {})`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  ASM_CASES_TAC `q < 5` THENL
   [ASM_MESON_TAC[EC_SSJSET_ZERO_SMALL_CHAR; NOT_IN_EMPTY]; ALL_TAC] THEN
  SUBGOAL_THEN `5 <= q /\ ~(q = 2) /\ ~(2 divides q) /\ ~(3 divides q)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2; PRIME_3] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `k:A ring`] SS_JSET_HASSE_CARD) THEN
  ASM_SIMP_TAC[GSYM EC_SSJSET_EQ_SS_JSET_HASSE; CARD_CLAUSES] THEN
  ASM_CASES_TAC `12 <= q` THENL
   [SUBGOAL_THEN `~(q DIV 12 = 0)` MP_TAC THENL
     [ASM_SIMP_TAC[DIV_EQ_0; ARITH_EQ] THEN ASM_ARITH_TAC; ARITH_TAC];
    ALL_TAC] THEN
  UNDISCH_TAC `~(2 divides q)` THEN UNDISCH_TAC `~(3 divides q)` THEN
  UNDISCH_TAC `5 <= q` THEN UNDISCH_TAC `~(12 <= q)` THEN
  SIMP_TAC[DIVIDES_MOD; ARITH_EQ] THEN
  SPEC_TAC(`q:num`,`n:num`) THEN REWRITE_TAC[NOT_LE] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* EC_SSJSET_SUM_INV_JWIDTH: with the same hypotheses, the sum over the      *)
(* supersingular j-invariants of the inverse widths (the width is 3 at j =   *)
(* 0, 2 at j = 1728, else 1) is (q - 1) / 12. Proof:                         *)
(* EC_SSJSET_EQ_SS_JSET_HASSE and SS_JSET_HASSE_SUM_INV_JWIDTH.              *)
(* ------------------------------------------------------------------------- *)

let EC_SSJSET_SUM_INV_JWIDTH = prove
 (`!q (k:A ring).
     algebraically_closed_field k /\ prime q /\ 5 <= q /\ ring_char k = q
     ==> sum (ec_ssjset q k)
             (\j. inv(if j = ring_0 k then &3
                      else if j = ring_of_num k 1728 then &2 else &1)) =
         (&q - &1) / (&12:real)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ec_ssjset q (k:A ring) = ss_jset_hasse q k` SUBST1_TAC THENL
   [MATCH_MP_TAC EC_SSJSET_EQ_SS_JSET_HASSE THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    MATCH_MP_TAC SS_JSET_HASSE_SUM_INV_JWIDTH THEN ASM_REWRITE_TAC[]]);;
